import FiniteMemory.Panels
import FiniteMemory.Binary
import FiniteMemory.Generators

/-!
Rescaling a finite table and applying both obstruction theorems. Closure
of the fixed-size factorization sets is a premise proved in the paper.
-/

namespace FiniteMemory
open Filter Topology Matrix
open scoped ComplexOrder
noncomputable section

def rescale {n : ℕ} (F : Table n) (x y : Fin n → ℝ) : Table n :=
  fun i j => x i * y j * F i j

theorem classical_scale {n r : ℕ} {F : Table n} (hf : ClassicalFactor F r)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    ClassicalFactor (rescale F x y) r := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  refine ⟨fun i k => x i * A i k,fun j k => y j * B j k,
    fun i k => mul_nonneg (hx i) (ha i k),fun j k => mul_nonneg (hy j) (hb j k),?_⟩
  intro i j
  rw [rescale,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem quantum_scale {n r : ℕ} {F : Table n} (hf : QuantumFactor F r)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    QuantumFactor (rescale F x y) r := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  refine ⟨fun i => x i • A i,fun j => y j • B j,
    fun i => (ha i).smul (hx i),fun j => (hb j).smul (hy j),?_⟩
  intro i j
  rw [rescale,h,pairing,pairing,smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul]
  simp [mul_assoc]

theorem classical_panel_limit {n r : ℕ}
    (hc : IsClosed {F : Table n | ClassicalFactor F r})
    (F : ℕ → ℕ → Table n) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hF : ∀ k l, ClassicalFactor (F k l) r)
    (hl : ∀ k i j, Tendsto (fun l => F k l i j) atTop (𝓝 (d k ^ 2 + panel 1 i j))) :
    n ≤ 2^r :=
  classical_obstruction (r:=r) (two_limits hc F 1 d hd hF hl)

theorem quantum_panel_limit {n r : ℕ}
    (hq : QuarticCover r)
    (hc : IsClosed {F : Table n | QuantumFactor F r})
    (F : ℕ → ℕ → Table n) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hF : ∀ k l, QuantumFactor (F k l) r)
    (hl : ∀ k i j, Tendsto (fun l => F k l i j) atTop (𝓝 (d k ^ 2 + panel (1/2) i j))) :
    n ≤ 4 * 7^(2*r^2) :=
  quantum_obstruction hq (two_limits hc F (1/2) d hd hF hl)

end
end FiniteMemory
