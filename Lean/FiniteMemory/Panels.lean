import FiniteMemory.Boxes
import FiniteMemory.Quantum

/-! Scaling the amplification blocks and passing to the two successive limits. -/

namespace FiniteMemory
open Filter Topology
noncomputable section

abbrev Column := Active × ℝ
abbrev Table (n : ℕ) := Fin n → Fin n → ℝ

def thin (t : ℝ) (v : Column) : Column := (t • v.1,v.2)
def amplify (g : ℝ) (l : ℕ) (v : Column) : Column := (v.1,g^l*v.2)

theorem scaled_amplifier {g : ℝ} (hg : 1 < g) (l : ℕ) (v : Column) :
    (g⁻¹)^l • amplify g l v = thin ((g⁻¹)^l) v := by
  ext <;> simp [amplify,thin,inv_pow,show g ≠ 0 by linarith]

def prepare (v : Active) (α : ℝ) (w : Column) : Column :=
  (w.1 + w.2 • v, α*w.1 0)
def expose (u : Active) (α : ℝ) (H : Active →ₗ[ℝ] ℝ) (w : Column) : Column :=
  (w.1 + w.2 • u, α*H w.1)
def middle (T : Active →ₗ[ℝ] Active) (w : Column) : Column := (T w.1,w.2)
def readout (τ : Active →ₗ[ℝ] ℝ) (w : Column) : ℝ := τ w.1 + w.2

/-- A panel entry with letter weights removed and both blocks divided by their gains. -/
def sample (τ H : Active →ₗ[ℝ] ℝ) (u v : Active) (α : ℝ) (w : Column)
    (T : Active →ₗ[ℝ] Active) (t : ℝ) : ℝ :=
  readout τ (thin t (expose u α H (middle T (prepare v α (thin t w)))))

theorem sample_zero (τ H : Active →ₗ[ℝ] ℝ) (u v : Active) (α : ℝ) (w : Column)
    (T : Active →ₗ[ℝ] Active) :
    sample τ H u v α w T 0 = w.2 * α * H (T v) := by
  simp [sample,thin,readout,expose,middle,prepare]
  ring

theorem sample_limit (τ H : Active →ₗ[ℝ] ℝ) (u v : Active) (α : ℝ) (w : Column)
    (T : Active →ₗ[ℝ] Active) {g : ℝ} (hg : 1 < g) :
    Tendsto (fun l : ℕ => sample τ H u v α w T ((g⁻¹)^l)) atTop
      (𝓝 (w.2 * α * H (T v))) := by
  have hτ := τ.continuous_of_finiteDimensional
  have hH := H.continuous_of_finiteDimensional
  have hT := T.continuous_of_finiteDimensional
  have hs : Continuous (sample τ H u v α w T) := by
    unfold sample thin readout expose middle prepare
    fun_prop
  rw [← sample_zero τ H u v α w T]
  exact (hs.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hg))

/-- The closure premise concerns finite tables at a fixed factor size. -/
theorem two_limits {n : ℕ} {S : Set (Table n)} (hc : IsClosed S)
    (F : ℕ → ℕ → Table n) (c : ℝ) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hF : ∀ k l, F k l ∈ S)
    (hl : ∀ k i j, Tendsto (fun l => F k l i j) atTop (𝓝 (d k ^ 2 + panel c i j))) :
    panel (n:=n) c ∈ S := by
  let G : ℕ → Table n := fun k i j => d k ^ 2 + panel c i j
  have hm : ∀ k, G k ∈ S := by
    intro k
    exact hc.mem_of_tendsto
      (show Tendsto (F k) atTop (𝓝 (G k)) from tendsto_pi_nhds.mpr fun i =>
        tendsto_pi_nhds.mpr fun j => hl k i j)
      (Eventually.of_forall (hF k))
  have ht : Tendsto G atTop (𝓝 (panel (n:=n) c)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [G,zero_pow (by decide : 2 ≠ 0),zero_add] using
      (hd.pow 2).add_const (panel c i j)
  exact hc.mem_of_tendsto ht (Eventually.of_forall hm)

end
end FiniteMemory
