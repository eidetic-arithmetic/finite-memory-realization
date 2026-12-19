import FiniteMemory.Clocks

/-!
The quantum obstruction starts with positive semidefinite Hermitian
matrices. The one external input, an explicit bound on the number of
connected pieces of a real algebraic set, is stated as a hypothesis.
-/

namespace FiniteMemory
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

abbrev CMatrix (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

def pairing {r : ℕ} (A B : CMatrix r) : ℝ := (A * B).trace.re

theorem pairing_nonneg {r : ℕ} {A B : CMatrix r} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ pairing A B := by
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [pairing,hZ,star_eq_conjTranspose,← Matrix.trace_mul_cycle Z B Zᴴ]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same Z).trace_nonneg).1

def QuantumFactor {n : ℕ} (F : Fin n → Fin n → ℝ) (r : ℕ) : Prop :=
  ∃ A B : Fin n → CMatrix r, (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
    ∀ i j, F i j = pairing (A i) (B j)

/-- A single real polynomial in a scalar and the entries of a complex square matrix. -/
def test {n r : ℕ} (B : Fin n → CMatrix r) (w : ℝ × CMatrix r) : ℝ :=
  ∑ j, (pairing (w.2ᴴ * w.2) (B j) - clock (1/2) w.1 (tick j.val))^2

theorem test_zero {n r : ℕ} (B : Fin n → CMatrix r) (w : ℝ × CMatrix r) :
    test B w = 0 ↔
    ∀ j, pairing (w.2ᴴ * w.2) (B j) = clock (1/2) w.1 (tick j.val) := by
  rw [test, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

theorem gap_excludes_test {n r : ℕ} {B : Fin n → CMatrix r} (hb : ∀ j, (B j).PosSemidef)
    {w : ℝ × CMatrix r} (hw : test B w = 0) (i : Fin n)
    (h : tick (i.val+1) < w.1) (h' : w.1 < tick i.val) : False := by
  have hp := pairing_nonneg (posSemidef_conjTranspose_mul_self w.2) (hb i)
  rw [(test_zero B w).mp hw i] at hp
  exact (forbidden_interval i.val h h').not_ge hp

/-- Milnor's degree-four component bound, restricted to the displayed
polynomials. Empty sets pad a cover smaller than the bound. -/
def QuarticCover (r : ℕ) : Prop :=
  ∀ (n : ℕ) (B : Fin n → CMatrix r),
  ∃ C : Fin (4 * 7^(2*r^2)) → Set (ℝ × CMatrix r),
    (∀ k, IsPreconnected (C k)) ∧
    (∀ k w, w ∈ C k → test B w = 0) ∧ (∀ w, test B w = 0 → ∃ k, w ∈ C k)

theorem one_tick_per_piece {n r : ℕ} {B : Fin n → CMatrix r}
    (hb : ∀ j, (B j).PosSemidef) {U : Set (ℝ × CMatrix r)}
    (hc : IsPreconnected U) (hz : ∀ w ∈ U, test B w = 0)
    {i j : Fin n} (hij : i < j)
    (hi : tick i.val ∈ Prod.fst '' U) (hj : tick j.val ∈ Prod.fst '' U) : False := by
  have hp := tick_pos i.val
  have h := tick_le_half (show i.val < j.val from hij)
  have hm : 3 * tick i.val / 4 ∈ Prod.fst '' U :=
    (hc.image Prod.fst continuous_fst.continuousOn).ordConnected.out hj hi
      ⟨by linarith,by linarith⟩
  obtain ⟨w,hw,he⟩ := hm
  apply gap_excludes_test hb (hz w hw) i
  · rw [tick_succ,he]
    linarith
  · rw [he]
    linarith

theorem quantum_obstruction {n r : ℕ} (hc : QuarticCover r)
    (hf : QuantumFactor (panel (n:=n) (1/2)) r) : n ≤ 4 * 7^(2*r^2) := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  obtain ⟨C,hp,hz,hu⟩ := hc n B
  have hmem : ∀ i : Fin n, ∃ k, tick i.val ∈ Prod.fst '' C k := by
    intro i
    obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha i).nonneg
    rw [star_eq_conjTranspose] at hZ
    have hh : test B (tick i.val,Z) = 0 := by
      apply (test_zero B _).mpr
      intro j
      simpa only [hZ,panel] using (h i j).symm
    obtain ⟨k,hk⟩ := hu _ hh
    exact ⟨k,_,hk,rfl⟩
  choose f he using hmem
  have inj : Function.Injective f := by
    intro i j e
    have hi := he i
    rw [e] at hi
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (one_tick_per_piece hb (hp _) (hz _) hij hi (he j)).elim
    · exact hij
    · exact (one_tick_per_piece hb (hp _) (hz _) hij (he j) hi).elim
  simpa using Fintype.card_le_of_injective f inj

end
end FiniteMemory
