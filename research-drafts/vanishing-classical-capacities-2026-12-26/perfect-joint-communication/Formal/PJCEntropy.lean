import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The collision estimate with singular reference state

The two matrices may have different eigenbases. We use the first
eigenbasis as coordinates, so that U changes the second eigenbasis to
the first. Inverses at eigenvalue zero act as zero. Eigenvalue-zero
components are removed *before* applying concavity of the logarithm.
-/

namespace PerfectJoint.Entropy
open Finset Matrix
noncomputable section

variable {I : Type} [Fintype I]

/-- Jensen on the positive-weight support. -/
theorem log_mean (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hx : ∀ i, 0 < w i → 0 < x i) :
    ∑ i, w i * Real.log (x i) ≤ Real.log (∑ i, w i * x i) := by
  let S := univ.filter fun i => 0 < w i
  have drop (f : I → ℝ) : (∑ i ∈ S, w i * f i) = ∑ i, w i * f i := by
    refine sum_filter_of_ne ?_
    intro i _ h
    exact (hw i).lt_of_ne (fun he => h (by rw [← he, zero_mul]))
  have h1 : ∑ i ∈ S, w i = 1 := by
    simpa only [mul_one] using (drop (fun _ => 1)).trans (by simpa using hsum)
  have hm : ∀ i ∈ S, x i ∈ Set.Ioi (0:ℝ) := fun i hi => hx i (mem_filter.mp hi).2
  have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun i _ => hw i) h1 hm
  simpa only [smul_eq_mul, drop] using j

theorem entropy_collision (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    -Real.logb 2 (∑ i, p i ^ 2) ≤ -∑ i, p i * Real.logb 2 (p i) := by
  apply neg_le_neg
  simp only [Real.logb, ← mul_div_assoc, ← sum_div, sq]
  exact div_le_div_of_nonneg_right (log_mean p p hp hsum (fun _ h => h))
    (Real.log_pos (by norm_num)).le

/- A spectral pair is specified in the eigenbasis of the first state. -/
variable [DecidableEq I]

def diagR (p : I → ℝ) : Matrix I I ℂ := diagonal fun i => (p i : ℂ)

def rotate (U : Matrix I I ℂ) (q : I → ℝ) := U * diagR q * Uᴴ

def mass (p : I → ℝ) (U : Matrix I I ℂ) (s : I × I) :=
  p s.1 * Complex.normSq (U s.1 s.2)

lemma row_unit (U : Matrix I I ℂ) (hu : U * Uᴴ = 1) (i : I) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have e : (U * Uᴴ) i i = 1 := by rw [hu, one_apply_eq]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj] using e

lemma mass_unit (p : I → ℝ) (U : Matrix I I ℂ) (hu : U * Uᴴ = 1)
    (hp : ∑ i, p i = 1) : ∑ s, mass p U s = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [mass, ← mul_sum, row_unit U hu, mul_one] using hp

lemma pair_trace (p q : I → ℝ) (U : Matrix I I ℂ) :
    (diagR p * rotate U q).trace =
      ((∑ i, ∑ j, p i * Complex.normSq (U i j) * q j : ℝ) : ℂ) := by
  simp only [Matrix.trace, diagR, rotate, diag_apply, diagonal_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_apply, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def]
  rw [← Complex.mul_conj]
  ring

lemma ratio_trace (p q : I → ℝ) (U : Matrix I I ℂ) :
    ((diagR p)^2 * rotate U (fun j => (q j)⁻¹)).trace.re =
      ∑ s, mass p U s * (p s.1 / q s.2) := by
  have hd : (diagR p)^2 = diagR (fun i => p i ^ 2) := by
    simp only [sq, diagR, diagonal_mul_diagonal, Complex.ofReal_mul]
  rw [hd, pair_trace, Complex.ofReal_re, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  unfold mass
  dsimp
  ring


/-- Vanishing overlap of the first support with the second kernel. -/
def Compatible (p q : I → ℝ) (U : Matrix I I ℂ) : Prop :=
  ∀ i j, 0 < p i → q j = 0 → U i j = 0

omit [Fintype I] [DecidableEq I] in
lemma positive_pair {p q : I → ℝ} {U : Matrix I I ℂ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) (hc : Compatible p q U)
    (s : I × I) (hs : 0 < mass p U s) : 0 < p s.1 ∧ 0 < q s.2 := by
  have h1 : 0 < p s.1 := lt_of_le_of_ne (hp _) (by
    intro he; unfold mass at hs; rw [← he, zero_mul] at hs; exact lt_irrefl _ hs)
  refine ⟨h1, lt_of_le_of_ne (hq _) ?_⟩
  intro he
  unfold mass at hs
  rw [hc _ _ h1 he.symm, map_zero, mul_zero] at hs
  exact lt_irrefl _ hs

lemma relative_trace {p q : I → ℝ} {U : Matrix I I ℂ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) (hu : U * Uᴴ = 1) (hc : Compatible p q U) :
    (diagR p * (diagR (Real.log ∘ p) - rotate U (Real.log ∘ q))).trace.re =
      ∑ s, mass p U s * Real.log (p s.1 / q s.2) := by
  rw [Matrix.mul_sub, trace_sub, pair_trace, Complex.sub_re, Complex.ofReal_re,
    Fintype.sum_prod_type]
  simp only [diagR, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← sum_sub_distrib, Function.comp_apply]
  refine sum_congr rfl (fun i _ => ?_)
  conv_lhs => lhs; rw [← mul_one (p i * Real.log (p i)), ← row_unit U hu i, mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  have h : 0 ≤ mass p U (i,j) := mul_nonneg (hp i) (Complex.normSq_nonneg _)
  rcases h.eq_or_lt with he | hl
  · unfold mass at *
    dsimp at he ⊢
    linear_combination (Real.log (p i / q j) - Real.log (p i) + Real.log (q j)) * he
  · obtain ⟨h1,h2⟩ := positive_pair hp hq hc (i,j) hl
    unfold mass
    rw [Real.log_div h1.ne' h2.ne']
    dsimp
    ring

/-- D(omega || sigma) in bits is bounded by log₂ Tr(omega² sigma⁺).
The reference is arbitrary and may be singular. The conclusion is
in spectral coordinates but the traces are actual matrix products. -/
theorem relative_collision {p q : I → ℝ} {U : Matrix I I ℂ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) (hsum : ∑ i, p i = 1) (hu : U * Uᴴ = 1)
    (hc : Compatible p q U) :
    (diagR p * (diagR (Real.log ∘ p) - rotate U (Real.log ∘ q))).trace.re /
        Real.log 2 ≤ Real.logb 2 (((diagR p)^2 * rotate U (fun j => (q j)⁻¹)).trace.re) := by
  rw [relative_trace hp hq hu hc, ratio_trace, Real.logb]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  apply log_mean (mass p U) (fun s => p s.1 / q s.2) _ (mass_unit p U hu hsum)
  · intro s hs
    obtain ⟨h1,h2⟩ := positive_pair hp hq hc s hs
    exact div_pos h1 h2
  · exact fun s => mul_nonneg (hp s.1) (Complex.normSq_nonneg _)

end
end PerfectJoint.Entropy
