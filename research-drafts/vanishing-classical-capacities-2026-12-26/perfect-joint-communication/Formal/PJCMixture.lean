import PJCTypes
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy of an ensemble and the loss under measuring a reference

All matrices are over ℂ. The entropy is the Shannon entropy of the
spectrum, padded with zeroes when necessary. The measurement identity
uses the purifying system. Its conditional states are the right Gram
matrices of the projected purification.
-/
namespace PerfectJoint.Types
open Finset Matrix Entropy
noncomputable section

variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]

lemma col_unit (U : Matrix I I ℂ) (hu : U * Uᴴ = 1) (i : I) :
    ∑ j, Complex.normSq (U j i) = 1 := by
  simpa only [conjTranspose_apply, Complex.star_def, Complex.normSq_conj] using
    row_unit Uᴴ (by rw [conjTranspose_conjTranspose, mul_eq_one_comm.mpr hu]) i

lemma diagonal (r : I → ℝ) (U : Matrix I I ℂ) (i : I) :
    rotate U r i i = ((∑ j, Complex.normSq (U i j) * r j : ℝ) : ℂ) := by
  rw [rotate, Matrix.mul_apply, Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [diagR, mul_diagonal, conjTranspose_apply, Complex.star_def, Complex.ofReal_mul,
      ← Complex.mul_conj]
  ring

theorem concave {w : T → ℝ} {p : I → ℝ} {r : T → I → ℝ} {U : T → Matrix I I ℂ}
    (hw : ∀ t, 0 ≤ w t) (h1 : ∑ t, w t = 1) (hr : ∀ t i, 0 ≤ r t i)
    (hu : ∀ t, U t * (U t)ᴴ = 1)
    (mix : diagR p = ∑ t, (w t : ℂ) • rotate (U t) (r t)) :
    ∑ t, w t * H (r t) ≤ H p := by
  have diag (i : I) : p i = ∑ t, w t * ∑ j, Complex.normSq (U t i j) * r t j := by
    apply Complex.ofReal_inj.mp
    have h := congrArg (fun A : Matrix I I ℂ => A i i) mix
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal] at h
    simpa only [diagR, diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul] using h
  let v (i : I) (a : T × I) := w a.1 * Complex.normSq (U a.1 i a.2)
  have jensen (i : I) : p i * Real.log (p i) ≤
      ∑ a : T × I, v i a * (r a.1 a.2 * Real.log (r a.1 a.2)) := by
    have e : ∑ a, v i a = 1 := by
      rw [Fintype.sum_prod_type]
      simpa only [v, ← Finset.mul_sum, row_unit _ (hu _), mul_one] using h1
    have mass : ∑ a, v i a * r a.1 a.2 = p i := by
      rw [Fintype.sum_prod_type, diag]
      simp only [v, mul_assoc, Finset.mul_sum]
    have h := Real.convexOn_mul_log.map_sum_le (fun a _ =>
      mul_nonneg (hw a.1) (Complex.normSq_nonneg (U a.1 i a.2))) e
      (show ∀ a : T × I, a ∈ univ → r a.1 a.2 ∈ Set.Ici (0:ℝ) from fun a _ => hr _ _)
    simp only [v] at mass
    simpa only [smul_eq_mul, v, mass] using h
  have total := sum_le_sum (s := univ) (fun i _ => jensen i)
  rw [sum_comm] at total
  have eq (a : T × I) : ∑ i, v i a * (r a.1 a.2 * Real.log (r a.1 a.2)) =
      w a.1 * (r a.1 a.2 * Real.log (r a.1 a.2)) := by
    rw [← Finset.sum_mul]
    simp only [v, ← Finset.mul_sum, col_unit _ (hu _), mul_one]
  simp only [eq, Fintype.sum_prod_type, ← Finset.mul_sum] at total
  simp only [H, Real.logb, ← mul_div_assoc, ← sum_div, mul_neg, sum_neg_distrib]
  exact neg_le_neg (div_le_div_of_nonneg_right total (Real.log_pos (by norm_num)).le)

variable {J : Type} [Fintype J]

/-- Z is the coefficient matrix of a purification in a basis that
diagonalizes the untouched system. The projectors may be singular.
The last spectral resolution is on the untouched system. -/
theorem measured {w : T → ℝ} {p : I → ℝ} {r : T → I → ℝ} {U : T → Matrix I I ℂ}
    (hw : ∀ t, 0 ≤ w t) (h1 : ∑ t, w t = 1) (hr : ∀ t i, 0 ≤ r t i)
    (hu : ∀ t, U t * (U t)ᴴ = 1)
    (Z : Matrix J I ℂ) (M : T → Matrix J J ℂ) [DecidableEq J]
    (state : Zᴴ * Z = diagR p) (complete : ∑ t, (M t)ᴴ * (M t) = 1)
    (post : ∀ t, (M t * Z)ᴴ * (M t * Z) = (w t : ℂ) • rotate (U t) (r t)) :
    ∑ t, w t * H (r t) ≤ H p := by
  apply concave hw h1 hr hu
  rw [← state]
  simp only [← post, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, complete, Matrix.mul_one]

end
end PerfectJoint.Types
