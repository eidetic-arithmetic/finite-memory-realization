import PJCEntropy
import Mathlib.Tactic.Positivity

/-!
# Power tilts of an output spectrum

Scalar arguments for the local image leakage estimate, the cancellation
of the reference charge, and the weighted list test. Spectral weights
may be zero. A ratio at an unused entry can be filled in by one.
-/

namespace PerfectJoint.Tilt
open Finset Real
noncomputable section

variable {I : Type} [Fintype I] {w x : I → ℝ} {s v D : ℝ}

/-- Compare two positive moments under a finite distribution. -/
theorem shrink (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (hd : 0 ≤ D)
    (hs : 0 < s) (hv : 0 < v) (p : v ≤ s)
    (moment : ∑ i, w i*(x i)^s ≤ D^s) :
    ∑ i, w i*(x i)^v ≤ D^v := by
  have hp : 1 ≤ s/v := (one_le_div hv).mpr p
  have hq : 0 < s/v := by positivity
  have h1 := (convexOn_rpow hp).map_sum_le (fun i _ => hw i) h
    (show ∀ i ∈ univ, x i ^ v ∈ Set.Ici (0:ℝ) from fun i _ => rpow_nonneg (hx i) _)
  have e (a : ℝ) (ha : 0 ≤ a) : (a^v)^(s/v) = a^s := by
    rw [← Real.rpow_mul ha, mul_div_cancel₀ _ hv.ne']
  simp only [smul_eq_mul,e _ (hx _)] at h1
  have z : 0 ≤ ∑ i, w i*(x i)^v :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (rpow_nonneg (hx i) v))
  apply (Real.rpow_le_rpow_iff z (Real.rpow_nonneg hd v) hq).mp
  rw [e D hd]
  exact h1.trans moment

omit [Fintype I] in
lemma above {r : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hv : 0 < v) (p : s ≤ v) :
    r^(s/2) - 1 ≤ (s/v) * r^(v/2) := by
  have q : 0 ≤ s/v := by positivity
  have z : 0 ≤ 1-s/v := sub_nonneg.mpr ((div_le_one hv).mpr p)
  have h := (convexOn_rpow_left hr).2
    (Set.mem_univ (v/2)) (Set.mem_univ 0) q z (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.rpow_zero, mul_one] at h
  rw [show s/v*(v/2) = s/2 by field_simp] at h
  linarith only [h,q]

omit [Fintype I] in
theorem atom {r : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hv : 0 < v) (p : s ≤ v) :
    (1-r^(s/2))^2 ≤ (s/v)^2*(r^v+(r⁻¹)^v) := by
  have double (a : ℝ) (ha : 0 < a) :
      ((s/v)*a^(v/2))^2 = (s/v)^2*a^v := by
    rw [mul_pow, ← Real.rpow_mul_natCast ha.le]
    norm_num
  rcases le_total 1 (r^(s/2)) with h|h
  · rw [← neg_sq, neg_sub]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr h) (above hr hs hv p) 2).trans
    rw [double _ hr]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have hi : 1 - r^(s/2) ≤ (r⁻¹)^(s/2)-1 := by
    rw [Real.inv_rpow hr.le]
    have a : 0 < r^(s/2) := by positivity
    have b := sq_nonneg (1-r^(s/2))
    apply (mul_le_mul_iff_left₀ a).mp
    rw [sub_mul, sub_mul, inv_mul_cancel₀ a.ne']
    linarith only [b]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr h) (hi.trans (above (inv_pos.mpr hr) hs hv p)) 2).trans
  rw [double _ (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

/-- Only two spectral moment bounds are required. The estimate does
not involve the number of other output sites. -/
theorem leakage (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (hx : ∀ i, 0 < x i) (hd : 0 ≤ D)
    (hs : 0 < s) (hv : 0 < v) (pv : v ≤ 1) (p : s ≤ v) (size : D^v ≤ 2)
    (plus : ∑ i, w i*(x i)^(1+s) ≤ D^(1+s))
    (minus : ∑ i, w i*(x i)⁻¹ ≤ D) :
    ∑ i, w i*(1-(x i)^(s/2))^2 ≤ (2*(s/v))^2 := by
  have hp := (shrink hw h (fun i => (hx i).le) hd (by positivity) hv
    (by linarith) plus).trans size
  have hm := (shrink hw h (fun i => (inv_pos.mpr (hx i)).le) hd zero_lt_one hv
    pv (by simpa)).trans size
  have hstep (i : I) : w i*(1-(x i)^(s/2))^2 ≤
      (s/v)^2*(w i*(x i)^v+w i*((x i)⁻¹)^v) := by
    apply (mul_le_mul_of_nonneg_left (atom (hx i) hs.le hv p) (hw i)).trans
    exact le_of_eq (by ring)
  refine (sum_le_sum (s := univ) (fun i _ => hstep i)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add hp hm) (sq_nonneg (s/v))).trans
  exact le_of_eq (by ring)


def tilt (p : I → ℝ) (s Z : ℝ) (i : I) := (p i)^(1+s)/Z

lemma tilt_sum {p : I → ℝ} {Z : ℝ} (hz : 0 < Z) (h : ∑ i, (p i)^(1+s) = Z) :
    ∑ i, tilt p s Z i = 1 := by
  simp only [tilt, ← sum_div, h, div_self hz.ne']

/-- Logarithms are natural here. The correction is a full ordinary
relative entropy, with coefficient (1+s)/s. -/
theorem tilt_identity {p : I → ℝ} {Z : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : 0 < s) (hz : 0 < Z) (h : ∑ i, (p i)^(1+s) = Z) :
    -(log Z)/s =
      -(∑ i, tilt p s Z i * log (tilt p s Z i)) +
      (1+s)/s * ∑ i, tilt p s Z i * log (tilt p s Z i / p i) := by
  have atom (i : I) :
      -(tilt p s Z i * log (tilt p s Z i)) +
        (1+s)/s * (tilt p s Z i * log (tilt p s Z i / p i)) =
      tilt p s Z i * (-(log Z)/s) := by
    rcases (hp i).eq_or_lt with t|t
    · simp [tilt,← t,Real.zero_rpow (by positivity : (1:ℝ)+s ≠ 0)]
    have ppos : 0 < p i ^ (1+s) := by positivity
    have hpos : 0 < tilt p s Z i := div_pos ppos hz
    rw [log_div hpos.ne' t.ne', tilt, log_div ppos.ne' hz.ne', Real.log_rpow t]
    field_simp
    ring
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [atom]
  rw [← Finset.sum_mul, tilt_sum hz h, one_mul]

/-- An entropy drop in a reference initially uniform is paid for
entirely by the relative entropy of the power tilt. -/
theorem pay_reference (s entropy nlog r r' rel power bound : ℝ)
    (hs : 0 < s) (nonneg : 0 ≤ rel) (data : r-r' ≤ rel)
    (identity : -power = entropy + (1+s)/s * rel)
    (repair : nlog - (entropy-r') ≤ bound) :
    nlog + r + power ≤ bound := by
  have h : 1 ≤ (1+s)/s := (one_le_div hs).mpr (by linarith)
  linarith only [data, identity, repair, mul_le_mul_of_nonneg_right h nonneg]

/-- Averaging the decoder tests. q is the null success probability for
each label. Their weighted average is at most 2 to the power -W. -/
theorem weighted {r a W b : ℝ} {q f : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (hq : ∀ i, 0 ≤ q i) (hb : 0 < b) (hb' : b ≤ 1)
    (nullTest : ∑ i, w i*q i ≤ (2:ℝ)^(-W))
    (hf : ∀ i, f i ≤ (2:ℝ)^(b*(a+r*W/2)) * (q i)^b) :
    ∑ i, w i*f i ≤ (2:ℝ)^(-b*((1-r/2)*W-a)) := by
  have hq' : ∑ i, w i*(q i)^b ≤ ((2:ℝ)^(-W))^b :=
    shrink hw h hq (by positivity) zero_lt_one hb hb' (by simpa)
  have hmul := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (2:ℝ)^(b*(a+r*W/2)))
  refine (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i))).trans ?_
  simp_rw [mul_left_comm (w _) ((2:ℝ)^(b*(a+r*W/2)))]
  rw [← Finset.mul_sum]
  apply hmul.trans
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by congr 1; ring)


section Spectral
open Matrix Entropy
variable {p q : I → ℝ} {Z : ℝ} {U : Matrix I I ℂ}

def ratio (p q : I → ℝ) (z : I × I) :=
  if 0 < p z.1 ∧ 0 < q z.2 then q z.2 / p z.1 else 1

omit [Fintype I] in
lemma ratio_pos (z : I × I) : 0 < ratio p q z := by
  unfold ratio
  split
  · next h => exact div_pos h.2 h.1
  · exact zero_lt_one

/-- The inverse moment uses the diagonal of the inverse comparison
in the first eigenbasis. Write its bound in support-safe form. -/
lemma minus_spectral (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : 0 < s) (hz : 0 < Z) (h : ∑ i, (p i)^(1+s) = Z)
    (hc : Compatible p q U)
    (inverse : ∀ i, p i * (∑ j, Complex.normSq (U i j) * (q j)⁻¹) ≤ D) :
    ∑ z, mass (tilt p s Z) U z * (ratio p q z)⁻¹ ≤ D := by
  have atom (i j : I) : mass (tilt p s Z) U (i,j) * (ratio p q (i,j))⁻¹ =
      tilt p s Z i * (p i * (Complex.normSq (U i j) * (q j)⁻¹)) := by
    rcases (hp i).eq_or_lt with he|hi
    · simp [mass, tilt, ← he, Real.zero_rpow (by positivity : (1:ℝ)+s ≠ 0)]
    rcases (hq j).eq_or_lt with he|hj
    · simp [mass, hc i j hi he.symm]
    simp only [mass,ratio,ite_eq_left (And.intro hi hj),inv_div]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [atom,← Finset.mul_sum]
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (inverse i)
      (div_nonneg (Real.rpow_nonneg (hp i) (1+s)) hz.le : 0 ≤ tilt p s Z i))).trans
  rw [← Finset.sum_mul, ← Finset.sum_div, h,div_self hz.ne',one_mul]

lemma plus_spectral [DecidableEq I] (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : 0 < s) (hz : 0 < Z) (hu : Uᴴ * U = 1)
    (hc : Compatible p q U)
    (pinch : ∑ j, (q j)^(1+s) ≤ D^(1+s)*Z) :
    ∑ z, mass (tilt p s Z) U z * (ratio p q z)^(1+s) ≤ D^(1+s) := by
  have atom (i j : I) : mass (tilt p s Z) U (i,j) * (ratio p q (i,j))^(1+s) ≤
      Complex.normSq (U i j) * ((q j)^(1+s)/Z) := by
    rcases (hp i).eq_or_lt with he|hi
    · simp only [mass, tilt, ← he, Real.zero_rpow (by positivity : (1:ℝ)+s ≠ 0),
        zero_div, zero_mul]
      exact mul_nonneg (Complex.normSq_nonneg _) (div_nonneg (rpow_nonneg (hq j) _) hz.le)
    rcases (hq j).eq_or_lt with he|hj
    · simp [mass, hc i j hi he.symm]
    have hpi : 0 < (p i)^(1+s) := by positivity
    simp only [mass, tilt, ratio, ite_eq_left (And.intro hi hj), Real.div_rpow hj.le hi.le]
    exact le_of_eq (by field_simp)
  have col (j : I) : ∑ i, Complex.normSq (U i j) = 1 := by
    have r := row_unit Uᴴ (by rw [conjTranspose_conjTranspose, hu]) j
    simpa [Complex.star_def] using r
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => atom i j))).trans
  rw [sum_comm]
  simp_rw [← Finset.sum_mul,col,one_mul,← Finset.sum_div]
  exact (div_le_iff₀ hz).mpr pinch


variable [DecidableEq I]

/-- Noncommuting spectral expansion of the weighted squared difference.
Only one changes basis. No simultaneous diagonalization is needed. -/
lemma spectral_trace (hu : U * Uᴴ = 1) (p x y : I → ℝ) :
    (diagR p * (diagR x - rotate U y)^2).trace.re =
    ∑ z, mass p U z * (x z.1-y z.2)^2 := by
  let V := diagR x * U - U * diagR y
  have h := show (diagR x - rotate U y) * U = V by
    rw [sub_mul, rotate, Matrix.mul_assoc (U * _), Matrix.mul_assoc]
    have eq : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
    rw [eq,Matrix.mul_one]
  have hadj (x : I → ℝ) : (diagR x)ᴴ = diagR x := by
    simp [diagR]
  have hself : (diagR x - rotate U y)ᴴ = diagR x - rotate U y := by
    simp [rotate, hadj,Matrix.mul_assoc]
  have key : (diagR x - rotate U y)^2 = V * Vᴴ := by
    rw [← h,conjTranspose_mul,hself,← Matrix.mul_assoc,
      Matrix.mul_assoc _ U,hu,Matrix.mul_one,sq]
  rw [key, Fintype.sum_prod_type]
  simp only [Matrix.trace, diagR, diag_apply, diagonal_mul, Complex.re_sum]
  simp only [Complex.re_sum,Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have entry : V i j = ((x i-y j : ℝ):ℂ) * U i j := by
    simp [V,diagR]
    ring
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, entry, map_mul,
      Complex.normSq_ofReal, ← Complex.ofReal_mul,Complex.ofReal_re]
  unfold mass
  ring


omit [Fintype I] [DecidableEq I] in
lemma ratio_power (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : 0 < s) (hc : Compatible p q U) (z : I × I) :
    mass p U z * ((p z.1)^(s/2)-(q z.2)^(s/2))^2 / Z =
    mass (tilt p s Z) U z * (1 - (ratio p q z)^(s/2))^2 := by
  rcases (hp z.1).eq_or_lt with he|hi
  · simp [mass,tilt, ← he,Real.zero_rpow (by positivity : (1:ℝ)+s ≠ 0)]
  rcases (hq z.2).eq_or_lt with he|hj
  · simp [mass,hc _ _ hi he.symm]
  have e : (p z.1)^(1+s) = p z.1 * ((p z.1)^(s/2))^2 := by
    rw [← Real.rpow_mul_natCast hi.le, Real.rpow_add hi,Real.rpow_one]
    norm_num
  have pos : 0 < (p z.1)^(s/2) := by positivity
  simp only [mass,tilt,e,ratio,ite_eq_left (And.intro hi hj),Real.div_rpow hj.le hi.le]
  rw [show 1-(q z.2)^(s/2)/(p z.1)^(s/2) =
      ((p z.1)^(s/2)-(q z.2)^(s/2))/(p z.1)^(s/2) by field_simp]
  rw [div_pow]
  field_simp

/-- The matrix estimate in the local projection step. p is the output
spectrum, q that of identity tensored with the partial trace. The
inverse and pinching hypotheses are the two local dimension bounds. -/
theorem matrix_leakage (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : U * Uᴴ = 1) (hc : Compatible p q U) (hd : 0 ≤ D)
    (hs : 0 < s) (hv : 0 < v) (pv : v ≤ 1) (ltv : s ≤ v) (size : D^v ≤ 2)
    (hz : 0 < Z) (h : ∑ i, (p i)^(1+s) = Z)
    (inverse : ∀ i, p i * (∑ j, Complex.normSq (U i j) * (q j)⁻¹) ≤ D)
    (pinch : ∑ j, (q j)^(1+s) ≤ D^(1+s)*Z) :
    (diagR p * (diagR (fun i => (p i)^(s/2)) -
      rotate U (fun j => (q j)^(s/2)))^2).trace.re / Z ≤ (2*(s/v))^2 := by
  have plus := plus_spectral hp hq hs hz (mul_eq_one_comm.mp hu) hc pinch
  have minus := minus_spectral hp hq hs hz h hc inverse
  have pos (z) : 0 ≤ mass (tilt p s Z) U z := mul_nonneg
    (div_nonneg (Real.rpow_nonneg (hp _) _) hz.le) (Complex.normSq_nonneg _)
  rw [spectral_trace hu, Finset.sum_div]
  simp_rw [ratio_power hp hq hs hc]
  exact leakage pos (mass_unit _ U hu (tilt_sum hz h)) ratio_pos hd
    hs hv pv ltv size plus minus

end Spectral
end
end PerfectJoint.Tilt
