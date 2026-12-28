import PJCGram
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Exact supports and the absolute value trick

The weighted operators in Appendix B can be indefinite. Their
positive majorants are handled here in an arbitrary unital C*-ring.
No lower bound on a nonzero singular value occurs in the proof.
-/

namespace PerfectJoint.Absolute
noncomputable section

variable {E : Type} [NormedRing E] [NormOneClass E] [StarRing E] [CStarRing E]

omit [NormOneClass E] [CStarRing E] [StarRing E] in
lemma rotate_pow (a b : E) (n : ℕ) :
    (a*b)^(n+1) = a * (b*a)^n * b := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ, h, pow_succ]
    simp only [mul_assoc]

/-- The norm of a self-adjoint product is at most the norm of the
cyclic shift, by the norm identity along powers of two. -/
theorem swap (a b : E) (h : IsSelfAdjoint (a*b)) : ‖a*b‖ ≤ ‖b*a‖ := by
  by_contra! he
  let y := (‖b*a‖ + ‖a*b‖) / 2
  have hy : 0 < y := by unfold y; linarith [norm_nonneg (b*a)]
  have hya : y < ‖a*b‖ := by unfold y; linarith
  have hyb : ‖b*a‖ ≤ y := by unfold y; linarith
  have grow := (one_lt_div hy).mpr hya
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖a‖*‖b‖/y) grow
  have e := hn.trans_le (pow_right_mono₀ grow.le (Nat.lt_two_pow_self (n := n)).le)
  dsimp only at e
  rw [div_pow, lt_div_iff₀ (pow_pos hy _), ← h.norm_pow_two_pow] at e
  let m := 2^n - 1
  have hm : 2^n = m+1 := by unfold m; have := Nat.lt_two_pow_self (n := n); omega
  rw [hm, rotate_pow] at e
  refine (not_lt_of_ge ?_) e
  calc
    ‖a * (b*a)^m * b‖ ≤ ‖a‖ * ‖(b*a)^m‖ * ‖b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖a‖ * y^m * ‖b‖ := by
      gcongr
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hyb _)
    _ = _ := by rw [pow_succ]; field_simp

omit [NormOneClass E] in
lemma replace (a b c : E) (h : star a * a = star b * b) : ‖a*c‖ = ‖b*c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, sq, ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self,
      star_mul, star_mul, ← mul_assoc, mul_assoc (star c), h]
  simp only [mul_assoc]

omit [NormOneClass E] in
lemma replace_right (a b c : E) (h : a * star a = b * star b) :
    ‖c*a‖ = ‖c*b‖ := by
  rw [← norm_star, ← norm_star (c*b), star_mul, star_mul]
  exact replace _ _ _ (by simpa only [star_star] using h)

/-- x and y represent sqrt(|D_T|) and sqrt(|D_S|). The fourth power
hypotheses and self-adjointness are enough, including at zero. -/
theorem overlap {x y A B : E}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hxa : x^4 = A^2) (hyb : y^4 = B^2) :
    ‖x*y‖^4 ≤ ‖A*B‖^2 := by
  unfold IsSelfAdjoint at hx hy ha hb
  have e : IsSelfAdjoint (y*(x*x*y)) := by
    simpa only [star_mul, hx, hy, mul_assoc] using IsSelfAdjoint.star_mul_self (x*y)
  have h := swap _ _ e
  rw [show y*(x*x*y) = star (x*y)*(x*y) by rw [star_mul,hx,hy]; simp [mul_assoc],
      CStarRing.norm_star_mul_self, mul_assoc (x*x) y y] at h
  have hx' : star (x*x) * (x*x) = star A * A := by
    rw [star_mul,hx,ha]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hxa
  have hy' : (y*y) * star (y*y) = B * star B := by
    rw [star_mul,hy,hb]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hyb
  rw [replace _ _ _ hx', replace_right _ _ _ hy', ← sq] at h
  rw [show 4 = 2*2 by norm_num, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

open Finset

/-- For one fixed output label of the square, the second input label
is a permutation of the first. Zero-pad the exact support elsewhere.
The norm hypothesis covers any product of two contractions and a phase. -/
theorem convolution {I F : Type} [Fintype I] [NormedAddCommGroup F]
    (e : Equiv.Perm I) (z : I → F) (w : I → ℝ) {U : ℝ}
    (term : ∀ i, ‖z i‖ ≤ w i * w (e i))
    (hn : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ U) :
    ‖∑ i, z i‖ ≤ U * ∑ i, w i := by
  have h : ∑ i, w (e i)^2 = ∑ i, w i^2 := Equiv.sum_comp e (fun i => w i ^ 2)
  have h' : ∑ i, w i^2 ≤ U * ∑ i, w i := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu i) (hn i)
  refine (norm_sum_le _ _).trans ?_
  have h'' : ∑ i, ‖z i‖ ≤ ∑ i, (w i^2 + w (e i)^2)/2 := by
    refine sum_le_sum fun i _ => (term i).trans ?_
    nlinarith only [sq_nonneg (w i - w (e i))]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_add_distrib, h] at h''
  linarith only [h'', h']

end
end PerfectJoint.Absolute
