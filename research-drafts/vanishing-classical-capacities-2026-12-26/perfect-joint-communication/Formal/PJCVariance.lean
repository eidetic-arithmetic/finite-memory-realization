import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Variance estimates for the physical dimension converse

Relative entropies in this file are in natural units. The input
information estimate is for each prior consisting of two equally
likely inputs, followed by a measurement of the test observable.
-/

namespace PerfectJoint.Variance
open Finset Real
noncomputable section

def rel (p q : ℝ) := p * log (p/q)

lemma hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    (√p - √q)^2 ≤ rel p q + q - p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h, rel, Real.sq_sqrt hq]
  have k := hs h
  have a := sqrt_pos.mpr h
  have b := sqrt_pos.mpr k
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos b a)) hp
  rw [log_div b.ne' a.ne', log_sqrt hq, log_sqrt hp, mul_sub p _ 1,
      show p * (√q / √p) = √p * √q by field_simp; rw [sq_sqrt hp]] at h1
  rw [rel, log_div h.ne' k.ne']
  linarith only [h1, sq_sqrt hq, sq_sqrt hp]

lemma mid {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (√p - √q)^2 ≤ 2 * (rel p ((p+q)/2) + rel q ((p+q)/2)) := by
  have hm : 0 ≤ (p+q)/2 := by positivity
  have a := hellinger hp hm (by intro; positivity)
  have b := hellinger hq hm (by intro; positivity)
  linarith only [a,b,sq_nonneg (√p + √q - 2*√((p+q)/2))]

variable {I : Type} [Fintype I] {p q H : I → ℝ} {t M : ℝ}

def js (p q : I → ℝ) :=
  (∑ i, (rel (p i) ((p i+q i)/2) + rel (q i) ((p i+q i)/2)))/2

lemma distance (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hj : 4 * js p q ≤ t^2) :
    ∑ i, (√(p i) - √(q i))^2 ≤ t^2 := by
  have h := sum_le_sum (s := univ) (fun i _ => mid (hp i) (hq i))
  rw [← Finset.mul_sum] at h
  unfold js at hj
  linarith only [h,hj]

/-- The second moment is taken in q alone. This is useful when the
sum of the second moments of many observables is controlled in one
common state. -/
theorem observable (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ t)
    (hj : 4 * js p q ≤ t^2) (hm : 0 ≤ M) (hh : ∀ i, |H i| ≤ M) :
    |∑ i, H i * (p i-q i)| ≤ 2*t*√(∑ i, q i*(H i)^2) + t^2*M := by
  let a i := |√(p i) - √(q i)|
  let b i := √(q i) * |H i|
  have da : ∑ i, (a i)^2 ≤ t^2 := by
    simpa only [a, sq_abs] using distance hp hq hj
  have db : ∑ i, (b i)^2 = ∑ i, q i*(H i)^2 := by
    simp only [b, mul_pow, sq_abs, sq_sqrt (hq _)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ a b
  rw [db] at hcs
  have cs := hcs.trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨ht,da⟩) (sqrt_nonneg _))
  have atom (i : I) :
      |H i*(p i-q i)| ≤ 2*(a i*b i) + (a i)^2*M := by
    have e : H i*(p i-q i) =
        2*(√(p i)-√(q i))*(√(q i)*H i) + (√(p i)-√(q i))^2*H i := by
      linear_combination -(H i)*(sq_sqrt (hp i)) + H i*(sq_sqrt (hq i))
    rw [e]
    apply (abs_add_le ..).trans
    simp only [a, b, abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (sqrt_nonneg _), mul_assoc, sq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hh i) (sq_nonneg _))
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => atom i)).trans ?_)
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc 2]
  exact add_le_add (mul_le_mul_of_nonneg_left cs (by norm_num))
    (mul_le_mul_of_nonneg_right da hm)


/-- Add the separate variances before taking the square root. -/
theorem squares {f r u : I → ℝ} {a b : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i, 0 ≤ f i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (obs : ∀ i, f i ≤ 2*t*r i + t^2*u i)
    (variance : ∑ i, (r i)^2 ≤ a^2) (size : ∑ i, (u i)^2 ≤ b^2) :
    ∑ i, (f i)^2 ≤ (2*t*a+t^2*b)^2 := by
  have hs := Real.sum_mul_le_sqrt_mul_sqrt univ r u
  have hr := sqrt_le_iff.mpr ⟨ha,variance⟩
  have hu := sqrt_le_iff.mpr ⟨hb,size⟩
  have mix := hs.trans (mul_le_mul hr hu (sqrt_nonneg _) ha)
  have atom (i : I) : (f i)^2 ≤
      (2*t)^2 * (r i)^2 + 4*t^3 * (r i*u i) + t^4 * (u i)^2 := by
    apply (pow_le_pow_left₀ (hf i) (obs i) 2).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := univ) (fun i _ => atom i)).trans
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left mix (by positivity : 0 ≤ 4*t^3),
    mul_le_mul_of_nonneg_left variance (sq_nonneg (2*t)),
    mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ t^4)]

lemma cross {f g : I → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, (f i)^2 ≤ a^2) (hg : ∑ i, (g i)^2 ≤ b^2) : ∑ i, f i*g i ≤ a*b :=
  (Real.sum_mul_le_sqrt_mul_sqrt univ f g).trans
    (mul_le_mul (sqrt_le_iff.mpr ⟨ha,hf⟩) (sqrt_le_iff.mpr ⟨hb,hg⟩)
      (sqrt_nonneg _) ha)

variable {J : Type} [Fintype J]

/-- At many labels, one family of first-side coefficients is repeated
and the second-side square budget runs over all labels together. -/
theorem many {f : I → ℝ} {g : J → I → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, (f i)^2 ≤ a^2) (hg : ∑ j, ∑ i, (g j i)^2 ≤ b^2) :
    ∑ j, ∑ i, f i*g j i ≤ √(Fintype.card J:ℝ)*a*b := by
  have hf' : ∑ p : J × I, (f p.2)^2 ≤ (√(Fintype.card J:ℝ)*a)^2 := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
      mul_pow, sq_sqrt (by positivity : 0 ≤ (Fintype.card J:ℝ))]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have hg' : ∑ p : J × I, (g p.1 p.2)^2 ≤ b^2 := by
    rwa [Fintype.sum_prod_type]
  simpa only [Fintype.sum_prod_type] using
    (cross (f := fun p : J × I => f p.2) (g := fun p => g p.1 p.2)
      (by positivity) hb hf' hg')

/-- Average the two per-message Cauchy--Schwarz terms. Here p and q
are the masses retained by the projections in the fixed states. -/
theorem compressed [Nonempty J] (mass accept err : J → ℝ) (p q a b ε z : ℝ)
    (hz : 0 ≤ z) (he : 0 ≤ ε)
    (ret : ∀ j, p+q-1-a-b ≤ mass j)
    (localTest : ∀ j, mass j ≤ accept j + err j)
    (success : ∑ j, (accept j)^2 ≤ (Fintype.card J:ℝ)*z)
    (error : ∑ j, (err j)^2 ≤ (Fintype.card J:ℝ)*ε) :
    (max 0 (p+q-1-a-b-√ε))^2 ≤ z := by
  have avg (x : J → ℝ) (r : ℝ) (hr : 0 ≤ r)
      (h : ∑ j, (x j)^2 ≤ (Fintype.card J:ℝ)*r) :
      ∑ j, x j ≤ (Fintype.card J:ℝ)*√r := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : J => (1:ℝ)) x
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
    apply h1.trans
    apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg _)).trans
    rw [Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card J:ℝ)),
        ← mul_assoc, ← sq, sq_sqrt (by positivity)]
  have h := sum_le_sum (s := univ) (fun j _ => (ret j).trans (localTest j))
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib] at h
  have h' := h.trans (add_le_add (avg accept z hz success) (avg err ε he error))
  have last : p+q-1-a-b-√ε ≤ √z := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card J:ℝ))).mp
    linarith only [h']
  exact (le_sqrt (le_max_left ..) hz).mp (max_le (sqrt_nonneg _) last)

end
end PerfectJoint.Variance
