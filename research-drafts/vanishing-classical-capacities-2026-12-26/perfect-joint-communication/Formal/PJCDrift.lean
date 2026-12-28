import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A negative-drift path with dependent increments

Edges are deleted from the head of a list. The random data are exposed
in the reverse order. The potential is a finite sum over all nonempty
prefixes with drift charged only after the first step.
-/

namespace PerfectJoint.Drift
open Finset
noncomputable section

def excursion (d : ℝ) : List ℝ → ℝ
  | [] => 0
  | z :: tail => max 0 (z + max 0 (excursion d tail - d))

lemma nonneg (d : ℝ) (zs : List ℝ) : 0 ≤ excursion d zs := by
  cases zs with
  | nil => exact le_rfl
  | cons z zs => exact le_max_left _ _

def potential (d t : ℝ) : List ℝ → ℝ
  | [] => 0
  | z :: tail => (2:ℝ) ^ (t*z) * (1 + (2:ℝ) ^ (-(t*d)) * potential d t tail)

lemma pot_nonneg (d t : ℝ) (zs : List ℝ) : 0 ≤ potential d t zs := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih => rw [potential]; positivity

/-- If the excursion crosses a positive level, some nonempty prefix
contributes at least the exponential of that level. -/
lemma pot_cross {d t : ℝ} (hd : 0 ≤ d) (zs : List ℝ)
    (h : 0 < excursion d zs) :
    (2:ℝ) ^ (t * excursion d zs) ≤ potential d t zs := by
  induction zs with
  | nil => exact False.elim (lt_irrefl 0 h)
  | cons z zs ih =>
    rw [excursion] at h ⊢
    have hp := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    rw [max_eq_right hp.le,
      potential, mul_add, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_or_gt (excursion d zs - d) 0 with he | he
    · rw [max_eq_left he, mul_zero, Real.rpow_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (pot_nonneg d t zs))
    · have hn : 0 < excursion d zs := by linarith
      rw [max_eq_right he.le, show t*(excursion d zs-d) = -(t*d)+t*excursion d zs by ring,
          Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact le_trans (mul_le_mul_of_nonneg_left (ih hn) (by positivity))
        (le_add_of_nonneg_left zero_le_one)

variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  prob : ∀ a, 0 ≤ w a
  unit : ∑ a, w a = 1

def avg (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ a, P.w a * f a

def values (Z : List (Ω → ℝ)) (a : Ω) := Z.map (· a)

/-- For each extension, a conditional exponential moment bound tested
against any nonnegative function of the data already revealed. -/
inductive Reverse (P : Law Ω) (t m : ℝ) : List (Ω → ℝ) → Prop
  | nil : Reverse P t m []
  | cons (z : Ω → ℝ) (Z : List (Ω → ℝ)) (tail : Reverse P t m Z)
      (cond : ∀ f : List ℝ → ℝ, (∀ l, 0 ≤ f l) →
        avg P (fun a => (2:ℝ) ^ (t*z a) * f (values Z a)) ≤
        m * avg P (fun a => f (values Z a))) :
      Reverse P t m (z :: Z)

lemma avg_affine (P : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    avg P (fun a => 1 + c * f a) = 1 + c * avg P f := by
  simp only [avg, mul_add, mul_one, sum_add_distrib, P.unit, mul_left_comm (P.w _) c,
    ← mul_sum]

theorem pot_bound {P : Law Ω} {t m d : ℝ} {Z : List (Ω → ℝ)}
    (h : Reverse P t m Z) (hm : 0 ≤ m)
    (drift : (2:ℝ)^(-(t*d)) * m ≤ 1/2) :
    avg P (fun a => potential d t (values Z a)) ≤ 2*m := by
  induction h with
  | nil =>
    simp only [avg, values, List.map_nil, potential, mul_zero, sum_const_zero]
    positivity
  | cons z Z _ cond ih =>
    let q := (2:ℝ)^(-(t*d))
    have hq : 0 ≤ q := by unfold q; positivity
    have bound := cond (fun zs => 1 + q * potential d t zs)
      (fun zs => add_nonneg zero_le_one (mul_nonneg hq (pot_nonneg ..)))
    rw [avg_affine] at bound
    apply le_trans bound
    rw [mul_comm 2 m]
    apply mul_le_mul_of_nonneg_left _ hm
    change q*m ≤ 1/2 at drift
    linarith only [drift, mul_le_mul_of_nonneg_left ih hq]

/-- The conditional moment alone suffices, without any independence
assumption on the costs. -/
theorem crossing {P : Law Ω} {t m d u : ℝ} {Z : List (Ω → ℝ)}
    (h : Reverse P t m Z) (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (drift : (2:ℝ)^(-(t*d)) * m ≤ 1/2) :
    (∑ a, if u < excursion d (values Z a) then P.w a else 0)
      ≤ 2*m / (2:ℝ)^(t*u) := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  apply le_trans _ (pot_bound h hm drift)
  apply sum_le_sum
  intro a _
  split
  · next e =>
    apply mul_le_mul_of_nonneg_left _ (P.prob a)
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left e.le ht)) (pot_cross hd _ (lt_of_le_of_lt hu e))
  · rw [zero_mul]
    exact mul_nonneg (P.prob a) (pot_nonneg ..)

/-- Substitute the parameters of the path estimate in Section 6. -/
theorem log_bound {P : Law Ω} {c t d u : ℝ} {Z : List (Ω → ℝ)}
    (h : Reverse P t ((2:ℝ)^(c*t^2)) Z) (hc : 1 ≤ c)
    (ht : 1 ≤ t) (ht' : 2*c*t ≤ d) (hu : 0 ≤ u) :
    (∑ a, if u < excursion d (values Z a) then P.w a else 0)
      ≤ (2:ℝ) ^ (1-t*u+c*t^2) := by
  have hcp : 0 < c := by linarith
  have htp : 0 < t := by linarith
  have hd : 0 ≤ d := le_trans (by positivity) ht'
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have hl : 1 ≤ c*t^2 := one_le_mul_of_one_le_of_one_le hc ht2
  have he : -(t*d)+c*t^2 ≤ -1 := by
    linarith only [hl, mul_le_mul_of_nonneg_left ht' htp.le]
  have hp : (0:ℝ) < 2 := by norm_num
  have drift : (2:ℝ)^(-(t*d)) * (2:ℝ)^(c*t^2) ≤ 1/2 := by
    rw [← Real.rpow_add hp]
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he)
    rw [Real.rpow_neg hp.le, Real.rpow_one, one_div]
  apply le_trans (crossing h (by positivity) hd htp.le hu drift)
  rw [show 1-t*u+c*t^2 = (1+c*t^2)-t*u by ring, Real.rpow_sub hp,
    Real.rpow_add hp, Real.rpow_one]

end
end PerfectJoint.Drift
