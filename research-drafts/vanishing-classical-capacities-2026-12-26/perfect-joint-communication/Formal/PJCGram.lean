import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The scalar Gram converse

Everything after the block norm and uniform restricted-nullity estimates
in Theorem 7.1. No infinite binomial series and no exchange of a limiting
block length with a channel supremum are needed.
-/

namespace PerfectJoint.Gram
open Finset

noncomputable section

/-- A truncated negative-binomial sum. -/
def col (N u : ℕ) (z : ℝ) := ∑ k ∈ range (N + 1), z ^ k * k.choose u

lemma short_step (N u : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (1 - z) * col N (u+1) z ≤ z * col N u z := by
  have ident : col N (u+1) z =
      z * (∑ k ∈ range N, z ^ k * k.choose u) +
      z * (∑ k ∈ range N, z ^ k * k.choose (u+1)) := by
    rw [col, sum_range_succ', mul_sum, mul_sum, ← sum_add_distrib]
    simp only [Nat.choose_eq_zero_of_lt (Nat.succ_pos u), Nat.cast_zero, mul_zero, add_zero]
    apply sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have mono (t : ℕ) :
      z * (∑ k ∈ range N, z ^ k * k.choose t) ≤ z * col N t z := by
    rw [col, sum_range_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hz
  linarith only [ident, mono u, mono (u + 1)]

theorem col_bound (N u : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    col N u z ≤ (1-z)⁻¹ * (z/(1-z)) ^ u := by
  have hp : 0 < 1-z := sub_pos.mpr hz'
  induction u with
  | zero =>
    simp only [col, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    rw [← one_div, le_div_iff₀' hp, mul_neg_geom_sum]
    exact sub_le_self _ (by positivity)
  | succ u ih =>
    apply (mul_le_mul_iff_right₀ hp).mp
    apply le_trans (short_step N u z hz)
    apply le_trans (mul_le_mul_of_nonneg_left ih hz)
    rw [pow_succ]
    exact le_of_eq (by field_simp)

/-- The two binomial coefficients count replacing u members of k. -/
def rows (N : ℕ) (z w : ℝ) : ℝ :=
  ∑ k ∈ range (N+1), ∑ u ∈ range (k+1),
    z ^ k * k.choose u * (N-k).choose u * w ^ u

theorem row_bound (N : ℕ) {z w : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (hw : 0 ≤ w) :
    rows N z w ≤ (1-z)⁻¹ * (1 + z*w/(1-z)) ^ N := by
  calc
    rows N z w ≤ ∑ k ∈ range (N+1), ∑ u ∈ range (N+1),
        z ^ k * k.choose u * N.choose u * w ^ u := by
      apply sum_le_sum
      intro k hk
      have h : k+1 ≤ N+1 := mem_range.mp hk
      refine le_trans (b := ∑ u ∈ range (k+1),
        z ^ k * k.choose u * N.choose u * w ^ u) ?_ ?_
      · apply sum_le_sum
        intro u _
        gcongr
        exact Nat.sub_le N k
      · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
          (fun _ _ _ => by positivity)
    _ = ∑ u ∈ range (N+1), col N u z * N.choose u * w ^ u := by
      rw [sum_comm]
      simp only [col, sum_mul]
    _ ≤ ∑ u ∈ range (N+1),
        (1-z)⁻¹ * (z/(1-z)) ^ u * N.choose u * w ^ u := by
      apply sum_le_sum
      intro u _
      gcongr
      exact col_bound N u hz hz'
    _ = _ := by
      rw [add_comm (1:ℝ), add_pow, mul_sum]
      apply sum_congr rfl
      intro u _
      rw [one_pow, mul_one, show z*w/(1-z) = z/(1-z)*w by ring, mul_pow]
      ring

/-- Applying a uniform bound at all tensor powers loses no multiplicative
constant at the original block length. -/
theorem amplify {X Y C : ℝ} (hy : 0 < Y) (hC : 1 ≤ C)
    (bound : ∀ j : ℕ, 0 < j → X ^ j ≤ C * Y ^ j) : X ≤ Y := by
  by_contra! h
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C ((one_lt_div hy).mpr h)
  have hpos : 0 < j := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, pow_zero] at hj
    exact not_lt_of_ge hC hj
  rw [div_pow, lt_div_iff₀ (pow_pos hy j)] at hj
  exact (not_lt_of_ge (bound j hpos)) hj

/-- Entry estimate after the common-factor Hilbert--Schmidt bound.
Here a is the number of accumulated targets, nK in the article,
and d is the logarithm of the actual reference dimension. -/
def entry (a k u : ℕ) (b α d : ℝ) : ℝ :=
  (2:ℝ) ^ (d + b*k + α*(a+k)/2) *
    min 1 ((2:ℝ) ^ ((b*((k:ℝ)-u)-d)/2))

lemma entry_interp (a k u : ℕ) {b α r s τ c d : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hmul : c*b = s)
    (hsum : s = r - α/2 - τ) :
    (2:ℝ) ^ (-(b+r)*k) * entry a k u b α d ≤
      (2:ℝ) ^ ((1-c)*d+α*a/2) * ((2:ℝ) ^ (-τ)) ^ k * ((2:ℝ) ^ (-s)) ^ u := by
  let x := b*((k:ℝ) - u) - d
  have small : min 1 ((2:ℝ) ^ (x/2)) ≤ (2:ℝ) ^ (c*x) := by
    rcases le_total 0 x with hx | hx
    · exact le_trans (min_le_left _ _) (Real.one_le_rpow (by norm_num) (mul_nonneg hc hx))
    · refine le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      rw [show x/2 = 1/2*x by ring]
      exact mul_le_mul_of_nonpos_right hc' hx
  unfold entry
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity))
  apply le_of_eq
  simp only [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  dsimp [x]
  rw [mul_sub c _ d, ← mul_assoc c b, hmul, hsum]
  ring

/-- Including the multiplicity of each u and the multiplier weight. -/
def major (a N : ℕ) (b α r d : ℝ) : ℝ :=
  ∑ k ∈ range (N+1), ∑ u ∈ range (k+1),
    (2:ℝ) ^ (-(b+r)*k) * entry a k u b α d * k.choose u * (N-k).choose u

lemma interpolate (a N : ℕ) {b α r s τ c d : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hmul : c*b = s)
    (hsum : s = r - α/2 - τ) :
    major a N b α r d ≤
      (2:ℝ) ^ ((1-c)*d+α*a/2) * rows N ((2:ℝ) ^ (-τ)) ((2:ℝ) ^ (-s)) := by
  unfold major rows
  simp only [mul_sum]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro u _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (entry_interp a k u hc hc' hmul hsum) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- All powers satisfy the same majorization, with both a and N scaled by j.
The conclusion has no prefactor outside the two exponential terms. -/
theorem sharp (a N : ℕ) {X b α r s τ c d : ℝ}
    (hτ : 0 < τ) (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hmul : c*b = s)
    (hsum : s = r - α/2 - τ)
    (gram : ∀ j : ℕ, 0 < j → X ^ j ≤ major (a*j) (N*j) b α r (d*j)) :
    X ≤ (2:ℝ) ^ ((1-c)*d+α*a/2) * (1 + (2:ℝ)^(-s)/((2:ℝ)^τ-1)) ^ N := by
  let z := (2:ℝ) ^ (-τ)
  let w := (2:ℝ) ^ (-s)
  have hz : 0 < z := by unfold z; positivity
  have hw : 0 < w := by unfold w; positivity
  have hz' : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hτ)
  have hp : 0 < 1-z := sub_pos.mpr hz'
  have hbase : 1 ≤ (1-z)⁻¹ := (one_le_inv₀ hp).mpr (by linarith)
  have conversion : z*w/(1-z) = (2:ℝ)^(-s)/((2:ℝ)^τ-1) := by
    unfold z w
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) τ]
    have hy := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hτ
    have hne : (2:ℝ)^τ ≠ 0 := by linarith
    have hne' : (2:ℝ)^τ - 1 ≠ 0 := by linarith
    field_simp
  rw [← conversion]
  apply amplify (by positivity) hbase
  intro j hj
  apply le_trans (gram j hj)
  apply le_trans (interpolate (a*j) (N*j) hc hc' hmul hsum)
  apply le_trans (mul_le_mul_of_nonneg_left (row_bound (N*j) hz.le hz' hw.le) (by positivity))
  apply le_of_eq
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← pow_mul,
      Nat.cast_mul,
      show ((1-c)*d+α*a/2)*(j:ℝ) = (1-c)*(d*j)+α*((a:ℝ)*j)/2 by ring]
  ring

end
end PerfectJoint.Gram
