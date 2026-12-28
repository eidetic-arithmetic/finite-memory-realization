import PJCMixture
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Spectral lower bound for the entropy of a matrix average

We compare unnormalized spectra, with natural logarithms. Interpolation
uses x log (1 - v + v x), so zero eigenvalues introduce no improper
integrals. The matrix step uses both eigenbases in the basis of their
average. The resolvent estimate is established by a pointwise square.
-/
namespace PerfectJoint.Resolvent
open Finset Matrix Entropy
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def piece (v x : ℝ) := 1 - v + v*x

def curve (w a : I → ℝ) (v : ℝ) := ∑ i, w i * (a i * Real.log (piece v (a i)))

def slope (w a : I → ℝ) (v : ℝ) :=
  (∑ i, w i * a i) / v - (∑ i, w i) / v^2 +
  ((1-v)/v^2) * ∑ i, w i / piece v (a i)

lemma pos {v x : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    0 < piece v x :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hv.2) (mul_nonneg hv.1.le hx)

lemma curve_cont (w a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ContinuousOn (curve w a) (Set.Icc (0:ℝ) 1) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  rcases (ha i).eq_or_lt with he|hi
  · simp [← he, continuousOn_const]
  have hn : ∀ v ∈ Set.Icc (0:ℝ) 1, piece v (a i) ≠ 0 := by
    intro v hv
    rcases hv.1.eq_or_lt with h|h
    · simp [← h, piece]
    exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) (mul_pos h hi)).ne'
  exact continuousOn_const.mul (continuousOn_const.mul
    (ContinuousOn.log (by unfold piece; fun_prop) hn))

lemma curve_deriv (w a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (curve w a) (slope w a v) v := by
  have atom (i : I) : HasDerivAt (fun u => w i * (a i * Real.log (piece u (a i))))
      (w i * a i / v - w i / v^2 + (1-v)/v^2 * (w i / piece v (a i))) v := by
    have dp : HasDerivAt (fun u => piece u (a i)) ((0-1)+1*a i) v :=
      ((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id' v)).add
        ((hasDerivAt_id' v).mul_const (a i))
    have ht := pos hv (ha i)
    convert ((dp.log ht.ne').const_mul (a i)).const_mul (w i) using 1
    have vp := hv.1
    field_simp
    unfold piece
    ring
  have h := HasDerivAt.fun_sum (u := univ) (fun i _ => atom i)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum] at h
  exact h

theorem compare {w a : I → ℝ} {u b : J → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (h0 : ∑ i, w i = ∑ j, u j)
    (h1 : ∑ i, w i * a i = ∑ j, u j * b j)
    (hr : ∀ v ∈ Set.Ioo (0:ℝ) 1,
      (∑ i, w i / piece v (a i)) ≤ ∑ j, u j / piece v (b j)) :
    ∑ i, w i * (a i * Real.log (a i)) ≤ ∑ j, u j * (b j * Real.log (b j)) := by
  have hd (v : ℝ) (hv : v ∈ interior (Set.Icc (0:ℝ) 1)) :
      HasDerivAt (curve u b - curve w a) (slope u b v - slope w a v) v := by
    rw [interior_Icc] at hv
    exact (curve_deriv u b hb hv).sub (curve_deriv w a ha hv)
  have mono : MonotoneOn (curve u b - curve w a) (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((curve_cont u b hb).sub (curve_cont w a ha))
    · exact fun v hv => (hd v hv).differentiableAt.differentiableWithinAt
    intro v hv
    rw [(hd v hv).deriv]
    rw [interior_Icc] at hv
    apply sub_nonneg.mpr
    unfold slope
    rw [h0,h1]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hr v hv)
      (div_nonneg (sub_nonneg.mpr hv.2.le) (sq_nonneg _))) _
  have h := mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simpa [curve, piece, sub_nonneg] using h

lemma square (z y : ℂ) {x : ℝ} (hx : 0 < x) :
    2 * (z * star y).re - x * Complex.normSq y ≤ Complex.normSq z / x := by
  have h := Complex.normSq_nonneg (z - (x : ℂ) * y)
  simp only [Complex.normSq_sub, map_mul, Complex.normSq_ofReal,
    Complex.conj_ofReal] at h
  rw [mul_left_comm z (x : ℂ), Complex.re_ofReal_mul] at h
  rw [le_div_iff₀ hx, Complex.star_def]
  nlinarith only [h]

variable [DecidableEq I]

def change (B C : Matrix I I ℂ) (y : I → ℝ) := Bᴴ * diagR y * C

omit [Fintype I] in
lemma diag_star (y : I → ℝ) : (diagR y)ᴴ = diagR y := by
  ext i j
  by_cases he : i = j
  · subst j; simp [diagR]
  · simp [diagR, he, Ne.symm he]

lemma change_star (B C : Matrix I I ℂ) (y : I → ℝ) :
    (change B C y)ᴴ = change C B y := by
  simp only [change, conjTranspose_mul, conjTranspose_conjTranspose, diag_star, Matrix.mul_assoc]

lemma diag_mul (x y : I → ℝ) : diagR x * diagR y = diagR (fun i => x i * y i) := by
  simp only [diagR, diagonal_mul_diagonal, Complex.ofReal_mul]

lemma row_mix (x y : I → ℝ) (B C : Matrix I I ℂ) (hc : C * Cᴴ = 1) (i : I) :
    (∑ j, (change B C x i j * star (change B C y i j)).re) =
      ∑ k, Complex.normSq (B k i) * (x k * y k) := by
  have h : change B C x * (change B C y)ᴴ = rotate Bᴴ (fun k => x k * y k) := by
    rw [change_star, change, change, rotate, conjTranspose_conjTranspose, ← diag_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Bᴴ * diagR x), hc,
      Matrix.mul_one, Matrix.mul_assoc Bᴴ (diagR x)]
  have g := congrArg (fun A : Matrix I I ℂ => (A i i).re) h
  simp only [Types.diagonal, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_re,
    Complex.re_sum, Complex.star_def, Complex.normSq_conj] at g
  simpa only [Complex.star_def] using g

lemma row_sq (y : I → ℝ) (B C : Matrix I I ℂ) (hc : C * Cᴴ = 1) (i : I) :
    ∑ j, Complex.normSq (change B C y i j) =
      ∑ k, Complex.normSq (B k i) * y k ^ 2 := by
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, sq] using
    row_mix y y B C hc i

lemma col_sq (y : I → ℝ) (B C : Matrix I I ℂ) (hb : B * Bᴴ = 1) (j : I) :
    ∑ i, Complex.normSq (change B C y i j) =
      ∑ k, Complex.normSq (C k j) * y k ^ 2 := by
  have h := row_sq y C B hb j
  rw [← change_star] at h
  simpa only [conjTranspose_apply, Complex.star_def, Complex.normSq_conj] using h

def mid (p q : I → ℝ) (ij : I × I) := (p ij.1 + q ij.2)/2

def overlap (B C : Matrix I I ℂ) (ij : I × I) := Complex.normSq ((Bᴴ * C) ij.1 ij.2)

lemma change_one (B C : Matrix I I ℂ) :
    change B C (fun _ => 1) = Bᴴ * C := by
  simp [change, diagR]

lemma total_cross (y : I → ℝ) (B C : Matrix I I ℂ)
    (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1) :
    (∑ s : I × I, ((Bᴴ * C) s.1 s.2 * star (change B C y s.1 s.2)).re) = ∑ k, y k := by
  rw [Fintype.sum_prod_type, ← change_one B C]
  simp only [row_mix _ _ B C hc, one_mul]
  rw [sum_comm]
  simp only [← sum_mul, row_unit B hb, one_mul]

lemma weighted (p q y : I → ℝ) (B C : Matrix I I ℂ)
    (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1) :
    (∑ s : I × I, mid p q s * Complex.normSq (change B C y s.1 s.2)) =
    ∑ k, ((∑ i, Complex.normSq (B k i) * p i) +
      (∑ j, Complex.normSq (C k j) * q j)) / 2 * y k ^ 2 := by
  let Y := change B C y
  have row : ∑ i, ∑ j, p i * Complex.normSq (Y i j) =
      ∑ k, (∑ i, Complex.normSq (B k i) * p i) * y k ^ 2 := by
    simp only [Y, ← Finset.mul_sum, row_sq _ _ _ hc]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have col : ∑ i, ∑ j, q j * Complex.normSq (Y i j) =
      ∑ k, (∑ j, Complex.normSq (C k j) * q j) * y k ^ 2 := by
    rw [sum_comm]
    simp only [Y, ← Finset.mul_sum, col_sq _ _ _ hb]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_prod_type]
  simp only [mid, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
  rw [row, col]

lemma middle {p q a : I → ℝ} {B C : Matrix I I ℂ}
    (h : diagR a + diagR a = rotate B p + rotate C q) (k : I) :
    ((∑ i, Complex.normSq (B k i) * p i) + (∑ j, Complex.normSq (C k j) * q j))/2 =
      a k := by
  have hk := congrArg (fun M : Matrix I I ℂ => (M k k).re) h
  simp only [Matrix.add_apply, Types.diagonal, diagR, diagonal_apply_eq, Complex.add_re,
    Complex.ofReal_re] at hk
  linarith

variable {p q a : I → ℝ} {B C : Matrix I I ℂ}

lemma total_sq (y : I → ℝ) (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1) :
    (∑ s : I × I, Complex.normSq (change B C y s.1 s.2)) = ∑ k, y k ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [row_sq _ _ _ hc]
  rw [sum_comm]
  simp only [← sum_mul, row_unit B hb, one_mul]

lemma test (y : I → ℝ) (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1)
    (h : diagR a + diagR a = rotate B p + rotate C q) (v : ℝ) :
    (∑ s : I × I, piece v (mid p q s) * Complex.normSq (change B C y s.1 s.2)) =
      ∑ k, piece v (a k) * y k ^ 2 := by
  have w := weighted p q y B C hb hc
  simp only [middle h] at w
  simp only [piece, add_mul, mul_assoc v, sum_add_distrib, ← mul_sum, w, total_sq y hb hc]

omit [Fintype I] [DecidableEq I] in
lemma mid_nonneg (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (s : I × I) :
    0 ≤ mid p q s := div_nonneg (add_nonneg (hp _) (hq _)) (by norm_num)

theorem inverse_order (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (ha : ∀ i, 0 ≤ a i)
    (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1)
    (h : diagR a + diagR a = rotate B p + rotate C q)
    {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (∑ k, 1 / piece v (a k)) ≤ ∑ s, overlap B C s / piece v (mid p q s) := by
  let y (k : I) := 1 / piece v (a k)
  have hsq (k : I) : piece v (a k) * y k ^ 2 = y k := by
    have hn := pos hv (ha k)
    dsimp only [y]
    field_simp
  have e := sum_le_sum (s := univ) (fun s _ => square ((Bᴴ * C) s.1 s.2)
    (change B C y s.1 s.2) (pos hv (mid_nonneg hp hq s)))
  rw [sum_sub_distrib, ← mul_sum, total_cross y B C hb hc, test y hb hc h] at e
  simp only [hsq, two_mul, add_sub_cancel_right] at e
  exact e

theorem spectral (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (ha : ∀ i, 0 ≤ a i)
    (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1)
    (h : diagR a + diagR a = rotate B p + rotate C q) :
    -∑ k, a k * Real.log (a k) ≥
      -∑ s, overlap B C s * (mid p q s * Real.log (mid p q s)) := by
  have h0 : (∑ _k : I, (1:ℝ)) = ∑ s, overlap B C s := by
    simpa only [change_one, one_pow, overlap] using (total_sq (fun _ => 1) hb hc).symm
  have h1 : (∑ k, 1 * a k) = ∑ s, overlap B C s * mid p q s := by
    have e := weighted p q (fun _ => 1) B C hb hc
    simp only [middle h, one_pow, mul_one, change_one] at e
    simpa only [one_mul, overlap, mul_comm (mid _ _ _)] using e.symm
  have e := compare ha (mid_nonneg hp hq) h0 h1
    (fun _ hv => inverse_order hp hq ha hb hc h hv)
  simpa only [one_mul] using neg_le_neg e

end
end PerfectJoint.Resolvent
