import PJCEntropy

/-!
# Relative entropy versus the sandwiched second moment

A direct finite proof with two Jensen inequalities. The result uses real
probabilities, complex matrices, arbitrary changes of eigenbasis and
inversion on the support. No pinching limit is required.
-/

namespace PerfectJoint.Entropy

open Finset Matrix
noncomputable section

variable {I : Type} [Fintype I]

lemma mean_pos (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hx : ∀ i, 0 < w i → 0 < x i) :
    0 < ∑ i, w i * x i := by
  apply sum_pos'
  · intro i _
    rcases (hw i).eq_or_lt with he | h
    · rw [← he, zero_mul]
    · exact (mul_pos h (hx i h)).le
  · obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have h' := (hw i).lt_of_ne (Ne.symm h)
    exact ⟨i, hi, mul_pos h' (hx i h')⟩

def invRoot (q : I → ℝ) (j : I) : ℝ := (Real.sqrt (q j))⁻¹

def avgRoot (U : Matrix I I ℂ) (q : I → ℝ) (i : I) : ℝ :=
  ∑ j, Complex.normSq (U i j) * invRoot q j

variable {p q : I → ℝ} {U : Matrix I I ℂ}

omit [Fintype I] in
lemma root_positive (hq : ∀ j, 0 ≤ q j) (hc : Compatible p q U)
    (i : I) (hi : 0 < p i) (j : I) (hj : 0 < Complex.normSq (U i j)) :
    0 < invRoot q j := by
  have h : 0 < q j :=
    lt_of_le_of_ne (hq j) (fun e => (Complex.normSq_pos.mp hj) (hc _ _ hi e.symm))
  exact inv_pos.mpr (Real.sqrt_pos.mpr h)

variable [DecidableEq I]

lemma avg_positive (hq : ∀ j, 0 ≤ q j) (hu : U * Uᴴ = 1) (hc : Compatible p q U)
    (i : I) (hi : 0 < p i) : 0 < avgRoot U q i :=
  mean_pos _ _ (fun j => Complex.normSq_nonneg (U i j)) (row_unit U hu i)
    (root_positive hq hc i hi)

lemma jensen_row (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hu : U * Uᴴ = 1) (hc : Compatible p q U) (i : I) :
    ∑ j, mass p U (i,j) * Real.log (p i / q j) ≤
    p i * Real.log (p i * avgRoot U q i ^ 2) := by
  rcases (hp i).eq_or_lt with he | hi
  · simp [mass, ← he]
  have ha := avg_positive hq hu hc i hi
  have jensen := log_mean _ _ (fun j => Complex.normSq_nonneg (U i j))
    (row_unit U hu i) (root_positive hq hc i hi)
  change _ ≤ Real.log (avgRoot U q i) at jensen
  have atom (j : I) : mass p U (i,j) * Real.log (p i / q j) =
      p i * (Complex.normSq (U i j) * Real.log (p i) +
        2 * (Complex.normSq (U i j) * Real.log (invRoot q j))) := by
    by_cases hj : q j = 0
    · simp [mass, hc i j hi hj]
    simp only [mass, invRoot, Real.log_div hi.ne' hj, Real.log_inv, Real.log_sqrt (hq j)]
    ring
  simp_rw [atom]
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, row_unit U hu i,
      one_mul, ← Finset.mul_sum, Real.log_mul hi.ne' (pow_ne_zero _ ha.ne'),
      Real.log_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left jensen (by norm_num)) _) hi.le

/-- The diagonal part of the moment suffices for the comparison. -/
theorem diagonal_comparison (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i, p i = 1) (hu : U * Uᴴ = 1) (hc : Compatible p q U) :
    (diagR p * (diagR (Real.log ∘ p) - rotate U (Real.log ∘ q))).trace.re ≤
      Real.log (∑ i, p i * (p i * (avgRoot U q i)^2)) := by
  rw [relative_trace hp hq hu hc, Fintype.sum_prod_type]
  refine le_trans (sum_le_sum (fun i _ => jensen_row hp hq hu hc i)) ?_
  apply log_mean _ _ hp hsum
  exact fun i hi => mul_pos hi (pow_pos (avg_positive hq hu hc i hi) _)

lemma rotate_diag (q : I → ℝ) (U : Matrix I I ℂ) (i : I) :
    rotate U (invRoot q) i i = (avgRoot U q i : ℂ) := by
  rw [rotate, Matrix.mul_apply, avgRoot, Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [diagR, mul_diagonal, conjTranspose_apply, Complex.star_def, Complex.ofReal_mul,
      ← Complex.mul_conj]
  ring

lemma rotate_hermitian (r : I → ℝ) (U : Matrix I I ℂ) :
    (rotate U r).IsHermitian := by
  have h : (diagR r)ᴴ = diagR r := by
    ext i j
    by_cases he : i = j
    · subst j; simp [diagR]
    · simp [diagR, he, Ne.symm he]
  unfold Matrix.IsHermitian rotate
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, h,
    Matrix.mul_assoc]

lemma moment_expansion (p : I → ℝ) (R : Matrix I I ℂ) (hr : R.IsHermitian) :
    ((diagR p * R)*(diagR p * R)).trace.re =
      ∑ i, ∑ j, p i * (p j * Complex.normSq (R i j)) := by
  have e : ((diagR p * R)*(diagR p * R)).trace =
      ((∑ i, ∑ j, p i * (p j * Complex.normSq (R i j)) : ℝ) : ℂ) := by
    simp only [Matrix.trace, diag_apply, Complex.ofReal_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    have h : R j i = (starRingEnd ℂ) (R i j) := by
      rw [← Complex.star_def, ← conjTranspose_apply, hr.eq]
    rw [diagR, diagonal_mul, diagonal_mul, h, Complex.ofReal_mul, Complex.ofReal_mul,
      ← Complex.mul_conj]
    ring
  rw [e, Complex.ofReal_re]


lemma keep_diagonal (hp : ∀ i, 0 ≤ p i) (q : I → ℝ) (U : Matrix I I ℂ) :
    ∑ i, p i * (p i * (avgRoot U q i)^2) ≤
      ((diagR p * rotate U (invRoot q))*(diagR p * rotate U (invRoot q))).trace.re := by
  rw [moment_expansion _ _ (rotate_hermitian _ _)]
  apply sum_le_sum
  intro i _
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j =>
    p i * (p j * Complex.normSq (rotate U (invRoot q) i j))) (fun j _ =>
      mul_nonneg (hp i) (mul_nonneg (hp j) (Complex.normSq_nonneg _))) (mem_univ i))
  rw [rotate_diag, Complex.normSq_ofReal, sq]

/-- The entropy comparison used in the corrected Theorem 7.1 and the
earlier extraction argument. The traces use the first eigenbasis. -/
theorem sandwiched_collision (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i, p i = 1) (hu : U * Uᴴ = 1) (hc : Compatible p q U) :
    (diagR p * (diagR (Real.log ∘ p) - rotate U (Real.log ∘ q))).trace.re /
        Real.log 2 ≤
    Real.logb 2 (((diagR p * rotate U (invRoot q))*
                  (diagR p * rotate U (invRoot q))).trace.re) := by
  unfold Real.logb
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  apply le_trans (diagonal_comparison hp hq hsum hu hc)
  apply Real.log_le_log _ (keep_diagonal hp q U)
  exact mean_pos _ _ hp hsum (fun i hi => mul_pos hi (pow_pos (avg_positive hq hu hc i hi) _))

end
end PerfectJoint.Entropy
