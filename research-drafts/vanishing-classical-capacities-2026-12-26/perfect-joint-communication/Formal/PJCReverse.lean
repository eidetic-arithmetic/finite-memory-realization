import PJCTrace
import PJCOverlap
import PJCSandwich

/-!
# Turning the reference estimate around

In Appendix C the sliced states share a purification. Squared Hilbert–Schmidt
norms can be computed on either side of this purification. We use this to
charge the rank of a small slice, and the number of slices only once.
-/

namespace PerfectJoint.Reverse
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def energy (A : Matrix I I ℂ) := (A * A).trace.re

lemma cross (A B : Matrix I I ℂ) (ha : Aᴴ = A) (hb : Bᴴ = B) :
    (A * B).trace.re ≤ (energy A + energy B) / 2 := by
  have h := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (A - B)).trace_nonneg).1
  simp only [conjTranspose_sub, ha, hb, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Complex.sub_re, trace_mul_comm B A] at h
  unfold energy
  linarith only [h]

/-- Purity loss under pinching. Use the positive summands of the
complementary marginal from a purification, one per slice. -/
theorem pinch (A : K → Matrix I I ℂ) (hA : ∀ i, (A i)ᴴ = A i) :
    energy (∑ i, A i) ≤ Fintype.card K * ∑ i, energy (A i) := by
  calc
    energy (∑ i, A i) = ∑ i, ∑ j, (A i * A j).trace.re := by
      simp only [energy, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Complex.re_sum]
      rw [sum_comm]
    _ ≤ ∑ i, ∑ j, (energy (A i) + energy (A j)) / 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => cross _ _ (hA i) (hA j)
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

/-- With A the coefficient matrix of a purifying vector. -/
theorem dual (A : Matrix I J ℂ) : energy (A * Aᴴ) = energy (Aᴴ * A) := by
  unfold energy
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma slice_bound (A : Matrix I J ℂ) [DecidableEq J] {u : ℝ}
    (h : ((u:ℂ) • (1 : Matrix J J ℂ) - Aᴴ * A).PosSemidef) :
    energy (A * Aᴴ) ≤ u * (A * Aᴴ).trace.re := by
  have e := (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same A).trace_nonneg).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    Matrix.mul_assoc] at e
  unfold energy
  rw [Matrix.mul_assoc]
  exact sub_nonneg.mp e


/-- Slice of a state on J and a K-dimensional register. The I index
comprises the purification and all unobserved factors. Only the J marginal
needs an eigenvalue cap. No normalization is required. -/
theorem small_slice (A : K → Matrix I J ℂ) [DecidableEq J] {u : ℝ}
    (hcap : ((u:ℂ) • (1 : Matrix J J ℂ) - ∑ t, (A t)ᴴ * A t).PosSemidef) :
    energy (∑ t, A t * (A t)ᴴ) ≤
      Fintype.card K * u * (∑ t, A t * (A t)ᴴ).trace.re := by
  classical
  apply le_trans (pinch _ (fun i => by simp))
  rw [mul_assoc, trace_sum, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro t _
  apply slice_bound
  let F := fun t => (A t)ᴴ * A t
  have h := hcap.add (posSemidef_sum (x := F) (univ.erase t) (fun i _ => posSemidef_conjTranspose_mul_self _))
  change (_ - ∑ j, F j + ∑ j ∈ univ.erase t, F j).PosSemidef at h
  rw [← add_sum_erase _ F (mem_univ t), ← sub_sub, sub_add_cancel] at h
  exact h


variable {S : Type} [Fintype S] [DecidableEq J]
variable {D : K → Type} [∀ i, Fintype (D i)]

/-- The reference blocks in a purification. The columns are the retained
first output, t indexes the auxiliary basis in interval i. -/
def gram (A : S → (i : K) → D i → Matrix I J ℂ) (s : S) (i : K) :=
  ∑ t, A s i t * (A s i t)ᴴ

/-- Rank dichotomy. Here r = bn, a = n beta, v can be n log(eM), c = s/b.
The large-rank hypothesis is the bound obtained from the first-setting
Gram sum before recombining slices. -/
theorem reverse (A : S → (i : K) → D i → Matrix I J ℂ) (d p : K → ℝ)
    {r a v c G : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hc : 0 ≤ c) (hav : 0 ≤ a + v) (hG : 1 ≤ G)
    (hS : Fintype.card S ≤ (2:ℝ)^v)
    (hD : ∀ i, Fintype.card (D i) ≤ (2:ℝ)^(d i))
    (cap : ∀ s i, ((((2:ℝ)^(-r+a) : ℝ) : ℂ) • (1 : Matrix J J ℂ)
      - ∑ t, (A s i t)ᴴ * A s i t).PosSemidef)
    (mass : ∀ s i, (gram A s i).trace.re ≤ p i)
    (large : ∀ i, r - a - v ≤ d i →
      (∑ s, energy (gram A s i)) ≤ G * (2:ℝ)^(c*(r-d i)) * p i) :
    (∑ s, energy (∑ i, gram A s i)) ≤
        (Fintype.card K:ℝ) * (G * (2:ℝ)^(c*(a+v))) := by
  have pos : (0:ℝ) < 2 := by norm_num
  have h1 : 1 ≤ G * (2:ℝ)^(c*(a+v)) :=
    one_le_mul_of_one_le_of_one_le hG (Real.one_le_rpow (by norm_num) (mul_nonneg hc hav))
  have hpart (i : K) :
      (∑ s, energy (gram A s i)) ≤ G * (2:ℝ)^(c*(a+v)) * p i := by
    rcases le_total (r-a-v) (d i) with h|h
    · refine le_trans (large i h) (mul_le_mul_of_nonneg_right ?_ (hp i))
      refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one hG)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by linarith only [h]) hc)
    · have each (s : S) :
          energy (gram A s i) ≤ (2:ℝ)^(d i) * (2:ℝ)^(-r+a) * p i := by
        apply le_trans (small_slice (A s i) (cap s i))
        apply le_trans (mul_le_mul_of_nonneg_left (mass s i) (by positivity))
        gcongr
        exacts [hp i, hD i]
      calc
        (∑ s, energy (gram A s i)) ≤
            ∑ _ : S, (2:ℝ)^(d i) * (2:ℝ)^(-r+a) * p i :=
          sum_le_sum fun s _ => each s
        _ ≤ (2:ℝ)^v * ((2:ℝ)^(d i) * (2:ℝ)^(-r+a)) * p i := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (by positivity)) (hp i)
        _ ≤ 1 * p i := by
          rw [← Real.rpow_add pos, ← Real.rpow_add pos]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [h])) (hp i)
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hp i)
  have hh (s : S) (i : K) : (gram A s i)ᴴ = gram A s i := by
    simp [gram, Matrix.conjTranspose_sum]
  apply le_trans (sum_le_sum (s := univ) (fun s _ => pinch _ (hh s)))
  rw [← Finset.mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_sum (fun i _ => hpart i))
  rw [← Finset.mul_sum, hp1, mul_one]


/-- Both assignments of the reference use the same interpolation.
The exponent X is 2bk for arbitrary supports and log D + bk for
compatible supports. In both cases 2X + L = log D + 3bk. -/
theorem interpolate {G X L b c : ℝ} (u : ℕ)
    (hc : 0 ≤ c) (hhalf : c ≤ 1/2)
    (first : G ≤ (2:ℝ)^X)
    (second : G^2 ≤ (2:ℝ)^(2*X+L-b*u)) :
    G ≤ (2:ℝ)^(X+c*L) * (((2:ℝ)^(-c*b/2))^u)^2 := by
  have pos : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos]
  push_cast
  rcases le_total 0 (L-b*u) with he|he
  · apply first.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_nonneg hc he]
  · apply le_of_sq_le_sq _ (by positivity)
    apply second.trans
    rw [← Real.rpow_mul_natCast pos.le]
    push_cast
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr hhalf) (neg_nonneg.mpr he)]

theorem johnson (N k : ℕ) (hk : k ≤ N) {x A : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) :
    (∑ u ∈ range (k+1), A * (x^u)^2 * k.choose u * (N-k).choose u) ≤
      A * Real.exp (N*x) := by
  have one (u : ℕ) : x^u * (N-k).choose u ≤ (x+1)^(N-k) := by
    by_cases h : u ≤ N-k
    · rw [add_pow]
      simp only [one_pow, mul_one]
      exact single_le_sum (f := fun v => x^v * (N-k).choose v) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero, mul_zero]
      positivity
  calc
    _ ≤ ∑ u ∈ range (k+1), A * (x^u * k.choose u) * (x+1)^(N-k) := by
      apply sum_le_sum
      intro u _
      apply le_trans _ (mul_le_mul_of_nonneg_left (one u) (by positivity))
      exact le_of_eq (by ring)
    _ = A * (x+1)^N := by
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        show (∑ u ∈ range (k+1), x^u * k.choose u) = (x+1)^k by
          rw [add_pow]; simp, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N) hA

open scoped InnerProductSpace

/-- The family may be restricted by setting omitted square roots to zero. -/
theorem support {V E : Type} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Finset V) (k : ℕ) (hk : k ≤ #U) (A : Finset V → E →L[ℂ] E)
    {X L b c : ℝ} (hc : 0 ≤ c) (hhalf : c ≤ 1/2)
    (self : ∀ T ∈ U.powersetCard k, ∀ x y, ⟪A T x,y⟫_ℂ = ⟪x,A T y⟫_ℂ)
    (first : ∀ T ∈ U.powersetCard k, ∀ W ∈ U.powersetCard k, ‖(A T).comp (A W)‖ ≤ (2:ℝ)^X)
    (second : ∀ T ∈ U.powersetCard k, ∀ W ∈ U.powersetCard k,
      ‖(A T).comp (A W)‖^2 ≤ (2:ℝ)^(2*X+L-b*#(T \ W))) :
    ‖∑ T ∈ U.powersetCard k, (A T).comp (A T)‖ ≤
      (2:ℝ)^(X+c*L) * Real.exp (#U*(2:ℝ)^(-c*b/2)) := by
  refine le_trans (Gram.support_norm U k A self
    (fun u => (2:ℝ)^(X+c*L) * (((2:ℝ)^(-c*b/2))^u)^2) (fun _ => by positivity) ?_)
    (johnson _ _ hk (by positivity) (by positivity))
  intro T hT W hW
  exact interpolate _ hc hhalf (first T hT W hW) (second T hT W hW)


/-- Divide eigenvalues into H dyadic intervals and a last interval
containing the tail, including zero. The product of the upper cutoff
and the dimension is at most two on each fibre. -/
theorem dyadic (p : I → ℝ) (H : ℕ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i ≤ 1) (hsize : Fintype.card I ≤ 2^H) :
    ∃ f : I → Fin (H+1), (∀ i, p i ≤ ((2:ℝ)^(f i).val)⁻¹) ∧
      ∀ j : Fin (H+1), (#{i | f i = j} : ℝ) * ((2:ℝ)^j.val)⁻¹ ≤ 2 := by
  classical
  let s := fun i => (range (H+1)).filter (fun t => p i ≤ ((2:ℝ)^t)⁻¹)
  have ne (i : I) : (s i).Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    simpa using (single_le_sum (f := p) (fun z _ => hp z) (mem_univ i)).trans h1
  have hmem (i : I) := mem_filter.mp (max'_mem (s i) (ne i))
  let f := fun i => (⟨(s i).max' (ne i), mem_range.mp (hmem i).1⟩ : Fin (H+1))
  refine ⟨f, fun i => (hmem i).2, ?_⟩
  intro j
  let B := univ.filter (fun i => f i = j)
  change (#B : ℝ) * ((2:ℝ)^j.val)⁻¹ ≤ 2
  by_cases h : j.val = H
  · have ht : (#B : ℝ) ≤ (2:ℝ)^j.val := by
      rw [h]
      exact_mod_cast (card_le_univ B).trans hsize
    apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [mul_inv_cancel₀ (by positivity)]
    norm_num
  have each (i : I) (hi : i ∈ B) : ((2:ℝ)^j.val)⁻¹ ≤ 2 * p i := by
    have hi' := congrArg Fin.val (mem_filter.mp hi).2
    have ht : ((2:ℝ)^(j.val+1))⁻¹ < p i := by
      by_contra! hc
      have ha : j.val + 1 ∈ s i := mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩
      have hv : j.val+1 ≤ (f i).val := le_max' _ _ ha
      omega
    rw [pow_succ, mul_inv] at ht
    linarith
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans (sum_le_sum each)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by norm_num) ((sum_le_univ_sum_of_nonneg hp).trans h1)

open Entropy

/-- Conversion of an unweighted coefficient to the corrected sandwiched
pairing at the upper spectral cutoff. r is the vector of square roots. -/
theorem coefficient [DecidableEq I] (r : I → ℝ) (C : Matrix I I ℂ) (hc : C.IsHermitian)
    {u : ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i, r i ^ 2 ≤ u) :
    let F := diagR r * C * diagR r
    (F * F).trace.re ≤ u * (F * C).trace.re := by
  let R := diagR r
  have hR : R * R = diagR (fun i => r i ^ 2) := by
    simp [R, diagR, diagonal_mul_diagonal, sq]
  have left : (R * C * R * (R * C * R)).trace =
      (R * R * C * (R * R * C)).trace := by
    rw [trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  have right : (R * C * R * C).trace = (R * C * (R * C)).trace := by
    simp only [Matrix.mul_assoc]
  change (R * C * R * (R * C * R)).trace.re ≤ u * (R * C * R * C).trace.re
  rw [left, right, hR, moment_expansion _ _ hc, moment_expansion r _ hc, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have h' : r i * r j ≤ u := by nlinarith only [h i, h j, sq_nonneg (r i - r j)]
  have h'' := mul_le_mul_of_nonneg_right h'
    (mul_nonneg (mul_nonneg (hr i) (hr j)) (Complex.normSq_nonneg (C i j)))
  linarith only [h'']

end
end PerfectJoint.Reverse
