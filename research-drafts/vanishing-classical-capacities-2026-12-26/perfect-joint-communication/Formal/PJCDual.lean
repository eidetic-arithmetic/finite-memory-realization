import PJCGram
import PJCParseval

/-!
# The comparison of two Fourier bounds

The Fourier weights can come from an arbitrary positive-definite function.
The spatial variable is a product, and the weights on characters need not
be independent. The block laws may be different.
-/

namespace PerfectJoint.Dual
open Finset

noncomputable section

variable {I V Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype Y]

omit [DecidableEq I] in
lemma weighted {a t : I → ℝ} (ha : ∀ i, 0 ≤ a i) {B : ℝ}
    (ht : ∀ i, |t i| ≤ B) :
    |∑ i, a i * t i| ≤ B * ∑ i, a i := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (ha i), mul_comm B]
  exact mul_le_mul_of_nonneg_left (ht i) (ha i)

omit [DecidableEq I] in
lemma all_factors (t d : I → ℝ) (ht : ∀ i, |t i| ≤ d i) :
    |∏ i, t i| ≤ ∏ i, d i := by
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ht i)

/-- Fourier side with nonnegative expansion coefficients. -/
theorem spectrum (χ : Y → I → V → ℝ) (β : Y → ℝ) (a : (I → V) → ℝ)
    (hβ : ∀ y, 0 ≤ β y)
    (inv : ∀ x, a x = ∑ y, β y * ∏ i, χ y i (x i))
    (f : I → V → ℝ) (d : I → ℝ)
    (hf : ∀ y i, |∑ v, χ y i v * f i v| ≤ d i) :
    |∑ x, a x * ∏ i, f i (x i)| ≤ (∏ i, d i) * ∑ y, β y := by
  simp_rw [inv]
  simp only [sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  simp only [← mul_sum]
  apply weighted hβ
  intro y
  rw [← Fintype.prod_sum (κ := fun _ : I => V) (fun i v => χ y i v * f i v)]
  exact all_factors _ _ (hf y)

omit [Fintype I] [DecidableEq I] in
lemma interp {z x y t : ℝ} (hx : |z| ≤ x) (hy : |z| ≤ y) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : z ≤ x^(1-t) * y^t := by
  apply (le_abs_self z).trans
  have h := mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hx (sub_nonneg.mpr ht'))
    (Real.rpow_le_rpow (abs_nonneg _) hy ht) (by positivity)
    (Real.rpow_nonneg ((abs_nonneg _).trans hx) _)
  rw [← Real.rpow_add' (abs_nonneg _) (by linarith : 1-t+t ≠ 0), sub_add_cancel,
    Real.rpow_one] at h
  exact h


lemma count (s : Finset I) (A : ℝ) :
    (∏ i : I, if i ∈ s then A else 1) = A ^ #s := by
  rw [prod_ite_mem univ s (fun _ => A), univ_inter, prod_const]

omit [DecidableEq I] [Fintype I] in
lemma mix {A d p q z t : ℝ} (j : ℕ) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (one : |z| ≤ A^j * p) (two : |z| ≤ (A*d)^j * q) :
    z ≤ (A*d^t)^j * (p^(1-t) * q^t) := by
  apply le_trans (interp one two ht ht')
  apply le_of_eq
  have powid : (d^j)^t = (d^t)^j := by
    rw [← Real.rpow_natCast_mul hd, mul_comm, Real.rpow_mul_natCast hd]
  rw [Real.mul_rpow (pow_nonneg hA _) hp, Real.mul_rpow (by positivity) hq,
    mul_pow A d, Real.mul_rpow (pow_nonneg hA _) (pow_nonneg hd _), powid, mul_pow A]
  have h : (A^j)^(1-t) * (A^j)^t = A^j := by
    rw [← Real.rpow_add' (pow_nonneg hA _) (by linarith : 1-t+t ≠ 0), sub_add_cancel,
      Real.rpow_one]
  calc
    _ = (A^j)^(1-t) * (A^j)^t * (d^t)^j * (p^(1-t) * q^t) := by ring
    _ = _ := by rw [h]

/-- A term with exactly the centered factors in s. Zero coefficients
and the empty set of factors are allowed. -/
theorem piece (χ : Y → I → V → ℝ) (β : Y → ℝ) (a : (I → V) → ℝ)
    (hβ : ∀ y, 0 ≤ β y) (ha : ∀ x, 0 ≤ a x)
    (inv : ∀ x, a x = ∑ y, β y * ∏ i, χ y i (x i))
    {A d t : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (s : Finset I) (f : I → V → ℝ)
    (f1 : ∀ i x, |f i x| ≤ if i ∈ s then A else 1)
    (f2 : ∀ y i, |∑ v, χ y i v * f i v| ≤
      (Fintype.card V:ℝ) * (if i ∈ s then A*d else 1)) :
    (∑ x, a x * ∏ i, f i (x i)) ≤
      (A*d^t)^#s * ((∑ x, a x)^(1-t) *
        (((Fintype.card V:ℝ)^(Fintype.card I)) * ∑ y, β y)^t) := by
  apply mix _ hA hd (sum_nonneg (fun x _ => ha x))
    (mul_nonneg (by positivity) (sum_nonneg (fun y _ => hβ y))) ht ht'
  · apply weighted ha
    intro x
    rw [← count s]
    exact all_factors _ _ (fun i => f1 i (x i))
  · have h := spectrum χ β a hβ inv f _ f2
    rw [prod_mul_distrib, prod_const, card_univ, count] at h
    apply h.trans
    exact le_of_eq (by ring)


/-- The product expansion. A factor may be a constant in the application. -/
lemma expand (e c : I → ℝ) :
    (∏ i, (e i + c i)) =
      ∑ s ∈ (univ : Finset I).powerset, ∏ i : I, if i ∈ s then e i else c i := by
  rw [prod_add]
  apply sum_congr rfl
  intro s _
  rw [prod_ite, filter_mem_eq_inter, univ_inter, sdiff_eq_filter]

/-- Lemma 7.3 in normalized variables. Apply to the functions
2^l μ_i(v) 1_{v ≠ 0} = e_i(v) + c_i. The exponent t may be any real
in [0,1]. The character expansion of a costs only its total mass. -/
theorem compare (χ : Y → I → V → ℝ) (β : Y → ℝ) (a : (I → V) → ℝ)
    (hβ : ∀ y, 0 ≤ β y) (ha : ∀ x, 0 ≤ a x)
    (inv : ∀ x, a x = ∑ y, β y * ∏ i, χ y i (x i))
    (hχ : ∀ y i v, |χ y i v| ≤ 1)
    {A d t : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (e : I → V → ℝ) (c : I → ℝ)
    (hc : ∀ i, |c i| ≤ 1)
    (e1 : ∀ i v, |e i v| ≤ A)
    (e2 : ∀ y i, |∑ v, χ y i v * e i v| ≤ (Fintype.card V:ℝ) * (A*d)) :
    (∑ x, a x * ∏ i, (e i (x i) + c i)) ≤
      (1+A*d^t)^(Fintype.card I) * ((∑ x, a x)^(1-t) *
        (((Fintype.card V:ℝ)^(Fintype.card I)) * ∑ y, β y)^t) := by
  have ex : (1+A*d^t)^(Fintype.card I) =
          ∑ s ∈ (univ : Finset I).powerset, (A*d^t)^#s := by
    have h := prod_add (fun _ : I => A*d^t) (fun _ => 1) univ
    simpa [add_comm] using h
  rw [ex, sum_mul]
  conv_lhs => simp only [expand (I := I) _ c, Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  apply piece χ β a hβ ha inv hA hd ht ht' s
    (fun i v => if i ∈ s then e i v else c i)
  · intro i v
    split
    · exact e1 _ _
    · exact hc _
  · intro y i
    by_cases hi : i ∈ s
    · simpa [hi] using e2 y i
    · simp only [ite_eq_right hi, mul_one]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : V, (1:ℝ) := by
          apply sum_le_sum
          intro v _
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hc i)).trans (hχ y i v)
        _ = _ := by simp

omit [DecidableEq I] [Fintype V] in
/-- Recover the Fourier mass as the value at zero. -/
lemma zero (χ : Y → I → V → ℝ) (β : Y → ℝ) (a : (I → V) → ℝ)
    (inv : ∀ x, a x = ∑ y, β y * ∏ i, χ y i (x i))
    (z : V) (hz : ∀ y i, χ y i z = 1) :
    (∑ y, β y) = a (fun _ => z) := by simp [inv, hz]


section Block
variable [DecidableEq V]

/-- Orthogonality converts the probability law on differences to
the Fourier transform of the averaged squared multiplier. -/
lemma invert (χ : V → V → ℝ) (p μ : V → ℝ)
    (orth : ∀ y z, ∑ v, χ y v * χ z v = if y=z then (Fintype.card V:ℝ) else 0)
    (diff : ∀ v, μ v = ∑ y, p y * χ y v) (y : V) :
    ∑ v, χ y v * μ v = Fintype.card V * p y := by
  simp_rw [diff, Finset.mul_sum]
  rw [sum_comm]
  have atom z v : χ y v * (p z * χ z v) = p z * (χ y v * χ z v) := by ring
  simp_rw [atom, ← Finset.mul_sum, orth]
  simp [mul_ite, mul_comm]

def centered (μ : V → ℝ) (o : V) (q d : ℝ) (v : V) :=
  q * μ v - (if v = o then q else 0) - (1-d)

omit [Fintype V] in
lemma spatial (μ : V → ℝ) (o : V) {q d A : ℝ} (hA : 1 ≤ A)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (h0 : μ o = 1)
    (hm : ∀ v, v ≠ o → 0 ≤ q * μ v ∧ q * μ v ≤ A) (v : V) :
    |centered μ o q d v| ≤ A := by
  simp only [centered, abs_le]
  by_cases hv : v = o
  · subst v
    simp only [h0, ite_true]
    constructor <;> linarith
  · simp only [ite_eq_right hv]
    obtain ⟨h,h'⟩ := hm v hv
    constructor <;> linarith

theorem frequency (χ : V → V → ℝ) (p μ : V → ℝ) (o : V)
    (orth : ∀ y z, ∑ v, χ y v * χ z v = if y=z then (Fintype.card V:ℝ) else 0)
    (left : ∀ v, χ o v = 1) (right : ∀ y, χ y o = 1)
    (diff : ∀ v, μ v = ∑ y, p y * χ y v)
    {q d A : ℝ} (hq : 0 ≤ q) (hA : 1 ≤ A)
    (ratio : (Fintype.card V:ℝ) * d = q) (hp : q * p o = 1)
    (flat : ∀ y, y ≠ o → 0 ≤ Fintype.card V * p y ∧ Fintype.card V * p y ≤ A)
    (y : V) :
    |∑ v, χ y v * centered μ o q d v| ≤ (Fintype.card V:ℝ) * (A*d) := by
  have hz : ∑ v, χ y v = if y=o then (Fintype.card V:ℝ) else 0 := by
    simpa only [left, mul_one] using orth y o
  have e (v : V) : χ y v * centered μ o q d v =
      q * (χ y v * μ v) - (if v = o then χ y v * q else 0) -
        χ y v * (1-d) := by
    simp only [centered]
    split <;> ring
  simp_rw [e, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, invert χ p μ orth diff, Finset.sum_ite_eq', ← Finset.sum_mul, hz]
  simp only [mem_univ, ite_true, right, one_mul]
  rw [mul_left_comm (Fintype.card V:ℝ), ratio]
  by_cases h : y = o
  · subst y
    rw [ite_eq_left (rfl : o=o), mul_left_comm q, hp]
    rw [mul_sub, ratio, mul_one, sub_self, abs_zero]
    exact mul_nonneg (by linarith) hq
  · rw [ite_eq_right h, zero_mul, sub_zero, abs_le]
    obtain ⟨low, high⟩ := flat y h
    constructor
    · linarith only [mul_nonneg hq low, mul_le_mul_of_nonneg_right hA hq]
    · linarith only [mul_le_mul_of_nonneg_left high hq, hq]

end Block


section Differences
variable [DecidableEq V] {H W : Type} [Fintype H] [Fintype W]

/-- Pair the draws inside each flag, before taking the flag average. -/
def law (p : H → ℝ) (q : H → W → ℝ) (D : H → W → W → V) (y : V) :=
  ∑ h, p h * ∑ u, q h u * ∑ v, q h v * (if D h u v = y then 1 else 0)

theorem same_flag (p : H → ℝ) (q : H → W → ℝ)
    (D : H → W → W → V) (χ : V → ℝ) (f : H → W → ℝ)
    (hχ : ∀ h u v, χ (D h u v) = f h u * f h v) :
    (∑ h, p h * (∑ u, q h u * f h u)^2) = ∑ y, law p q D y * χ y := by
  unfold law
  simp only [Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← Finset.mul_sum, sq]
  congr 1
  rw [sum_comm, Finset.sum_mul]
  apply sum_congr rfl
  intro u _
  simp only [← Finset.mul_sum, mul_assoc]
  congr 1
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← Finset.mul_sum]
  simp [ite_mul, hχ, mul_left_comm]

end Differences


section Matrices
open Matrix Parseval
open scoped Kronecker ComplexOrder
variable {R B : Type} [Fintype R] [Fintype B] [DecidableEq R] [DecidableEq V]

/-- Fourier positivity from the implemented signs. X is a square root
of the positive Pauli projection, with normalization absorbed. Neither
an inverse nor a nondegenerate commutation form is required. -/
theorem positive (F : V → Mat R) (W : V → Mat B) (χ : V → ℝ)
    (X : Mat (R × B)) (U : Mat B) {d : ℝ} (hd : 0 < d)
    (orth : ∀ i j, (W i * W j).trace = if i=j then (d:ℂ) else 0)
    (conj : ∀ i, U * W i * Uᴴ = (χ i:ℂ) • W i)
    (factor : expansion univ F W = Xᴴ * X) :
    0 ≤ ∑ v, χ v * (F v * F v).trace.re := by
  let T := (1 : Mat R) ⊗ₖ U
  let G := fun i => (χ i:ℂ) • F i
  have shift : T * expansion univ F W * Tᴴ = expansion univ G W := by
    unfold T G expansion
    simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, conj]
    apply sum_congr rfl
    intro v _
    ext ⟨i,j⟩ ⟨k,l⟩
    simp
    ring
  have hp := (posSemidef_conjTranspose_mul_self X).mul_mul_conjTranspose_same T
  have h := (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same X).trace_nonneg).1
  rw [trace_mul_cycle, ← factor, shift, intersection _ _ _ _ W orth, inter_self] at h
  simp only [G, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_sum] at h
  exact nonneg_of_mul_nonneg_right h hd

end Matrices


section Final
variable [DecidableEq V]

/-- Full inversion requires only column orthogonality. -/
theorem synthesis (χ : V → V → ℝ) (a : V → ℝ)
    (orth : ∀ x z, ∑ y, χ y x * χ y z = if x=z then (Fintype.card V:ℝ) else 0)
    (x : V) :
    a x = ∑ y, ((∑ z, a z * χ y z)/(Fintype.card V:ℝ))*χ y x := by
  have : Nonempty V := ⟨x⟩
  have e (y : V) :
      (∑ z, a z * χ y z)/(Fintype.card V:ℝ)*χ y x =
      (∑ z, a z * (χ y x * χ y z))/(Fintype.card V:ℝ) := by
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [e]
  rw [← sum_div, sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  simp [mul_ite, Fintype.card_ne_zero]

/-- Exact-support inequality before dividing by the graph-size power.
The nonnegative character expansion is global and may correlate all sites. -/
theorem exact_support (χ : V → V → ℝ) (β a : (I → V) → ℝ)
    (hβ : ∀ y, 0 ≤ β y) (ha : ∀ x, 0 ≤ a x)
    (inv : ∀ x, a x = ∑ y, β y * ∏ i, χ (y i) (x i))
    (o : V) (left : ∀ v, χ o v = 1) (right : ∀ y, χ y o = 1)
    (hχ : ∀ y v, |χ y v| ≤ 1)
    (orth : ∀ y z, ∑ v, χ y v * χ z v = if y=z then (Fintype.card V:ℝ) else 0)
    {A q d t : ℝ} (hA : 1 ≤ A) (hq : 0 ≤ q) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ratio : (Fintype.card V:ℝ) * d = q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (μ p : I → V → ℝ)
    (diff : ∀ i v, μ i v = ∑ y, p i y * χ y v)
    (hp : ∀ i, q * p i o = 1) (h0 : ∀ i, μ i o = 1)
    (hm : ∀ i v, v ≠ o → 0 ≤ q * μ i v ∧ q * μ i v ≤ A)
    (flat : ∀ i y, y ≠ o → 0 ≤ Fintype.card V * p i y ∧ Fintype.card V * p i y ≤ A) :
    q^(Fintype.card I) * (∑ x : I → V, a x * ∏ i, if x i = o then 0 else μ i (x i)) ≤
      (1+A*d^t)^(Fintype.card I) * ((∑ x, a x)^(1-t) *
        (((Fintype.card V:ℝ)^(Fintype.card I)) * a (fun _ => o))^t) := by
  let φ := fun (y : I → V) i v => χ (y i) v
  let e := fun i => centered (μ i) o q d
  have h := compare φ β a hβ ha inv (fun y i v => hχ (y i) v) (zero_le_one.trans hA)
    hd ht ht' e (fun _ => 1-d)
    (fun _ => abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun i => spatial _ _ hA hd hd' (h0 i) (hm i))
    (fun y i => frequency χ _ _ o orth left right (diff i) hq hA ratio (hp i) (flat i) (y i))
  rw [zero φ β a inv o (fun y i => right (y i))] at h
  apply le_trans _ h
  rw [Finset.mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have e' (i : I) : e i (x i) + (1-d) = q * (if x i = o then 0 else μ i (x i)) := by
    simp only [e, centered, sub_add_cancel]
    by_cases hx : x i = o <;> simp [hx, h0]
  simp_rw [e', prod_mul_distrib, prod_const, card_univ]
  ring

end Final

end
end PerfectJoint.Dual
