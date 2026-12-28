import PJCTilt

/-!
# The local dimension cost of tracing out one system

Work in the eigenbasis of the state and the tensor basis of the
omitted system and an eigenbasis of the marginal. The partial trace is
specified by its quadratic form on all complex test vectors.
-/

namespace PerfectJoint.Marginal
open Matrix Finset Real Entropy Tilt
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
    {p : A × B → ℝ} {q : B → ℝ} {U : Matrix (A × B) (A × B) ℂ} {s Z : ℝ}

/-- The marginal in diagonal form, as a quadratic form. -/
def IsMarginal (p : A × B → ℝ) (q : B → ℝ) (U : Matrix (A × B) (A × B) ℂ) :=
  ∀ z : B → ℂ,
    ∑ i, ∑ a, p i * Complex.normSq (∑ b, U i (a,b) * z b) =
    ∑ b, q b * Complex.normSq (z b)

lemma diagonal (marg : IsMarginal p q U) (b : B) :
    ∑ i, ∑ a, p i * Complex.normSq (U i (a,b)) = q b := by
  classical
  have h := marg (fun c => if c = b then 1 else 0)
  simpa [mul_ite, apply_ite] using h

lemma compatible (marg : IsMarginal p q U) (hp : ∀ i, 0 ≤ p i) :
    Compatible p (fun j => q j.2) U := by
  rintro i ⟨a,b⟩ hi hb
  have hpos (j : A × B) (c : A) : 0 ≤ p j * Complex.normSq (U j (c,b)) :=
    mul_nonneg (hp j) (Complex.normSq_nonneg _)
  have h := (single_le_sum (fun c _ => hpos i c) (mem_univ a)).trans
    (single_le_sum (fun j _ => sum_nonneg (fun c _ => hpos j c)) (mem_univ i))
  change q b = 0 at hb
  rw [diagonal marg,hb] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right h hi) (Complex.normSq_nonneg _))

/-- Use a single summand of the marginal identity to test the
inverse comparison, with zero coordinates interpreted as zero. -/
lemma one_slice (marg : IsMarginal p q U) (hp : ∀ i, 0 ≤ p i) (hq : ∀ b, 0 ≤ q b)
    (i : A × B) (a : A) :
    p i * (∑ b, Complex.normSq (U i (a,b)) * (q b)⁻¹) ≤ 1 := by
  let z b := star (U i (a,b)) * (((q b)⁻¹ : ℝ) : ℂ)
  let r := ∑ b, Complex.normSq (U i (a,b)) * (q b)⁻¹
  have hr : 0 ≤ r := sum_nonneg (fun b _ =>
    mul_nonneg (Complex.normSq_nonneg _) (inv_nonneg.mpr (hq b)))
  have hinner : ∑ b, U i (a,b) * z b = (r : ℂ) := by
    unfold r z
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun b _ => by
      rw [← mul_assoc, Complex.star_def,Complex.mul_conj,Complex.ofReal_mul])
  have htest : ∑ b, q b * Complex.normSq (z b) = r := by
    apply sum_congr rfl
    intro b _
    by_cases h : q b = 0
    · simp [h]
    simp only [z, map_mul, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal]
    field_simp
  have hpos (j : A × B) (c : A) :
      0 ≤ p j * Complex.normSq (∑ b, U j (c,b) * z b) :=
    mul_nonneg (hp j) (Complex.normSq_nonneg _)
  have h := (single_le_sum (fun c _ => hpos i c) (mem_univ a)).trans
    (single_le_sum (fun j _ => sum_nonneg (fun c _ => hpos j c)) (mem_univ i))
  rw [marg z,htest,hinner,Complex.normSq_ofReal] at h
  change p i * r ≤ 1
  rcases hr.eq_or_lt with e|e
  · simp [← e]
  apply (mul_le_mul_iff_left₀ e).mp
  linarith only [h]

lemma inverse (marg : IsMarginal p q U) (hp : ∀ i, 0 ≤ p i) (hq : ∀ b, 0 ≤ q b)
    (i : A × B) :
    p i * (∑ j, Complex.normSq (U i j) * (q j.2)⁻¹) ≤ Fintype.card A := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have h := sum_le_sum (s := univ) (fun a _ => one_slice marg hp hq i a)
  simpa using h

def weight (U : Matrix (A × B) (A × B) ℂ) (b : B) (i : A × B) :=
  ∑ a, Complex.normSq (U i (a,b))

variable [DecidableEq A] [DecidableEq B]

lemma weight_unit (hu : U * Uᴴ = 1) (i : A × B) :
    ∑ b, weight U b i = 1 := by
  have h := row_unit U hu i
  rw [Fintype.sum_prod_type] at h
  unfold weight
  rw [sum_comm]
  exact h

lemma weight_size (hu : U * Uᴴ = 1) (b : B) :
    ∑ i, weight U b i = Fintype.card A := by
  have col (a : A) : ∑ i, Complex.normSq (U i (a,b)) = 1 := by
    have h := row_unit Uᴴ (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]) (a,b)
    simpa [Complex.star_def] using h
  unfold weight
  rw [sum_comm]
  simp [col]

variable [Nonempty A]

lemma pinch_one (marg : IsMarginal p q U) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ b, 0 ≤ q b) (hu : U * Uᴴ = 1) (hs : 0 < s) (b : B) :
    (q b)^(1+s) ≤ (Fintype.card A:ℝ)^s * ∑ i, (p i)^(1+s)*weight U b i := by
  let D := (Fintype.card A:ℝ)
  have hd : 0 < D := by unfold D; positivity
  let w i := weight U b i / D
  have hw (i : A × B) : 0 ≤ w i :=
    div_nonneg (sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) hd.le
  have hunit : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_div,weight_size hu,div_self hd.ne']
  have expectation (f : A × B → ℝ) :
      ∑ i, w i • f i = (∑ i, f i * weight U b i)/D := by
    rw [Finset.sum_div]
    exact sum_congr rfl (fun i _ => by rw [smul_eq_mul]; unfold w; ring)
  have eq : ∑ i, p i * weight U b i = q b := by
    simp_rw [weight,Finset.mul_sum]
    exact diagonal marg b
  have j := (convexOn_rpow (show 1 ≤ 1+s by linarith)).map_sum_le
    (fun i _ => hw i) hunit (show ∀ i ∈ univ, p i ∈ Set.Ici (0:ℝ) from fun i _ => hp i)
  rw [expectation,eq,expectation, Real.div_rpow (hq b) hd.le, Real.rpow_add hd, Real.rpow_one] at j
  rw [div_le_div_iff₀ (by positivity) hd] at j
  change _ ≤ D^s * _
  apply (mul_le_mul_iff_left₀ hd).mp
  exact j.trans (le_of_eq (by ring))

theorem pinch (marg : IsMarginal p q U) (hp : ∀ i, 0 ≤ p i) (hq : ∀ b, 0 ≤ q b)
    (hu : U * Uᴴ = 1) (hs : 0 < s) (hz : ∑ i, (p i)^(1+s) = Z) :
    ∑ j : A × B, (q j.2)^(1+s) ≤ (Fintype.card A:ℝ)^(1+s) * Z := by
  have h := sum_le_sum (s := univ) (fun b _ => pinch_one marg hp hq hu hs b)
  rw [← Finset.mul_sum, sum_comm] at h
  simp_rw [← Finset.mul_sum,weight_unit hu,mul_one,hz] at h
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  rw [Real.rpow_add (by positivity : 0 < (Fintype.card A:ℝ)), Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)


/-- A local bound independent of the size of B, the rest of the
system. No assumed rank, inverse estimates or moment bounds. -/
theorem local_estimate (marg : IsMarginal p q U) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ b, 0 ≤ q b) (hu : U * Uᴴ = 1) (hs : 0 < s)
    (hz : 0 < Z) (h : ∑ i, (p i)^(1+s) = Z) {v : ℝ}
    (hv : 0 < v) (pv : v ≤ 1) (ltv : s ≤ v) (size : (Fintype.card A:ℝ)^v ≤ 2) :
    (diagR p * (diagR (fun i => (p i)^(s/2)) -
      rotate U (fun j => (q j.2)^(s/2)))^2).trace.re / Z ≤ (2*(s/v))^2 :=
  matrix_leakage hp (fun j => hq j.2) hu (compatible marg hp) (by positivity)
    hs hv pv ltv size hz h (inverse marg hp hq) (pinch marg hp hq hu hs h)

end
end PerfectJoint.Marginal
