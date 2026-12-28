import PJCResolvent
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Binary information bounds in natural units

The concave function f is the entropy of the two pure signals' average.
The matrix estimate uses a general pair of eigenbases; the specialization
to a sign and its flip uses their common spectrum.
-/
namespace PerfectJoint.Binary
open Finset Real Set Matrix Entropy Resolvent
noncomputable section

def f (x : ℝ) := binEntropy ((1 - √(1-x)) / 2)

def odds (u : ℝ) := log ((1+u)/2) - log ((1-u)/2)

lemma odds_deriv {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    HasDerivAt odds (2/(1-u^2)) u := by
  have hp : 0 < 1+u := by linarith [hu.1]
  have hn : 0 < 1-u := sub_pos.mpr hu.2
  have h := ((((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id' u)).div_const 2).log
    (div_pos hp (by norm_num)).ne').sub
      ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).div_const 2).log
        (div_pos hn (by norm_num)).ne')
  have hz : 0 < 1-u^2 := by nlinarith [mul_pos hp hn]
  convert h using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

lemma odds_convex : StrictConvexOn ℝ (Ico (0:ℝ) 1) odds := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _)
  · exact fun u hu => (odds_deriv hu).continuousAt.continuousWithinAt
  intro u hu v hv huv
  have a := interior_subset hu
  have b := interior_subset hv
  rw [(odds_deriv a).deriv, (odds_deriv b).deriv]
  exact div_lt_div_of_pos_left (by norm_num) (by nlinarith [b.1,b.2])
    (by nlinarith [a.1])

lemma sqrt_range {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : √(1-x) ∈ Ioo (0:ℝ) 1 := by
  exact ⟨sqrt_pos.mpr (sub_pos.mpr hx.2), (sqrt_lt' zero_lt_one).mpr (by linarith [hx.1])⟩

lemma f_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt f (odds (√(1-x)) / (√(1-x)) / 4) x := by
  have hu := sqrt_range hx
  have hs : HasDerivAt (fun z : ℝ => √(1-z)) ((0-1)/(2*√(1-x))) x :=
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).sqrt (sub_pos.mpr hx.2).ne'
  have hr := ((hasDerivAt_const x (1:ℝ)).sub hs).div_const 2
  have hh := hasDerivAt_binEntropy (p := (1 - √(1-x))/2)
    (by linarith [hu.2]) (by linarith [hu.1])
  convert hh.comp x hr using 1
  · rfl
  unfold odds
  rw [show 1 - (1 - √(1-x))/2 = (1 + √(1-x))/2 by ring]
  ring

theorem strict : StrictConcaveOn ℝ (Icc (0:ℝ) 1) f := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
  · unfold f
    fun_prop
  rw [interior_Icc]
  intro x hx y hy hxy
  have h := sqrt_range hx
  have k := sqrt_range hy
  have lt := sqrt_lt_sqrt (sub_nonneg.mpr hy.2.le) (sub_lt_sub_left hxy (1:ℝ))
  have s := odds_convex.secant_strict_mono (left_mem_Ico.mpr zero_lt_one)
    ⟨k.1.le,k.2⟩ ⟨h.1.le,h.2⟩ k.1.ne' h.1.ne' lt
  rw [(f_deriv hx).deriv, (f_deriv hy).deriv]
  apply div_lt_div_of_pos_right _ (by norm_num)
  simpa only [show odds 0 = 0 by simp [odds], sub_zero] using s

theorem mono : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hr (v : ℝ) (h : v ∈ Icc (0:ℝ) 1) :
      (1 - √(1-v))/2 ∈ Icc (0:ℝ) 2⁻¹ := by
    have u : √(1-v) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one, by linarith [h.1]⟩
    constructor
    · linarith
    · linarith [sqrt_nonneg (1-v)]
  apply binEntropy_strictMonoOn.monotoneOn (hr x hx) (hr y hy)
  linarith [sqrt_le_sqrt (sub_le_sub_left hxy (1:ℝ))]
def coeff (x y : ℝ) := 4*x*y/(x+y)^2

lemma coeff_range {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    coeff x y ∈ Icc (0:ℝ) 1 := by
  rcases (add_nonneg hx hy).eq_or_lt with e|hp
  · simp [coeff, ← e]
  refine ⟨by unfold coeff; positivity, (div_le_iff₀ (pow_pos hp _)).mpr ?_⟩
  nlinarith [sq_nonneg (x-y)]

lemma entropy_coeff (u : ℝ) :
    f (4*u*(1-u)) = binEntropy u := by
  unfold f
  rw [show 1-4*u*(1-u) = (1-2*u)^2 by ring, sqrt_sq_eq_abs]
  rcases le_total 0 (1-2*u) with h|h
  · rw [abs_of_nonneg h, show (1-(1-2*u))/2 = u by ring]
  · rw [abs_of_nonpos h, show (1-(-(1-2*u)))/2 = 1-u by ring, binEntropy_one_sub]

lemma entropy_atom {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog ((x+y)/2) =
      (negMulLog x + negMulLog y)/2 + (x+y)/2 * (log 2 - f (coeff x y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with e|hp
  · have he : x = 0 := by linarith
    have hf : y = 0 := by linarith
    simp [he,hf]
  let t := x+y
  let u := x/t
  have ht : t ≠ 0 := hp.ne'
  have cx : u*t = x := by unfold u; field_simp
  have cy : (1-u)*t = y := by rw [sub_mul, one_mul, cx]; unfold t; ring
  have hco : coeff x y = 4*u*(1-u) := by
    change 4*x*y/t^2 = _
    rw [← cx, ← cy]
    field_simp
  have a := negMulLog_mul u t
  have b := negMulLog_mul (1-u) t
  have c := negMulLog_mul (2:ℝ)⁻¹ t
  rw [cx] at a
  rw [cy] at b
  rw [show (2:ℝ)⁻¹*t=t/2 by ring, show negMulLog (2:ℝ)⁻¹=log 2/2 by
    simp [negMulLog]; ring] at c
  rw [hco, entropy_coeff, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change negMulLog (t/2) = _ + t/2 * _
  rw [a,b,c]
  ring
variable {I : Type} [Fintype I] [DecidableEq I]

def mass (B C : Matrix I I ℂ) (p : I → ℝ) (s : I × I) := overlap B C s * mid p p s

def score (B C : Matrix I I ℂ) (p : I → ℝ) :=
  ∑ s : I × I, mass B C p s * coeff (p s.1) (p s.2)

lemma preserve (p : I → ℝ) {B C : Matrix I I ℂ}
    (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1) :
    ∑ s, mass B C p s = ∑ i, p i := by
  have hu : (Bᴴ * C) * (Bᴴ * C)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ,
        hc, Matrix.mul_one, mul_eq_one_comm.mpr hb]
  rw [Fintype.sum_prod_type]
  simp only [mass, overlap, mid, mul_div_assoc', mul_add, ← sum_div, sum_add_distrib]
  have ha : (∑ i, ∑ j, Complex.normSq ((Bᴴ * C) i j) * p i) = ∑ i, p i := by
    simp only [← sum_mul, row_unit _ hu, one_mul]
  have hd : (∑ i, ∑ j, Complex.normSq ((Bᴴ * C) i j) * p j) = ∑ j, p j := by
    rw [sum_comm]
    simp only [← sum_mul, Types.col_unit _ hu, one_mul]
  rw [ha,hd]
  ring

variable {p a : I → ℝ} {B C : Matrix I I ℂ}

theorem upper (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1)
    (h : diagR a + diagR a = rotate B p + rotate C p) :
    log 2 - ((∑ i, negMulLog (a i)) - ∑ i, negMulLog (p i)) ≤ f (score B C p) := by
  have m (s : I × I) : 0 ≤ mass B C p s :=
    mul_nonneg (Complex.normSq_nonneg _) (mid_nonneg hp hp s)
  have w := (preserve p hb hc).trans ht
  have j := strict.concaveOn.le_map_sum (fun s _ => m s) w
    (show ∀ s : I × I, s ∈ Finset.univ → coeff (p s.1) (p s.2) ∈ Icc (0:ℝ) 1
      from fun s _ => coeff_range (hp _) (hp _))
  simp only [smul_eq_mul] at j
  have l : ∑ s, overlap B C s * negMulLog (mid p p s) ≤ ∑ i, negMulLog (a i) := by
    simpa only [negMulLog, neg_mul, mul_neg, sum_neg_distrib] using spectral hp hp ha hb hc h
  have atom (s : I × I) :
      overlap B C s * negMulLog (mid p p s) = mass B C (negMulLog ∘ p) s +
      mass B C p s * log 2 - mass B C p s * f (coeff (p s.1) (p s.2)) := by
    unfold mid
    rw [entropy_atom (hp _) (hp _)]
    simp only [mass, mid, Function.comp_apply]
    ring
  simp_rw [atom] at l
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, w, one_mul, preserve _ hb hc] at l
  simp only [Function.comp_apply] at l
  unfold score
  linarith
omit [DecidableEq I] in
theorem posterior {w z : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hz : ∀ i, |z i| ≤ 1) :
    ∑ i, w i * binEntropy ((1+z i)/2) ≤ f (1 - ∑ i, w i * z i ^ 2) := by
  have h (i : I) : 1-z i^2 ∈ Icc (0:ℝ) 1 := by
    have k := hz i
    constructor
    · nlinarith [sq_abs (z i),abs_nonneg (z i)]
    · linarith [sq_nonneg (z i)]
  have h' (i : I) : binEntropy ((1+z i)/2) = f (1-z i^2) := by
    rw [← entropy_coeff, show 4*((1+z i)/2)*(1-(1+z i)/2) = 1-z i^2 by ring]
  have j := strict.concaveOn.le_map_sum (fun i _ => hw i) hs
    (show ∀ i ∈ Finset.univ, 1-z i^2 ∈ Icc (0:ℝ) 1 from fun i _ => h i)
  simp only [smul_eq_mul, mul_sub, mul_one, sum_sub_distrib, hs] at j
  simp_rw [h']
  exact j

omit [DecidableEq I] in
theorem separate [Nonempty I] {β Δ : I → ℝ} (hp : ∀ i, 0 ≤ β i)
    (hb : ∑ i, β i ≤ 1) (hd : ∀ i, Δ i ≤ f (β i)) :
    ∑ i, Δ i ≤ Fintype.card I * f (1 / Fintype.card I) := by
  let n : ℝ := Fintype.card I
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hpos : 0 < n := by linarith
  have w : ∑ _i : I, 1/n = 1 := by simp [n, Fintype.card_ne_zero]
  have hz (i : I) : β i ∈ Icc (0:ℝ) 1 :=
    ⟨hp i, le_trans (single_le_sum (fun j _ => hp j) (mem_univ i)) hb⟩
  have j := strict.concaveOn.le_map_sum (fun (_ : I) _ => (one_div_pos.mpr hpos).le) w
    (fun i _ => hz i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at j
  have h1 : 1 / n ∈ Icc (0:ℝ) 1 := ⟨(one_div_pos.mpr hpos).le, (div_le_iff₀ hpos).mpr
    (by linarith)⟩
  have le : 1/n * ∑ i, β i ≤ 1/n := mul_le_of_le_one_right h1.1 hb
  have j' := j.trans (mono ⟨mul_nonneg h1.1 (sum_nonneg fun i _ => hp i),le.trans h1.2⟩ h1 le)
  rw [one_div, inv_mul_le_iff₀ hpos] at j'
  rw [one_div]
  exact le_trans (sum_le_sum fun i _ => hd i) j'
def diff (p : I → ℝ) (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => (√(p i * p j) : ℂ) * Z j i

def pred (p : I → ℝ) (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ((2 : ℝ) / (p i+p j) : ℝ) * diff p Z i j

variable {Z : Matrix I I ℂ}

omit [DecidableEq I] [Fintype I] in
lemma diff_herm (p : I → ℝ) (hz : Zᴴ = Z) : (diff p Z)ᴴ = diff p Z := by
  ext i j
  have a : star (Z i j) = Z j i := congrArg (fun M : Matrix I I ℂ => M j i) hz
  simp only [diff, conjTranspose_apply, of_apply, star_mul', a, mul_comm (p j) (p i)]
  simp

omit [DecidableEq I] [Fintype I] in
lemma pred_herm (p : I → ℝ) (hz : Zᴴ = Z) : (pred p Z)ᴴ = pred p Z := by
  ext i j
  have a : star (diff p Z j i) = diff p Z i j :=
    congrArg (fun M : Matrix I I ℂ => M i j) (diff_herm p hz)
  simp only [pred, conjTranspose_apply, of_apply, star_mul', a, add_comm (p j) (p i)]
  simp

theorem sylvester (hp : ∀ i, 0 ≤ p i) (Z : Matrix I I ℂ) :
    diagR p * pred p Z + pred p Z * diagR p = diff p Z + diff p Z := by
  ext i j
  simp only [diagR, Matrix.add_apply, diagonal_mul, mul_diagonal, pred, of_apply]
  rcases (add_nonneg (hp i) (hp j)).eq_or_lt with he|h
  · have hi : p i = 0 := by linarith [hp i, hp j]
    simp [diff, hi]
  have hc : (p i : ℂ) + (p j : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast
  field_simp
  ring

theorem calibration (hp : ∀ i, 0 ≤ p i) (Z : Matrix I I ℂ) :
    (diagR p * (pred p Z * pred p Z)).trace = (diff p Z * pred p Z).trace := by
  have e := congrArg (fun M : Matrix I I ℂ => (M * pred p Z).trace) (sylvester hp Z)
  simp only [Matrix.add_mul, trace_add, Matrix.mul_assoc] at e
  rw [Matrix.trace_mul_comm (pred p Z), Matrix.mul_assoc] at e
  linear_combination e / 2

omit [DecidableEq I] in
theorem exact_score (hp : ∀ i, 0 ≤ p i) (hz : (Bᴴ * C)ᴴ = Bᴴ * C) :
    (diff p (Bᴴ * C) * pred p (Bᴴ * C)).trace = (score B C p : ℂ) := by
  let Z := Bᴴ * C
  rw [score, Fintype.sum_prod_type, Complex.ofReal_sum]
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  have hz' : Z j i = star (Z i j) := (congrArg (fun M : Matrix I I ℂ => M j i) hz).symm
  change diff p Z i j * pred p Z j i = _
  simp only [pred, diff, of_apply, hz', mul_comm (p j) (p i), add_comm (p j) (p i)]
  rw [show ∀ (r s z : ℂ), r * star z * (s * (r * z)) = (r^2*s)*(z * star z)
    from fun r s z => by ring]
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg (hp _) (hp _))]
  change _ = ((Complex.normSq (Z i j) * ((p i+p j)/2) * coeff (p i) (p j) : ℝ) : ℂ)
  simp only [← Complex.ofReal_mul]
  congr 1
  unfold coeff
  by_cases he : p i + p j = 0
  · rw [he]; simp
  field_simp
  ring
open scoped ComplexOrder
variable {J : Type} [Fintype J]

lemma nonnegative (hp : ∀ i, 0 ≤ p i) {E : Matrix I I ℂ} (he : E.PosSemidef) :
    0 ≤ (diagR p * E).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, diagR, diagonal_mul, Complex.re_sum,
    Complex.re_ofReal_mul]
  exact sum_nonneg fun i _ => mul_nonneg (hp _) (Complex.nonneg_iff.mp he.diag_nonneg).1

theorem estimate (hp : ∀ i, 0 ≤ p i) (hz : Zᴴ = Z)
    {E : Matrix I I ℂ} (he : E.PosSemidef) (z : ℝ) :
    2 * z * (diff p Z * E).trace.re - z^2 * (diagR p * E).trace.re ≤
      (diagR p * (pred p Z * E * pred p Z)).trace.re := by
  let H := pred p Z
  have h := nonnegative hp (he.conjTranspose_mul_mul_same (H - (z : ℂ) • (1 : Matrix I I ℂ)))
  have hs : Hᴴ = H := pred_herm p hz
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, hs, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul] at h
  have e := congrArg (fun M : Matrix I I ℂ => (M * E).trace.re) (sylvester hp Z)
  simp only [Matrix.add_mul, trace_add, Complex.add_re] at e
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (pred p Z * diagR p) E,
    ← Matrix.mul_assoc E, Matrix.trace_mul_comm (E * pred p Z)] at e
  unfold H at h
  linear_combination h - z * e

theorem measured (hp : ∀ i, 0 ≤ p i) (hz : Zᴴ = Z)
    (E : J → Matrix I I ℂ) (he : ∀ j, (E j).PosSemidef)
    (ht : ∑ j, E j = 1) (z : J → ℝ)
    (post : ∀ j, (diff p Z * E j).trace.re = z j * (diagR p * E j).trace.re) :
    (∑ j, (diagR p * E j).trace.re * z j^2) ≤ (diff p Z * pred p Z).trace.re := by
  rw [← calibration hp]
  have s : (∑ j, (diagR p * (pred p Z * E j * pred p Z)).trace.re)
      = (diagR p * (pred p Z * pred p Z)).trace.re := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ht, Matrix.mul_one]
  rw [← s]
  apply sum_le_sum
  intro j _
  have e := estimate hp hz (he j) (z j)
  rw [post] at e
  linarith

theorem attained (hp : ∀ i, 0 ≤ p i) (E : J → Matrix I I ℂ)
    (ht : ∑ j, E j = 1) (z : J → ℝ)
    (he : ∀ j, pred p Z * E j = (z j : ℂ) • E j)
    (he' : ∀ j, E j * pred p Z = (z j : ℂ) • E j) :
    (∀ j, (diff p Z * E j).trace.re = z j * (diagR p * E j).trace.re) ∧
    (∑ j, (diagR p * E j).trace.re * z j^2) = (diff p Z * pred p Z).trace.re := by
  have step (j : J) : (diff p Z * E j).trace.re = z j * (diagR p * E j).trace.re := by
    have e := congrArg (fun M : Matrix I I ℂ => (M * E j).trace.re) (sylvester hp Z)
    simp only [Matrix.add_mul, trace_add, Complex.add_re] at e
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle (pred p Z), he, he',
      Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul, Matrix.trace_mul_comm (E j)] at e
    simp only [smul_eq_mul, Complex.re_ofReal_mul] at e
    linarith
  refine ⟨step, ?_⟩
  have h : ∑ j, pred p Z * E j = pred p Z := by rw [← Matrix.mul_sum, ht, Matrix.mul_one]
  conv_rhs => rw [← h, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, step]
  ring
theorem sign_bound (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1)
    (h : diagR a + diagR a = rotate B p + rotate C p)
    (hz : (Bᴴ * C)ᴴ = Bᴴ * C) :
    log 2 - ((∑ i, negMulLog (a i)) - ∑ i, negMulLog (p i)) ≤
      f (diagR p * (pred p (Bᴴ * C) * pred p (Bᴴ * C))).trace.re := by
  rw [calibration hp, exact_score hp hz, Complex.ofReal_re]
  exact upper hp ht ha hb hc h
end
end PerfectJoint.Binary
