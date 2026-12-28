import PJCResolvent
import Mathlib.Analysis.Matrix.Order

/-!
# From the Ricard-Xu two-point inequality to a Pauli entropy bound

The input G x s is the squared normalized Schatten x-norm of the
partial sum on labels s. We require the one-coordinate inequality,
the values on singleton supports, and a spectral formula at the root.
The conclusions are in natural units. No spectral value needs to be
strictly positive.
-/

namespace PerfectJoint.Spin
open Finset Filter Real
open scoped Topology
noncomputable section

variable {I V J : Type} [DecidableEq I]

def wt (m : I → V → Bool) (t : Finset I) (v : V) := (t.filter fun i => m i v).card

def power (m : I → V → Bool) (c : V → ℝ) (t : Finset I) (s : Finset V) (x : ℝ) :=
  ∑ v ∈ s, (x-1) ^ wt m t v * c v

/-- At each step the unused coordinates distinguish the surviving labels. -/
theorem split (m : I → V → Bool) (c : V → ℝ) (G : Finset V → ℝ)
    {x : ℝ} (hx : 1 < x) (g0 : G ∅ = 0) (g1 : ∀ v, G {v} = c v)
    (step : ∀ i s, G (s.filter (fun v => ¬ m i v)) +
      (x-1)*G (s.filter (fun v => m i v)) ≤ G s)
    (t : Finset I) (s : Finset V)
    (dist : ∀ v ∈ s, ∀ w ∈ s, (∀ i ∈ t, m i v = m i w) → v = w) :
    power m c t s x ≤ G s := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    rcases s.eq_empty_or_nonempty with e | ⟨v,hv⟩
    · simp [power, e, g0]
    have hs : s = {v} := by
      ext w
      simp only [mem_singleton]
      exact ⟨fun h => dist w h v hv (by simp), by rintro rfl; exact hv⟩
    simp [hs, power, wt, g1]
  | @insert i t hi ih =>
    have sub (P : V → Prop) [DecidablePred P] (a : Bool)
        (b : ∀ v, P v → m i v = a) :
        power m c t (s.filter P) x ≤ G (s.filter P) := by
      apply ih
      intro v hv w hw he
      apply dist v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
      intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        exact (b _ (mem_filter.mp hv).2).trans (b _ (mem_filter.mp hw).2).symm
      · exact he j h
    have neg := sub (fun v => ¬ m i v) false (by simp)
    have pos := sub (fun v => m i v) true (fun _ h => h)
    apply le_trans _ (step i s)
    apply le_trans _ (add_le_add neg (mul_le_mul_of_nonneg_left pos (sub_nonneg.mpr hx.le)))
    unfold power
    rw [Finset.mul_sum, ← sum_filter_add_sum_filter_not s (fun v => m i v), add_comm]
    apply le_of_eq
    congr 1
    · refine sum_congr rfl fun v hv => ?_
      simp [wt, filter_insert, (mem_filter.mp hv).2]
    · refine sum_congr rfl fun v hv => ?_
      have h : i ∉ t.filter (fun j => m j v) := by simp [hi]
      simp only [wt, filter_insert, (mem_filter.mp hv).2, ite_true, card_insert_of_notMem h, pow_succ]
      ring

variable [Fintype J]

/-- L is log dimension. The prefactor p counts a zero eigenvalue as zero. -/
def moment (p : J → ℝ) (L x : ℝ) :=
  ∑ j, p j * exp ((x-2)*((L+log (p j))/2))

def schatten (p : J → ℝ) (L x : ℝ) := exp ((2/x)*log (moment p L x))

lemma moment_two (p : J → ℝ) (L : ℝ) (hp : ∑ j, p j = 1) :
    moment p L 2 = 1 := by simp [moment, hp]

lemma at_two (p : J → ℝ) (L : ℝ) (hp : ∑ j, p j = 1) :
    HasDerivAt (schatten p L) ((L+∑ j, p j * log (p j))/2) 2 := by
  have h (j : J) :
      HasDerivAt (fun x => p j * exp ((x-2)*((L+log (p j))/2)))
        (p j * ((L+log (p j))/2)) 2 := by
    simpa only [Pi.sub_apply, sub_zero, sub_self, zero_mul, exp_zero, one_mul] using
      (((hasDerivAt_id' (2:ℝ)).sub (hasDerivAt_const 2 (2:ℝ))).mul_const
        ((L+log (p j))/2)).exp.const_mul (p j)
  have dm : HasDerivAt (moment p L) ((L+∑ j, p j * log (p j))/2) 2 := by
    have e : (∑ j, p j * ((L+log (p j))/2)) = (L+∑ j, p j * log (p j))/2 := by
      simp only [← mul_div_assoc, ← sum_div, mul_add, sum_add_distrib, ← sum_mul, hp, one_mul]
    rw [← e]
    exact HasDerivAt.fun_sum (u := univ) fun j _ => h j
  have hn := moment_two p L hp
  have a := ((hasDerivAt_const (2:ℝ) (2:ℝ)).div (hasDerivAt_id' 2)
    (by norm_num)).mul (dm.log (by rw [hn]; norm_num))
  convert a.exp using 1
  · rfl
  simp [hn]

omit [DecidableEq I] in
lemma power_at_two (m : I → V → Bool) (c : V → ℝ) (t : Finset I) (s : Finset V) :
    HasDerivAt (power m c t s) (∑ v ∈ s, (wt m t v : ℝ) * c v) 2 := by
  have h (v : V) : HasDerivAt (fun x => (x-1) ^ wt m t v * c v)
      ((wt m t v : ℝ) * c v) 2 := by
    have a := (((hasDerivAt_id' (2:ℝ)).sub_const 1).pow (wt m t v)).mul_const (c v)
    simpa only [Pi.pow_apply, show (2:ℝ) - 1 = 1 by norm_num, one_pow, mul_one] using a
  exact HasDerivAt.fun_sum (u := s) fun v _ => h v

lemma derivative_order {F G : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt F a 2)
    (hg : HasDerivAt G b 2) (eq : F 2 = G 2)
    (le : ∀ x ∈ Set.Ioo (1:ℝ) 2, G x ≤ F x) : a ≤ b := by
  apply le_of_tendsto_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    (hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)<2 by norm_num)] with x hx
  rw [slope_def_field, slope_def_field, eq]
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right (sub_le_sub_right (le x hx) _) (inv_nonpos.mpr (sub_nonpos.mpr hx.2.le))

theorem log_sobolev (m : I → V → Bool) (c : V → ℝ) (t : Finset I) (s : Finset V)
    (dist : ∀ v ∈ s, ∀ w ∈ s, (∀ i ∈ t, m i v = m i w) → v = w)
    (hs : ∑ v ∈ s, c v = 1)
    (p : J → ℝ) (hp : ∑ j, p j = 1) (L : ℝ) (G : ℝ → Finset V → ℝ)
    (root : ∀ x ∈ Set.Ioo (1:ℝ) 2, G x s = schatten p L x)
    (zero : ∀ x ∈ Set.Ioo (1:ℝ) 2, G x ∅ = 0)
    (leaf : ∀ x ∈ Set.Ioo (1:ℝ) 2, ∀ v, G x {v} = c v)
    (rx : ∀ x ∈ Set.Ioo (1:ℝ) 2, ∀ i a,
      G x (a.filter (fun v => ¬ m i v)) + (x-1)*G x (a.filter (fun v => m i v)) ≤ G x a) :
    L + ∑ j, p j * log (p j) ≤ 2 * ∑ v ∈ s, (wt m t v : ℝ) * c v := by
  have he : schatten p L 2 = power m c t s 2 := by
    simp [schatten, moment_two p L hp, power, show (2:ℝ)-1=1 by norm_num, hs]
  have ho : ∀ x ∈ Set.Ioo (1:ℝ) 2, power m c t s x ≤ schatten p L x := by
    intro x hx
    rw [← root x hx]
    exact split m c (G x) hx.1 (zero x hx) (leaf x hx) (rx x hx) t s dist
  linarith only [derivative_order (at_two p L hp) (power_at_two m c t s) he ho]

def paired (m : I → V → Bool) (c : V → ℝ) (s : Finset V) (i : I) :=
  ∑ v ∈ s, (if m i v then (-1:ℝ) else 1) * c v

omit [DecidableEq I] in
theorem sum_flips (m : I → V → Bool) (c : V → ℝ) (s : Finset V) (t : Finset I)
    (hs : ∑ v ∈ s, c v = 1) :
    ∑ i ∈ t, (1 - paired m c s i) = 2 * ∑ v ∈ s, (wt m t v : ℝ) * c v := by
  have term (i : I) : 1 - paired m c s i =
      ∑ v ∈ s, 2 * (if m i v then (1:ℝ) else 0) * c v := by
    unfold paired
    nth_rw 1 [← hs]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by cases m i v <;> simp; ring
  simp_rw [term]
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [wt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

variable [DecidableEq V]
open Matrix

def expansion (s : Finset V) (c : V → ℝ) (W : V → Matrix J J ℂ) :=
  ∑ v ∈ s, (c v : ℂ) • W v

omit [DecidableEq I] in
theorem pauli (m : I → V → Bool) (c : V → ℝ) (W : V → Matrix J J ℂ)
    (s : Finset V) {d : ℝ} (orth : ∀ v w, (W v * W w).trace = if v=w then (d:ℂ) else 0)
    (i : I) (U : Matrix J J ℂ)
    (flip : ∀ v, U * W v * Uᴴ = (if m i v then (-1:ℂ) else 1) • W v) :
    (expansion s c W * (U * expansion s c W * Uᴴ)).trace =
      (d * paired m (fun v => c v^2) s i : ℝ) := by
  unfold expansion paired
  have h : U * (∑ v ∈ s, (c v : ℂ) • W v) * Uᴴ = ∑ v ∈ s, (c v : ℂ) • ((if m i v then (-1:ℂ) else 1) • W v) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, flip]
  rw [h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul, trace_sum,
    trace_smul, smul_eq_mul, orth, mul_ite, mul_zero, sum_ite_eq', Finset.mul_sum,
    Complex.ofReal_sum]
  refine sum_congr rfl fun v hv => ?_
  cases m i v <;> simp [hv] <;> ring

open scoped ComplexOrder

lemma trace_square (A : Matrix J J ℂ) : 0 ≤ (Aᴴ * A).trace.re :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

lemma overlap_square (A B : Matrix J J ℂ) (hb : (Bᴴ * B).trace.re ≤ 1) :
    (Bᴴ * A).trace.re ^ 2 ≤ (Aᴴ * A).trace.re := by
  let z := (Bᴴ * A).trace.re
  have h := trace_square (A - (z : ℂ) • B)
  have adj : (Aᴴ * B).trace.re = z := by
    have e := congrArg Complex.re (trace_conjTranspose (Bᴴ * A))
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_re] using e
  simp only [conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, adj] at h
  change z^2 ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_left hb (sq_nonneg z)]

lemma mixed (A B : Matrix J J ℂ) (ha : Aᴴ = A) (hb : Bᴴ = B)
    (h1 : (A * A).trace.re = 1) (h2 : (B * B).trace.re = 1) :
    (A * B).trace.re ≤ 1 := by
  have h := trace_square (A-B)
  simp only [conjTranspose_sub, ha, hb, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Complex.sub_re, h1, h2, trace_mul_comm B A] at h
  linarith

variable [DecidableEq J]

/-- X,Y stand for positive fourth roots. Maximizing the real part over U
gives root fidelity by polar decomposition. -/
theorem affinity (X Y U : Matrix J J ℂ) (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hu : U * Uᴴ = 1)
    (h1 : (X * X * (X * X)).trace.re = 1) (h2 : (Y * Y * (Y * Y)).trace.re = 1) :
    (U * (X * X) * (Y * Y)).trace.re ^ 2 ≤ (X * X * (Y * Y)).trace.re := by
  let A := X * Y
  let B := X * Uᴴ * Y
  let S := Uᴴ * (Y * Y) * U
  have hs : Sᴴ = S := by
    simp only [S, conjTranspose_mul, conjTranspose_conjTranspose, hy, Matrix.mul_assoc]
  have ss : (S*S).trace.re = 1 := by
    unfold S
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hu, Matrix.one_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (Y * Y), ← Matrix.mul_assoc Uᴴ,
        trace_mul_cycle, hu, Matrix.one_mul]
    exact h2
  have hb : (Bᴴ * B).trace.re ≤ 1 := by
    have h := mixed (X*X) S (by rw [conjTranspose_mul,hx]) hs h1 ss
    unfold B
    rw [conjTranspose_mul, conjTranspose_mul, hx, hy, conjTranspose_conjTranspose]
    unfold S at h
    simp only [Matrix.mul_assoc] at h ⊢
    rw [trace_mul_comm Y, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
    exact h
  have e := overlap_square A B hb
  unfold A B at e
  simp only [conjTranspose_mul, hx, hy, conjTranspose_conjTranspose, Matrix.mul_assoc] at e
  rw [trace_mul_comm Y, trace_mul_comm Y] at e
  simp only [Matrix.mul_assoc] at e ⊢
  exact e
omit [DecidableEq V] [DecidableEq J] in
theorem entropy (m : I → V → Bool) (c : V → ℝ) (t : Finset I) (s : Finset V)
    (dist : ∀ v ∈ s, ∀ w ∈ s, (∀ i ∈ t, m i v = m i w) → v = w)
    (hs : ∑ v ∈ s, c v = 1)
    (p : J → ℝ) (hp : ∑ j, p j = 1) (L : ℝ) (G : ℝ → Finset V → ℝ)
    (root : ∀ x ∈ Set.Ioo (1:ℝ) 2, G x s = schatten p L x)
    (zero : ∀ x ∈ Set.Ioo (1:ℝ) 2, G x ∅ = 0)
    (leaf : ∀ x ∈ Set.Ioo (1:ℝ) 2, ∀ v, G x {v} = c v)
    (rx : ∀ x ∈ Set.Ioo (1:ℝ) 2, ∀ i a,
      G x (a.filter (fun v => ¬ m i v)) + (x-1)*G x (a.filter (fun v => m i v)) ≤ G x a)
    (F : I → ℝ) (aff : ∀ i ∈ t, F i ^ 2 ≤ paired m c s i) :
    L + ∑ j, p j * log (p j) ≤ 2 * ∑ i ∈ t, (1 - F i) := by
  have ls := log_sobolev m c t s dist hs p hp L G root zero leaf rx
  rw [← sum_flips m c s t hs] at ls
  rw [Finset.mul_sum]
  exact ls.trans (sum_le_sum fun i hi => by nlinarith [aff i hi, sq_nonneg (1 - F i)])
end
end PerfectJoint.Spin
