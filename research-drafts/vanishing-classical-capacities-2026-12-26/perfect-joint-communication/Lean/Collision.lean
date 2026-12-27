import Std

/-!
# Collision bound for every number of uses

Each label carries an arbitrary coefficient depending on the entire input.
Only the bounds used after grouping by exact supports have to factor.

Given a bound on the averaged squared multiplier and the restricted
Parseval estimate, `averaged_collision` proves the power bound by finite
summation. Separately, `projected_line` proves the single-block multiplier
estimate over finite fields with denominators cleared. `independent_bound`
handles multiplication across independent flags. The Pauli expansion and
the restricted Parseval estimate are quantum inputs from the paper.
-/

namespace PerfectJoint.Collision
open Std Lean.Grind Semiring CommSemiring OrderedRing OrderedAdd

variable {S V R : Type} [CommRing R]

def total (xs : List V) (f : V → R) : R := (xs.map f).sum

theorem total_factor (xs : List V) (c : R) (f : V → R) :
    total xs (fun v => c * f v) = c * total xs f := by
  induction xs with
  | nil => exact (mul_zero c).symm
  | cons v vs ih =>
    change c * f v + total vs _ = c * (f v + total vs f)
    rw [ih, left_distrib]

theorem total_add (xs : List V) (f g : V → R) :
    total xs (fun v => f v + g v) = total xs f + total xs g := by
  induction xs with
  | nil => exact (add_zero (0 : R)).symm
  | cons v vs ih =>
    change f v + g v + total vs _ = f v + total vs f + (g v + total vs g)
    rw [ih, add_assoc, add_assoc, ← add_assoc (g v), add_comm (g v), add_assoc]

theorem total_zero (xs : List V) : total xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change (0 : R) + total vs _ = 0
    rw [ih, add_zero]

theorem total_single [DecidableEq V] (xs : List V) (hn : xs.Nodup)
    (x : V) (hx : x ∈ xs) (f : V → R) :
    total xs (fun v => if v = x then f v else 0) = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hn
    change (if y = x then f y else 0) + total ys _ = f x
    by_cases e : y = x
    · subst y
      have hz : total ys (fun v => if v = x then f v else 0) = (0 : R) := by
        unfold total
        have eq := List.map_congr_left (l := ys)
          (f := fun v => if v = x then f v else 0) (g := fun _ => 0)
          (fun v hv => ite_eq_right (fun ve : v = x => hy (ve ▸ hv)))
        rw [eq]
        exact total_zero ys
      rw [hz, ite_eq_left rfl, add_zero]
    · have h := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      rw [ite_eq_right e, ih ht h, add_comm, add_zero]

/-- The Cartesian power, including the empty word. -/
def Word (S : Type) : Nat → Type
  | 0 => Unit
  | n+1 => S × Word S n

def over (sites : List S) : (n : Nat) → (Word S n → R) → R
  | 0, f => f ()
  | n+1, f => total sites fun t => over sites n fun ts => f (t, ts)

def prod (w : S → R) : (n : Nat) → Word S n → R
  | 0, _ => 1
  | n+1, (t, ts) => w t * prod w n ts

theorem over_factor (sites : List S) (n : Nat) (c : R) (f : Word S n → R) :
    over sites n (fun ts => c * f ts) = c * over sites n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [over, ih]
    exact total_factor _ _ _

theorem over_prod (sites : List S) (n : Nat) (w : S → R) :
    over sites n (prod w n) = total sites w ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    rw [over]
    simp only [prod, over_factor, ih, pow_succ]
    simp only [mul_comm _ (total sites w ^ n)]
    exact total_factor _ _ _

theorem prod_mul (n : Nat) (w c : S → R) (ts : Word S n) :
    prod w n ts * prod c n ts = prod (fun t => w t * c t) n ts := by
  induction n with
  | zero => exact mul_one _
  | succ n ih =>
    obtain ⟨t, rest⟩ := ts
    simp only [prod]
    rw [← ih, mul_assoc, mul_assoc, ← mul_assoc (prod w n rest),
      mul_comm (prod w n rest) (c t), mul_assoc]

theorem total_swap (xs : List V) (ys : List S) (f : V → S → R) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih, total_add]

theorem over_swap (sites : List S) (n : Nat) (xs : List V) (f : V → Word S n → R) :
    total xs (fun v => over sites n (f v)) =
    over sites n (fun ts => total xs (fun v => f v ts)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [over]
    rw [total_swap]
    exact congrArg (total sites) (funext fun t => ih (fun v ts => f v (t, ts)))

theorem over_zero (sites : List S) (n : Nat) :
    over sites n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [over, ih, total_zero]

open scoped Classical

theorem over_single (sites : List S) (hn : sites.Nodup) (hall : ∀ t, t ∈ sites)
    (n : Nat) (ts : Word S n) (a : R) :
    over sites n (fun us => if us = ts then a else 0) = a := by
  induction n with
  | zero =>
    cases ts
    rw [over]
    exact ite_eq_left rfl
  | succ n ih =>
    obtain ⟨t, rest⟩ := ts
    rw [over]
    refine Eq.trans ?_ (total_single sites hn t (hall t) (fun _ => a))
    apply congrArg (total sites)
    funext s
    by_cases e : s = t
    · subst s
      rw [ite_eq_left rfl]
      refine Eq.trans ?_ (ih rest)
      apply congrArg (over sites n)
      funext u
      by_cases h : u = rest
      · subst u
        rw [ite_eq_left rfl]
        exact ite_eq_left rfl
      · rw [ite_eq_right h]
        exact ite_eq_right (fun he => h (congrArg Prod.snd he))
    · rw [ite_eq_right e]
      refine Eq.trans ?_ (over_zero sites n)
      apply congrArg (over sites n)
      funext u
      exact ite_eq_right (fun he => e (congrArg Prod.fst he))

/-- Pair each flag with its own local label. -/
def paired {H : Type} (a : H → V → R) : (n : Nat) → Word H n → Word V n → R
  | 0, _, _ => 1
  | n+1, (h, hs), (v, vs) => a h v * paired a n hs vs

/-- Each a h v may include the probability of h. Flag sums factor even
for a label word with different letters at different sites. -/
theorem independent {H : Type} (flags : List H) (a : H → V → R)
    (n : Nat) (vs : Word V n) :
    over flags n (fun hs => paired a n hs vs) =
      prod (fun v => total flags (fun h => a h v)) n vs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v, rest⟩ := vs
    rw [over, prod]
    simp only [paired, over_factor, ih]
    rw [mul_comm (total flags _), ← total_factor]
    apply congrArg (total flags)
    funext h
    exact mul_comm _ _

variable [LE R] [LT R] [IsPartialOrder R] [OrderedRing R]

theorem total_le (xs : List V) (f g : V → R) (h : ∀ v, f v ≤ g v) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons v vs ih => exact add_le_add (h v) ih

theorem over_le (sites : List S) (n : Nat) (f g : Word S n → R)
    (h : ∀ ts, f ts ≤ g ts) : over sites n f ≤ over sites n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [over, over]
    exact total_le _ _ _ (fun t => ih _ _ (fun ts => h (t, ts)))

variable [LawfulOrderLT R]

theorem prod_nonneg (n : Nat) (w : S → R) (hw : ∀ t, 0 ≤ w t) (ts : Word S n) :
    0 ≤ prod w n ts := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    obtain ⟨t, rest⟩ := ts
    exact mul_nonneg (hw t) (ih rest)

theorem prod_le (n : Nat) (x y : S → R) (hx : ∀ s, 0 ≤ x s)
    (h : ∀ s, x s ≤ y s) (ts : Word S n) : prod x n ts ≤ prod y n ts := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    obtain ⟨t, rest⟩ := ts
    rw [prod, prod]
    exact le_trans (mul_le_mul_of_nonneg_right (h t) (prod_nonneg _ _ hx rest))
      (mul_le_mul_of_nonneg_left (ih rest) (le_trans (hx t) (h t)))

/-- A single-block estimate on averaged squared multipliers gives
the product bound on any word, with independent local flags. -/
theorem independent_bound {H : Type} (flags : List H) (a : H → V → R)
    (decay : V → R) (n : Nat) (vs : Word V n)
    (ha : ∀ v, 0 ≤ total flags (fun h => a h v))
    (hb : ∀ v, total flags (fun h => a h v) ≤ decay v) :
    over flags n (fun hs => paired a n hs vs) ≤ prod decay n vs := by
  rw [independent]
  exact prod_le n _ decay ha hb vs

/-- `included ts v` means v belongs to the *enlarged* space supported on ts.
In the paper `decay T` is 2^(-(b+r)|T|), `cap T` is 2^(b|T| + a_T/2).
The sum on the left is the expanded normalized collision probability,
with the multiplier already averaged over the flag. -/
theorem collision (sites : List S) (hn : sites.Nodup) (hall : ∀ t, t ∈ sites)
    (n : Nat) (labels : List V) (support : V → Word S n)
    (included : Word S n → V → Prop) (contains : ∀ v, included (support v) v)
    (decay cap : S → R) (mass weight : V → R)
    (hd : ∀ t, 0 ≤ decay t) (hm : ∀ v, 0 ≤ mass v)
    (multiplier : ∀ v, weight v ≤ prod decay n (support v))
    (parseval : ∀ ts, total labels (fun v => if included ts v then mass v else 0)
      ≤ prod cap n ts) :
    total labels (fun v => weight v * mass v) ≤
      (total sites (fun t => decay t * cap t)) ^ n := by
  have group : total labels (fun v => weight v * mass v) =
      over sites n (fun ts => total labels (fun v =>
        if ts = support v then weight v * mass v else 0)) := by
    rw [← over_swap]
    simp only [over_single sites hn hall]
  rw [group, ← over_prod]
  apply over_le
  intro ts
  rw [← prod_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (parseval ts) (prod_nonneg n decay hd ts))
  rw [← total_factor]
  apply total_le
  intro v
  by_cases hv : ts = support v
  · subst ts
    rw [ite_eq_left rfl, ite_eq_left (contains v)]
    exact mul_le_mul_of_nonneg_right (multiplier v) (hm v)
  · rw [ite_eq_right hv]
    apply mul_nonneg (prod_nonneg _ _ hd _)
    split
    · exact hm v
    · exact le_refl _

omit [LE R] [LT R] [IsPartialOrder R] [OrderedRing R] [LawfulOrderLT R] in
/-- Moving the flag average inside the Pauli sum does not require
the coefficients to factor. The law on flags may be arbitrary here. -/
theorem average {H : Type} (flags : List H) (p : H → R) (labels : List V)
    (alpha : H → V → R) (mass : V → R) :
    total flags (fun h => p h * total labels (fun v => alpha h v ^ 2 * mass v)) =
    total labels (fun v => total flags (fun h => p h * alpha h v ^ 2) * mass v) := by
  simp only [← total_factor, ← mul_assoc]
  rw [total_swap]
  apply congrArg (total labels)
  funext v
  rw [mul_comm (total flags _), ← total_factor]
  apply congrArg (total flags)
  funext h
  exact mul_comm _ _

/-- The flag-averaged normalized purity bound after Pauli expansion.
The right-hand base is the single-site support sum Z. -/
theorem averaged_collision {H : Type}
    (sites : List S) (hn : sites.Nodup) (hall : ∀ t, t ∈ sites)
    (n : Nat) (labels : List V) (support : V → Word S n)
    (included : Word S n → V → Prop) (contains : ∀ v, included (support v) v)
    (decay cap : S → R) (mass : V → R) (flags : List H) (p : H → R) (alpha : H → V → R)
    (hd : ∀ t, 0 ≤ decay t) (hm : ∀ v, 0 ≤ mass v)
    (multiplier : ∀ v, total flags (fun h => p h * alpha h v ^ 2) ≤ prod decay n (support v))
    (parseval : ∀ ts, total labels (fun v => if included ts v then mass v else 0)
      ≤ prod cap n ts) :
    total flags (fun h => p h * total labels (fun v => alpha h v ^ 2 * mass v)) ≤
      (total sites (fun t => decay t * cap t)) ^ n := by
  rw [average]
  exact collision sites hn hall n labels support included contains decay cap mass _
    hd hm multiplier parseval

section Field

variable {K : Type}

/-- A complete enumeration of the finite field. -/
structure FieldList (K : Type) where
  xs : List K
  distinct : xs.Nodup
  full : ∀ x, x ∈ xs

theorem FieldList.perm (D : FieldList K) (p q : K → K)
    (left : ∀ x, q (p x) = x) (right : ∀ x, p (q x) = x) :
    (D.xs.map p).Perm D.xs := by
  have distinct : (D.xs.map p).Nodup := by
    refine List.Pairwise.map p ?_ D.distinct
    intro a b ne eq
    exact ne ((left a).symm.trans ((congrArg q eq).trans (left b)))
  refine (List.perm_ext_iff_of_nodup distinct D.distinct).mpr ?_
  intro x
  exact ⟨fun _ => D.full x, fun _ => List.mem_map.mpr ⟨q x, D.full _, right x⟩⟩

variable [Field K]

theorem FieldList.translate (D : FieldList K) (x : K) :
    (D.xs.map fun y => x + y).Perm D.xs := by
  apply D.perm _ (fun y => -x + y)
  · intro y
    rw [← add_assoc, Ring.neg_add_cancel, add_comm, add_zero]
  · intro y
    rw [← add_assoc, add_comm x, Ring.neg_add_cancel, add_comm, add_zero]

theorem FieldList.scale (D : FieldList K) (x : K) (hx : x ≠ 0) :
    (D.xs.map fun y => y * x).Perm D.xs := by
  apply D.perm _ (fun y => y * x⁻¹)
  · intro y
    rw [mul_assoc, Field.mul_inv_cancel hx, mul_one]
  · intro y
    rw [mul_assoc, Field.inv_mul_cancel hx, mul_one]

/-- The second functional in the paper is pulled back along π.
Surjectivity of π preserves its nontriviality. -/
def BinaryLinear (f : K → Bool) := ∀ x y, f (x + y) = (f x ^^ f y)

theorem linear_zero (f : K → Bool) (hf : BinaryLinear f) : f 0 = false := by
  have h := hf 0 0
  rw [add_zero] at h
  cases hx : f 0 <;> simp [hx] at h ⊢

def sign (b : Bool) : Int := if b then -1 else 1

def raw (D : FieldList K) (f g : K → Bool) (h : K) : Int :=
  total D.xs fun u => sign (f u ^^ g (h * u))

theorem perm_total {xs ys : List V} (h : xs.Perm ys) (f : V → Int) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun a => f x + a) ih
  | swap x y l =>
    change f y + (f x + total l f) = f x + (f y + total l f)
    omega
  | trans _ _ ih ij => exact ih.trans ij

omit [Field K] in
theorem permute (D : FieldList K) (p : K → K) (hp : (D.xs.map p).Perm D.xs)
    (f : K → Int) : total D.xs (fun x => f (p x)) = total D.xs f := by
  simpa only [total, List.map_map, Function.comp_def] using perm_total hp f

theorem cancel (D : FieldList K) (f : K → Bool) (hf : BinaryLinear f)
    (hne : ∃ x, f x = true) : total D.xs (fun x => sign (f x)) = 0 := by
  obtain ⟨x, hx⟩ := hne
  have h := permute D _ (D.translate x) (fun y => sign (f y))
  have flip : (fun y => sign (f (x + y))) = (fun y => (-1 : Int) * sign (f y)) := by
    funext y
    rw [hf x y, hx]
    cases f y <;> rfl
  rw [flip, total_factor] at h
  omega

theorem total_ones (xs : List V) : total xs (fun _ => (1 : Int)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change 1 + total vs _ = ((vs.length + 1 : Nat) : Int)
    omega

theorem raw_dichotomy (D : FieldList K) (f g : K → Bool)
    (hf : BinaryLinear f) (hg : BinaryLinear g) (h : K) :
    raw D f g h = 0 ∨ raw D f g h = D.xs.length := by
  let a := fun u => f u ^^ g (h * u)
  have ha : BinaryLinear a := by
    intro x y
    dsimp only [a]
    rw [left_distrib, hf x y, hg]
    cases f x <;> cases f y <;> cases g (h * x) <;> cases g (h * y) <;> rfl
  by_cases ne : ∃ u, a u = true
  · exact Or.inl (cancel D a ha ne)
  · right
    refine Eq.trans ?_ (total_ones D.xs)
    unfold raw
    apply congrArg (total D.xs)
    funext u
    change sign (a u) = 1
    cases e : a u
    · rfl
    · exact False.elim (ne ⟨u, e⟩)

theorem raw_mean (D : FieldList K) (f g : K → Bool)
    (hf : BinaryLinear f) (hg : BinaryLinear g)
    (ng : ∃ x, g x = true) : total D.xs (raw D f g) = D.xs.length := by
  unfold raw
  rw [total_swap]
  refine Eq.trans ?_ (total_single D.xs D.distinct 0 (D.full 0)
    (fun _ => (D.xs.length : Int)))
  apply congrArg (total D.xs)
  funext u
  by_cases hu : u = 0
  · subst u
    rw [ite_eq_left rfl]
    simp only [mul_zero, linear_zero f hf, linear_zero g hg]
    exact total_ones D.xs
  · rw [ite_eq_right hu]
    have shift : (fun h => sign (f u ^^ g (h * u))) =
        (fun h => sign (f u) * sign (g (h * u))) := by
      funext h
      cases f u <;> cases g (h * u) <;> rfl
    rw [shift, total_factor, permute D _ (D.scale u hu) (fun x => sign (g x)),
        cancel D g hg ng, Int.mul_zero]

/-- For a nonzero target label let q be the field size. The left side is
q³ times the mean squared multiplier, since the u-sum is unnormalized.
It is exactly q² for nonzero g and zero for g = 0. -/
theorem field_multiplier (D : FieldList K) (f g : K → Bool)
    (hf : BinaryLinear f) (hg : BinaryLinear g)
    (nz : (∃ x, f x = true) ∨ (∃ x, g x = true)) :
    total D.xs (fun h => raw D f g h * raw D f g h) =
      if ∃ x, g x = true then (D.xs.length : Int) * D.xs.length else 0 := by
  have scale : (fun h => raw D f g h * raw D f g h) =
      (fun h => (D.xs.length : Int) * raw D f g h) := by
    funext h
    rcases raw_dichotomy D f g hf hg h with zero | q
    · rw [zero, Int.mul_zero, Int.mul_zero]
    · rw [q]
  rw [scale, total_factor]
  by_cases ng : ∃ x, g x = true
  · rw [ite_eq_left ng, raw_mean D f g hf hg ng]
  · have gz : ∀ y, g y = false := by
      intro y
      cases e : g y
      · rfl
      · exact False.elim (ng ⟨y, e⟩)
    have vanish : raw D f g = fun _ => 0 := by
      funext h
      simp only [raw, gz, Bool.xor_false]
      exact cancel D f hf (nz.resolve_right ng)
    rw [ite_eq_right ng, vanish, total_zero, Int.mul_zero]

/-- The actual projected field line (u, π(h u)). For a nontrivial pair
of binary functionals this is the bound 1/q after division by q³. -/
theorem projected_line {B : Type} [Add B] (D : FieldList K) (π : K → B)
    (additive : ∀ x y, π (x + y) = π x + π y) (onto : ∀ b, ∃ x, π x = b)
    (f : K → Bool) (g : B → Bool)
    (hf : BinaryLinear f) (hg : ∀ x y, g (x + y) = (g x ^^ g y))
    (nz : (∃ x, f x = true) ∨ (∃ b, g b = true)) :
    total D.xs (fun h => (total D.xs (fun u => sign (f u ^^ g (π (h * u))))) ^ 2)
      ≤ (D.xs.length : Int) ^ 2 := by
  have linear : BinaryLinear (g ∘ π) := by
    intro x y
    simp only [Function.comp_apply, additive, hg]
  have lifted : (∃ x, f x = true) ∨ (∃ x, (g ∘ π) x = true) := by
    rcases nz with ne | ⟨b, hb⟩
    · exact Or.inl ne
    obtain ⟨x, hx⟩ := onto b
    exact Or.inr ⟨x, (congrArg g hx).trans hb⟩
  change total D.xs (fun h => raw D f (g ∘ π) h ^ 2) ≤ _
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [field_multiplier D f _ hf linear lifted]
  split
  · exact Int.le_refl _
  · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

end Field
end PerfectJoint.Collision
