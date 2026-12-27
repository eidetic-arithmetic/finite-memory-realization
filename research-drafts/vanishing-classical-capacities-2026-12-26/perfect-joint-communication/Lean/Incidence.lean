import Std

/-!
# Rotating the side registers on an affine plane

The line at the distinguished site passes through a fixed point, and all
other sites rotate their intercepts.  The two inverse identities are the
finite sample-space change of variables for independent uniform settings.
The memory statement is literal disjointness of labelled registers, for any
set of used columns and any number of sites.  No probability or entropy
theorem is presumed here.

Only the displayed characteristic-two laws are used.  A concrete model
over four elements follows the general argument.
-/

namespace PerfectJoint.Incidence

/-- The algebra needed for slopes and intercepts over a binary field. -/
structure Plane (F : Type) where
  zero : F
  add : F → F → F
  mul : F → F → F
  comm : ∀ a b, add a b = add b a
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  twice : ∀ a, add a a = zero
  distribute : ∀ a x z, mul a (add x z) = add (mul a x) (mul a z)
  scale_cancel : ∀ a b z, z ≠ zero → mul a z = mul b z → a = b

variable {F S : Type}

namespace Plane
variable (P : Plane F)

theorem undo (a b : F) : P.add a (P.add a b) = b := by
  rw [← P.assoc, P.twice, P.zero_add]

theorem undoRight (a b : F) : P.add (P.add a b) b = a := by
  rw [P.comm (P.add a b), P.comm a b, P.undo]

theorem cancel {a b c : F} (h : P.add a b = P.add a c) : b = c := by
  simpa only [P.undo] using congrArg (P.add a) h

theorem diff_ne_zero {x z : F} (h : x ≠ z) : P.add x z ≠ P.zero := by
  intro h0
  exact h (P.cancel ((P.twice x).trans h0.symm))

/-- A line is encoded by the pair (slope, intercept). -/
def height (l : F × F) (x : F) := P.add (P.mul l.1 x) l.2

theorem diff_heights (l : F × F) (x z : F) :
    P.add (P.height l x) (P.height l z) = P.mul l.1 (P.add x z) := by
  unfold height
  rw [P.distribute, P.assoc, P.comm l.2, P.undoRight]

/-- Two columns of agreement force equality of slopes. -/
theorem two_points {l m : F × F} {x z : F} (hxz : x ≠ z)
    (hx : P.height l x = P.height m x)
    (hz : P.height l z = P.height m z) : l.1 = m.1 := by
  apply P.scale_cancel _ _ (P.add x z) (P.diff_ne_zero hxz)
  rw [← P.diff_heights l, ← P.diff_heights m, hx, hz]

end Plane

/-- Fixed data while varying i. Entries at other sites are (slope, offset). -/
structure Frame (F S : Type) (v : S) where
  y : F
  other : {u : S // u ≠ v} → F × F

variable [DecidableEq S] (P : Plane F) (v : S) (x : F)

def rotate (p : Frame F S v × F) (u : S) : F × F :=
  if h : u = v then (p.2, P.add (P.mul p.2 x) p.1.y)
  else
    let ah := p.1.other ⟨u,h⟩
    (ah.1, P.add ah.2 p.2)

def recover (lines : S → F × F) : Frame F S v × F :=
  (⟨P.height (lines v) x,
    fun u => ((lines u.val).1, P.add (lines u.val).2 (lines v).1)⟩,
   (lines v).1)

theorem read_pivot (f : Frame F S v) (i : F) :
    P.height (rotate P v x (f,i) v) x = f.y := by
  simp only [rotate, dite_true, Plane.height, P.undo]

theorem recover_rotate :
    Function.LeftInverse (recover P v x) (rotate P v x) := by
  rintro ⟨⟨y, other⟩, i⟩
  unfold recover
  rw [read_pivot]
  have ho :
      (fun u : {u : S // u ≠ v} =>
        ((rotate P v x (⟨y, other⟩, i) u.val).1,
         P.add (rotate P v x (⟨y, other⟩, i) u.val).2
           (rotate P v x (⟨y, other⟩, i) v).1)) = other := by
    funext u
    simp only [rotate, dite_eq_right u.property, dite_true, P.undoRight]
  rw [ho]
  simp only [rotate, dite_true]

theorem rotate_recover :
    Function.RightInverse (recover P v x) (rotate P v x) := by
  intro lines
  funext u
  by_cases h : u = v
  · subst u
    simp only [rotate, dite_true, recover, Plane.height, P.undo]
  · simp only [rotate, dite_eq_right h, recover, P.undoRight]

theorem rotate_bijective :
    Function.Injective (rotate P v x) ∧ Function.Surjective (rotate P v x) :=
  ⟨(recover_rotate P v x).injective, (rotate_recover P v x).surjective⟩

/-- The point and target hardware are different registers even where
their numerical labels happen to agree. -/
inductive Register (S F : Type) where
  | point (site : S) (column row : F)
  | target (site : S) (line : F × F)

def selected (columns : F → Prop) (lines : S → F × F) :
    Register S F → Prop
  | .point u z y => columns z ∧ P.height (lines u) z = y
  | .target u l => lines u = l

def memory (columns : F → Prop) (f : Frame F S v) (i : F)
    (r : Register S F) : Prop :=
  selected P columns (rotate P v x (f,i)) r ∧ r ≠ .point v x f.y

theorem pivot_selected (columns : F → Prop) (hx : columns x)
    (f : Frame F S v) (i : F) :
    selected P columns (rotate P v x (f,i)) (.point v x f.y) :=
  ⟨hx, read_pivot P v x f i⟩

theorem target_changes (f : Frame F S v) (i j : F) (u : S)
    (h : rotate P v x (f,i) u = rotate P v x (f,j) u) : i = j := by
  by_cases hu : u = v
  · simpa only [rotate, dite_eq_left hu] using congrArg Prod.fst h
  · have e := congrArg Prod.snd h
    simp only [rotate, dite_eq_right hu] at e
    exact P.cancel e

/-- Every overlap of distinct settings is the single omitted register. -/
theorem only_pivot (columns : F → Prop) (f : Frame F S v) {i j : F}
    (hij : i ≠ j) (r : Register S F)
    (hi : selected P columns (rotate P v x (f,i)) r)
    (hj : selected P columns (rotate P v x (f,j)) r) :
    r = .point v x f.y := by
  cases r with
  | target u l =>
    exact False.elim (hij (target_changes P v x f i j u (hi.trans hj.symm)))
  | point u z t =>
    have he := hi.2.trans hj.2.symm
    by_cases hu : u = v
    · subst u
      by_cases hz : x = z
      · subst z
        have ht : t = f.y := hi.2.symm.trans (read_pivot P v x f i)
        rw [ht]
      · have hs := P.two_points hz
          ((read_pivot P v x f i).trans (read_pivot P v x f j).symm) he
        simp only [rotate, dite_true] at hs
        exact False.elim (hij hs)
    · simp only [rotate, dite_eq_right hu, Plane.height] at he
      exact False.elim (hij (P.cancel (P.cancel he)))

theorem memories_disjoint (columns : F → Prop) (f : Frame F S v) {i j : F}
    (hij : i ≠ j) (r : Register S F) :
    memory P v x columns f i r → ¬ memory P v x columns f j r := by
  intro hi hj
  exact hi.2 (only_pivot P v x columns f hij r hi.1 hj.1)

/-- An enumeration of a finite set, without repetitions. -/
structure Enumeration (A : Type) where
  items : List A
  nodup : items.Nodup
  covers : ∀ a, a ∈ items

private theorem injective_map_nodup {A B : Type} (g : A → B) (hg : Function.Injective g)
    {l : List A} (hl : l.Nodup) : (l.map g).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h e => h (hg e)) hl

private theorem product_nodup {A B : Type} (xs : List A) (ys : List B)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun a => ys.map (fun b => (a,b))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨injective_map_nodup _ (fun _ _ e => congrArg Prod.snd e) hy, ih ht, ?_⟩
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hys, h⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    intro eq
    have he : x = y := congrArg Prod.fst eq
    exact hn (he.symm ▸ hys)

def Enumeration.product {A B : Type} (a : Enumeration A) (b : Enumeration B) :
    Enumeration (A × B) where
  items := a.items.flatMap fun x => b.items.map (fun y => (x,y))
  nodup := product_nodup _ _ a.nodup b.nodup
  covers := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x, a.covers x, List.mem_map.mpr ⟨y, b.covers y, rfl⟩⟩

/-- The original independent uniform sample space is exactly the rotated
one, with multiplicities preserved. -/
theorem settings_perm (frames : Enumeration (Frame F S v)) (slopes : Enumeration F)
    (settings : Enumeration (S → F × F)) :
    settings.items.Perm ((frames.product slopes).items.map (rotate P v x)) := by
  apply (List.perm_ext_iff_of_nodup settings.nodup
    (injective_map_nodup _ (rotate_bijective P v x).1 (frames.product slopes).nodup)).mpr
  intro lines
  exact ⟨fun _ => List.mem_map.mpr
    ⟨recover P v x lines, (frames.product slopes).covers _, rotate_recover P v x lines⟩,
    fun _ => settings.covers lines⟩

section Sums
variable {R : Type} [Add R] [Zero R] [Std.Associative (fun a b : R => a + b)]
  [Std.Commutative (fun a b : R => a + b)]

private theorem sum_perm {l m : List R} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap a b l =>
    simp only [List.sum_cons]
    have assoc : ∀ x y z : R, (x + y) + z = x + (y + z) := Std.Associative.assoc
    have comm : ∀ x y : R, x + y = y + x := Std.Commutative.comm
    rw [← assoc, comm b a, assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable [Std.LawfulLeftIdentity (fun a b : R => a + b) 0]

/-- A finite change of variables with an arbitrary weight. The sum over
slopes is inside the sum over fixed frames, exactly as in the entropy proof. -/
theorem sum_settings (frames : Enumeration (Frame F S v)) (slopes : Enumeration F)
    (settings : Enumeration (S → F × F)) (weight : (S → F × F) → R) :
    (settings.items.map weight).sum =
    (frames.items.map (fun f =>
      (slopes.items.map (fun i => weight (rotate P v x (f,i)))).sum)).sum := by
  rw [sum_perm ((settings_perm P v x frames slopes settings).map weight)]
  change ((((frames.items.flatMap (fun f => slopes.items.map (fun i => (f,i)))).map
    (rotate P v x)).map weight).sum) = _
  generalize frames.items = fs
  induction fs with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]
    simp only [List.map_map, Function.comp_def]
end Sums

namespace Four

/-- Bits encode the coefficients of 1 and t modulo t² + t + 1. -/
abbrev Q := Bool × Bool

def plus (a b : Q) : Q := (a.1 ^^ b.1, a.2 ^^ b.2)

def times (a b : Q) : Q :=
  ((a.1 && b.1) ^^ (a.2 && b.2),
   (a.1 && b.2) ^^ (a.2 && b.1) ^^ (a.2 && b.2))

def plane : Plane Q where
  zero := (false, false)
  add := plus
  mul := times
  comm := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  zero_add := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  twice := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  distribute := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  scale_cancel := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Four slopes and all four abscissae, still with arbitrary block length. -/
theorem block {n : Nat} (pivot : Fin n) (col : Q) :
    Function.Injective (rotate plane pivot col) ∧
    Function.Surjective (rotate plane pivot col) ∧
    ∀ (f : Frame Q (Fin n) pivot) (i j : Q), i ≠ j →
      ∀ r, memory plane pivot col (fun _ => True) f i r →
           ¬ memory plane pivot col (fun _ => True) f j r :=
  ⟨(rotate_bijective plane pivot col).1, (rotate_bijective plane pivot col).2,
    fun f _ _ hij => memories_disjoint plane pivot col _ f hij⟩

end Four
end PerfectJoint.Incidence
