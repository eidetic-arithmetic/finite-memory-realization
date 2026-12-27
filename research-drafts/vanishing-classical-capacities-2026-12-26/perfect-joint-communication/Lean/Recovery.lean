import Pauli

/-!
# Exact joint decoding and the restricted packing converse
The first error is arbitrary off the reported block. The second has a
free prefix and a suffix determined by that prefix and the public flags.
The decoder does not require linearity of the suffix function.
-/

namespace PerfectJoint.Recovery
open PerfectJoint.Pauli

abbrev Vec (n : Nat) := Fin n → Bool

variable {c l m t : Nat}
def xorV {n : Nat} (a b : Vec n) : Vec n := fun i => a i ^^ b i
def nilV (n : Nat) : Vec n := fun _ => false

@[simp] theorem nil_left {n : Nat} (v : Vec n) : xorV (nilV n) v = v := by
  funext i
  simp [xorV, nilV]

@[simp] theorem nil_right {n : Nat} (v : Vec n) : xorV v (nilV n) = v := by
  funext i
  simp [xorV, nilV]

@[simp] theorem cancel {n : Nat} (v w : Vec n) : xorV (xorV v w) w = v := by
  funext i
  change ((v i ^^ w i) ^^ w i) = v i
  cases v i <;> cases w i <;> rfl

@[simp] theorem self {n : Nat} (v : Vec n) : xorV v v = nilV n := by
  funext i
  change (v i ^^ v i) = false
  cases v i <;> rfl

structure Coord (c l m t : Nat) where
  ctl : Vec c
  pre : Fin t → Vec l
  check : Fin t → Vec m

abbrev Hash (l m t : Nat) := Fin t → Vec l → Vec m

def add (a b : Coord c l m t) : Coord c l m t :=
  ⟨xorV a.ctl b.ctl, fun i => xorV (a.pre i) (b.pre i),
   fun i => xorV (a.check i) (b.check i)⟩

def code (w : Vec m) : Coord c l m t :=
  ⟨nilV c, fun _ => nilV l, fun _ => w⟩

def allowedP (j : Fin t) (z : Coord c l m t) :=
  z.pre j = nilV l ∧ z.check j = nilV m

def allowedQ (f : Hash l m t) (y : Coord c l m t) :=
  ∀ i, y.check i = f i (y.pre i)

def decode (j : Fin t) (f : Hash l m t) (v : Coord c l m t) :=
  xorV (v.check j) (f j (v.pre j))

theorem exact_readout (j : Fin t) (f : Hash l m t) (w : Vec m)
    (z y : Coord c l m t) (hz : allowedP j z) (hy : allowedQ f y) :
    decode j f (add (add z (code w)) y) = w := by
  simp [decode, add, code, hz.1, hz.2, hy j]

/-- For different messages, *every* pair of received coefficient arrays
at the same flags has zero inner product. Different flags are classical
orthogonal sectors. The chart is the inverse commutation matrix followed
by the choice of Pauli coordinates. -/
theorem physical_separation (n : Nat) (enc : Coord c l m t → Label n)
    (faithful : ∀ a b, enc a = enc b → a = b)
    (linear : ∀ a b, enc (add a b) = plus n (enc a) (enc b))
    (j : Fin t) (f : Hash l m t) (w w' : Vec m) (hne : w ≠ w')
    (z y z' y' : Coord c l m t) (hz : allowedP j z) (hy : allowedQ f y)
    (hz' : allowedP j z') (hy' : allowedQ f y') :
    inner n (received n (enc z) (enc (code w)) (enc y))
      (received n (enc z') (enc (code w')) (enc y')) = 0 := by
  apply transport_readout n add enc faithful linear (decode j f)
  rw [exact_readout j f w z y hz hy, exact_readout j f w' z' y' hz' hy']
  exact hne

/-- Even for a nonlinear function, a common prefix of zero can always
be forced. Erase everything except a single m-bit syndrome. -/
def hit (j : Fin t) (w : Vec m) : Coord c l m t :=
  ⟨nilV c, fun _ => nilV l, fun i => if i = j then w else nilV m⟩

def reaches (j : Fin t) (f : Hash l m t) (a b : Coord c l m t) :=
  ∃ z y, allowedP j z ∧ allowedQ f y ∧ add (add z a) y = b

theorem force_hit (j : Fin t) (f : Hash l m t) (a : Coord c l m t) :
    reaches j f a (hit j (decode j f a)) := by
  let y : Coord c l m t := ⟨a.ctl, a.pre, fun i => f i (a.pre i)⟩
  let z : Coord c l m t :=
    ⟨nilV c, fun _ => nilV l,
      fun i => if i = j then nilV m else xorV (y.check i) (a.check i)⟩
  refine ⟨z, y, ⟨rfl, by simp [z]⟩, fun _ => rfl, ?_⟩
  simp only [add, z, hit, nil_left, self, y]
  congr 1
  funext i
  by_cases h : i = j
  · simp [h, decode]
  · simp [h]

/-- A zero-error code supported on Bell words embeds in strings of
n m-bit words. This statement concerns only Bell-word inputs. -/
theorem packing {n : Nat} {M : Type} (j : Fin n → Fin t) (f : Fin n → Hash l m t)
    (send : M → Fin n → Coord c l m t)
    (separate : ∀ x x' : M, ∀ b : Fin n → Coord c l m t,
      (∀ i, reaches (j i) (f i) (send x i) (b i)) →
      (∀ i, reaches (j i) (f i) (send x' i) (b i)) → x = x') :
    Function.Injective (fun x i => decode (j i) (f i) (send x i)) := by
  intro x x' h
  apply separate x x' (fun i => hit (j i) (decode (j i) (f i) (send x i)))
  · exact fun i => force_hit _ _ _
  · intro i
    rw [show decode (j i) (f i) (send x i) = decode (j i) (f i) (send x' i) from congrFun h i]
    exact force_hit _ _ _

end PerfectJoint.Recovery
