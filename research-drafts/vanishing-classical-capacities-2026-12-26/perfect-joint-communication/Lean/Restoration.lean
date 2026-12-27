import Recovery

/-!
# Which error survives restoration?

Work in primal graph coordinates and the dual displacement chart.
The free dual coordinate axes are the control and all the other target
blocks. A dual axis tests the corresponding primal bit. We show that
their twirl is precisely the Pauli-basis projection onto the retained
graph, and that each actual product of these errors satisfies the
orthogonality test of Recovery. This uses no averaging over messages.
-/
namespace PerfectJoint.Restoration

open PerfectJoint.Pauli PerfectJoint.Recovery
variable {c l m t n k : Nat}

abbrev Chart (c l m t n : Nat) := Coord c l m t → Label n
abbrev Gen (c l m t k : Nat) := Word (Coord c l m t) k

def mapAxes (e : Chart c l m t n) : (k : Nat) → Gen c l m t k → Word (Label n) k
  | 0, _ => ()
  | k+1, g => (e g.1, mapAxes e k g.2)

def ok (j : Fin t) : (k : Nat) → Gen c l m t k → Prop
  | 0, _ => True
  | k+1, g => allowedP j g.1 ∧ ok j k g.2

def origin : Coord c l m t :=
  ⟨nilV c, fun _ => nilV l, fun _ => nilV m⟩

def chooseAxes : (k : Nat) → Gen c l m t k → Bits k → Coord c l m t
  | 0, _, _ => origin
  | k+1, g, x =>
    if x.1 then add g.1 (chooseAxes k g.2 x.2) else chooseAxes k g.2 x.2

theorem allowed (j : Fin t) (g : Gen c l m t k) (h : ok j k g) (x : Bits k) :
    allowedP j (chooseAxes k g x) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [ok] at h
    have hs := ih g.2 h.2 x.2
    rw [chooseAxes]
    split
    · simp [allowedP, add, h.1.1, h.1.2, hs.1, hs.2]
    · exact hs

variable (e : Chart c l m t n)
variable (lin : ∀ a b, e (add a b) = plus n (e a) (e b))

include lin in
theorem coordinate_sum (g : Gen c l m t k) (x : Bits k) :
    noise n k (mapAxes e k g) x = e (chooseAxes k g x) := by
  induction k with
  | zero =>
    have h : add origin origin = (origin : Coord c l m t) := by simp [origin, add]
    have h0 := lin origin origin
    rw [h, (plus_zero_iff n _ _).mpr rfl] at h0
    exact h0.symm
  | succ k ih =>
    simp only [mapAxes, noise, chooseAxes]
    split <;> simp only [lin, ih]

/-- Read the off-graph primal coordinates. The character of each
corresponding dual basis vector is the sign of that coordinate. -/
def duality (a : Label n) : (k : Nat) → Gen c l m t k → Bits k → Prop
  | 0, _, _ => True
  | k+1, g, v =>
    character n (e g.1) a = (if v.1 then -1 else 1) ∧ duality a k g.2 v.2

def onGraph : (k : Nat) → Bits k → Bool
  | 0, _ => true
  | k+1, v => (!v.1) && onGraph k v.2

theorem fixed_graph (a : Label n) (g : Gen c l m t k) (v : Bits k)
    (hd : duality e a k g v) :
    fixedBy n a k (mapAxes e k g) = onGraph k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [duality] at hd
    simp only [fixedBy, mapAxes, onGraph, hd.1, ih g.2 v.2 hd.2]
    cases v.1 <;> rfl

/- Matrix entries before division by the number of free error strings. -/
include lin in
theorem restoration (a : Label n) (g : Gen c l m t k) (v : Bits k)
    (hd : duality e a k g v) (i j : Bits n) :
    total k (fun x => received n (e (chooseAxes k g x)) a (e (chooseAxes k g x)) i j)
      = if onGraph k v then (2:Int)^k * matrix n a i j else 0 := by
  simpa only [coordinate_sum e lin, fixed_graph e a g v hd] using
    twirl n a k (mapAxes e k g) i j

/- The same free axes, this time used for individual noise paths. -/
include lin in
theorem exact_paths (faithful : ∀ a b, e a = e b → a = b)
    (j : Fin t) (f : Hash l m t) (g : Gen c l m t k) (hg : ok j k g)
    (x x' : Bits k) (w w' : Vec m) (hw : w ≠ w')
    (y y' : Coord c l m t) (hy : allowedQ f y) (hy' : allowedQ f y') :
    inner n (received n (noise n k (mapAxes e k g) x) (e (code w)) (e y))
      (received n (noise n k (mapAxes e k g) x') (e (code w')) (e y')) = 0 := by
  rw [coordinate_sum e lin, coordinate_sum e lin]
  exact physical_separation n e faithful lin j f w w' hw _ _ _ _
    (allowed j g hg x) hy (allowed j g hg x') hy'

end PerfectJoint.Restoration
