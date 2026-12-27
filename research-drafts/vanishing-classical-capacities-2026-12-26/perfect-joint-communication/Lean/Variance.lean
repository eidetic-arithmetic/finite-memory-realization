import Std

/-!
# The separate-memory square estimate

The input operators live in one algebra. In the application, each observable
acts on the common register, while each predictor acts on its own memory.
These supports imply the commutations required here. No commutation between
the observables is imposed: *anticommutation* is the essential assumption.

The proof handles any finite list of distinct indices. It uses positivity
on the single square (1 − F)† (1 − F) in place of invoking a variance theorem.
The final theorem also proves the diagonal scalar comparison. It takes the
attaining basis data as input. The passage to entropy remains in the paper. The order on scalar expectations may be
the usual real order, and expectation on all operators may be taken to be
the real part of the state's trace pairing.
-/

namespace SeparateMemory

variable {O S ι : Type} [Add O] [Mul O] [Neg O] [Zero O] [One O]

/-- Laws used for the operator calculation. Multiplication need not commute. -/
structure OperatorLaws (O : Type) [Add O] [Mul O] [Neg O] [Zero O] [One O] where
  addAssoc : ∀ x y z : O, (x + y) + z = x + (y + z)
  addComm : ∀ x y : O, x + y = y + x
  addZero : ∀ x : O, x + 0 = x
  negAdd : ∀ x : O, -x + x = 0
  mulAssoc : ∀ x y z : O, (x * y) * z = x * (y * z)
  mulAdd : ∀ x y z : O, x * (y + z) = x * y + x * z
  addMul : ∀ x y z : O, (x + y) * z = x * z + y * z
  mulZero : ∀ x : O, x * 0 = 0
  zeroMul : ∀ x : O, 0 * x = 0
  oneMul : ∀ x : O, 1 * x = x
  mulOne : ∀ x : O, x * 1 = x
  negSquare : ∀ x : O, (-x) * (-x) = x * x
  adj : O → O
  adjZero : adj 0 = 0
  adjOne : adj 1 = 1
  adjAdd : ∀ x y, adj (x + y) = adj x + adj y
  adjMul : ∀ x y, adj (x * y) = adj y * adj x
  adjNeg : ∀ x, adj (-x) = -(adj x)

variable [Add S] [Zero S] [One S] [LE S]

/-- Only additive linearity, normalization, positivity and ordered addition
are needed. None of the fields assumes a bound on the test family. -/
structure State (R : OperatorLaws O) (S : Type) [Add S] [Zero S] [One S] [LE S] where
  ev : O → S
  evZero : ev 0 = 0
  evOne : ev 1 = 1
  evAdd : ∀ x y, ev (x + y) = ev x + ev y
  positive : ∀ x, 0 ≤ ev (R.adj x * x)
  zeroAdd : ∀ x : S, 0 + x = x
  leRefl : ∀ x : S, x ≤ x
  leTrans : ∀ {x y z : S}, x ≤ y → y ≤ z → x ≤ z
  addMono : ∀ {u v x y : S}, u ≤ v → x ≤ y → u + x ≤ v + y

/-- A test family with disjoint predictors. Only commutation relations
entailed by those disjoint supports, and self-adjointness, are used. -/
structure Tests (R : OperatorLaws O) (ι : Type) where
  A : ι → O
  H : ι → O
  selfA : ∀ i, R.adj (A i) = A i
  selfH : ∀ i, R.adj (H i) = H i
  involution : ∀ i, A i * A i = 1
  anti : ∀ i j, i ≠ j → A i * A j + A j * A i = 0
  commuteH : ∀ i j, i ≠ j → H i * H j = H j * H i
  commuteAH : ∀ i j, H i * A j = A j * H i

variable {R : OperatorLaws O} (t : Tests R ι)

/-- The summands of the observable F. -/
def term (i : ι) : O := t.A i * t.H i

theorem product (i j : ι) :
    term t i * term t j = (t.A i * t.A j) * (t.H i * t.H j) := by
  unfold term
  rw [R.mulAssoc, ← R.mulAssoc (t.H i), t.commuteAH i j,
    R.mulAssoc (t.A j), R.mulAssoc]

theorem cross_cancel (i j : ι) (hne : i ≠ j) :
    term t i * term t j + term t j * term t i = 0 := by
  rw [product t i j, product t j i, t.commuteH j i (Ne.symm hne),
    ← R.addMul, t.anti i j hne, R.zeroMul]

theorem diagonal (i : ι) :
    term t i * term t i = t.H i * t.H i := by
  rw [product t, t.involution, R.oneMul]

def observable (l : List ι) : O := (l.map (term t)).sum

theorem self_observable (l : List ι) :
    R.adj (observable t l) = observable t l := by
  induction l with
  | nil => exact R.adjZero
  | cons i l ih =>
    change R.adj (term t i + observable t l) = term t i + observable t l
    rw [R.adjAdd, ih]
    unfold term
    rw [R.adjMul, t.selfH, t.selfA, t.commuteAH]

theorem cross_tail (i : ι) (l : List ι) (hi : i ∉ l) :
    term t i * observable t l + observable t l * term t i = 0 := by
  induction l with
  | nil => change term t i * 0 + 0 * term t i = 0
           rw [R.mulZero, R.zeroMul, R.addZero]
  | cons j l ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (.inl h))
    have hl : i ∉ l := fun h => hi (List.mem_cons.mpr (.inr h))
    change term t i * (term t j + observable t l) +
      (term t j + observable t l) * term t i = 0
    rw [R.mulAdd, R.addMul, R.addAssoc, ← R.addAssoc (term t i * observable t l),
        R.addComm (term t i * observable t l), R.addAssoc (term t j * term t i),
        ih hl, R.addZero, cross_cancel t i j hj]

/-- No mixed product survives in the square, at every family size. -/
theorem square (l : List ι) (hl : l.Nodup) :
    observable t l * observable t l = (l.map fun i => t.H i * t.H i).sum := by
  induction l with
  | nil => exact R.zeroMul 0
  | cons i l ih =>
    obtain ⟨hi, htail⟩ := List.nodup_cons.mp hl
    change (term t i + observable t l) * (term t i + observable t l) =
      t.H i * t.H i + (l.map fun j => t.H j * t.H j).sum
    rw [R.addMul, R.mulAdd, R.mulAdd, R.addAssoc,
        ← R.addAssoc (term t i * observable t l), cross_tail t i l hi,
        R.addComm 0, R.addZero, diagonal t i, ih htail]

variable (e : State R S)

/-- A form of the variance argument using just one unscaled square. -/
theorem expectation_le_one (F : O) (self : R.adj F = F) (balance : e.ev (F * F) = e.ev F) :
    e.ev F ≤ 1 := by
  have pos := e.positive (1 + -F)
  rw [R.adjAdd, R.adjOne, R.adjNeg, self] at pos
  have opid : (1 + -F) * (1 + -F) + F = (1 + -F) + F * F := by
    rw [R.addMul, R.oneMul, R.mulAdd, R.mulOne, R.negSquare,
        R.addAssoc, R.addComm (-F) (F * F), R.addAssoc (F * F),
        R.negAdd, R.addZero]
  have evId : e.ev ((1 + -F) * (1 + -F)) + e.ev F = 1 := by
    rw [← e.evAdd, opid, e.evAdd, balance, ← e.evAdd, R.addAssoc,
        R.negAdd, R.addZero, e.evOne]
  have h := e.addMono pos (e.leRefl (e.ev F))
  rw [e.zeroAdd, evId] at h
  exact h

/-- Linearity over any finite list. -/
theorem ev_sum (l : List ι) (f : ι → O) :
    e.ev (l.map f).sum = (l.map fun i => e.ev (f i)).sum := by
  induction l with
  | nil => exact e.evZero
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e.evAdd, ih]

/-- The calibration equations are pointwise identities for the predictors,
not a condition on any cross terms or on the sum over the family. -/
theorem beta_sum_le_one (l : List ι) (hl : l.Nodup)
    (β : ι → S) (mean : ∀ i, e.ev (t.A i * t.H i) = β i)
    (moment : ∀ i, e.ev (t.H i * t.H i) = β i) :
    (l.map β).sum ≤ 1 := by
  have first : e.ev (observable t l) = (l.map β).sum := by
    unfold observable
    rw [ev_sum]
    exact congrArg (fun f : ι → S => (l.map f).sum) (funext mean)
  have second : e.ev (observable t l * observable t l) = (l.map β).sum := by
    rw [square t l hl, ev_sum]
    exact congrArg (fun f : ι → S => (l.map f).sum) (funext moment)
  rw [← first]
  exact expectation_le_one e _ (self_observable t l) (second.trans first.symm)

/-- Apply to loss i = 1 − fidelity i after the separate, scalar comparison. -/
theorem loss_sum_le_one (l : List ι) (hl : l.Nodup)
    (β loss : ι → S) (mean : ∀ i, e.ev (t.A i * t.H i) = β i)
    (moment : ∀ i, e.ev (t.H i * t.H i) = β i)
    (bound : ∀ i, loss i ≤ β i) :
    (l.map loss).sum ≤ 1 := by
  have mono : (l.map loss).sum ≤ (l.map β).sum := by
    clear hl
    induction l with
    | nil => exact e.leRefl 0
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact e.addMono (bound i) ih
  exact e.leTrans mono (beta_sum_le_one t e l hl β mean moment)

/-! ## The diagonal scalar comparison

Each row is a pair of nonnegative square roots of diagonal masses, and a
predictor h satisfying the defining equation of (p − q) / (p + q).
Rows of mass zero can simply be omitted. This avoids any division in the
proof and makes it valid over arbitrary linearly ordered commutative rings.
-/

section Calibration

open Lean.Grind

variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

structure Row (K : Type) [CommRing K] [LE K] [LT K] where
  a : K
  b : K
  h : K
  ha : 0 ≤ a
  hb : 0 ≤ b
  pos : 0 < a^2 + b^2
  calibration : (a^2 + b^2) * h = a^2 - b^2

namespace Row

def mass (x : Row K) := x.a^2 + x.b^2
def overlap (x : Row K) := 2 * x.a * x.b
def signal (x : Row K) := (x.a^2 - x.b^2) * x.h
def moment (x : Row K) := (x.a^2 + x.b^2) * x.h * x.h

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matched (x : Row K) : x.moment = x.signal := by
  unfold signal moment
  rw [x.calibration]

theorem compare (x : Row K) : x.mass - x.overlap ≤ x.signal := by
  obtain ⟨a, b, h, ha, hb, mass, calibrate⟩ := x
  change a^2 + b^2 - 2 * a * b ≤ (a^2 - b^2) * h
  rw [show a^2 + b^2 - 2 * a * b = (a-b)^2 from by grind]
  have h₀ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb)
    (OrderedRing.sq_nonneg (a := a-b))
  have he : (a^2+b^2) * ((a^2-b^2)*h) =
      (a^2+b^2) * (a-b)^2 + 2 * (a*b * (a-b)^2) := by
    calc
      _ = ((a^2+b^2)*h)*(a^2-b^2) := by grind
      _ = _ := by rw [calibrate]; grind
  apply Classical.byContradiction
  intro hf
  have hh := OrderedRing.mul_lt_mul_of_pos_left (show (a^2-b^2)*h < (a-b)^2 by grind) mass
  rw [he] at hh
  grind

theorem total_compare (rows : List (Row K)) :
    (rows.map mass).sum - (rows.map overlap).sum ≤ (rows.map signal).sum := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hh := OrderedAdd.add_le_add (compare x) ih
    grind

end Row

/-- Given the diagonal data in a basis attaining the two-block fidelity,
the sum of the fidelity deficits is at most one. The basis existence and
identification of quantum expectations with diagonal sums are explicit
inputs, as is normalization. Neither the local scalar inequality nor the
global sum bound is assumed. -/
theorem fidelity_deficit (st : State R K) (l : List ι) (hl : l.Nodup)
    (rows : ι → List (Row K)) (fidelity : ι → K)
    (mass : ∀ i, ((rows i).map Row.mass).sum = 1)
    (overlap : ∀ i, ((rows i).map Row.overlap).sum = fidelity i)
    (mean : ∀ i, st.ev (t.A i * t.H i) = ((rows i).map Row.signal).sum)
    (moment : ∀ i, st.ev (t.H i * t.H i) = ((rows i).map Row.moment).sum) :
    (l.map fun i => 1 - fidelity i).sum ≤ 1 := by
  apply loss_sum_le_one t st l hl (fun i => ((rows i).map Row.signal).sum)
    (fun i => 1 - fidelity i) mean
  · intro i
    rw [moment, show @Row.moment K _ _ _ = @Row.signal K _ _ _ from funext Row.matched]
  · intro i
    have h := Row.total_compare (rows i)
    rw [mass, overlap] at h
    exact h

end Calibration

end SeparateMemory
