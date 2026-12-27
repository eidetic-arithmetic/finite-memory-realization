import Std

/-!
# Binary Pauli matrices and the Bell readout

This module uses the real representatives X^x Z^z. All entries are integers.
A Bell vector is kept without its common factor 1/sqrt(2^n), as an array
of coefficients in the product computational basis. Every sum below is
over all words of the given length. No dimension is fixed in the proofs.
-/
namespace PerfectJoint.Pauli

/-- A word of length n, with the first letter exposed. -/
def Word (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => α × Word α n

abbrev Letter := Bool × Bool
abbrev Label := Word Letter
abbrev Bits := Word Bool
abbrev Mat (α : Type) := α → α → Int

def total : (n : Nat) → (Bits n → Int) → Int
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

theorem total_factor (n : Nat) (c : Int) (f : Bits n → Int) :
    total n (fun x => c * f x) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih, Int.mul_add]

def mul (n : Nat) (A B : Mat (Bits n)) : Mat (Bits n) :=
  fun u v => total n (fun w => A u w * B w v)

def trans {α : Type} (A : Mat α) : Mat α := fun u v => A v u

def scale {α : Type} (c : Int) (A : Mat α) : Mat α := fun u v => c * A u v

def tensor {α : Type} (A : Mat Bool) (B : Mat α) : Mat (Bool × α) :=
  fun u v => A u.1 v.1 * B u.2 v.2

def smallMul (A B : Mat Bool) : Mat Bool := fun u v =>
  A u false * B false v + A u true * B true v

theorem tensor_mul (n : Nat) (A B : Mat Bool) (C D : Mat (Bits n)) :
    mul (n+1) (tensor A C) (tensor B D) =
      tensor (smallMul A B) (mul n C D) := by
  funext u v
  have factor (i : Bool) :
      total n (fun x => (A u.1 i * C u.2 x) * (B i v.1 * D x v.2)) =
        (A u.1 i * B i v.1) * total n (fun x => C u.2 x * D x v.2) := by
    rw [← total_factor]
    congr 1
    funext x
    ac_rfl
  simp only [mul, total, tensor, smallMul, factor, Int.add_mul]

theorem tensor_scale {α : Type} (a b : Int) (A : Mat Bool) (B : Mat α) :
    tensor (scale a A) (scale b B) = scale (a*b) (tensor A B) := by
  funext u v
  simp only [tensor, scale]
  ac_rfl

theorem mul_scale (n : Nat) (a b : Int) (A B : Mat (Bits n)) :
    mul n (scale a A) (scale b B) = scale (a*b) (mul n A B) := by
  funext u v
  simp only [mul, scale]
  rw [← total_factor]
  congr 1
  funext x
  ac_rfl

def oneSite (p : Letter) : Mat Bool := fun u v =>
  if u = (p.1 ^^ v) then (if p.2 && v then -1 else 1) else 0

def merge (p q : Letter) : Letter := (p.1 ^^ q.1, p.2 ^^ q.2)

def sign (p q : Letter) : Int := if p.2 && q.1 then -1 else 1

theorem small_mul (p q : Letter) :
    smallMul (oneSite p) (oneSite q) = scale (sign p q) (oneSite (merge p q)) := by
  funext u v
  have eq : ∀ x z y t a b : Bool,
      smallMul (oneSite (x,z)) (oneSite (y,t)) a b =
        scale (sign (x,z) (y,t)) (oneSite (merge (x,z) (y,t))) a b := by decide
  exact eq p.1 p.2 q.1 q.2 u v

theorem small_trans (p : Letter) :
    trans (oneSite p) = scale (sign p p) (oneSite p) := by
  funext u v
  have eq : ∀ x z a b : Bool, trans (oneSite (x,z)) a b =
      scale (sign (x,z) (x,z)) (oneSite (x,z)) a b := by decide
  exact eq p.1 p.2 u v

def matrix : (n : Nat) → Label n → Mat (Bits n)
  | 0, _ => fun _ _ => 1
  | n+1, p => tensor (oneSite p.1) (matrix n p.2)

def plus : (n : Nat) → Label n → Label n → Label n
  | 0, _, _ => ()
  | n+1, p, q => (merge p.1 q.1, plus n p.2 q.2)

def phase : (n : Nat) → Label n → Label n → Int
  | 0, _, _ => 1
  | n+1, p, q => sign p.1 q.1 * phase n p.2 q.2

theorem phase_sq (n : Nat) (p q : Label n) :
    phase n p q * phase n p q = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : sign p.1 q.1 * sign p.1 q.1 = 1 := by unfold sign; split <;> decide
    simp only [phase]
    calc
      _ = (sign p.1 q.1 * sign p.1 q.1) *
          (phase n p.2 q.2 * phase n p.2 q.2) := by ac_rfl
      _ = 1 := by rw [h, ih]; rfl

theorem matrix_mul (n : Nat) (p q : Label n) :
    mul n (matrix n p) (matrix n q) = scale (phase n p q) (matrix n (plus n p q)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [matrix, plus, phase, tensor_mul, small_mul, ih, tensor_scale]
    rfl

theorem matrix_trans (n : Nat) (p : Label n) :
    trans (matrix n p) = scale (phase n p p) (matrix n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensor (trans (oneSite p.1)) (trans (matrix n p.2)) = _
    rw [small_trans, ih, tensor_scale]
    rfl

def zeroLabel : (n : Nat) → Label n
  | 0 => ()
  | n+1 => ((false,false),zeroLabel n)

theorem plus_comm (n : Nat) (p q : Label n) : plus n p q = plus n q p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [plus, merge, Bool.xor_comm, ih p.2 q.2]
    rfl

theorem plus_zero_iff (n : Nat) (p q : Label n) :
    plus n p q = zeroLabel n ↔ p = q := by
  induction n with
  | zero => exact iff_of_true rfl (Subsingleton.elim (α := Unit) p q)
  | succ n ih =>
    have bit : ∀ x z y t : Bool, merge (x,z) (y,t) = (false,false) ↔
        (x,z) = (y,t) := by decide
    change (merge p.1 q.1, plus n p.2 q.2) = ((false,false),zeroLabel n) ↔
      (p.1,p.2) = (q.1,q.2)
    have hbit : merge p.1 q.1 = (false,false) ↔ p.1 = q.1 :=
      bit p.1.1 p.1.2 q.1.1 q.1.2
    rw [Prod.mk.injEq, ih, hbit]
    exact (Prod.mk.injEq p.1 p.2 q.1 q.2).to_iff.symm

theorem zero_diag (n : Nat) (x : Bits n) : matrix n (zeroLabel n) x x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ i : Bool, oneSite (false,false) i i = 1 := by decide
    change oneSite (false,false) x.1 x.1 * matrix n (zeroLabel n) x.2 x.2 = 1
    rw [h, ih]; rfl

theorem zero_off (n : Nat) (x y : Bits n) (hne : x ≠ y) :
    matrix n (zeroLabel n) x y = 0 := by
  induction n with
  | zero => exact (hne (Subsingleton.elim (α := Unit) x y)).elim
  | succ n ih =>
    change oneSite (false,false) x.1 y.1 * matrix n (zeroLabel n) x.2 y.2 = 0
    by_cases h : x.1 = y.1
    · have hn : x.2 ≠ y.2 := fun e => hne (Prod.ext h e)
      rw [ih x.2 y.2 hn, Int.mul_zero]
    · have h0 : oneSite (false,false) x.1 y.1 = 0 := by
        simp [oneSite, h]
      rw [h0, Int.zero_mul]

theorem scale_scale {α} (a b : Int) (A : Mat α) :
    scale a (scale b A) = scale (a*b) A := by
  funext u v
  exact (Int.mul_assoc a b (A u v)).symm

theorem scale_one {α} (A : Mat α) : scale 1 A = A := by
  funext u v
  exact Int.one_mul _

theorem mul_scale_left (n : Nat) (a : Int) (A B : Mat (Bits n)) :
    mul n (scale a A) B = scale a (mul n A B) := by
  simpa only [scale_one, Int.mul_one] using mul_scale n a 1 A B

/-- Each real Pauli is orthogonal. The right side is the identity by
    zero_diag and zero_off. -/
theorem unitary (n : Nat) (p : Label n) :
    mul n (trans (matrix n p)) (matrix n p) = matrix n (zeroLabel n) := by
  rw [matrix_trans, mul_scale_left, matrix_mul, scale_scale, phase_sq, scale_one,
    (plus_zero_iff n p p).mpr rfl]

theorem commutation (n : Nat) (p q : Label n) :
    mul n (matrix n p) (matrix n q) =
      scale (phase n p q * phase n q p) (mul n (matrix n q) (matrix n p)) := by
  rw [matrix_mul, matrix_mul, scale_scale, Int.mul_assoc, phase_sq,
      Int.mul_one, plus_comm n p q]

def trace (n : Nat) (A : Mat (Bits n)) : Int := total n (fun u => A u u)

def inner (n : Nat) (A B : Mat (Bits n)) : Int := trace n (mul n (trans A) B)

theorem trace_tensor (n : Nat) (a : Mat Bool) (A : Mat (Bits n)) :
    trace (n+1) (tensor a A) = (a false false + a true true) * trace n A := by
  simp only [trace, total, tensor, total_factor, Int.add_mul]

theorem trace_scale (n : Nat) (a : Int) (A : Mat (Bits n)) :
    trace n (scale a A) = a * trace n A :=
  total_factor n a (fun u => A u u)

theorem trace_id (n : Nat) : trace n (matrix n (zeroLabel n)) = (2:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change trace (n+1) (tensor (oneSite (false,false)) (matrix n (zeroLabel n))) = _
    rw [trace_tensor, ih, Int.pow_succ, Int.mul_comm]
    rfl

theorem trace_nontrivial (n : Nat) (p : Label n) (h : p ≠ zeroLabel n) :
    trace n (matrix n p) = 0 := by
  induction n with
  | zero => exact (h (Subsingleton.elim (α := Unit) p (zeroLabel 0))).elim
  | succ n ih =>
    rw [matrix, trace_tensor]
    by_cases ht : p.2 = zeroLabel n
    · have h1 : p.1 ≠ (false,false) := fun e => h (Prod.ext e ht)
      have sm : ∀ x z : Bool, (x,z) ≠ (false,false) →
          oneSite (x,z) false false + oneSite (x,z) true true = 0 := by decide
      rw [sm p.1.1 p.1.2 h1, Int.zero_mul]
    · rw [ih p.2 ht, Int.mul_zero]

theorem bell_norm (n : Nat) (p : Label n) :
    inner n (matrix n p) (matrix n p) = (2:Int)^n := by
  rw [inner, unitary, trace_id]

theorem bell_orthogonal (n : Nat) (p q : Label n) (h : p ≠ q) :
    inner n (matrix n p) (matrix n q) = 0 := by
  have hn : plus n p q ≠ zeroLabel n := fun e => h ((plus_zero_iff n p q).mp e)
  rw [inner, matrix_trans, mul_scale_left, matrix_mul, scale_scale,
      trace_scale, trace_nontrivial n _ hn, Int.mul_zero]

/-- The array of the Bell vector after physical errors z and y, with input
    label a. Transposition on the right comes from the second tensor factor.
    The chosen representatives are real, so entrywise conjugation is trivial. -/
def received (n : Nat) (z a y : Label n) : Mat (Bits n) :=
  mul n (mul n (matrix n z) (matrix n a)) (trans (matrix n y))

/-- Component form of the tensor-product action, independent of the label rule. -/
theorem received_entry (n : Nat) (z a y : Label n) (u v : Bits n) :
    received n z a y u v = total n (fun j => total n (fun i =>
      matrix n z u i * matrix n y v j * matrix n a i j)) := by
  unfold received mul trans
  congr 1
  funext j
  rw [Int.mul_comm, ← total_factor]
  congr 1
  funext i
  ac_rfl

def residual (n : Nat) (z a y : Label n) : Label n := plus n (plus n z a) y

def globalSign (n : Nat) (z a y : Label n) : Int :=
  (phase n z a * phase n y y) * phase n (plus n z a) y

theorem globalSign_sq (n : Nat) (z a y : Label n) :
    globalSign n z a y * globalSign n z a y = 1 := by
  unfold globalSign
  calc
    _ = (phase n z a * phase n z a) * (phase n y y * phase n y y) *
        (phase n (plus n z a) y * phase n (plus n z a) y) := by ac_rfl
    _ = 1 := by rw [phase_sq, phase_sq, phase_sq]; rfl

theorem bell_shift (n : Nat) (z a y : Label n) :
    received n z a y =
      scale (globalSign n z a y) (matrix n (residual n z a y)) := by
  rw [received, matrix_mul, matrix_trans, mul_scale, matrix_mul, scale_scale]
  rfl

theorem inner_scale_left (n : Nat) (c : Int) (A B : Mat (Bits n)) :
    inner n (scale c A) B = c * inner n A B := by
  change trace n (mul n (scale c (trans A)) B) = _
  rw [mul_scale_left, trace_scale]
  rfl

theorem inner_scale_right (n : Nat) (c : Int) (A B : Mat (Bits n)) :
    inner n A (scale c B) = c * inner n A B := by
  have h := mul_scale n 1 c (trans A) B
  rw [scale_one, Int.one_mul] at h
  rw [inner, h, trace_scale]
  rfl

/-- Probability numerator for testing a noisy Bell state against a candidate
    Bell label. Division by the common 2^n squared gives exactly 0 or 1. -/
theorem bell_readout (n : Nat) (z a y test : Label n) [Decidable (residual n z a y = test)] :
    inner n (received n z a y) (matrix n test) ^ 2 =
      if residual n z a y = test then ((2:Int)^n)^2 else 0 := by
  rw [bell_shift, inner_scale_left]
  split
  · next h =>
      have sq (x : Int) : x^2 = x*x := by rw [Int.pow_succ, Int.pow_one]
      rw [← h, bell_norm, sq, sq]
      calc
        _ = globalSign n z a y * globalSign n z a y * ((2:Int)^n * 2^n) := by ac_rfl
        _ = _ := by rw [globalSign_sq, Int.one_mul]
  · next h =>
      rw [bell_orthogonal n _ _ h, Int.mul_zero]
      rfl

/-- Distinct residual labels force orthogonality even for different errors
    on the two codewords. This is the support condition needed for mixtures. -/
theorem disjoint_outputs (n : Nat) (z a y z' a' y' : Label n)
    (h : residual n z a y ≠ residual n z' a' y') :
    inner n (received n z a y) (received n z' a' y') = 0 := by
  rw [bell_shift, bell_shift, inner_scale_left, inner_scale_right,
      bell_orthogonal n _ _ h, Int.mul_zero, Int.mul_zero]


/-- Commutation sign for the binary symplectic pairing. -/
def character (n : Nat) (p a : Label n) : Int := phase n p a * phase n a p

theorem character_sq (n : Nat) (p a : Label n) :
    character n p a * character n p a = 1 := by
  unfold character
  calc
    _ = (phase n p a * phase n p a) * (phase n a p * phase n a p) := by ac_rfl
    _ = 1 := by rw [phase_sq, phase_sq]; rfl

theorem phase_plus (n : Nat) (p q a : Label n) :
    phase n (plus n p q) a = phase n p a * phase n q a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ x z y t u v : Bool,
        sign (merge (x,z) (y,t)) (u,v) = sign (x,z) (u,v) * sign (y,t) (u,v) := by decide
    have h' : sign (merge p.1 q.1) a.1 = sign p.1 a.1 * sign q.1 a.1 :=
      h p.1.1 p.1.2 q.1.1 q.1.2 a.1.1 a.1.2
    change sign (merge p.1 q.1) a.1 * phase n (plus n p.2 q.2) a.2 =
      (sign p.1 a.1 * phase n p.2 a.2) * (sign q.1 a.1 * phase n q.2 a.2)
    rw [h', ih]
    ac_rfl

theorem phase_plus_right (n : Nat) (a p q : Label n) :
    phase n a (plus n p q) = phase n a p * phase n a q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ u v x z y t : Bool,
        sign (u,v) (merge (x,z) (y,t)) = sign (u,v) (x,z) * sign (u,v) (y,t) := by decide
    have h' : sign a.1 (merge p.1 q.1) = sign a.1 p.1 * sign a.1 q.1 :=
      h a.1.1 a.1.2 p.1.1 p.1.2 q.1.1 q.1.2
    change sign a.1 (merge p.1 q.1) * phase n a.2 (plus n p.2 q.2) =
      (sign a.1 p.1 * phase n a.2 p.2) * (sign a.1 q.1 * phase n a.2 q.2)
    rw [h', ih]
    ac_rfl

theorem character_plus (n : Nat) (p q a : Label n) :
    character n (plus n p q) a = character n p a * character n q a := by
  unfold character
  rw [phase_plus, phase_plus_right]
  ac_rfl

theorem character_id (n : Nat) (a : Label n) :
    character n (zeroLabel n) a = 1 := by
  have eq := character_plus n a a a
  rw [(plus_zero_iff n a a).mpr rfl, character_sq] at eq
  exact eq

theorem residual_self (n : Nat) (p a : Label n) : residual n p a p = a := by
  unfold residual
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    have h : ∀ x z y t : Bool, merge (merge (x,z) (y,t)) (x,z) = (y,t) := by decide
    have h' : merge (merge p.1 a.1) p.1 = a.1 := h p.1.1 p.1.2 a.1.1 a.1.2
    change (merge (merge p.1 a.1) p.1, plus n (plus n p.2 a.2) p.2) = (a.1, a.2)
    rw [h', ih]

theorem conjugation (n : Nat) (p a : Label n) :
    received n p a p = scale (character n p a) (matrix n a) := by
  rw [bell_shift, residual_self]
  have eq : globalSign n p a p = character n p a := by
    unfold globalSign character
    rw [phase_plus]
    calc
      _ = phase n p a * phase n a p * (phase n p p * phase n p p) := by ac_rfl
      _ = _ := by rw [phase_sq, Int.mul_one]
  rw [eq]

/-- A binary sum of generators indexed by the supplied word of free bits.
    The generators need not be independent. -/
def noise (n : Nat) : (k : Nat) → Word (Label n) k → Bits k → Label n
  | 0, _, _ => zeroLabel n
  | k+1, g, x =>
      if x.1 then plus n g.1 (noise n k g.2 x.2) else noise n k g.2 x.2

def fixedBy (n : Nat) (a : Label n) : (k : Nat) → Word (Label n) k → Bool
  | 0, _ => true
  | k+1, g => (character n g.1 a == 1) && fixedBy n a k g.2

theorem character_sum (n : Nat) (a : Label n) (k : Nat) (g : Word (Label n) k) :
    total k (fun x => character n (noise n k g x) a) =
      if fixedBy n a k g then (2:Int)^k else 0 := by
  induction k with
  | zero => exact character_id n a
  | succ k ih =>
    change total k (fun x => character n (noise n k g.2 x) a) +
        total k (fun x => character n (plus n g.1 (noise n k g.2 x)) a) =
          if ((character n g.1 a == 1) && fixedBy n a k g.2) then (2:Int)^(k+1) else 0
    simp only [character_plus, total_factor, ih]
    have hs : character n g.1 a = 1 ∨ character n g.1 a = -1 := by
      have hh := character_sq n g.1 a
      have hz : (character n g.1 a - 1) * (character n g.1 a + 1) = 0 := by
        rw [Int.sub_mul, Int.mul_add, hh, Int.mul_one, Int.one_mul]
        omega
      rcases Int.mul_eq_zero.mp hz with h | h
      · left; omega
      · right; omega
    rcases hs with h | h <;> cases ht : fixedBy n a k g.2 <;>
      simp [h, Int.pow_succ] <;> omega

/-- Entrywise Pauli twirl multiplied by 2^k. Every commuting Pauli is fixed
    and every Pauli that anticommutes with a generator is annihilated. -/
theorem twirl (n : Nat) (a : Label n) (k : Nat) (g : Word (Label n) k)
    (u v : Bits n) :
    total k (fun x => received n (noise n k g x) a (noise n k g x) u v) =
      if fixedBy n a k g then (2:Int)^k * matrix n a u v else 0 := by
  simp only [conjugation, scale]
  have h : total k (fun x => character n (noise n k g x) a * matrix n a u v) =
           matrix n a u v * total k (fun x => character n (noise n k g x) a) := by
    rw [← total_factor]
    congr 1
    funext x
    exact Int.mul_comm _ _
  rw [h, character_sum]
  split
  · exact Int.mul_comm _ _
  · exact Int.mul_zero _

/-- Sum over all 4^n binary Pauli labels. -/
def totalLabels : (n : Nat) → (Label n → Int) → Int
  | 0, f => f ()
  | n+1, f =>
      totalLabels n (fun p => f ((false,false),p)) +
      totalLabels n (fun p => f ((false,true),p)) +
      totalLabels n (fun p => f ((true,false),p)) +
      totalLabels n (fun p => f ((true,true),p))

theorem totalLabels_factor (n : Nat) (c : Int) (f : Label n → Int) :
    totalLabels n (fun p => c * f p) = c * totalLabels n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [totalLabels, ih, Int.mul_add]

/-- Resolution of the identity on the entire 2^n by 2^n coefficient array.
    Indices (u,v) and (i,j) are independently arbitrary. The matrices with
    label zero on the right are Kronecker deltas by zero_diag and zero_off. -/
theorem bell_complete (n : Nat) (u v i j : Bits n) :
    totalLabels n (fun p => matrix n p u v * matrix n p i j) =
      (2:Int)^n * (matrix n (zeroLabel n) u i * matrix n (zeroLabel n) v j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have splitTerm (a : Letter) :
        totalLabels n (fun p => matrix (n+1) (a,p) u v * matrix (n+1) (a,p) i j) =
        (oneSite a u.1 v.1 * oneSite a i.1 j.1) *
         ((2:Int)^n * (matrix n (zeroLabel n) u.2 i.2 * matrix n (zeroLabel n) v.2 j.2)) := by
      rw [← ih, ← totalLabels_factor]
      congr 1
      funext p
      change (oneSite a u.1 v.1 * matrix n p u.2 v.2) *
             (oneSite a i.1 j.1 * matrix n p i.2 j.2) = _
      ac_rfl
    have small : ∀ a b c d : Bool,
        oneSite (false,false) a b * oneSite (false,false) c d +
        oneSite (false,true) a b * oneSite (false,true) c d +
        oneSite (true,false) a b * oneSite (true,false) c d +
        oneSite (true,true) a b * oneSite (true,true) c d =
          2 * (oneSite (false,false) a c * oneSite (false,false) b d) := by decide
    rw [totalLabels]
    simp only [splitTerm]
    rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, small, Int.pow_succ]
    change _ = ((2:Int)^n * 2) *
      ((oneSite (false,false) u.1 i.1 * matrix n (zeroLabel n) u.2 i.2) *
       (oneSite (false,false) v.1 j.1 * matrix n (zeroLabel n) v.2 j.2))
    ac_rfl

/-- Transport through any injective linear coordinate choice. A decoder on
    the abstract coordinates that separates two label sums separates their
    actual received vectors. No distributional restriction on errors occurs. -/
theorem transport_readout {D M : Type} (n : Nat) (add : D → D → D)
    (enc : D → Label n) (faithful : ∀ p q, enc p = enc q → p = q)
    (linear : ∀ p q, enc (add p q) = plus n (enc p) (enc q))
    (decode : D → M) (z a y z' a' y' : D)
    (different : decode (add (add z a) y) ≠ decode (add (add z' a') y')) :
    inner n (received n (enc z) (enc a) (enc y))
      (received n (enc z') (enc a') (enc y')) = 0 := by
  apply disjoint_outputs
  intro h
  apply different
  apply congrArg decode
  apply faithful
  simp only [linear]
  exact h

/-! ## The anticommuting control generators

Each site contributes two axes. A real representative for the second axis
is XZ. Its Hermitian representative is iXZ. The scalar factors cancel from
the commutation identity. We prove that identity for the integer arrays.
-/

inductive Axis : Nat → Type
  | first (n : Nat) (b : Bool) : Axis (n+1)
  | later {n : Nat} : Axis n → Axis (n+1)

def axisLabel : {n : Nat} → Axis n → Label n
  | _, .first n b => ((true,b), zeroLabel n)
  | _, .later i => ((false,true), axisLabel i)

theorem character_succ (n : Nat) (a b : Letter) (p q : Label n) :
    character (n+1) (a,p) (b,q) = sign a b * sign b a * character n p q := by
  change (sign a b * phase n p q) * (sign b a * phase n q p) =
      sign a b * sign b a * (phase n p q * phase n q p)
  ac_rfl

theorem character_comm (n : Nat) (p q : Label n) :
    character n p q = character n q p :=
  Int.mul_comm _ _

theorem axes_sign {n : Nat} (i j : Axis n) (hne : i ≠ j) :
    character n (axisLabel i) (axisLabel j) = -1 := by
  induction i with
  | first n b =>
    cases j with
    | first _ c =>
      change character (n+1) ((true,b),zeroLabel n) ((true,c),zeroLabel n) = -1
      rw [character_succ, character_id, Int.mul_one]
      cases b <;> cases c <;> first | exact (hne rfl).elim | rfl
    | later j =>
      change character (n+1) ((true,b),zeroLabel n) ((false,true),axisLabel j) = -1
      rw [character_succ, character_id, Int.mul_one]
      cases b <;> rfl
  | @later n i ih =>
    cases j with
    | first _ b =>
      rw [character_comm]
      change character (n+1) ((true,b),zeroLabel n) ((false,true),axisLabel i) = -1
      rw [character_succ, character_id, Int.mul_one]
      cases b <;> rfl
    | later j =>
      change character (n+1) ((false,true),axisLabel i) ((false,true),axisLabel j) = -1
      have h : i ≠ j := fun e => hne (congrArg Axis.later e)
      rw [character_succ, ih j h]
      rfl

theorem anticommute {n : Nat} (i j : Axis n) (hne : i ≠ j) :
    mul n (matrix n (axisLabel i)) (matrix n (axisLabel j)) =
      scale (-1) (mul n (matrix n (axisLabel j)) (matrix n (axisLabel i))) := by
  rw [commutation]
  change scale (character n (axisLabel i) (axisLabel j)) _ = _
  rw [axes_sign i j hne]

end PerfectJoint.Pauli
