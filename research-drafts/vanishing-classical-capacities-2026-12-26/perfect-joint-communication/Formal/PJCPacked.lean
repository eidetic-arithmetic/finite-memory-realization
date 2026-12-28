import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rank certificates by integer products

The degree n digit of a product computes an inner product with a reversed
column, provided the base is large enough. The numerical test uses only
natural numbers. A successful test gives a right inverse over ZMod.
-/

namespace PerfectJoint.Packed
open Finset Matrix
section

def digit (b x i : ℕ) : ℕ := x / b^i % b

theorem expand (b x n : ℕ) :
    ∑ i ∈ range n, digit b x i * b^i = x % b^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ, digit, mul_comm _ (b^n),
      ← Nat.mod_mul_right_div_self]
    conv => lhs; lhs; rw [← Nat.mod_mul_right_mod x (b^n) b]
    exact Nat.mod_add_div _ _

private lemma tail_bound {b y m l : ℕ} (hb : 0 < b)
    (hy : ∀ i < m, digit b y i ≤ l) :
    b * (y % b^m) ≤ m*l*b^m := by
  rw [← expand, mul_sum]
  calc
    _ ≤ ∑ _i ∈ range m, l*b^m := by
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm, ← pow_succ']
      exact Nat.mul_le_mul (hy i (mem_range.mp hi))
        (Nat.pow_le_pow_right hb (mem_range.mp hi))
    _ = _ := by simp [mul_assoc]

theorem dot_product {b x y n k l : ℕ} (hb : 0 < b)
    (safe : (n+1)*(n+1)*k*l < b)
    (hx : ∀ i < n+1, digit b x i ≤ k) (hy : ∀ i < n+1, digit b y i ≤ l) :
    digit b (x*y) n = ∑ i ∈ range (n+1), digit b x i * digit b y (n-i) := by
  let low i := digit b x i * b^i * (y % b^(n-i))
  let high i := digit b x i * (y / b^(n-i))
  have split (i : ℕ) (hi : i ∈ range (n+1)) :
      digit b x i * b^i * y = low i + b^n * high i := by
    have E : b^i * b^(n-i) = b^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    dsimp [low, high]
    conv => lhs; rhs; rw [← Nat.mod_add_div y (b^(n-i))]
    rw [mul_add, ← E]
    ac_rfl
  have small : (∑ i ∈ range (n+1), low i) < b^n := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ range (n+1), k*((n+1)*l)*b^n := by
        apply sum_le_sum
        intro i hi
        have him := mem_range.mp hi
        have t : b * (y % b^(n-i)) ≤ (n+1)*l*b^(n-i) :=
          le_trans (tail_bound hb (fun j hj => hy j (by omega)))
            (by gcongr; omega)
        dsimp [low]
        rw [mul_left_comm]
        refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (hx _ him)) t) ?_
        have E : b^i * b^(n-i) = b^n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← E]
        exact le_of_eq (by ac_rfl)
      _ = (n+1)*(n+1)*k*l*b^n := by
        rw [sum_const, card_range, smul_eq_mul]
        ac_rfl
      _ < _ := (Nat.mul_lt_mul_of_pos_right safe (by positivity))
  have main : (∑ i ∈ range (n+1), digit b x i * digit b y (n-i)) < b := by
    calc
      _ ≤ ∑ _i ∈ range (n+1), k*l := sum_le_sum fun i hi =>
        Nat.mul_le_mul (hx i (mem_range.mp hi)) (hy _ (by omega))
      _ = (n+1)*k*l := by simp [mul_assoc]
      _ ≤ (n+1)*(n+1)*k*l := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
      _ < _ := safe
  have prod : (x % b^(n+1)) * y = (∑ i ∈ range (n+1), low i) +
      b^n * (∑ i ∈ range (n+1), high i) := by
    rw [← expand, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl split
  have cut : digit b (x*y) n = digit b ((x % b^(n+1))*y) n := by
    simp only [digit, ← Nat.mod_mul_right_div_self, pow_succ]
    rw [Nat.mul_mod, Nat.mul_mod (x % _) y, Nat.mod_mod]
  rw [cut, prod, digit, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small, zero_add]
  calc
    _ = (∑ i ∈ range (n+1), digit b x i * digit b y (n-i)) % b := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simp only [high, digit, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_mod]
    _ = _ := Nat.mod_eq_of_lt main


/-- Lists are allowed to omit trailing zero rows. -/
def entry (X : List ℕ) (i : ℕ) : ℕ := X[i]?.getD 0

def bounded (b n k x : ℕ) : Bool :=
  (List.range (n+1)).all fun i => decide (digit b x i ≤ k)

def check (p b r n k l : ℕ) (X Y : List ℕ) : Bool :=
  let idx := List.range r
  idx.all (fun i => bounded b n k (entry X i)) &&
  idx.all (fun j => bounded b n l (entry Y j)) &&
  idx.all (fun i => idx.all (fun j =>
    digit b (entry X i * entry Y j) n % p == (if i = j then 1 else 0)))

def rows (p b r n : ℕ) (X : List ℕ) : Matrix (Fin r) (Fin (n+1)) (ZMod p) :=
  .of fun i j => (digit b (entry X i) j : ZMod p)

def cols (p b r n : ℕ) (Y : List ℕ) : Matrix (Fin (n+1)) (Fin r) (ZMod p) :=
  .of fun i j => (digit b (entry Y j) (n-i.val) : ZMod p)

lemma right_inverse {p b r n k l : ℕ} {X Y : List ℕ}
    (hb : 0 < b) (safe : (n+1)*(n+1)*k*l < b)
    (hc : check p b r n k l X Y = true) :
    rows p b r n X * cols p b r n Y = 1 := by
  simp only [check, bounded, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at hc
  ext i j
  have e := hc.2 i i.isLt j j.isLt
  rw [dot_product hb safe (hc.1.1 i i.isLt) (hc.1.2 j j.isLt)] at e
  have t := congrArg (fun x : ℕ => (x : ZMod p)) e
  rw [ZMod.natCast_mod, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range] at t
  simpa only [Matrix.mul_apply, rows, cols, of_apply, dotProduct,
    Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Matrix.one_apply,
    Fin.ext_iff] using t

theorem independent {p b r n k l : ℕ} {X Y : List ℕ}
    (hb : 0 < b) (safe : (n+1)*(n+1)*k*l < b)
    (hc : check p b r n k l X Y = true) :
    LinearIndependent (ZMod p) (fun i j => rows p b r n X i j) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h : a ᵥ* rows p b r n X = 0 := by
    ext j
    simpa only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using congrFun ha j
  have e := congrArg (fun z => z ᵥ* cols p b r n Y) h
  rw [vecMul_vecMul, right_inverse hb safe hc, vecMul_one, zero_vecMul] at e
  exact congrFun e i


/-- Construct candidates for the reversed columns by ordinary row reduction.
The proof above does not assume anything about this search procedure.
The kernel will check all digits and all products separately. -/
def candidates (p b n : ℕ) (X : List ℕ) : List ℕ := Id.run do
  let m := X.length
  let mut a := Array.ofFn fun i : Fin m =>
    (Array.ofFn fun j : Fin n => digit b X[i] j % p) ++
      (Array.ofFn fun j : Fin m => if i = j then 1 else 0)
  let mut pivots : Array ℕ := #[]
  for j in [:n] do
    let t := pivots.size
    if t == m then break
    let mut u := t
    for i in [t:m] do
      if (a[i]!)[j]! != 0 then
        u := i
        break
    if (a[u]!)[j]! == 0 then continue
    a := a.swapIfInBounds t u
    let inv := ((a[t]!)[j]!)^(p-2) % p
    let r := a[t]!.map fun y => inv*y % p
    a := a.set! t r
    for i in [:m] do
      if i == t then continue
      let mut row := a[i]!
      let c := row[j]!
      if c == 0 then continue
      for k in [j:n+m] do
        row := row.set! k ((row[k]! + (p-c)*r[k]!) % p)
      a := a.set! i row
    pivots := pivots.push j
  let mut out := #[]
  for j in [:m] do
    let mut col := 0
    for i in [:pivots.size] do
      col := col + (a[i]!)[n+j]! * b^(n-1-pivots[i]!)
    out := out.push col
  return out.toList

end
end PerfectJoint.Packed
