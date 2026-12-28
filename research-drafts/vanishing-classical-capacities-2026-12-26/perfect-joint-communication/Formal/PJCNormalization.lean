import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Eval
import PJCWindow

/-!
# Positive blocks for a single fixed helper

The two integer arrays use the transposed presentation of the paper.
All entries of a solution use one common positive denominator.
-/

namespace PerfectJoint.Normalization
open Matrix Finset Packed
section

set_option maxHeartbeats 2400000
set_option maxRecDepth 40000

abbrev Table := List (List ℤ)
abbrev Vector := List ℤ

def atIndex (v : Vector) (i : ℕ) : ℤ := v[i]?.getD 0

def matrix (n : ℕ) (a : Vector) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => (atIndex a (i.val*n+j.val) : ℝ)

/-- The numerator is symmetric and closer than d to the scalar matrix d I,
measured by the maximum absolute row sum. -/
def test (n : ℕ) (a : Vector) (d : ℤ) : Bool :=
  let m := fun i j => atIndex a (i*n+j)
  let s := List.range n
  decide (0 < d) && s.all (fun i =>
    s.all (fun j => m i j == m j i) &&
    decide ((s.map fun j => |m i j - (if i = j then d else 0)|).sum < d))

theorem dominance {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (sym : ∀ i j, M i j = M j i)
    (d : ℝ) (close : ∀ i, ∑ j, |M i j - (if i = j then d else 0)| < d) :
    M.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext (fun i j => by simpa using sym j i), ?_⟩
  intro x hx
  let R (i j : n) := M i j - (if i = j then d else 0)
  let q (i j : n) := |R i j| * x i ^ 2
  have rem (i j : n) : -(q i j + q j i) ≤ 2 * (x i * (R i j * x j)) := by
    have sy : R j i = R i j := by simp only [R, sym j i, eq_comm (a := j)]
    dsimp [q]
    rw [sy]
    rcases le_total 0 (R i j) with h | h
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg h (sq_nonneg (x i + x j))]
    · rw [abs_of_nonpos h]
      nlinarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x i - x j))]
  have twice : -(∑ i, ∑ j, q i j) ≤ ∑ i, ∑ j, x i * (R i j * x j) := by
    have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => rem i j))
    have flip : ∑ i, ∑ j, q j i = ∑ i, ∑ j, q i j := sum_comm
    simp only [sum_neg_distrib, sum_add_distrib, ← mul_sum, flip] at h
    simp only [← mul_sum]
    linarith only [h]
  have strict : (∑ i, ∑ j, q i j) < ∑ i, d * x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    apply sum_lt_sum
    · intro k _
      simp only [q, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (close k).le (sq_nonneg _)
    · refine ⟨i, mem_univ _, ?_⟩
      simp only [q, ← sum_mul]
      exact mul_lt_mul_of_pos_right (close i) (sq_pos_of_ne_zero hi)
  have split : star x ⬝ᵥ M *ᵥ x =
      (∑ i, ∑ j, x i * (R i j * x j)) + ∑ i, d * x i ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [R, mul_sub, sum_sub_distrib, mul_sum, sq, mul_comm, mul_left_comm]
  rw [split]
  linarith only [strict, twice]

theorem positive {n : ℕ} {a : Vector} {d : ℤ} (h : test n a d = true) :
    (matrix n a).PosDef := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  refine dominance ?_ d ?_
  · intro i j
    simp only [matrix, of_apply]
    rw [(h.2 i i.isLt).1 j j.isLt]
  intro i
  have e := (h.2 i i.isLt).2
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range] at e
  have t := Int.cast_lt (R := ℝ) |>.mpr e
  simpa only [matrix, of_apply, Fin.ext_iff, Int.cast_sum, Int.cast_abs, Int.cast_sub,
    Int.cast_ite, Int.cast_zero] using t


def S : List Table := [
  [[1,0,0,0], [0,1,0,0], [0,0,1,0], [0,0,0,1]],
  [[8,-2,3,-4], [-2,4,-3,-1], [3,-3,8,-4], [-4,-1,-4,-4]],
  [[8,-2,2,3], [-2,-6,0,-1], [2,0,6,-5], [3,-1,-5,-2]],
  [[2,-6,-3,0], [-6,2,5,-3], [-3,5,-6,1], [0,-3,1,-6]],
  [[6,-4,-4,2], [-4,8,-1,2], [-4,-1,-8,-1], [2,2,-1,-8]],
  [[0,-2,1,2], [2,0,6,-1], [-1,-6,0,6], [-2,1,-6,0]],
  [[0,4,-2,3], [-4,0,-1,3], [2,1,0,-1], [-3,-3,1,0]]]

def U : List Table := [
  [[-17,-59,-39], [44,69,-51], [3,21,127], [61,-68,20]]]

def V : List Table := [
  [[-14,5,-91,-3,-49,-7,5,30], [14,-17,53,-32,3,57,-3,31], [-7,4,-38,-10,-11,-13,32,28], [8,93,46,-47,-50,-15,17,-4]],
  [[-12,-16,-30,-61,9,63,33,-50], [-63,-1,8,-58,0,-30,7,15], [13,18,20,-4,3,8,70,56], [16,2,-30,-20,54,7,-40,60]],
  [[17,7,16,-31,11,-47,-36,-14], [-10,-78,16,8,-69,-3,-2,4], [-44,14,4,92,51,-15,41,-1], [39,13,-31,-7,23,-53,21,-39]]]

def dot (u v : Vector) : ℤ := (List.zipWith (· * ·) u v).sum

def columns (X : Table) : Table :=
  (List.range (X.headD []).length).map fun i => X.map (fun row => atIndex row i)

/-- Integer coefficients of W before division by 10000. -/
def products (X Y : List Table) : Table :=
  X.flatMap fun x => Y.flatMap fun y => S.map fun z =>
    (columns x).flatMap fun u =>
      (columns y).map fun v => dot u (z.map (fun a => dot a v))

def traces (X : List Table) : Vector :=
  X.zipIdx.flatMap fun x => X.zipIdx.flatMap fun y =>
    S.map fun z =>
      if x.2 = y.2 then 10000 * (z.zipIdx.map (fun p => atIndex p.1 p.2)).sum
      else 0

/-- Candidate for the numerator and denominator of a normalization.
Use fraction-free elimination on W Wᵀ with augmented column b.
Only the resulting values enter the proofs. -/
def construct (W : Table) (v : Vector) : Vector × ℤ := Id.run do
  let mut G := ((W.zip v).map fun (u,b) =>
    ((W.map (fun w => dot u w)) ++ [b]).toArray).toArray
  let n := W.length
  let mut d : ℤ := 1
  for k in [:n] do
    let t := G[k]!
    let a := t[k]!
    for i in [:n] do
      if k == i then continue
      let mut r := G[i]!
      let b := r[k]!
      for j in [:n+1] do
        r := r.set! j ((a * r[j]! - b * t[j]!) / d)
      G := G.set! i r
    d := a
  let c := G.toList.map (fun r => r[n]!)
  return ((columns W).map (fun z => dot z c), d)

/-- These equalities give all equations including the off-diagonal ones. -/
def solution (X : List Table) (K : Vector × ℤ) : Prop :=
  0 < K.2 ∧ (products X X).map (fun r => dot r K.1) = (traces X).map (K.2 * ·)

private def EU : Table := eval% products U U
private def EV : Table := eval% products V V
private theorem eqU : products U U = EU := by decide +kernel
private theorem eqV : products V V = EV := by decide +kernel

def K₁ : Vector × ℤ := eval% construct EU (traces U)
def K₃ : Vector × ℤ := eval% construct EV (traces V)

theorem solved₁ : solution U K₁ := by
  unfold solution
  rw [eqU]
  decide +kernel

theorem solved₃ : solution V K₃ := by
  unfold solution
  rw [eqV]
  decide +kernel

theorem pd₁ : (matrix 3 K₁.1).PosDef :=
  positive (d := K₁.2) (by decide +kernel)

theorem pd₃ : (matrix 8 K₃.1).PosDef :=
  positive (d := K₃.2) (by decide +kernel)

end
end PerfectJoint.Normalization
