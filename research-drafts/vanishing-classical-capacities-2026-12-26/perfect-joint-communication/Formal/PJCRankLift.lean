import PJCNormalization

/-!
# The four full ranks over characteristic zero

A modular right inverse need not lift to an integer right inverse.
Its arbitrary integer lift gives a nonzero determinant after composition.
-/

namespace PerfectJoint.Normalization
open Matrix Finset Packed
section

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem lift {r c : ℕ} {F : Type} [Field F] [CharZero F]
    {p : ℕ} [NeZero p] [Nontrivial (ZMod p)] {A : Matrix (Fin r) (Fin c) ℤ}
    {B : Matrix (Fin c) (Fin r) (ZMod p)}
    (h : A.map (Int.castRingHom (ZMod p)) * B = 1) :
    LinearIndependent F (fun i j => (A i j : F)) := by
  let L : Matrix (Fin c) (Fin r) ℤ := of (fun i j => (B i j).val)
  let f := Int.castRingHom (ZMod p)
  have ll : L.map f = B := by
    ext i j
    simp [L, f, ZMod.natCast_val]
  have nz : (A*L).det ≠ 0 := by
    have e : f (A*L).det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, ll, show A.map f * B = 1 from h,
        Matrix.det_one]
    intro z
    rw [z, map_zero] at e
    exact zero_ne_one e
  let g := Int.castRingHom F
  have unit : IsUnit ((A.map g * L.map g).det) := by
    rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr nz)
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hA : a ᵥ* A.map g = 0 := by
    ext j
    simpa only [g, Int.coe_castRingHom, Matrix.map_apply, vecMul, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun ha j
  have hB := congrArg (fun v => v ᵥ* L.map g ᵥ* (A.map g * L.map g)⁻¹) hA
  change (a ᵥ* A.map g) ᵥ* L.map g ᵥ* (A.map g * L.map g)⁻¹ = _ at hB
  rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit,
    vecMul_one, zero_vecMul, zero_vecMul] at hB
  exact congrFun hB i

def redact (u : ℤ) : ℕ := (u % 101).toNat

def pack (v : Vector) := Window.encode Window.base (v.map redact)

lemma reduce (v : Vector) (j : ℕ) :
    (digit Window.base (pack v) j : ZMod 101) = (atIndex v j : ZMod 101) := by
  have hr (x : ℤ) : redact x < Window.base := by
    unfold Window.base redact
    omega
  have hp : 0 < Window.base := by decide
  induction v generalizing j with
  | nil => simp [atIndex, digit, pack, Window.encode]
  | cons x xs ih =>
    have e : pack (x::xs) = redact x + Window.base * pack xs := rfl
    rw [e]
    cases j with
    | zero =>
      rw [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr x)]
      change (redact x : ZMod 101) = (x : ZMod 101)
      rw [← Int.cast_natCast, redact, Int.toNat_of_nonneg (by omega)]
      exact ZMod.intCast_mod x 101
    | succ j =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hr x), zero_add]
      exact ih j

def asMatrix (r c : ℕ) (u : Table) : Matrix (Fin r) (Fin c) ℤ :=
  of (fun i j => atIndex (u[i.val]?.getD []) j)

theorem rows_eq (r n : ℕ) (u : Table) :
    (asMatrix r (n+1) u).map (Int.castRingHom (ZMod 101)) =
    rows 101 Window.base r n (u.map pack) := by
  ext i j
  simp only [asMatrix, Matrix.map_apply, of_apply, Int.coe_castRingHom, rows,
    Packed.entry, List.getElem?_map]
  cases u[i.val]? with
  | some v => exact (reduce v j).symm
  | none => exact (reduce [] j).symm

local instance : Fact (1 < (101 : ℕ)) := ⟨by decide⟩


private def X11 : List ℕ := eval% (products U U).map pack
private def Y11 : List ℕ := eval% candidates 101 Window.base 9 X11
private theorem eq11 : (products U U).map pack = X11 := by decide +kernel

theorem independent11 {F : Type} [Field F] [CharZero F] :
    LinearIndependent F (fun i j => (asMatrix 7 9 (products U U) i j : F)) := by
  apply lift (B := cols 101 Window.base 7 8 Y11)
  rw [rows_eq 7 8, eq11]
  apply right_inverse (k := 100) (l := 100) (by decide) (by decide)
  decide +kernel

private def X13 : List ℕ := eval% (products U V).map pack
private def Y13 : List ℕ := eval% candidates 101 Window.base 24 X13
private theorem eq13 : (products U V).map pack = X13 := by decide +kernel

theorem independent13 {F : Type} [Field F] [CharZero F] :
    LinearIndependent F (fun i j => (asMatrix 21 24 (products U V) i j : F)) := by
  apply lift (B := cols 101 Window.base 21 23 Y13)
  rw [rows_eq 21 23, eq13]
  apply right_inverse (k := 100) (l := 100) (by decide) (by decide)
  decide +kernel

private def X31 : List ℕ := eval% (products V U).map pack
private def Y31 : List ℕ := eval% candidates 101 Window.base 24 X31
private theorem eq31 : (products V U).map pack = X31 := by decide +kernel

theorem independent31 {F : Type} [Field F] [CharZero F] :
    LinearIndependent F (fun i j => (asMatrix 21 24 (products V U) i j : F)) := by
  apply lift (B := cols 101 Window.base 21 23 Y31)
  rw [rows_eq 21 23, eq31]
  apply right_inverse (k := 100) (l := 100) (by decide) (by decide)
  decide +kernel

private def X33 : List ℕ := eval% (products V V).map pack
private def Y33 : List ℕ := eval% candidates 101 Window.base 64 X33
private theorem eq33 : (products V V).map pack = X33 := by decide +kernel

theorem independent33 {F : Type} [Field F] [CharZero F] :
    LinearIndependent F (fun i j => (asMatrix 63 64 (products V V) i j : F)) := by
  apply lift (B := cols 101 Window.base 63 63 Y33)
  rw [rows_eq 63 63, eq33]
  apply right_inverse (k := 100) (l := 100) (by decide) (by decide)
  decide +kernel

end
end PerfectJoint.Normalization
