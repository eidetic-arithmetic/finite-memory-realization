import PJCPacked
import Mathlib.Tactic.Eval

/-!
# Polynomial windows, Appendix G

Entries in a row are encoded in base 2^48, with x the fast coordinate.
All seven lists are computed from the displayed kernel basis and the
same sequence as in the paper. Evaluation only proposes numerals.
Both the computed rows and their right inverses are checked in the kernel.
-/

namespace PerfectJoint.Window
open Packed
section

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

abbrev Table := List (List ℕ)

def base : ℕ := 2^48

def encode (b : ℕ) (x : List ℕ) : ℕ :=
  x.foldr (fun t z => t + b*z) 0

def dot (x y : List ℕ) : ℕ := (List.zipWith (· * ·) x y).sum

def prod (x : List ℕ) (A : Table) (y : List ℕ) : ℕ :=
  dot x (A.map fun row => dot row y)

def sequence (start h w : ℕ) : Table :=
  (List.range h).map fun i => (List.range w).map fun j =>
    48271^(1+start+i*w+j) % 2147483647 % 13

def A := sequence 0 4 5
def B := sequence 20 4 5

def S : List Table := [
  [[1,12,8,10], [0,7,0,8], [6,1,0,0], [0,0,0,0]],
  [[0,10,0,0], [1,1,3,1], [2,0,1,0], [0,0,0,0]],
  [[9,9,3,0], [12,6,8,9], [7,0,0,1], [0,0,0,0]],
  [[6,7,3,4], [0,9,3,6], [6,0,0,0], [1,0,0,0]],
  [[10,0,4,12], [4,8,11,3], [8,0,0,0], [0,1,0,0]],
  [[7,3,3,9], [0,1,11,5], [4,0,0,0], [0,0,1,0]],
  [[7,6,9,7], [6,6,11,5], [8,0,0,0], [0,0,0,1]]]

/-- A coefficient list for every product a_u(t)b_v(t), one per row. -/
def kernelMap := (A.map (encode base)).flatMap fun a =>
  (B.map (encode base)).map (a * ·)

def nine := (List.range 9).map fun i => encode base
  (kernelMap.map fun v => digit base v i)

private def X9 : List ℕ := eval% nine
private def Y9 : List ℕ := eval% candidates 13 base 16 X9
private theorem exact9 : nine = X9 := by decide +kernel

theorem rank9 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 9 15 nine i j) := by
  rw [exact9]
  apply independent (Y := Y9) (k := 720) (l := 12) (by decide) (by decide)
  decide +kernel

def diag := S.map fun z => prod (A.map (encode base)) z (B.map (encode base))

theorem diagonal_vanish :
    diag.all (fun v => (List.range 9).all (fun i => digit base v i % 13 == 0)) = true := by
  decide +kernel

def width (r : ℕ) : ℕ := (8*r+2)/3

def first (r : ℕ) : ℕ := if r = 2 then 40 else if r = 3 then 52 else 82

/-- fᵢ(x) and gⱼ(y), respectively. -/
def factors (r : ℕ) (left : Bool) : Table :=
  let n := width r - 3
  sequence (first r + if left then 0 else r*n) r n

/-- Coefficient lists for fᵢ(x) a(x)ᵀ Sₗ b(y) gⱼ(y).
Here y = x^(width r+1). This uses the rows before division by x-y. -/
def rect (r s : ℕ) : List ℕ :=
  let Y := base^(width r + 1)
  let L := (factors r true).map (encode base)
  let R := (factors s false).map (encode Y)
  let M := S.map fun z => prod (A.map (encode base)) z (B.map (encode Y))
  L.flatMap fun u => R.flatMap fun v => M.map fun z => u * v * z


private def X22 : List ℕ := eval% rect 2 2
private def Y22 : List ℕ := eval% candidates 13 base 49 X22
private theorem exact22 : rect 2 2 = X22 := by decide +kernel

theorem rank22 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 28 48 (rect 2 2) i j) := by
  rw [exact22]
  apply independent (Y := Y22) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

private def X23 : List ℕ := eval% rect 2 3
private def Y23 : List ℕ := eval% candidates 13 base 63 X23
private theorem exact23 : rect 2 3 = X23 := by decide +kernel

theorem rank23 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 42 62 (rect 2 3) i j) := by
  rw [exact23]
  apply independent (Y := Y23) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

private def X32 : List ℕ := eval% rect 3 2
private def Y32 : List ℕ := eval% candidates 13 base 63 X32
private theorem exact32 : rect 3 2 = X32 := by decide +kernel

theorem rank32 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 42 62 (rect 3 2) i j) := by
  rw [exact32]
  apply independent (Y := Y32) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

private def X33 : List ℕ := eval% rect 3 3
private def Y33 : List ℕ := eval% candidates 13 base 81 X33
private theorem exact33 : rect 3 3 = X33 := by decide +kernel

theorem rank33 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 63 80 (rect 3 3) i j) := by
  rw [exact33]
  apply independent (Y := Y33) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

private def X34 : List ℕ := eval% rect 3 4
private def Y34 : List ℕ := eval% candidates 13 base 108 X34
private theorem exact34 : rect 3 4 = X34 := by decide +kernel

theorem rank34 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 84 107 (rect 3 4) i j) := by
  rw [exact34]
  apply independent (Y := Y34) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

private def X43 : List ℕ := eval% rect 4 3
private def Y43 : List ℕ := eval% candidates 13 base 108 X43
private theorem exact43 : rect 4 3 = X43 := by decide +kernel

theorem rank43 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 84 107 (rect 4 3) i j) := by
  rw [exact43]
  apply independent (Y := Y43) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

private def X44 : List ℕ := eval% rect 4 4
private def Y44 : List ℕ := eval% candidates 13 base 144 X44
private theorem exact44 : rect 4 4 = X44 := by decide +kernel

theorem rank44 :
    LinearIndependent (ZMod 13) (fun i j => rows 13 base 112 143 (rect 4 4) i j) := by
  rw [exact44]
  apply independent (Y := Y44) (k := 100000000) (l := 12)
    (by decide) (by decide)
  decide +kernel

end
end PerfectJoint.Window
