import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Loss from discarding labels

Finite scalar estimates in Appendices D–F. All variables are real so the
bounds apply to expectations without any integrality requirement. The
residual in E.3 may have either sign. Entropic and rank estimates used as
input below are explicit hypotheses.
-/

namespace PerfectJoint.StabLoss
noncomputable section

/-- The costs from a random site cut, with the rank of each leading
minor charged only once (D.2). -/
theorem site_cut {d x r u : ℝ} (hxr : x ≤ 8 * (r-x) + 5*u)
    (hu : u ≤ d-x) (hr : d ≤ r) : d/14 ≤ r-x := by
  linarith

/-- The two estimates obtained using all three counts (D.1, E.3).
Here e is the total excess with the sum of signed cut errors removed.
The parameters are already averaged over first partitions. -/
theorem counts {e x r d c ε p γ δ M B F C z y j : ℝ}
    (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hslack : p ≤ c*(1-γ)/2) (hz : y-z ≤ δ*B)
    (h₁ : z+j-γ*F ≤ C) (h₂ : x+r+F-B-y-j ≤ C)
    (h₃ : x-d+(1-γ)*F/2 ≤ C)
    (h : e ≤ x + p*(F-B) - c*C + ε*(M*d+B)) :
    e ≤ (1-c)*x-c*(r-x)/2+ε*M*d+(c*(1+δ)/2-p+ε)*B ∧
    e ≤ (1-c)*x+c*d+ε*M*d-(p-ε)*B := by
  have h₄ : x+r+(1-γ)*F-(1+δ)*B ≤ 2*C := by
    linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ hc
  have h₆ := mul_le_mul_of_nonneg_left h₃ hc
  have h₇ := mul_le_mul_of_nonneg_right hslack hF
  constructor <;> linarith only [h, h₅, h₆, h₇]

/-- A weight eliminating the price of missing coordinates. The conclusion
also records the exact continuous coefficients used for the sharper E.3. -/
theorem mix {e x r d c ε p δ M B w : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hB : 0 ≤ B)
    (hcost : (1-w)*c*(1+δ)/2 ≤ p-ε)
    (h : e ≤ (1-c)*x-c*(r-x)/2+ε*M*d+(c*(1+δ)/2-p+ε)*B)
    (h' : e ≤ (1-c)*x+c*d+ε*M*d-(p-ε)*B) :
    e ≤ (1-c)*x - (1-w)*c*(r-x)/2 + (w*c+ε*M)*d := by
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw')
  have h₂ := mul_le_mul_of_nonneg_left h' hw
  have h₃ := mul_le_mul_of_nonneg_right hcost hB
  linarith only [h₁, h₂, h₃]

/-- The explicit finite constants in D.1. -/
theorem stabilize {d r x B e : ℝ}
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hcut : d/14 ≤ r-x)
    (h : e ≤ 0.002*d-0.49*(r-x)+0.002*B)
    (h' : e ≤ 1.001*d-0.49*B) : e ≤ -d/64 := by
  have hm : e ≤ 0.99*(0.002*d-0.49*(r-x)+0.002*B) + 0.01*(1.001*d-0.49*B) :=
    by linarith only [h, h']
  linarith only [hm, hd, hcut, hB]

/-- Finite form of the loss after comparing the selected entropy with the
disturbed entropy. Taking c → 1, w, ρ, εM → 0 gives the 1/2 coefficient. -/
theorem relative {e x r d c β w ρ : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hb : 0 ≤ β) (hd : d ≤ r) (hx : x ≤ ρ*r)
    (h : e ≤ (1-c)*x-(1-w)*c*(r-x)/2+(w*c+β)*d) :
    e ≤ -((1-w)*c*(1-ρ)/2-(1-c)*ρ-w*c-β)*r := by
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hc')
  have h₂ := mul_le_mul_of_nonneg_left hx (mul_nonneg (sub_nonneg.mpr hw') hc)
  have h₃ := mul_le_mul_of_nonneg_left hd (add_nonneg (mul_nonneg hw hc) hb)
  linarith only [h, h₁, h₂, h₃]

/-- The smaller-alphabet estimate, with the price of the first marginal
kept separate from the price of the whole joint output (F.1). -/
theorem thin {e y x c θ r ρ : ℝ}
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hx : x ≤ ρ*r)
    (he : e ≤ -c*r) (hy : y ≤ (1-θ)*x+θ*e) :
    y ≤ -(θ*c-(1-θ)*ρ)*r := by
  have h₁ := mul_le_mul_of_nonneg_left he ht
  have h₂ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht')
  linarith only [h₁, h₂, hy]

/-- For an arbitrary number of second uses, the two explicit size
conditions in F.3 absorb both the missing blocks and their codimensions. -/
theorem rectangle {e x r a s k L h b C : ℝ}
    (hh : 1 < h) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (h₁ : s+L*a*(a+1) ≤ k*(h-1)) (h₂ : 10*(a+1) ≤ h-1)
    (hr : r ≤ (s+L*a*(a+1))*b+2*(a+1)*C)
    (hx : (h-1)*x ≤ r) (he : e ≤ x+k*(a-b)-C/5) :
    e ≤ k*a := by
  have h₃ := mul_le_mul_of_nonneg_right h₁ hb
  have h₄ := mul_le_mul_of_nonneg_right h₂ hc
  have hx' : x ≤ k*b+C/5 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
    linarith only [h₃, h₄, hr, hx]
  linarith only [he, hx']

/-- The cost from all nonsaturated companion selections. This is
pointwise, before averaging over the joint choice. -/
theorem companions {a s L b C b' C' r : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hC' : 0 ≤ C')
    (h : r ≤ s*b + L*a + 2*C)
    (hsat : b+b' = 0 → r ≤ 2*C+2*C') (gap : b+b' = 0 ∨ 1 ≤ b+b') :
    r ≤ s*b + L*a*(b+b') + 2*(C+C') := by
  rcases gap with he|he
  · have ht := hsat he
    rw [he]
    linarith only [ht, mul_nonneg hs hb]
  · have ht := mul_le_mul_of_nonneg_left he (mul_nonneg hL ha)
    linarith only [h, ht, hC']

end
end PerfectJoint.StabLoss
