import FiniteMemory.Clocks

/-! Degree-two endpoint control vectors and a uniform bound on their slack. -/

namespace FiniteMemory
noncomputable section

abbrev Slots := Bool → ℝ

def mean (x : Slots) : ℝ := (x false + x true) / 2
def prod (x : Slots) : ℝ := x false * x true
def width (x : Slots) : ℝ := x true - x false

def average (f : ℝ → ℝ → ℝ) (x y : Slots) : ℝ :=
  (f (x false) (y false) + f (x false) (y true) +
   f (x true) (y false) + f (x true) (y true)) / 4

theorem average_bound {F : ℝ → ℝ → ℝ} {x y : Slots} {d : ℝ}
    (h : ∀ i j, d ≤ F (x i) (y j)) : d ≤ average F x y := by
  unfold average
  linarith [h true true,h true false,h false true,h false false]

def mismatch (a b p q : ℝ) : ℝ := (p - (a + b*q))^2

def mismatchCoeff (a b : ℝ) (p q : Slots) : ℝ :=
  prod p + a^2 + b^2*prod q - 2*a*mean p + 2*a*b*mean q - 2*b*mean p*mean q

def clockCoeff (c : ℝ) (x y : Slots) : ℝ :=
  prod x - (1+c)*mean x*mean y + c*prod y

theorem mismatch_average (a b : ℝ) (p q : Slots) :
    mismatchCoeff a b p q =
      average (mismatch a b) p q - ((width p)^2 + b^2 * (width q)^2)/2 := by
  unfold mismatchCoeff average mismatch width mean prod
  ring

theorem clock_average (c : ℝ) (x y : Slots) :
    clockCoeff c x y =
      average (clock c) x y - ((width x)^2 + c*(width y)^2)/2 := by
  unfold clockCoeff average clock width mean prod
  ring

theorem gap_at_endpoint {a b p q p₀ q₀ d ρ : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (h : d ≤ |p₀ - (a + b*q₀)|)
    (hp : |p-p₀| ≤ ρ) (hq : |q-q₀| ≤ ρ) :
    d - 2*ρ ≤ |p - (a + b*q)| := by
  have hq' : |b*(q-q₀)| ≤ ρ := by
    rw [abs_mul,abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb').trans hq
  rw [abs_le] at hp hq'
  rcases le_abs.mp h with h|h
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

theorem exposure_lower_bound {a b c d ρ : ℝ} {x y p q : Slots}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 1/2 ≤ c) (hc' : c ≤ 1)
    (hd : 0 < d) (hr : 0 ≤ ρ) (hr' : ρ ≤ d/8)
    (hx : ∀ i, Dyadic (x i)) (hy : ∀ i, Dyadic (y i))
    (hg : ∀ i j, d - 2*ρ ≤ |p i - (a + b*q j)|)
    (wx : |width x| ≤ ρ) (wy : |width y| ≤ ρ)
    (wp : |width p| ≤ ρ) (wq : |width q| ≤ ρ) :
    17*d^2/32 ≤ mismatchCoeff a b p q + clockCoeff c x y := by
  have h0 : 0 ≤ average (clock c) x y :=
    average_bound fun i j => clock_nonneg hc hc' (hx i) (hy j)
  have h1 : (3*d/4)^2 ≤ average (mismatch a b) p q := by
    apply average_bound
    intro i j
    have ht : 3*d/4 ≤ |p i - (a + b*q j)| := by linarith [hg i j]
    simpa only [mismatch,sq_abs] using pow_le_pow_left₀ (by positivity) ht 2
  have bound {u : Slots} (h : |width u| ≤ ρ) : width u ^ 2 ≤ ρ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have ht : ρ^2 ≤ (d/8)^2 := pow_le_pow_left₀ hr hr' 2
  have ha : c * width y ^ 2 ≤ ρ^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hc').trans (bound wy)
  have hq : b^2 * width q ^ 2 ≤ ρ^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith : b^2 ≤ 1)).trans (bound wq)
  rw [mismatch_average,clock_average]
  linarith [bound wx,bound wp]

theorem exposure_positive {a b c d : ℝ} {x y p q : Slots} (hd : 0 < d)
    (h : 17*d^2/32 ≤ mismatchCoeff a b p q + clockCoeff c x y) :
    0 < mismatchCoeff a b p q + clockCoeff c x y :=
  lt_of_lt_of_le (by positivity) h

theorem affine_slots (a b : ℝ) (x : Slots) :
    mean (fun i => a + b*x i) = a + b*mean x ∧
    prod (fun i => a + b*x i) = a^2 + 2*a*b*mean x + b^2*prod x := by
  unfold mean prod
  constructor <;> ring

end
end FiniteMemory
