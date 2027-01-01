-- corrects: oeis-a160487
import Mathlib

/-!
A160487 https://oeis.org/A160487
General formula for GL, coefficientwise in X = z². Index r denotes column
n = r+1 and k denotes m = k+1 in the Lambda triangle. The initial GL
series is arbitrary since the identity is formal in that series.
-/
namespace OMA.S_oeis_a160487_c2

noncomputable section

def oddSq (r : ℕ) : ℚ := (2 * (r : ℚ) + 1)^2
def step (r : ℕ) : ℕ := (2*r+2)*(2*r+1)

def cfn : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | r+1, 0 => 1
  | r+1, k+1 => oddSq r * cfn r k + cfn r (k+1)

/-- LS1[-2,r+1] from the Bernoulli sum. -/
def negRow (r : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (r+1),
    2 * (1 - (2 : ℚ)^(2*j+1)) * (-bernoulli (2*j+2) / (2*(j : ℚ)+2)) *
    (-1 : ℚ)^(j+r) * cfn r (r-j)) / (Nat.factorial (2*r) : ℚ)

def delta (r : ℕ) : ℚ :=
  (-1 : ℚ)^r * negRow r / (4^(r+1) * (2*(r : ℚ)+1))

/-- Integer b(r+1) in the A160490 algorithm, reduced before taking numerator. -/
def b (r : ℕ) : ℕ :=
  (2*r+2) * (delta r).den / Nat.gcd ((2*r+2) * (delta r).den) (4^(r+1))

def p : ℕ → ℕ
  | 0 => 1
  | r+1 => Nat.lcm (p r * step r) (b r)

def h (r : ℕ) : ℚ := (p r : ℚ) / Nat.factorial (2*r)
def zl (r : ℕ) : ℚ := h (r+1) / h r

def first : ℕ → ℚ
  | 0 => 0
  | r+1 => (negRow r - oddSq r * first r) / step r

def lambda : ℕ → ℕ → ℚ
  | 0, _ => 0
  | r+1, 0 => (p (r+1) : ℚ) * first (r+1)
  | r+1, k+1 => zl r * (lambda r k - oddSq r * lambda r (k+1))

/-- Coefficients of the product of the first r factors X - (2j+1)²
times the initial series. -/
def central (g : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, k => g k
  | r+1, 0 => -oddSq r * central g r 0
  | r+1, k+1 => central g r k - oddSq r * central g r (k+1)

def gl (g : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, k => g k
  | r+1, 0 => (negRow r - oddSq r * gl g r 0) / step r
  | r+1, k+1 => (gl g r k - oddSq r * gl g r (k+1)) / step r

theorem main : ∀ (g : ℕ → ℚ) (r k : ℕ),
    gl g r k = (h r * central g r k + lambda r k) / (p r : ℚ) := by sorry

end
end OMA.S_oeis_a160487_c2
