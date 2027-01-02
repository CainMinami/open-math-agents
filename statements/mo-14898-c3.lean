-- corrects: mo-14898-c2
import Mathlib

/-!
# Relation between complete elliptic integrals of the first and third kind across all sign chambers

Original source: https://mathoverflow.net/questions/14898
Reference: J. Lundqvist, An explicit calculation of the Ronkin function,
Proposition 3.8 and Example 3.9 (arXiv:1306.6249).

The previous edition `mo-14898-c2` corrected the misprinted coefficients of the
2010 MathOverflow post and gave an elementary logarithmic primitive `T`, but
restricted `(a, b, c)` to the single sign chamber `(+, +, +)` defined by
`b + c < 1 + a`, `a + c < 1 + b`, and `a + b < 1 + c`.

This edition extends the identity and its elementary transformation to all
eight sign chambers of `(1 + a - b - c, 1 - a + b - c, 1 - a - b + c)`, i.e.,
all `a, b, c > 0` away from the denominator hyperplanes `a = 1`, `b = 1`,
`a = c`, `b = c` and the contour hyperplanes `M a b c = 1` (equivalently
`b + c = 1 + a`, `a + c = 1 + b`, or `a + b = 1 + c`, where `K(M)` diverges):
1. It establishes the reciprocal-characteristic transformation in Cauchy
   principal value, `PV n m = P 0 m - P (m / n) m` for all `m < 1 < n`.
2. It proves the unified 5-term complete elliptic integral symmetry identity
   for all `a, b, c > 0` with `a ≠ 1`, `b ≠ 1`, `a ≠ c`, `b ≠ c`, and
   `M a b c ≠ 1`, using the squared modulus `M a b c` when `M a b c < 1` and
   the reciprocal squared modulus `1 / M a b c` when `1 < M a b c`, with
   Cauchy principal values when a characteristic exceeds `1`.
3. In every one of the eight sign chambers (both inside and outside the amoeba),
   it gives the exact pole-free incomplete elliptic integral identity for all
   `y : ℝ` in terms of an explicit elementary logarithmic primitive `Tch` built
   from `T` (reused from `mo-14898-c2`), its reciprocal-modulus counterpart
   `Tinv`, and the Klein four-group of chamber symmetries.
-/
namespace OMA.S_mo_14898_c3
noncomputable section
open Real

def F (n m x : ℝ) := 1 / ((1 - n * sin x ^ 2) * √(1 - m * sin x ^ 2))
def I (n m y : ℝ) := ∫ x in (0 : ℝ)..y, F n m x
def P (n m : ℝ) := I n m (π / 2)

/-- Complete elliptic integral of the third kind, given by `P n m` for `n < 1`
and by the Cauchy principal value around `arcsin (1 / √n)` for `1 < n`. -/
def PV (n m : ℝ) : ℝ :=
  if n < 1 then P n m
  else Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε =>
    (∫ x in (0 : ℝ)..(arcsin (1 / √n) - ε), F n m x) +
    (∫ x in (arcsin (1 / √n) + ε)..(π / 2), F n m x)

/-- Pole-free incomplete elliptic integral of the third kind: `I n m y` when
`n < 1`, and the reciprocal-characteristic form `I 0 m y - I (m / n) m y`
when `1 < n`. -/
def Iadj (n m y : ℝ) : ℝ :=
  if n < 1 then I n m y else I 0 m y - I (m / n) m y

def M (a b c : ℝ) :=
  (1 + a + b - c) * (1 + a - b + c) * (1 - a + b + c) * (-1 + a + b + c) / (16 * a * b * c)
def N (a b c : ℝ) := (1 - a + b + c) * (-1 + a + b + c) / (4 * b * c)
def R (a b c : ℝ) := N a b c * (b - c) ^ 2 / (1 - a) ^ 2
def A (a b c : ℝ) := 1 - a + b - c
def B (a b c : ℝ) := (1 + a) * (b + c) * (1 - a + b - c) / ((1 - a) * (b - c))
def C (a b c : ℝ) := 2 * (1 + a + b - c) * (a - b) * c / ((a - c) * (c - b))

def q (a b c : ℝ) := 2 * (a - b) * (a + b + c - 1) / ((1 - a) * (1 - b))
def p (a b c : ℝ) := N a b c * N b a c * (b - c) * (a - c) / ((1 - a) * (1 - b))
def E (a b c : ℝ) :=
  (a + c) * (b + c) * (1 + a - b - c) * (1 - a + b - c) * (1 - a - b + c) ^ 2 /
    (16 * a * b * c ^ 2 * (1 - a) * (1 - b))
def L (a b c : ℝ) := E a b c - 1 - p a b c
def Y (m x : ℝ) := sin x * cos x * √(1 - m * sin x ^ 2)
def W (f g x : ℝ) := 1 + f * sin x ^ 2 + g * (sin x ^ 2) ^ 2
def primitive (m f g t h x : ℝ) :=
  (log (W f g x + h * t * Y m x) - log (W f g x - h * t * Y m x)) / (2 * h)

/-- Elementary primitive for chamber `(+, +, +)` (`M < 1`), reused from `mo-14898-c2`. -/
def T (a b c y : ℝ) :=
  primitive (M a b c) (L a b c) (p a b c) (q a b c)
    (√((1 - a - b + c) ^ 2 / (16 * a * b * c))) y

/-- Reciprocal-modulus elementary primitive for chamber `(-, -, -)` (`1 < M`). -/
def Tinv (a b c y : ℝ) :=
  primitive (1 / M a b c) (L a b c / M a b c) (p a b c / (M a b c) ^ 2) (q a b c)
    (√((1 - a - b + c) ^ 2 / (16 * a * b * c * M a b c))) y

/-- Elementary logarithmic primitive across all eight sign chambers via the
Klein four-group of chamber symmetries. -/
def Tch (a b c y : ℝ) : ℝ :=
  let s1 := 1 + a - b - c
  let s2 := 1 - a + b - c
  let s3 := 1 - a - b + c
  let f := if M a b c < 1 then T else Tinv
  if 0 < s1 * s2 ∧ 0 < s1 * s3 then f a b c y
  else if s1 * s2 < 0 ∧ s1 * s3 < 0 then -a * f (1 / a) (c / a) (b / a) y
  else if s1 * s2 < 0 ∧ s2 * s3 < 0 then -b * f (c / b) (1 / b) (a / b) y
  else c * f (b / c) (a / c) (1 / c) y

theorem main :
    (∀ n m : ℝ, m < 1 → 1 < n →
      Filter.Tendsto
        (fun ε =>
          (∫ x in (0 : ℝ)..(arcsin (1 / √n) - ε), F n m x) +
          (∫ x in (arcsin (1 / √n) + ε)..(π / 2), F n m x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (P 0 m - P (m / n) m))) ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      a ≠ 1 → b ≠ 1 → a ≠ c → b ≠ c → M a b c ≠ 1 →
      let m := if M a b c < 1 then M a b c else 1 / M a b c
      let sc := if M a b c < 1 then 1 else 1 / M a b c
      C a b c * P 0 m + A a b c * PV (sc * N a b c) m
        - A b a c * PV (sc * N b a c) m + B a b c * PV (sc * R a b c) m
        - B b a c * PV (sc * R b a c) m = 0 ∧
      ∀ y : ℝ,
        C a b c * I 0 m y + A a b c * Iadj (sc * N a b c) m y
          - A b a c * Iadj (sc * N b a c) m y + B a b c * Iadj (sc * R a b c) m y
          - B b a c * Iadj (sc * R b a c) m y = Tch a b c y) := by
  sorry

end
end OMA.S_mo_14898_c3
