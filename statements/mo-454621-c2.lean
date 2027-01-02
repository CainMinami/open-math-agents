-- corrects: mo-454621
import Mathlib

/-!
# An integer criterion on the modular word of a continued fraction

Source https://mathoverflow.net/questions/454621

Use the slow regular continued fraction (Stern–Brocot coding). Start with [0,1]
translated by the integer part of x. Its upper and lower endpoints
are the first and second columns, read as fractions. Each letter replaces one
endpoint by the mediant. The two letters are T and T S T, so runs encode
partial quotients in unary. Indeed, for columns (a,c) and (b,d), the errors
a-cx and dx-b start at 1-fract(x) and fract(x). The letter T subtracts
the former from the latter, and T S T does the reverse. This is the
subtractive Euclidean algorithm. At a tie keep the mediant as the lower
endpoint and continue towards it, padding a terminating expansion.

The criterion uses only the sum of the two columns of each prefix product.
One finite system of operations must work uniformly along the entire word.
A product or square equation may have error linear in the denominator, even
though its terms are quadratic in scale. No real coefficients or limits occur
in the test. The characterization is arithmetic and makes no periodicity claim.
-/

namespace OMA.S_mo_454621_c2

open ModularGroup

/-- Real straightedge-and-compass numbers, by closure under field operations
and extraction of real square roots. Subtraction also gives zero and addition. -/
inductive Constructible : ℝ → Prop
  | one : Constructible 1
  | sub {x y} : Constructible x → Constructible y → Constructible (x - y)
  | mul {x y} : Constructible x → Constructible y → Constructible (x * y)
  | inv {x} : Constructible x → x ≠ 0 → Constructible x⁻¹
  | root {x} : Constructible x → 0 ≤ x → Constructible (Real.sqrt x)

abbrev ModMat := Matrix.SpecialLinearGroup (Fin 2) ℤ

def num (m : ModMat) : ℤ := m 0 0 + m 0 1
def den (m : ModMat) : ℤ := m 1 0 + m 1 1

noncomputable def cfPrefix (x : ℝ) : ℕ → ModMat
  | 0 => T ^ (⌊x⌋ : ℤ) * (T * S * T)
  | n + 1 =>
    let m := cfPrefix x n
    if (num m : ℝ) ≤ x * den m then m * T else m * (T * S * T)

abbrev StreamZ := ℕ → ℤ

def LinearError (q a b : StreamZ) : Prop :=
  ∃ C : ℕ, ∀ n, |a n - b n| ≤ (C : ℤ) * q n

/-- A finite derivation with integer streams as witnesses. The lower bound
in the reciprocal rule prevents division by a vanishing normalized input. -/
inductive Generated (q : StreamZ) : StreamZ → Prop
  | copy {a z} : Generated q a → LinearError q (z * q) (a * q) → Generated q z
  | one {z} : LinearError q (z * q) (q * q) → Generated q z
  | sub {a b z} : Generated q a → Generated q b →
      LinearError q (z * q) ((a - b) * q) → Generated q z
  | mul {a b z} : Generated q a → Generated q b →
      LinearError q (z * q) (a * b) → Generated q z
  | inv {a z} : Generated q a → (∃ K N : ℕ, ∀ n ≥ N, q n ≤ (K : ℤ) * |a n|) →
      LinearError q (z * a) (q * q) → Generated q z
  | root {a z} : Generated q a → (∀ n, 0 ≤ z n) →
      LinearError q (z * z) (a * q) → Generated q z

theorem main : ∀ x : ℝ, Constructible x ↔
    Generated (den ∘ cfPrefix x) (num ∘ cfPrefix x) := by sorry

end OMA.S_mo_454621_c2
