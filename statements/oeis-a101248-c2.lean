-- corrects: oeis-a101248
import Mathlib

/-!
OEIS A101248. Count fixed-length decimal words in reading order.
The grammar excludes leading zeros, so each word represents a distinct
integer of exactly that length. Interpret approximate power growth as
two-sided bounds up to positive constant factors for all large lengths.
-/
namespace OMA.S_oeis_a101248_c2

abbrev Word := List (Fin 10)
abbrev Valuation := Word → Bool

inductive Connective : ℕ → (Bool → Bool → Bool) → Prop where
  | conj : Connective 4 (fun a b => a && b)
  | xorOp : Connective 5 (fun a b => a != b)
  | disj : Connective 6 (fun a b => a || b)
  | imp : Connective 7 (fun a b => !a || b)
  | equiv : Connective 8 (fun a b => a == b)

/-- The index bounds the weakest unparenthesized operator.
The stricter right operand implements left association. -/
inductive Parses : ℕ → Word → (Valuation → Bool) → Prop where
  | atom {w : Word} (hne : w ≠ []) (hd : ∀ d ∈ w, d = 1 ∨ d = 2) :
      Parses 3 w (fun v => v w)
  | neg {w f} : Parses 3 w f → Parses 3 (3 :: w) (fun v => !f v)
  | parens {w f} : Parses 8 w f → Parses 3 (9 :: (w ++ [0])) f
  | relax {i j w f} : i ≤ j → Parses i w f → Parses j w f
  | binary {i op l r f g} : Connective i op → Parses i l f → Parses (i - 1) r g →
      Parses i (l ++ (Fin.ofNat 10 i :: r)) (fun v => op (f v) (g v))

def contingent (w : Word) : Prop :=
  ∃ f, Parses 8 w f ∧ (∃ v, f v = true) ∧ (∃ v, f v = false)

noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 10 => contingent (List.ofFn w))).card

theorem main :
    ∃ D c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ D ≤ count n ∧ (count n : ℝ) ≤ C * (n : ℝ) ^ D := by sorry

end OMA.S_oeis_a101248_c2
