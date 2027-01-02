-- corrects: oeis-a166746
import Mathlib

/-!
OEIS A166746 and A101273 (https://oeis.org/A166746, https://oeis.org/A101273).
We interpret "approximately D^n" as asymptotic proportionality, with a
strictly positive, finite leading constant.
-/

namespace OMA.S_oeis_a166746_c2

abbrev Word := List (Fin 10)
abbrev Valuation := Word → Prop

/-- Binary connectives in order of decreasing binding strength. -/
inductive Connective : Fin 10 → (Prop → Prop → Prop) → Prop where
  | conj : Connective 4 And
  | xorOp : Connective 5 (fun p q => ¬ (p ↔ q))
  | disj : Connective 6 Or
  | imp : Connective 7 (fun p q => p → q)
  | equiv : Connective 8 Iff

/-- A parse with its semantics. The bound is the weakest permitted operator.
Only the left operand admits another operator of equal precedence.
Parentheses reset the bound, even around a single variable. -/
inductive Reads : ℕ → Word → (Valuation → Prop) → Prop where
  | var {b : ℕ} {x : Word} (hne : x ≠ []) (hd : ∀ d ∈ x, d = 1 ∨ d = 2) :
      Reads b x (fun v => v x)
  | neg {b x p} (h : Reads 3 x p) :
      Reads b (3 :: x) (fun v => ¬ p v)
  | group {b x p} (h : Reads 8 x p) :
      Reads b (9 :: (x ++ [0])) p
  | binary {b : ℕ} {d : Fin 10} {f x y p q} (op : Connective d f)
      (hb : d.val ≤ b) (l : Reads d.val x p) (r : Reads (d.val - 1) y q) :
      Reads b (x ++ d :: y) (fun v => f (p v) (q v))

def Taut (x : Word) : Prop := ∃ p, Reads 8 x p ∧ ∀ v, p v

/-- All decimal strings of length at most n. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ ×ˢ words n |>.image (fun z => z.1 :: z.2))

/-- No formula starts with zero and 10^n itself is never a formula.
Counting strings counts codes once, independently of derivations. -/
noncomputable def theorems (n : ℕ) : Finset Word := by
  classical
  exact (words n).filter Taut

noncomputable def a (n : ℕ) : ℕ := (theorems n).card

theorem main : ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / D ^ n) Filter.atTop (nhds C) := by
  sorry

end OMA.S_oeis_a166746_c2
