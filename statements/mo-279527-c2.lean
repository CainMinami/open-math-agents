-- corrects: mo-279527
import Mathlib

/-!
# Four piles with logarithmically many subset weighings

https://mathoverflow.net/questions/279527

At a decision node the query is fixed before its real answer is known.
The predicate P describes the inputs consistent with the answers so far.
The two bounds sandwich the optimal worst-case depth on every dyadic scale.
-/
namespace OMA.S_mo_279527_c2

abbrev Weights (n : ℕ) := Fin n → ℝ
abbrev Piles (n : ℕ) := Fin 4 → Finset (Fin n)

def Partition {n : ℕ} (f : Piles n) : Prop :=
  (∀ i, (f i).Nonempty) ∧ ∀ x, ∃! i, x ∈ f i

noncomputable def mass {n : ℕ} (w : Weights n) (s : Finset (Fin n)) : ℝ :=
  ∑ x ∈ s, w x

def Fair {n : ℕ} (w : Weights n) (f : Piles n) : Prop :=
  ∀ a b, ∃ c ∈ f b, mass w ((f b).erase c) ≤ mass w (f a)

inductive Can {n : ℕ} : ℕ → (Weights n → Prop) → Prop
  | done {q P} (f : Piles n) (part : Partition f) (ok : ∀ w, P w → Fair w f) :
      Can q P
  | ask {q P} (s : Finset (Fin n))
      (next : ∀ r : ℝ, Can q (fun w => P w ∧ mass w s = r)) : Can (q+1) P

def solves (n q : ℕ) := Can q (fun w : Weights n => ∀ i, 0 ≤ w i)

theorem main :
    ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, 2^k ≤ n → n < 2^(k+1) →
      solves n (20 * (k+1)) ∧ ∀ q, solves n q → k ≤ q + 2 := by
  sorry

end OMA.S_mo_279527_c2
