-- corrects: arxiv-1805.03186
import Mathlib

/-!
Goodrich, Mbirika and Nielsen, Question 1, https://arxiv.org/abs/1805.03186.
We use the least nonnegative CRT solutions for the two predecessors.
Rows index increasing x and columns increasing y, as in M after Equation (2).
-/
namespace OMA.S_arxiv_1805_03186_c2

abbrev Cell (n : ℕ) := Fin n × Fin n

def grid {n : ℕ} (x y : ℕ) (c : Cell n) : ℕ :=
  Nat.gcd (x + c.1.val) (y + c.2.val)

def Hidden (n x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ ∀ c : Cell n, 1 < grid x y c

/-- Definition 4.6. Allow any source forest and any tie choices.
An empty product gives a 1 in an unfilled cell. -/
def Quasiprime {n : ℕ} (q : Cell n → ℕ) : Prop :=
  ∃ a b : ℕ, Hidden n a b ∧
    let g : Cell n → ℕ := grid a b
    let support := Finset.univ.biUnion fun c => (g c).primeFactors
    let power := fun p : ℕ => Finset.univ.sup fun c => (g c).factorization p
    ∃ place : ℕ → Cell n,
      (∀ p ∈ support, (g (place p)).factorization p = power p) ∧
      ∀ c, q c = ∏ p ∈ support.filter (fun p => place p = c), p ^ power p

def Solves {n : ℕ} (m : Fin n → ℕ) (t : ℕ) : Prop :=
  ∀ i, m i ∣ t + 1 + i.val

theorem main : ∀ n : ℕ, 0 < n → ∀ x y : ℕ, Hidden n x y →
    ∃ q : Cell n → ℕ, Quasiprime q ∧
      IsLeast {t | Solves (fun i => ∏ j, q (i, j)) t} (x - 1) ∧
      IsLeast {t | Solves (fun j => ∏ i, q (i, j)) t} (y - 1) := by sorry

end OMA.S_arxiv_1805_03186_c2
