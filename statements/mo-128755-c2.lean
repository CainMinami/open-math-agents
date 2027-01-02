-- corrects: mo-128755
import Mathlib

/-!
Expected minimum Hamming distance with overlaps (MathOverflow 128755).
https://mathoverflow.net/questions/128755

Write the positive number of windows as k+1. The independent uniform
pattern, first window and remaining k bits give exactly the product law
of the pattern and the relevant text prefix. Sliding discards the oldest
bit and appends one fresh bit, including when the window is empty.

For each pattern the integer transfer matrix has (n+1) * 2^n states,
independent of k. Binary powering takes O(log(k+1)) matrix multiplications
in the arithmetic model, avoiding enumeration of the 2^k continuations.
-/

namespace OMA.S_mo_128755_c2

abbrev Word (n : ℕ) := Fin n → Bool

def distance {n : ℕ} (a w : Word n) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => a i ≠ w i).card, Nat.lt_succ_of_le (by
    simpa using (Finset.card_filter_le Finset.univ (fun i => a i ≠ w i)))⟩

def slide {n : ℕ} (w : Word n) (b : Bool) : Word n :=
  fun i => if h : i.val + 1 < n then w ⟨i.val + 1, h⟩ else b

/-- Minimum over the current window and every successive shift. -/
def minimumDistance {n : ℕ} (a w : Word n) : List Bool → ℕ
  | [] => (distance a w).val
  | b :: bs => min (distance a w).val (minimumDistance a (slide w b) bs)

def expectation (n k : ℕ) : ℚ :=
  (∑ a : Word n, ∑ w : Word n, ∑ u : Word k,
    (minimumDistance a w (List.ofFn u) : ℚ)) / 2^(n+n+k)

abbrev State (n : ℕ) := Word n × Fin (n+1)

def advance {n : ℕ} (a : Word n) (s : State n) (b : Bool) : State n :=
  let v := slide s.1 b
  (v, min s.2 (distance a v))

def transfer {n : ℕ} (a : Word n) : Matrix (State n) (State n) ℕ :=
  Matrix.of fun s t => ∑ b : Bool, if advance a s b = t then 1 else 0

def formula (n k : ℕ) : ℚ :=
  ((∑ a : Word n, ∑ w : Word n, ∑ t : State n,
    (transfer a ^ k) (w, distance a w) t * t.2.val : ℕ) : ℚ) / 2^(n+n+k)

theorem main : ∀ n k : ℕ, expectation n k = formula n k := by sorry

end OMA.S_mo_128755_c2
