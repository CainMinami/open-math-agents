-- corrects: mo-402827
import Mathlib

/-!
Next smooth number (MathOverflow 402827).
We count recursive calls and candidates inspected by the minimum scan,
with multiplicity. List processing and arithmetic costs are excluded.
The recursive factor generator branches on exponent zero
versus positive, reducing the budget before descending. The second method
uses binary scaling (normalization): enumerate only odd parts and jump
straight to the first admissible exponent of two. Prime generation and bit
costs are excluded. The two simplex bounds include the lattice boundary
correction and give matching leading terms for fixed B.
-/
namespace OMA.S_mo_402827_c2

def oddPrimes (B : ℕ) := (List.range (B+1)).filter (fun p => decide (2 < p ∧ Nat.Prime p))
def primes (B : ℕ) := 2 :: oddPrimes B

def smooth (B n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ B

def generate : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, n =>
    generate ps n ++
      if 1 < p ∧ p ≤ n then (generate (p :: ps) (n / p)).map (p * ·) else []
termination_by ps n => (n, ps.length)
decreasing_by
  · apply Prod.Lex.right; simp
  · apply Prod.Lex.left
    exact Nat.div_lt_self (by omega) (by omega)

/-- Number of invocations of generate, including the root and leaves. -/
def calls : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, n =>
    1 + calls ps n + if 1 < p ∧ p ≤ n then calls (p :: ps) (n / p) else 0
termination_by ps n => (n, ps.length)
decreasing_by
  · apply Prod.Lex.right; simp
  · apply Prod.Lex.left
    exact Nat.div_lt_self (by omega) (by omega)

def limit (s : ℕ) := 2 ^ (Nat.log 2 s + 1)

def jump (s m : ℕ) := if s < m then m else m * 2 ^ (Nat.log 2 (s / m) + 1)

def full (s B : ℕ) := generate (primes B) (limit s)
def scaled (s B : ℕ) := (generate (oddPrimes B) (limit s)).map (jump s)

def scan (s : ℕ) : List ℕ → ℕ
  | [] => limit s
  | x :: xs => if s < x then min x (scan s xs) else scan s xs

noncomputable def weights (ps : List ℕ) := ps.map (fun p => Real.log (p : ℝ))
noncomputable def denom (ps : List ℕ) : ℝ := ps.length.factorial * (weights ps).prod

def complexity (ps : List ℕ) (n cost : ℕ) : Prop :=
  cost ≤ calls ps n ∧ calls ps n + 1 ≤ (ps.length + 2) * cost ∧
  Real.log (n : ℝ) ^ ps.length ≤ cost * denom ps ∧
  cost * denom ps ≤ (Real.log (n : ℝ) + (weights ps).sum) ^ ps.length

theorem main : ∀ s B : ℕ, 2 ≤ B →
    IsLeast {n | s < n ∧ smooth B n} (scan s (full s B)) ∧
    scan s (scaled s B) = scan s (full s B) ∧
    (scaled s B).length < (full s B).length ∧
    complexity (primes B) (limit s) (full s B).length ∧
    complexity (oddPrimes B) (limit s) (scaled s B).length := by sorry

end OMA.S_mo_402827_c2
