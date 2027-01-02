-- corrects: oeis-a280738
import Mathlib

/-!
Shared prime factors p(n) of consecutive terms of A280864, https://oeis.org/A280738

Question (B. Selcoe's comment in the entry): "Let {i,j,k} be distinct fixed positive numbers. Conjecture: All
squarefree numbers appear infinitely often, and all terms a(n) = j are immediately preceded and followed infinitely
often by all terms a(n-1) = i and a(n+1) = k. If so, then A280864 is a permutation of the natural numbers."

Partial answer. `main` proves, for S = A280864 and p = A280738:
1. the greedy rule used here to define S (least unused number coprime to p(n) and divisible by q(n)) gives the
   lexicographically earliest sequence of distinct positive numbers in which, for every prime, each run of
   consecutive multiples has length exactly 2;
2. p(n) is squarefree, p(n) p(n+1) is the product of the distinct primes of S(n), and p(n), p(n+1), p(n+2) are
   pairwise coprime, so the second half of the conjecture can only hold for pairwise coprime squarefree i, j, k;
3. if the radical of v (product of its distinct primes) appears infinitely often in p, then v occurs in S;
4. hence the "If so" sentence is true: if all squarefree numbers appear infinitely often in p, then S is a
   permutation of the positive integers;
5. a prime r appears infinitely often in p if and only if all powers r, r^2, r^3, ... occur in S.
Not proved: that any given number does appear infinitely often, so the conjecture itself stays open, and so does its
second half for pairwise coprime triples.
Lean indices start at 0: `S n` is A280864(n+1), `p n` is A280738(n+1).
The parent asked for all triples of distinct squarefree numbers, which item 2 rules out (e.g. 2, 5, 6).
We did not check whether these facts are in the literature.
Credit: @pankajarm
-/

namespace OMA.S_oeis_a280738_c2

/-- Product of the distinct primes shared by `a` and `b`. -/
def shared (a b : ℕ) : ℕ := ∏ r ∈ a.primeFactors ∩ b.primeFactors, r

/-- Product of the distinct primes in `b` but not in `a`. -/
def fresh (a b : ℕ) : ℕ := ∏ r ∈ b.primeFactors \ a.primeFactors, r

/-- Product of the distinct primes of `a`. -/
def rad (a : ℕ) : ℕ := ∏ r ∈ a.primeFactors, r

/-- The list `[S(n), S(n-1), ..., S(1)]` of terms chosen so far gives the next term: the least
positive number not chosen yet that is coprime to `p(n)` and divisible by `q(n)`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ L ∧ m.Coprime (shared (L.getD 1 1) (L.getD 0 1)) ∧
    fresh (L.getD 1 1) (L.getD 0 1) ∣ m}

noncomputable def hist : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (hist n) :: hist n

/-- `S n` is the term A280864(n+1). -/
noncomputable def S (n : ℕ) : ℕ := (hist n).getD 0 1

/-- `p n` is the term A280738(n+1). -/
noncomputable def p : ℕ → ℕ
  | 0 => 1
  | n + 1 => shared (S n) (S (n + 1))

/-- Distinct positive terms; every run of consecutive terms divisible by a given prime has length
exactly two. -/
def Paired (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧ Function.Injective s ∧
  (∀ r : ℕ, r.Prime → r ∣ s 0 → r ∣ s 1) ∧
  (∀ r n : ℕ, r.Prime → r ∣ s (n + 1) → (r ∣ s n ↔ ¬ r ∣ s (n + 2)))

/-- The value `d` appears infinitely often in A280738. -/
def InfOften (d : ℕ) : Prop := ∀ N, ∃ n ≥ N, p n = d

theorem main :
    (Paired S ∧ ∀ t, Paired t → t ≠ S → ∃ n, (∀ i < n, t i = S i) ∧ S n < t n) ∧
    (∀ n, Squarefree (p n) ∧ p n * p (n + 1) = rad (S n) ∧
      (p n).Coprime (p (n + 1)) ∧ (p n).Coprime (p (n + 2))) ∧
    (∀ v, 0 < v → InfOften (rad v) → ∃ n, S n = v) ∧
    ((∀ d, Squarefree d → InfOften d) → Set.BijOn S Set.univ (Set.Ioi 0)) ∧
    (∀ r : ℕ, r.Prime → (InfOften r ↔ ∀ k, 1 ≤ k → ∃ n, S n = r ^ k)) := by sorry

end OMA.S_oeis_a280738_c2
