import OMAReductions.R_oeis_a375281_R2_H2_R1

/-!
At a prime factor's first appearance, all smaller primes have
already appeared as factors. Moreover the new term is the product
of the primes missing from the preceding support, with at most
one additional factor in case of equal cardinalities.

It thus suffices to find cheaper unused neighbors at a specific
stage. Namely, when a prime p is still unused as a term, a larger
prime q has appeared as a factor, and r is the least prime that
has never appeared as a factor. H2 is a sufficient condition on the prefix
alone. It does not require examining future terms near p.
-/
namespace OMA.R_oeis_a375281_R2_H2_R1_H1_R1
open OMA.S_oeis_a375281 OMA.R_oeis_a375281_R2 Nat Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n r : ℕ, r ∈ (a (n+1)).primeFactors →
    (∀ i ≤ n, r ∉ (a i).primeFactors) →
    (∀ t : ℕ, t ∈ primesBelow r ↔ ∃ i ≤ n, t ∈ (a i).primeFactors) ∧
    let A := (a n).primeFactors
    let T := primesLE r \ A
    ∃ c : ℕ, (if A.card = T.card then c ∈ A else c = 1) ∧ a (n+1) = c * ∏ t ∈ T, t

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n r p q : ℕ, r.Prime →
    (∀ t : ℕ, t ∈ primesBelow r ↔ ∃ i ≤ n, t ∈ (a i).primeFactors) →
    p.Prime → 7 ≤ p → (∀ i ≤ n, a i ≠ p) → q.Prime → p < q → q < r →
    let A := (a n).primeFactors
    let T := primesLE r \ A
    ∀ c : ℕ, (if A.card = T.card then c ∈ A else c = 1) →
      ∃ x : ℕ, 0 < x ∧ (∀ i ≤ n, a i ≠ x) ∧ Adj (a n) x ∧ x < c * ∏ t ∈ T, t

theorem main : H1 → H2 → OMA.R_oeis_a375281_R2_H2_R1.H1 := by
  classical
  intro one two a _ ha n hp low j hj
  let p := a (n+3)
  let U := (a j).primeFactors ∪ primesLE p
  have pj : p ∈ U := mem_union_right _ (mem_primesLE.mpr ⟨le_rfl,hp⟩)
  let r := U.max' ⟨p,pj⟩
  have hr : r ∈ U := max'_mem _ _
  have primeU (t : ℕ) (h : t ∈ U) : t.Prime :=
    (mem_union.mp h).elim prime_of_mem_primeFactors (fun ht => (mem_primesLE.mp ht).2)
  refine ⟨r, Subset.antisymm ?_ ?_⟩
  · intro t ht
    exact mem_primesLE.mpr ⟨le_max' U t ht, primeU t ht⟩
  intro q hq
  obtain ⟨qr,qp⟩ := mem_primesLE.mp hq
  by_cases l : q ≤ p
  · exact mem_union_right _ (mem_primesLE.mpr ⟨l,qp⟩)
  rcases qr.eq_or_lt with e|lt
  · exact e.symm ▸ hr
  have rj : r ∈ (a j).primeFactors := (mem_union.mp hr).resolve_right
    (fun h => l (lt.le.trans (mem_primesLE.mp h).1))
  have existsR : ∃ i : ℕ, r ∈ (a i).primeFactors := ⟨j,rj⟩
  have early := Nat.find_min' existsR rj
  have first := Nat.find_spec existsR
  have fresh : ∀ i < Nat.find existsR, r ∉ (a i).primeFactors :=
    fun i hi => Nat.find_min existsR hi
  cases he : Nat.find existsR with
  | zero =>
    rw [he,start ha] at first
    simp at first
  | succ i =>
    rw [he] at first fresh early
    obtain ⟨seen,c,hc,hu⟩ := one a ha i r first (fun k hk => fresh k (by omega))
    have bj : j ≤ n+1 := by simp only [mem_insert,mem_singleton] at hj; omega
    have miss : ∀ k ≤ i, a k ≠ p := by
      intro k hk h
      have := ha.1.2.1 (show a k = a (n+3) from h)
      omega
    obtain ⟨x,hx,hf,hadj,hlt⟩ := two a ha i r p q (primeU r hr) seen hp low miss qp
      (lt_of_not_ge l) lt c hc
    obtain ⟨k,hk,h⟩ := smaller_used ha hx hadj (hlt.trans_eq hu.symm)
    exact (hf k hk h).elim

end OMA.R_oeis_a375281_R2_H2_R1_H1_R1

