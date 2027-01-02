import OMAReductions.R_oeis_a374068_R1_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://oeis.org/A374068 (Spezia's zero-diagonal conjecture)
-- The statement of the underlying problem is by @jarrettbranch.

/-!
# Adjacent exchanges and strict local minima for prime Toeplitz permanents

The order is n+1. Minimize the permanent among the survivors of the product
test, then minimize the off-diagonal product among all ties. Correcting ANY
inversion strictly lowers this second objective, as proved below by a
factorization over triangular prefixes. Thus even a tie in the permanent
rules out the chosen permutation. This gives a strict local condition.

H1 has an arithmetic test on the list of weights alone. It does not evaluate
a permanent to decide if an exchange is certified. H2 and H3 handle the
finite base and the list with only its final position out of order. H4
only concerns strict inversion minima that escape all adjacent tests.
-/
namespace OMA.R_oeis_a374068_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a374068

-- For the adjacent inverted pair a,b the shorter diagonal has length L.
-- V a is the total downward variation away from this pair. Only prime
-- weights and the remaining room q are needed to bound the exchange.
def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let p : ℕ → ℕ := Nat.nth Nat.Prime
    let M := p (n-1)
    let drops := univ.filter (fun k : Fin n => ∃ j : Fin n, k.val+1 = j.val ∧ σ j < σ k)
    let V := fun a => ∑ k ∈ drops.erase a,
      if h : k.val+1 < n then p (σ k).val - p (σ ⟨k.val+1,h⟩).val else 0
    ∀ a b : Fin n, a.val+1 = b.val → σ b < σ a →
    let L := n - b.val
    (∃ t q : ℕ, q + 4*t + 11 ≤ n ∧
      (L+1)*((L+4)*M + V a)*M < q*(p t * p t)) →
    (toeplitz n (σ * Equiv.swap a b)).permanent < (toeplitz n σ).permanent

-- The finite base includes all 7! assignments at order eight.
def H2 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), n ≤ 7 →
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent

-- Move any one prime to the outermost band, keeping all others in order.
def H3 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 8 ≤ n →
    (∀ i j : Fin n, i < j → j.val+1 < n → σ i < σ j) →
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent

-- At least one inversion is internal. Every inversion correction raises
-- the permanent strictly. No other swap within the pool reduces it.
-- All adjacent drops must also fail the independent numerical test.
def H4 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 8 ≤ n →
    let cost := fun τ => (toeplitz n τ).permanent
    let live := fun τ => Nat.card (derangements (Fin (n+1))) ^ n *
      (∏ i, ∏ j ∈ univ.erase i, toeplitz n τ j i) < cost (Equiv.refl _) ^ n
    let p : ℕ → ℕ := Nat.nth Nat.Prime
    let M := p (n-1)
    let drops := univ.filter (fun k : Fin n => ∃ j : Fin n, k.val+1 = j.val ∧ σ j < σ k)
    let V := fun a => ∑ k ∈ drops.erase a,
      if h : k.val+1 < n then p (σ k).val - p (σ ⟨k.val+1,h⟩).val else 0
    live σ →
    (∃ i j : Fin n, i < j ∧ j.val+1 < n ∧ σ j < σ i) →
    (∀ a b : Fin n, a < b → σ b < σ a → cost σ < cost (σ * Equiv.swap a b)) →
    (∀ a b : Fin n, live (σ * Equiv.swap a b) → cost σ ≤ cost (σ * Equiv.swap a b)) →
    (∀ a b : Fin n, a.val+1 = b.val → σ b < σ a →
      let L := n - b.val
      ∀ t q : ℕ, q + 4*t + 11 ≤ n →
        q*(p t * p t) ≤ (L+1)*((L+4)*M + V a)*M) →
    cost (Equiv.refl _) ≤ cost σ

variable {n : ℕ}

-- In column i, the entries strictly above the diagonal use exactly
-- the first i band positions, once each, in reverse order.
lemma row_prod_eq (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    (∏ j : Fin (n+1) with j < i, toeplitz n σ j i) = (∏ k : Fin n with k.val < i.val, Nat.nth Nat.Prime (σ k)) := by
  let S := (univ : Finset (Fin (n+1))).filter fun j => j < i
  have sm (j : Fin (n+1)) (h : j ∈ S) : j.val < i.val := (mem_filter.mp h).2
  let p := fun (j : Fin (n+1)) (h : j ∈ S) =>
    (⟨i.val-j.val-1, by have := sm j h; omega⟩ : Fin n)
  apply prod_bij p
  · intro j h
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simp only [p]; have := sm j h; omega⟩
  · intro j hj k hk e
    have := sm j hj
    have := sm k hk
    have ep := congrArg Fin.val e
    simp only [p] at ep
    omega
  · intro k hk
    have := (mem_filter.mp hk).2
    let j : Fin (n+1) := ⟨i.val-k.val-1, by omega⟩
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, by simp only [j,Fin.lt_def]; omega⟩, ?_⟩
    apply Fin.ext
    simp only [p,j]
    omega
  · intro j hj
    have := sm j hj
    have dist : Int.natAbs ((j:ℤ)-(i:ℤ)) = i.val - j.val := by omega
    rw [toeplitz]
    simp only [dist, if_neg (by omega : j ≠ i), dif_pos (by omega : i.val-j.val-1 < n)]
    rfl

-- Multiply the triangular prefixes and use symmetry for the other half.
theorem offProd_eq (σ : Equiv.Perm (Fin n)) :
    (∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i) =
      (∏ i : Fin (n+1), (∏ k : Fin n with k.val < i.val, Nat.nth Nat.Prime (σ k)))^2 := by
  let u := fun (i j : Fin (n+1)) => if j < i then toeplitz n σ j i else 1
  have row (i : Fin (n+1)) : ∏ j, u i j = (∏ k : Fin n with k.val < i.val, Nat.nth Nat.Prime (σ k)) := by
    rw [← row_prod_eq,prod_filter]
  have symm (i j : Fin (n+1)) : toeplitz n σ i j = toeplitz n σ j i := by
    have eq : Int.natAbs ((i:ℤ)-(j:ℤ)) = Int.natAbs ((j:ℤ)-(i:ℤ)) := by omega
    simp only [toeplitz, eq, eq_comm (a:=i) (b:=j)]
  have split (i : Fin (n+1)) :
      (∏ j ∈ univ.erase i, toeplitz n σ j i) = ∏ j, u i j * u j i := by
    rw [← prod_erase _ (a := i) (f := fun j => u i j * u j i) (by simp [u])]
    apply prod_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with e|e
    · simp [u,e,not_lt_of_ge e.le]
    · simp [u,e,not_lt_of_ge e.le,symm i j]
  simp_rw [split,prod_mul_distrib]
  rw [prod_comm (f := fun i j => u j i),sq]
  simp_rw [row]

-- Prefixes containing both bands are unchanged. Those containing a
-- but not b become strictly cheaper, including the prefix ending at a.
theorem inversion_cost (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a < b) (hi : σ b < σ a) :
    (∏ i, ∏ j ∈ univ.erase i, toeplitz n (σ * Equiv.swap a b) j i) <
      (∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i) := by
  have dec (k : Fin n) (hk : k ≠ b) :
      Nat.nth Nat.Prime ((σ * Equiv.swap a b) k) ≤ Nat.nth Nat.Prime (σ k) := by
    simp only [Equiv.Perm.mul_apply]
    by_cases h : k = a
    · rw [h, Equiv.swap_apply_left]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime hi.le
    rw [Equiv.swap_apply_of_ne_of_ne h hk]
  rw [offProd_eq, offProd_eq]
  apply Nat.pow_lt_pow_left _ (by decide)
  apply prod_lt_prod
  · intro i _
    exact prod_pos fun _ _ => (Nat.prime_nth_prime _).pos
  · intro i _
    by_cases hb : b.val < i.val
    · apply le_of_eq
      apply prod_equiv (Equiv.swap a b)
      · intro k
        simp only [mem_filter, mem_univ, true_and, Equiv.swap_apply_def]
        split_ifs <;> omega
      · intro k _
        rfl
    · exact prod_le_prod (fun _ _ => Nat.zero_le _) fun k hk =>
        dec k (fun e => hb (e ▸ (mem_filter.mp hk).2))
  · let i : Fin (n+1) := ⟨a.val+1, by omega⟩
    refine ⟨i,mem_univ _,?_⟩
    apply prod_lt_prod
    · intro k _
      exact (Nat.prime_nth_prime _).pos
    · intro k hk
      have hh := (mem_filter.mp hk).2
      simp only [i] at hh
      exact dec k (by omega)
    · refine ⟨a,mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩,?_⟩
      simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
      exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hi

-- The residual step is necessary as well, given the preceding scalar
-- exchange inequality. In particular it asks for no new global conjecture.
lemma residual_of_parent (scalar : OMA.R_oeis_a374068_R1_H2_R1.H1)
    (parent : OMA.R_oeis_a374068_R1_H2_R1.H2) : H4 := by
  intro m σ hm _ _ _ _ _ _ live _ _ _ _
  exact OMA.R_oeis_a374068_R1_H2_R1.main scalar parent m σ (by omega) live

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a374068_R1_H2_R1.H2 := by
  classical
  intro exchange base boundary residual m _ live _ _ _ _ _ σ hs _ _
  by_cases small : m ≤ 7
  · exact base m σ small
  have large : 8 ≤ m := by omega
  let cost := fun τ => (toeplitz m τ).permanent
  let product := fun τ => ∏ i, ∏ j ∈ univ.erase i, toeplitz m τ j i
  let pool := univ.filter live
  have mem (τ) : τ ∈ pool ↔ live τ := by simp [pool]
  obtain ⟨u, hu, least⟩ := exists_min_image pool cost ⟨σ, (mem σ).mpr hs⟩
  let ties := pool.filter fun τ => cost τ = cost u
  have inTie (τ) : τ ∈ ties ↔ live τ ∧ cost τ = cost u := by
    simp only [ties, mem_filter, mem]
  obtain ⟨s, hmem, first⟩ := exists_min_image ties product
    ⟨u, (inTie u).mpr ⟨(mem u).mp hu,rfl⟩⟩
  obtain ⟨ls, eq⟩ := (inTie s).mp hmem
  have best (τ) (hτ : live τ) : cost s ≤ cost τ := eq ▸ least τ ((mem τ).mpr hτ)
  apply le_trans _ (best σ hs)
  by_cases inside : ∃ i j : Fin m, i < j ∧ j.val+1 < m ∧ s j < s i
  · have strict (a b : Fin m) (ab : a < b) (inv : s b < s a) :
        cost s < cost (s * Equiv.swap a b) := by
      have drop := inversion_cost s ab inv
      have ht : live (s * Equiv.swap a b) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ drop.le) ls
      apply lt_of_le_of_ne (best _ ht)
      intro tie
      exact (first _ ((inTie _).mpr ⟨ht,tie.symm.trans eq⟩)).not_gt drop
    refine residual m s large ls inside strict (fun _ _ h => best _ h) ?_
    intro a b adj inv L t q room
    apply le_of_not_gt
    intro test
    exact (strict a b (by omega) inv).asymm (exchange m s a b adj inv ⟨t,q,room,test⟩)
  · apply boundary m s large
    intro i j ij hj
    exact lt_of_le_of_ne (le_of_not_gt fun h => inside ⟨i,j,ij,hj,h⟩)
      (s.injective.ne ij.ne)

end OMA.R_oeis_a374068_R1_H2_R1_H2_R1
