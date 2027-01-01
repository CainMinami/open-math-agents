import OMAReductions.R_oeis_a257340_R2_H2_R1

/-!
A failure of majority closure contains an inclusion-minimal forbidden
set S of primes. Every deletion occurs and S has at least three elements.
For each deleted prime p the remaining primes must jointly block almost
all cells when p is large. The estimate holds simultaneously on every
prefix and uses the moment bound from the parent reduction. In addition,
each new ring starts with just one neighbor. The number of diagonal
labels coprime to the product of S is strictly below that product.
-/

namespace OMA.R_oeis_a257340_R2_H2_R1_H2_R1
open Finset OMA.S_oeis_a257340
open scoped Classical
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ m p N t : ℕ, 0 < m → (∀ i < N, a i ≠ m) →
      4*(1+64*⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊) ≤ t → 64*t^7 ≤ p →
      t * ((range N).filter fun i => ∀ j < i, Adjacent (position j) (position i) →
        ∀ q ∈ m.primeFactors.erase p, ¬ q ∣ a j).card ≤ t*m + 6*N

def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ m : ℕ, 0 < m → (∀ i, a i ≠ m) →
    ∀ F : Finset ℕ, (∀ k ∈ F, ∀ i, position i = ((k:ℤ),(k:ℤ)) → m.Coprime (a i)) →
      F.card < m

def H3 : Prop :=
  let C := ⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 3 ≤ S.card →
    (∀ p ∈ S, ∃ i, ∀ q ∈ S.erase p, q ∣ a i) →
    let m := ∏ q ∈ S, q
    (∀ p ∈ S, ∀ N t : ℕ, 4*(1+64*C) ≤ t → 64*t^7 ≤ p →
      t * ((range N).filter fun i => ∀ j < i, Adjacent (position j) (position i) →
        ∀ q ∈ m.primeFactors.erase p, ¬ q ∣ a j).card ≤ t*m + 6*N) →
    (∀ F : Finset ℕ, (∀ k ∈ F, ∀ i, position i = ((k:ℤ),(k:ℤ)) → m.Coprime (a i)) →
      F.card < m) →
    ∃ i, ∀ q ∈ S, q ∣ a i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257340_R2_H2_R1.H2 := by
  intro bound diagonal core a a0 g i j k
  let P := fun p : ℕ =>
    ((p ∣ a i ∧ p ∣ a j) ∨ (p ∣ a j ∧ p ∣ a k) ∨ (p ∣ a k ∧ p ∣ a i))
  let S := ((a i).primeFactors ∪ (a j).primeFactors).filter P
  have positive := OMA.R_oeis_a257340_R2_H2_R1.positive a0 g
  have joint (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime) (sub : ∀ p ∈ T, P p) :
      ∃ n, ∀ p ∈ T, p ∣ a n := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases small : T.card ≤ 2
      · by_cases one : T.card ≤ 1
        · rcases T.eq_empty_or_nonempty with e|ne
          · exact ⟨0,by simp [e]⟩
          obtain ⟨p,e⟩ := card_eq_one.mp (le_antisymm one (card_pos.mpr ne))
          have pv := sub p (by simp [e])
          obtain ⟨n,d⟩ : ∃ n, p ∣ a n := by
            rcases pv with h|h|h
            · exact ⟨i,h.1⟩
            · exact ⟨j,h.1⟩
            · exact ⟨k,h.1⟩
          exact ⟨n,by simpa [e] using d⟩
        obtain ⟨p,q,_,eq⟩ := card_eq_two.mp (show T.card = 2 by omega)
        have pv := sub p (by simp [eq])
        have qv := sub q (by simp [eq])
        have both : ∃ n, p ∣ a n ∧ q ∣ a n := by
          rcases pv with h|h|h <;> rcases qv with f|f|f
          · exact ⟨i,h.1,f.1⟩
          · exact ⟨j,h.2,f.1⟩
          · exact ⟨i,h.1,f.2⟩
          · exact ⟨j,h.1,f.2⟩
          · exact ⟨j,h.1,f.1⟩
          · exact ⟨k,h.2,f.1⟩
          · exact ⟨i,h.2,f.1⟩
          · exact ⟨k,h.1,f.2⟩
          · exact ⟨k,h.1,f.1⟩
        obtain ⟨n,d⟩ := both
        exact ⟨n,by simpa [eq] using d⟩
      have del (p : ℕ) (hp : p ∈ T) : ∃ n, ∀ q ∈ T.erase p, q ∣ a n :=
        ih _ (erase_ssubset hp) (fun q h => pr q (mem_erase.mp h).2)
          (fun q h => sub q (mem_erase.mp h).2)
      let m := ∏ q ∈ T, q
      have hm : 0 < m := prod_pos (fun p hp => (pr p hp).pos)
      by_contra bad
      have miss (n : ℕ) : a n ≠ m := by
        intro e
        refine bad ⟨n,fun p hp => ?_⟩
        rw [e]
        exact dvd_prod_of_mem (fun q : ℕ => q) hp
      apply bad
      apply core a a0 g T pr (by omega) del
      · intro p _ N t ht hp
        exact bound a a0 g m p N t hm (fun n _ => miss n) ht hp
      · exact diagonal a a0 g m hm miss
  obtain ⟨l,d⟩ := joint S (fun _ h => (mem_union.mp (mem_filter.mp h).1).elim
    Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors) (fun _ h => (mem_filter.mp h).2)
  refine ⟨l,fun p hp h => d p (mem_filter.mpr ⟨?_,h⟩)⟩
  rcases h with h|h|h
  · exact mem_union_left _ (hp.mem_primeFactors h.1 (positive i).ne')
  · exact mem_union_right _ (hp.mem_primeFactors h.1 (positive j).ne')
  · exact mem_union_left _ (hp.mem_primeFactors h.2 (positive i).ne')

end OMA.R_oeis_a257340_R2_H2_R1_H2_R1

