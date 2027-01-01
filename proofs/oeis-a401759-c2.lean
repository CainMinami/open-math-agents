import OMAStatements.S_oeis_a401759_c2
import Mathlib.Init

open OMA.S_oeis_a401759_c2


private theorem domain (n k : Nat) :
    trials n k ≠ none ↔ ∃ p, p ≤ k ∧ prime p ∧ prime (2*n-p) := by
  induction k with
  | zero =>
    rw [trials]
    constructor
    · exact fun h => False.elim (h rfl)
    · rintro ⟨p, hp, ⟨h2, _⟩, _⟩
      omega
  | succ k ih =>
    have desc : (trials n k).map Nat.succ ≠ none ↔ trials n k ≠ none := by
      cases trials n k <;> simp
    have next : (∃ p, p ≤ k+1 ∧ prime p ∧ prime (2*n-p)) ↔
        (prime (k+1) ∧ prime (2*n-(k+1))) ∨ (∃ p, p ≤ k ∧ prime p ∧ prime (2*n-p)) := by
      constructor
      · rintro ⟨p, hp, h, g⟩
        by_cases e : p = k+1
        · exact Or.inl (e ▸ And.intro h g)
        · exact Or.inr ⟨p, by omega, h, g⟩
      · rintro (⟨h,g⟩ | ⟨p,hp,h,g⟩)
        · exact ⟨k+1, Nat.le_refl _, h,g⟩
        · exact ⟨p, by omega,h,g⟩
    rw [next, ← ih, trials]
    split
    · split <;> simp_all
    · simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a401759_c2.main := by
  have spec (n : Nat) : trials n n ≠ none ↔ ∃ p q, prime p ∧ prime q ∧ p+q = 2*n := by
    rw [domain]
    constructor
    · rintro ⟨p,hp,h,g⟩
      exact ⟨p, 2*n-p, h, g, by omega⟩
    · rintro ⟨p,q,h,g,e⟩
      by_cases hp : p ≤ n
      · exact ⟨p,hp,h,by rwa [show 2*n-p = q by omega]⟩
      · exact ⟨q,by omega,g,by rwa [show 2*n-q = p by omega]⟩
  refine ⟨spec, ?_, ?_⟩
  · rintro h m hm ⟨n,rfl⟩
    exact (spec n).mp (h n (by omega))
  · intro h n hn
    exact (spec n).mpr (h _ (by omega) ⟨n,rfl⟩)
