import OMAStatements.S_oeis_a088753_c2
import Mathlib.Init

open OMA.S_oeis_a088753_c2

private def search : Nat → Nat → Bool
  | 0, _ => false
  | k+1, x => (rev (step x) == step x) || search k (step x)

private theorem searchSpec (k x : Nat) : search k x = true ↔ reaches k x := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro h
      contradiction
    · rintro ⟨t,ht,hle,_⟩
      omega
  | succ k ih =>
    rw [search,Bool.or_eq_true,beq_iff_eq,ih]
    constructor
    · rintro (h|⟨t,ht,hl,h⟩)
      · exact ⟨1,by omega,by omega,h⟩
      · exact ⟨t+1,by omega,by omega,h⟩
    · rintro ⟨t,ht,hl,h⟩
      cases t with
      | zero => omega
      | succ t =>
        by_cases he : t = 0
        · subst t
          exact Or.inl h
        exact Or.inr ⟨t,by omega,by omega,h⟩

private theorem early : ∀ i : Fin 196, search 24 i.val = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a088753_c2.main := by
  refine ⟨?_,?_,by decide +kernel,?_⟩
  · intro n hn
    exact (searchSpec 24 n).mp (early ⟨n,hn⟩)
  · rw [← searchSpec]
    decide +kernel
  · intro t
    rw [run,run,show step 196 = step 295 by decide +kernel]
