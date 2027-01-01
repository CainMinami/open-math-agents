import OMAReductions.R_oeis_a094405_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a094405_R2_H2_R1.H2 := by
  intro s hs pre hp n T
  have par (i : ℕ) (hi : 3 ≤ i) : i%2 = 0 ∨ s i%2 = 0 := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    by_cases b : (j+1)%2 = 0
    · exact Or.inl b
    right
    rw [hs _ (by omega)]
    have h := Nat.mod_add_div (s j) j
    have hm : (j * (s j / j)) % 2 = 0 := by
      rw [Nat.mul_mod, show j%2 = 0 by omega, zero_mul]
      rfl
    omega
  have aux (k a : ℕ) (ha : 3 ≤ a) :
      s a ∈ (List.range' a k).foldr (fun i (A : Finset ℕ) =>
        (A.biUnion (pre i)).filter (fun x => i%2 = 0 ∨ x%2 = 0)) T ↔
      s (a+k) ∈ T := by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      rw [List.range'_succ, List.foldr_cons, Finset.mem_filter, and_iff_left (par a ha),
        Finset.mem_biUnion, show a + k.succ = a+1+k by omega, ← ih (a+1) (by omega)]
      constructor
      · rintro ⟨y,hy,hm⟩
        rwa [hs a (by omega), ← (hp _ _ _ (by omega : 2 ≤ a)).mp hm]
      · intro h
        exact ⟨_,h,(hp _ _ _ (by omega)).mpr (hs _ (by omega))⟩
  exact aux n 3 le_rfl

