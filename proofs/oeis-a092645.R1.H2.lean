import OMAReductions.R_oeis_a092645_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a092645_R1.H2 := by
  unfold OMA.R_oeis_a092645_R1.H2
  intro C n r s
  have hp : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have le_pi (i : ℕ) : i ≤ Nat.nth Nat.Prime i :=
    Nat.le_nth (fun hf => False.elim (hp.not_finite hf))
  let S (t : ℕ) : Set ℕ :=
    {k | Nat.nth Nat.Prime (k + t) < 10 ^ n ∧ ∀ j < r, Nat.nth Nat.Prime (k + j) % 4 = 1}
  have finiteS (t : ℕ) : (S t).Finite := by
    refine Set.Finite.subset (Set.finite_lt_nat (10 ^ n)) ?_
    intro k hk
    have hlt : k + t < 10 ^ n := lt_of_le_of_lt (le_pi (k + t)) hk.1
    exact lt_of_le_of_lt (Nat.le_add_right k t) hlt
  have hsub : S (s + 1) ⊆ S s := by
    intro k hk
    exact ⟨lt_of_le_of_lt ((Nat.nth_le_nth hp).mpr (Nat.le_succ (k + s))) hk.1, hk.2⟩
  have hdiff : (S s \ S (s + 1)).ncard ≤ 1 := by
    have hfin : (S s \ S (s + 1)).Finite := (finiteS s).subset Set.sdiff_subset
    rw [Set.ncard_le_one hfin]
    intro a ha b hb
    rcases lt_trichotomy a b with hab | hab | hab
    · rcases ha with ⟨⟨hcuta, hresa⟩, hnota⟩
      have hgea : 10 ^ n ≤ Nat.nth Nat.Prime (a + s + 1) := by
        by_contra hlt
        exact hnota ⟨lt_of_not_ge hlt, hresa⟩
      have hleb : Nat.nth Nat.Prime (a + s + 1) ≤ Nat.nth Nat.Prime (b + s) :=
        (Nat.nth_le_nth hp).mpr (by omega)
      have hltb : Nat.nth Nat.Prime (b + s) < 10 ^ n := hb.1.1
      exact absurd hltb (not_lt_of_ge (hgea.trans hleb))
    · exact hab
    · rcases hb with ⟨⟨hcutb, hresb⟩, hnotb⟩
      have hgeb : 10 ^ n ≤ Nat.nth Nat.Prime (b + s + 1) := by
        by_contra hlt
        exact hnotb ⟨lt_of_not_ge hlt, hresb⟩
      have hlea : Nat.nth Nat.Prime (b + s + 1) ≤ Nat.nth Nat.Prime (a + s) :=
        (Nat.nth_le_nth hp).mpr (by omega)
      have hlta : Nat.nth Nat.Prime (a + s) < 10 ^ n := ha.1.1
      exact absurd hlta (not_lt_of_ge (hgeb.trans hlea))
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hsub (finiteS s)
  have hleft : (S (s + 1)).ncard ≤ (S s).ncard := by
    have := congrArg (fun k : ℕ => k) hsplit
    omega
  have hright : (S s).ncard ≤ (S (s + 1)).ncard + 1 := by
    have hle : (S s \ S (s + 1)).ncard ≤ 1 := hdiff
    omega
  have hid (t : ℕ) : C n r t = ((S t).ncard : ℝ) := rfl
  rw [hid s, hid (s + 1)]
  constructor
  · exact_mod_cast hleft
  · have hcast : ((S s).ncard : ℝ) ≤ ((S (s + 1)).ncard + 1 : ℝ) := by
      exact_mod_cast hright
    simpa [Nat.cast_add, Nat.cast_one] using hcast
