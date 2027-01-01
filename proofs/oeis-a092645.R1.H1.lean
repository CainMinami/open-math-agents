import OMAReductions.R_oeis_a092645_R1
import Mathlib

open OMA.S_oeis_a092645

theorem OMA.solution : OMA.R_oeis_a092645_R1.H1 := by
  unfold OMA.R_oeis_a092645_R1.H1
  intro C n
  have hp : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have le_pi (i : ℕ) : i ≤ Nat.nth Nat.Prime i :=
    Nat.le_nth (fun hf => False.elim (hp.not_finite hf))
  let one (i : ℕ) : Prop := Nat.nth Nat.Prime i % 4 = 1
  let cut (i : ℕ) : Prop := Nat.nth Nat.Prime i < 10 ^ n
  let blk (k r : ℕ) : Prop := ∀ j < r, one (k + j)
  let B (r s : ℕ) : Set ℕ := {k | cut (k + s) ∧ blk k r}
  have finiteB (r s : ℕ) : (B r s).Finite := by
    refine Set.Finite.subset (Set.finite_lt_nat (10 ^ n)) ?_
    intro k hk
    have hlt : k + s < 10 ^ n := lt_of_le_of_lt (le_pi (k + s)) hk.1
    exact lt_of_le_of_lt (Nat.le_add_right k s) hlt
  have extend (r s : ℕ) : B (r + 1) s ⊆ B r s := by
    intro k hk
    exact ⟨hk.1, fun j hj => hk.2 j (Nat.lt_succ_of_lt hj)⟩
  have sub53 : B 5 3 ⊆ B 4 3 := by simpa using extend 4 3
  have sub64 : B 6 4 ⊆ B 5 4 := by simpa using extend 5 4
  let T : Set ℕ := {k | cut (k + 3) ∧ blk k 4 ∧ ¬ one (k + 4)}
  have eqT : B 4 3 \ B 5 3 = T := by
    ext k
    constructor
    · intro hk
      refine ⟨hk.1.1, hk.1.2, ?_⟩
      intro hone
      apply hk.2
      refine ⟨hk.1.1, ?_⟩
      intro j hj
      have : j < 4 ∨ j = 4 := by omega
      rcases this with h | rfl
      · exact hk.1.2 j h
      · exact hone
    · intro hk
      refine ⟨⟨hk.1, hk.2.1⟩, ?_⟩
      intro hbad
      exact hk.2.2 (hbad.2 4 (by decide))
  let Bad : Set ℕ := {k | 0 < k ∧ k ∈ T ∧ one (k - 1)}
  let Aset : Set ℕ :=
    {k | cut (k + 3) ∧ blk k 4 ∧ (k = 0 ∨ ¬ one (k - 1)) ∧ ¬ one (k + 4)}
  have bad_sub : Bad ⊆ T := fun _ hk => hk.2.1
  have finiteT : T.Finite := by
    rw [← eqT]
    exact (finiteB 4 3).subset Set.sdiff_subset
  have a_split : Aset = T \ Bad := by
    ext k
    constructor
    · intro hk
      refine ⟨⟨hk.1, hk.2.1, hk.2.2.2⟩, ?_⟩
      intro hbad
      rcases hk.2.2.1 with rfl | hnot
      · exact (Nat.not_lt_zero 0) hbad.1
      · exact hnot hbad.2.2
    · intro hk
      refine ⟨hk.1.1, hk.1.2.1, ?_, hk.1.2.2⟩
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · refine Or.inr ?_
        intro hone
        exact hk.2 ⟨Nat.pos_of_ne_zero hk0, hk.1, hone⟩
  let f : ℕ → ℕ := fun k => k - 1
  have img : f '' Bad = B 5 4 \ B 6 4 := by
    ext m
    constructor
    · intro hm
      obtain ⟨k, hk, rfl⟩ := hm
      unfold f
      have ht : k ∈ T := hk.2.1
      have hone : one (k - 1) := hk.2.2
      have hkpos : 0 < k := hk.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have heq : (k - 1) + 4 = k + 3 := by omega
        simpa [heq] using ht.1
      · intro j hj
        cases j with
        | zero => simpa using hone
        | succ j =>
          have heq : (k - 1) + (j + 1) = k + j := by omega
          have hj4 : j < 4 := by omega
          simpa [heq] using ht.2.1 j hj4
      · intro h6
        have hone5 : one ((k - 1) + 5) := h6.2 5 (by decide)
        have heq : (k - 1) + 5 = k + 4 := by omega
        exact ht.2.2 (by simpa [heq] using hone5)
    · intro hm
      refine ⟨m + 1, ?_, ?_⟩
      have h5 := hm.1
      have hcut : cut ((m + 1) + 3) := by
        have heq : (m + 1) + 3 = m + 4 := by omega
        simpa [heq] using h5.1
      have hblk : blk (m + 1) 4 := by
        intro j hj
        have := h5.2 (j + 1) (by omega)
        have heq : m + (j + 1) = (m + 1) + j := by omega
        simpa [heq] using this
      have hnot1 : ¬ one ((m + 1) + 4) := by
        intro hone
        apply hm.2
        refine ⟨h5.1, ?_⟩
        intro j hj
        have : j < 5 ∨ j = 5 := by omega
        rcases this with h | rfl
        · exact h5.2 j h
        · have heq : m + 5 = (m + 1) + 4 := by omega
          simpa [heq] using hone
      have hone0 : one ((m + 1) - 1) := by simpa using h5.2 0 (by decide)
      exact ⟨by omega, ⟨hcut, hblk, hnot1⟩, hone0⟩
      unfold f
      omega
  have inj : Set.InjOn f Bad := by
    intro a ha b hb h
    unfold f at h
    have ha0 : 0 < a := ha.1
    have hb0 : 0 < b := hb.1
    omega
  have nT : T.ncard = (B 4 3).ncard - (B 5 3).ncard := by
    rw [← eqT, Set.ncard_sdiff' sub53 (finiteB 4 3)]
  have nBad : Bad.ncard = (B 5 4).ncard - (B 6 4).ncard := by
    have himg := inj.ncard_image
    rw [img] at himg
    rw [← himg, Set.ncard_sdiff' sub64 (finiteB 5 4)]
  have nA : Aset.ncard = T.ncard - Bad.ncard := by
    rw [a_split, Set.ncard_sdiff' bad_sub finiteT]
  have hle43 : (B 5 3).ncard ≤ (B 4 3).ncard := Set.ncard_le_ncard sub53 (finiteB 4 3)
  have hle64 : (B 6 4).ncard ≤ (B 5 4).ncard := Set.ncard_le_ncard sub64 (finiteB 5 4)
  have hcast : (Aset.ncard : ℝ) =
      (B 4 3).ncard - (B 5 3).ncard - ((B 5 4).ncard - (B 6 4).ncard) := by
    have h1 : (T.ncard : ℝ) = (B 4 3).ncard - (B 5 3).ncard := by
      rw [nT, Nat.cast_sub hle43]
    have h2 : (Bad.ncard : ℝ) = (B 5 4).ncard - (B 6 4).ncard := by
      rw [nBad, Nat.cast_sub hle64]
    have h3 : (Aset.ncard : ℝ) = T.ncard - Bad.ncard := by
      rw [nA, Nat.cast_sub (Set.ncard_le_ncard bad_sub finiteT)]
    rw [h3, h1, h2]
  have hA : a n = Aset.ncard := by
    unfold a Aset one cut blk
    rfl
  have hC (r s : ℕ) : C n r s = ((B r s).ncard : ℝ) := by
    unfold B cut blk one
    rfl
  rw [hA, hC 4 3, hC 5 3, hC 5 4, hC 6 4, hcast]
  ring
