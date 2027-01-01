import OMAStatements.S_oeis_a387383_c2

open OMA.S_oeis_a387383_c2

private theorem hasZero (k : ℕ) : 0 ∈ offsets k := by
  exact Finset.mem_insert_self _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a387383_c2.main := by
  constructor
  · intro k hk
    change ¬ admissible (offsets k) at hk
    unfold admissible at hk
    push Not at hk
    obtain ⟨q, hq, cover⟩ := hk
    apply (Set.finite_Iic q).subset
    intro p hp
    obtain ⟨d, hd, he⟩ := cover (-(p : ZMod q))
    have div : q ∣ p + d := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, he, add_neg_cancel]
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hp.2 d hd)).mp div
    change p ≤ q
    omega
  · intro H
    have inf : ∀ k ∈ A387383, (starts (offsets k)).Infinite :=
      fun k hk => H _ (hasZero k) hk
    exact ⟨fun k hf hk => inf k hk hf, fun k hk => (inf k hk).nonempty⟩
