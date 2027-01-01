import OMAReductions.R_oeis_a023192_c2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh for the reduction and @Dugongue for the corrected statement.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426532
-- Source: https://oeis.org/A023192

open Finset

private lemma large_crt (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℕ) (n : ℕ) :
    ∃ b : ℕ, n ≤ b ∧ ∀ p ∈ S, (b : ZMod p) = (a p : ZMod p) := by
  classical
  have hs : ∀ p ∈ S, id p ≠ 0 := fun p h => (hp p h).ne_zero
  have hc : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp' q hq hn
    exact (Nat.coprime_primes (hp p hp') (hp q hq)).2 hn
  let k := Nat.chineseRemainderOfFinset a id S hs hc
  have hprod : 0 < ∏ p ∈ S, id p := Finset.prod_pos fun p h => (hp p h).pos
  refine ⟨k.val + n * (∏ p ∈ S, id p), ?_, ?_⟩
  · have : n ≤ n * (∏ p ∈ S, id p) := by nlinarith
    omega
  · intro p h
    apply (ZMod.natCast_eq_natCast_iff _ _ p).2
    have hd : p ∣ ∏ p ∈ S, id p := Finset.dvd_prod_of_mem id h
    have hz : n * (∏ p ∈ S, id p) ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    simpa using (Nat.ModEq.add (k.property p h) hz)


private lemma missing (B : Finset ℕ) (p : ℕ) (hp : p.Prime) (h : B.card < p) :
    ∃ r : ZMod p, ∀ b ∈ B, (b : ZMod p) ≠ r := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hc : (B.image fun b : ℕ => (b : ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
    simpa using (Finset.card_image_le.trans_lt h : (B.image fun b : ℕ => (b : ZMod p)).card < p)
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨r, ?_⟩
  intro b hb he
  exact hr (Finset.mem_image.mpr ⟨b, hb, he⟩)

theorem OMA.solution : OMA.R_oeis_a023192_c2_R1.H2 := by
  classical
  intro n j A hj hjA hadm
  obtain ⟨q, hql, hq⟩ := Nat.exists_infinite_primes (max n (A.sup id) + 1)
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hnq : n < q := by omega
  have hAq (a : ℕ) (ha : a ∈ A) : a < q := by
    have : a ≤ A.sup id := Finset.le_sup (f := id) ha
    omega
  let S := (Finset.range (A.card + q + 1)).filter Nat.Prime
  let r (p : ℕ) : ZMod p := if h : p.Prime then (hadm p h).choose else 0
  have hr (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : a ∈ A) : (a : ZMod p) ≠ r p := by
    simpa [r, hp] using (hadm p hp).choose_spec a ha
  let v (z : ZMod q) (p : ℕ) : ℕ := if h : p = q then z.val else (r p + 1).val
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hqs : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have hv (z : ZMod q) : ∃ b : ℕ, n ≤ b ∧ ∀ p ∈ S, (b : ZMod p) = (v z p : ZMod p) :=
    large_crt S hs (v z) n
  let b (z : ZMod q) := (hv z).choose
  have hb (z : ZMod q) : n ≤ b z ∧ ∀ p ∈ S, (b z : ZMod p) = (v z p : ZMod p) := (hv z).choose_spec
  have hbq (z : ZMod q) : (b z : ZMod q) = z := by
    simpa [v] using (hb z).2 q hqs
  let B := A ∪ ((Finset.univ : Finset (ZMod q)).erase (j : ZMod q)).image b
  refine ⟨B, q, Finset.subset_union_left, ?_, ?_, hq, ?_⟩
  · intro i hi hiB
    rcases Finset.mem_union.mp hiB with hiA | hiB
    · exact hiA
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hiB
    have := (hb z).1
    omega
  · intro p hp
    by_cases hps : p ∈ S
    · by_cases hpq : p = q
      · subst p
        refine ⟨(j : ZMod q), ?_⟩
        intro a ha he
        rcases Finset.mem_union.mp ha with ha | ha
        · have he' := (ZMod.natCast_eq_natCast_iff a j q).1 he
          have hjq : j < q := by omega
          have haq := hAq a ha
          have : a = j := by
            change a % q = j % q at he'
            simpa [Nat.mod_eq_of_lt haq, Nat.mod_eq_of_lt hjq] using he'
          exact hjA (this ▸ ha)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_erase.mp hz).1 ((hbq z).symm.trans he)
      · letI : NeZero p := ⟨hp.ne_zero⟩
        letI : Fact p.Prime := ⟨hp⟩
        refine ⟨r p, ?_⟩
        intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hr p hp a ha
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
        have he := (hb z).2 p hps
        simp only [v, dif_neg hpq] at he
        rw [he, ZMod.natCast_zmod_val]
        simp
    · apply missing B p hp
      have hcard : B.card ≤ A.card + q := by
        dsimp [B]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_image_le.trans ((Finset.card_erase_le).trans (by simp))) _)
      have hbig : A.card + q < p := by
        have : ¬ p < A.card + q + 1 := fun h => hps (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hp⟩)
        omega
      omega
  · intro z hz
    refine ⟨b z, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩, rfl⟩), hbq z⟩
