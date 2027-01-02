import OMAStatements.S_mo_117877_c2

open OMA.S_mo_117877_c2 Finset

private theorem lower {n : ℕ} {P : Finset ℕ → Prop} {s : Finset ℕ}
    (hs : s ⊆ Icc 1 n) (hp : P s) : s.card ≤ extremum n P := by
  apply le_csSup _ (show s.card ∈ {k : ℕ | ∃ t : Finset ℕ, t ⊆ Icc 1 n ∧ P t ∧ t.card = k}
    from ⟨s, hs, hp, rfl⟩)
  exact ⟨(Icc 1 n).card, by rintro _ ⟨t, ht, _, rfl⟩; exact card_le_card ht⟩

private theorem upper {n k : ℕ} {P : Finset ℕ → Prop} (he : P ∅)
    (h : ∀ s : Finset ℕ, s ⊆ Icc 1 n → P s → s.card ≤ k) : extremum n P ≤ k := by
  apply csSup_le
  · exact ⟨_, ∅, empty_subset _, he, rfl⟩
  · rintro _ ⟨s, hs, hp, rfl⟩
    exact h s hs hp

private theorem bounds (n : ℕ) : e3Mod n ≤ e3Nat n ∧ e3Nat n ≤ 2 * e3Mod n := by
  constructor
  · exact upper (by simp [CyclicFree, Free]) fun s hs hp => lower hs hp.1
  apply upper (by simp [Free])
  intro s hs hf
  have small (t : Finset ℕ) (ht : t ⊆ s)
      (hd : ∀ x ∈ t, ∀ y ∈ t, 2*x < 2*y+n) : t.card ≤ e3Mod n := by
    apply lower (Subset.trans ht hs)
    constructor
    · exact fun a ha b hb c hc => hf a (ht ha) b (ht hb) c (ht hc)
    intro a ha b hb c hc _ _ _
    have := hd a ha c hc
    have := hd b hb c hc
    have := hd c hc a ha
    have := hd c hc b hb
    omega
  have left := small _ (filter_subset (fun x => 2*x ≤ n+1) s) (by
    intro x hx y hy
    have := (mem_Icc.mp (hs (mem_filter.mp hy).1)).1
    have := (mem_filter.mp hx).2
    omega)
  have right := small _ (filter_subset (fun x => ¬ 2*x ≤ n+1) s) (by
    intro x hx y hy
    have := (mem_Icc.mp (hs (mem_filter.mp hx).1)).2
    have := (mem_filter.mp hy).2
    omega)
  have : (s.filter (fun x => 2*x ≤ n+1)).card + (s.filter (fun x => ¬ 2*x ≤ n+1)).card = s.card := card_filter_add_card_filter_not (fun x => 2*x ≤ n+1)
  omega

private theorem five : e3Mod 5 ≤ 2 := by
  apply upper (by simp [CyclicFree, Free])
  intro s hs hf
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h
  have aa := mem_Icc.mp (hs ha)
  have bb := mem_Icc.mp (hs hb)
  have cc := mem_Icc.mp (hs hc)
  have := hf.1 a ha b hb c hc hab hac hbc
  have := hf.1 a ha c hc b hb hac hab hbc.symm
  have := hf.1 b hb c hc a ha hbc hab.symm hac.symm
  have := hf.2 a ha b hb c hc hab hac hbc
  have := hf.2 a ha c hc b hb hac hab hbc.symm
  have := hf.2 b hb c hc a ha hbc hab.symm hac.symm
  omega

theorem OMA.solution : type_of% @OMA.S_mo_117877_c2.main := by
  constructor
  · intro n _
    have := bounds n
    omega
  have h : 4 ≤ e3Nat 5 := by
    have hs : ({1,2,4,5} : Finset ℕ) ⊆ Icc 1 5 := by decide
    have hf : Free {1,2,4,5} := by
      intro a ha b hb c hc
      simp at ha hb hc
      omega
    exact le_trans (by decide) (lower hs hf)
  have := five
  have := bounds 5
  omega
