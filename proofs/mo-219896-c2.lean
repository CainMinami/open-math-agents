import OMAStatements.S_mo_219896_c2

open OMA.S_mo_219896_c2 groupHomology Finsupp
variable {H : Type} [Group H]

/- Adjoining an element outside a subgroup raises the exponent of its order
by at least one, since every subgroup has prime-power order. -/
private theorem generators [Finite H] {p : ℕ} (hp : p.Prime) (hH : IsPGroup p H) :
    ∃ S : Finset H, S.card ≤ Nat.log p (Nat.card H) ∧
      Subgroup.closure (S : Set H) = ⊤ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hH.exists_card_eq
  have grow (k : ℕ) (hk : k ≤ n) :
      ∃ S : Finset H, S.card ≤ k ∧ p ^ k ≤ Nat.card (Subgroup.closure (S : Set H)) := by
    induction k with
    | zero =>
      exact ⟨∅, le_rfl, by rw [pow_zero]; exact Nat.card_pos⟩
    | succ k ih =>
      obtain ⟨S, hs, hc⟩ := ih (by omega)
      let K := Subgroup.closure (S : Set H)
      by_cases htop : K = ⊤
      · refine ⟨S, by omega, ?_⟩
        change p ^ (k + 1) ≤ Nat.card K
        rw [htop, Subgroup.card_top, hn]
        exact Nat.pow_le_pow_right hp.pos hk
      rw [Subgroup.eq_top_iff'] at htop
      push Not at htop
      obtain ⟨x, hx⟩ := htop
      let L := Subgroup.closure (↑(insert x S : Finset H) : Set H)
      have hle : K ≤ L := Subgroup.closure_mono (by
        intro a ha
        exact Finset.mem_insert_of_mem (show a ∈ S from ha))
      have hlt : Nat.card K < Nat.card L := by
        by_contra! h
        apply hx
        rw [Subgroup.eq_of_le_of_card_ge hle h]
        exact Subgroup.subset_closure (Finset.mem_insert_self x S)
      obtain ⟨m, hm⟩ := (hH.to_subgroup L).exists_card_eq
      refine ⟨insert x S, (Finset.card_insert_le x S).trans (by omega), ?_⟩
      change p ^ (k + 1) ≤ Nat.card L
      rw [hm] at hlt ⊢
      apply Nat.pow_le_pow_right hp.pos
      by_contra! h
      exact (not_le_of_gt (lt_of_le_of_lt hc hlt)) (Nat.pow_le_pow_right hp.pos (by omega))
  obtain ⟨S, hs, hc⟩ := grow n le_rfl
  rw [hn, Nat.log_pow hp.one_lt]
  exact ⟨S, hs, Subgroup.eq_top_of_le_card _ (hn.le.trans hc)⟩

/- Reduce each bar symbol to the chosen generators modulo boundaries.
The coefficient on the second factor is twisted by the inverse action. -/
private theorem reduceChain (A : Rep ℤ H) (S : Finset H)
    (hs : Subgroup.closure (S : Set H) = ⊤) (x : H →₀ A) :
    ∃ y : H →₀ A, (∀ g ∉ S, y g = 0) ∧ x - y ∈ boundaries₁ A := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨v, hv, hyv⟩ := hy
    refine ⟨u + v, fun g hg => by simp [hu g hg, hv g hg], ?_⟩
    rw [add_sub_add_comm]
    exact (boundaries₁ A).add_mem hxu hyv
  | single g a =>
    have hg : g ∈ Subgroup.closure (S : Set H) := hs ▸ Subgroup.mem_top g
    revert a
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro a
      refine ⟨single g a, ?_, by simp⟩
      intro i hi
      exact single_eq_of_ne (show i ≠ g by rintro rfl; exact hi hg)
    | one =>
      intro a
      exact ⟨0, fun _ _ => rfl, by rw [sub_zero]; exact single_one_mem_boundaries₁ a⟩
    | mul g h _ _ ig ih =>
      intro a
      obtain ⟨u, hu, bu⟩ := ig a
      obtain ⟨v, hv, bv⟩ := ih (A.ρ g⁻¹ a)
      refine ⟨u + v, fun i hi => by simp [hu i hi, hv i hi], ?_⟩
      have bd : d₂₁ A (single (g,h) a) ∈ boundaries₁ A := ⟨_, rfl⟩
      rw [d₂₁_single] at bd
      convert (boundaries₁ A).sub_mem ((boundaries₁ A).add_mem bu bv) bd using 1
      abel
    | inv g _ ig =>
      intro a
      obtain ⟨u, hu, bu⟩ := ig (A.ρ g a)
      refine ⟨-u, fun i hi => by simp [hu i hi], ?_⟩
      convert (boundaries₁ A).sub_mem
        (single_ρ_self_add_single_inv_mem_boundaries₁ (A := A) g a) bu using 1
      abel

private theorem present [Finite H] {p : ℕ} (hp : p.Prime) (hH : IsPGroup p H)
    (A : Rep ℤ H) [Finite A] : smallPresentation p A := by
  classical
  obtain ⟨S, hs, hgen⟩ := generators hp hH
  have reps (z : H1 A) : ∃ x : cycles₁ A, (∀ g ∉ S, x.val g = 0) ∧ H1π A x = z := by
    induction z using H1_induction_on with
    | h x =>
      obtain ⟨y, hy, hb⟩ := reduceChain A S hgen x.val
      have cy : y ∈ cycles₁ A := by
        have h := (cycles₁ A).sub_mem x.property (boundaries₁_le_cycles₁ A hb)
        rwa [sub_sub_cancel] at h
      exact ⟨⟨y, cy⟩, hy, ((H1π_eq_iff x ⟨y, cy⟩).mpr hb).symm⟩
  have witnesses := reps
  choose r hr he using witnesses
  let f : H1 A → (↥S → A) := fun z g => (r z).val g.val
  have inj : Function.Injective f := by
    intro x y h
    have eq : r x = r y := by
      apply Subtype.ext
      ext g
      by_cases hg : g ∈ S
      · exact congrFun h ⟨g, hg⟩
      · rw [hr x g hg, hr y g hg]
    exact (he x).symm.trans ((congrArg (H1π A) eq).trans (he y))
  refine ⟨Finite.of_injective f inj, ?_, S, hs, hgen, reps, fun x y => H1π_eq_iff x y⟩
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe]
  exact Nat.pow_le_pow_right Nat.card_pos hs

theorem OMA.solution : type_of% @OMA.S_mo_219896_c2.main := by
  intro G _ _ p hp hG N _
  exact ⟨present hp hG _, present hp (hG.to_quotient N) _⟩
