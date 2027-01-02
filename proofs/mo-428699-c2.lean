import OMAStatements.S_mo_428699_c2

open OMA.S_mo_428699_c2

private lemma same_coset {G : Type} [Group G] (g x y : G)
    (h : (x : G ⧸ Subgroup.zpowers g) = (y : G ⧸ Subgroup.zpowers g)) :
    ∃ k : ℤ, y = x * g ^ k := by
  rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk]; group⟩

private lemma fiber_le {G : Type} [Group G] (S : Finset G) (hS : NoSolution S) (g : G)
    (c : G ⧸ Subgroup.zpowers g) [DecidablePred fun x : G => (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g) = c] :
    (S.filter fun x : G => (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g) = c).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  rw [Finset.mem_filter] at hx hy hz
  obtain ⟨m, hm⟩ := same_coset g x y (hx.2.trans hy.2.symm)
  obtain ⟨k, hk⟩ := same_coset g x z (hx.2.trans hz.2.symm)
  apply hS x hx.1 y hy.1 z hz.1 hxy hyz hxz
  rw [hm, hk]
  group

private lemma part1 (G : Type) [Group G] [Fintype G] (S : Finset G) (hS : NoSolution S)
    (g : G) : S.card * orderOf g ≤ 2 * Fintype.card G := by
  classical
  set H := Subgroup.zpowers g
  have h1 : S.card = ∑ c : G ⧸ H, (S.filter fun x : G => (QuotientGroup.mk x : G ⧸ H) = c).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  have h2 : S.card ≤ 2 * Fintype.card (G ⧸ H) := by
    rw [h1]
    calc ∑ c : G ⧸ H, (S.filter fun x : G => (QuotientGroup.mk x : G ⧸ H) = c).card
        ≤ ∑ _c : G ⧸ H, 2 := Finset.sum_le_sum fun c _ => fiber_le S hS g c
      _ = 2 * Fintype.card (G ⧸ H) := by simp [mul_comm]
  have h3 : Fintype.card (G ⧸ H) * orderOf g = Fintype.card G := by
    have := H.index_mul_card
    rw [Nat.card_zpowers] at this
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact this
  calc S.card * orderOf g ≤ 2 * Fintype.card (G ⧸ H) * orderOf g :=
        Nat.mul_le_mul_right _ h2
    _ = 2 * Fintype.card G := by rw [mul_assoc, h3]

private lemma part2 (n : ℕ) (S : Finset (DihedralGroup (n + 1))) (hS : NoSolution S) :
    S.card ≤ 4 := by
  have := part1 _ S hS (DihedralGroup.r 1)
  rw [DihedralGroup.orderOf_r_one, DihedralGroup.card] at this
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_428699_c2.main :=
  ⟨part1, part2⟩
