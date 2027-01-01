import OMAStatements.S_mo_90084_c2

open Finset OMA.S_mo_90084_c2

namespace PairedRows

variable {A : Type} [DecidableEq A] {n : ℕ}

private theorem inj (f : Fin n → A) (h : (univ.image f).card = n) :
    Function.Injective f := by
  have hi := card_image_iff.mp (show (univ.image f).card = univ.card by simpa using h)
  exact fun _ _ e => hi (mem_univ _) (mem_univ _) e

private theorem full (f : Fin n → A) (s : Finset A) (hs : s.card = n)
    (hi : Function.Injective f) (hm : ∀ i, f i ∈ s) : univ.image f = s := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun i _ => hm i
  · simp [card_image_of_injective _ hi, hs]

private theorem blocks {R C : Fin n → Finset A} (hr : ∀ i, (R i).card = n)
    (hc : ∀ j, (C j).card = n) {p : Fin n → Fin n} (hp : Function.Involutive p)
    (M : Fin n → Fin n → A) (r : ∀ i, univ.image (M i) = R i)
    (c : ∀ j, (univ.image fun i => M i j) = C j) : PairedHall R C p := by
  have ci (j) : Function.Injective (fun i => M i j) :=
    inj _ (by rw [c, hc])
  have cm (i j) : M i j ∈ C j := by
    rw [← c j]
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  refine ⟨fun i j => {M i j, M (p i) j}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [hp i, pair_comm (M (p i) j) (M i j)]
  · intro i j
    exact insert_subset (cm i j) (singleton_subset_iff.mpr (cm (p i) j))
  · intro i j
    by_cases h : p i = i
    · simp [h]
    · rw [if_neg h]
      exact card_pair (fun e => h ((ci j e).symm))
  · intro i k j h₁ h₂
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h₁ (ci j (hy.symm.trans hx))
    · exact h₂ (by rw [← ci j (hy.symm.trans hx), hp k])
    · exact h₂ (ci j (hy.symm.trans hx))
    · exact h₁ (hp.injective (ci j (hy.symm.trans hx)))
  · intro i x hx
    rw [← r i] at hx
    obtain ⟨j, _, hj⟩ := mem_image.mp hx
    refine ⟨j, by simp [hj], ?_⟩
    intro h hx'
    rw [← r (p i)] at hx'
    obtain ⟨k, _, hk⟩ := mem_image.mp hx'
    refine ⟨k, ?_, by simp [hk]⟩
    rintro rfl
    exact h (ci _ (hk.trans hj.symm))
  · intro i
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mpr
    refine ⟨M i, inj _ (by rw [r, hr]), fun j => mem_inter.mpr ⟨by simp, ?_⟩⟩
    rw [← r i]
    exact mem_image_of_mem _ (mem_univ _)

private theorem other (s : Finset A) (x : A) (hx : x ∈ s) (h : s.card = 2) :
    ∃ y ∈ s, x ≠ y ∧ ∀ z ∈ s, z = x ∨ z = y := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, by simp, hab, by simp⟩
  · exact ⟨a, by simp, hab.symm, by simp [or_comm]⟩

end PairedRows

open PairedRows

theorem OMA.solution : type_of% @OMA.S_mo_90084_c2.main := by
  intro A inst n R C hr hc p hp
  constructor
  · rintro ⟨M, r, c⟩
    exact blocks hr hc hp M r c
  rintro ⟨B, symmB, sub, size, sep, cover, hall⟩
  choose f fi fm using fun i =>
    (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp (hall i)
  have fb (i j) := (mem_inter.mp (fm i j)).1
  have fr (i j) := (mem_inter.mp (fm i j)).2
  have rest (i j) : ∃ y ∈ B i j, p i ≠ i →
      f i j ≠ y ∧ ∀ z ∈ B i j, z = f i j ∨ z = y := by
    by_cases h : p i = i
    · exact ⟨f i j, fb i j, fun hn => (hn h).elim⟩
    obtain ⟨y, hy, hxy⟩ := other _ _ (fb i j) (by rw [size, if_neg h])
    exact ⟨y, hy, fun _ => hxy⟩
  choose g gb go using rest
  -- The unchosen entries cover every symbol of the partner row.
  have gr (i) (h : p i ≠ i) : univ.image (g i) = R (p i) := by
    have incl : R (p i) ⊆ univ.image (g i) := by
      intro x hx
      obtain ⟨j, hj, more⟩ := cover (p i) x hx
      rw [symmB] at hj
      rcases (go i j h).2 x hj with e | e
      · rw [hp i] at more
        obtain ⟨k, ne, hk⟩ := more (Ne.symm h) (e.symm ▸ fr i j)
        rw [symmB] at hk
        rcases (go i k h).2 x hk with ek | ek
        · exact (ne (fi i (ek.symm.trans e))).elim
        · exact mem_image.mpr ⟨k, mem_univ _, ek.symm⟩
      · exact mem_image.mpr ⟨j, mem_univ _, e.symm⟩
    exact (eq_of_subset_of_card_le incl (by rw [hr]; simpa using
      (card_image_le (s := univ) (f := g i)))).symm
  let M := fun i j => if i ≤ p i then f i j else g (p i) j
  have mb (i j) : M i j ∈ B i j := by
    unfold M
    split
    · exact fb i j
    · rw [← symmB i j]
      exact gb _ _
  have diff (i j) (h : i < p i) : M i j ≠ M (p i) j := by
    simpa only [M, hp i, if_pos h.le, if_neg (not_le.mpr h)] using (go i j h.ne').1
  refine ⟨M, ?_, ?_⟩
  · intro i
    by_cases h : i ≤ p i
    · simpa only [M, if_pos h] using full (f i) (R i) (hr i) (fi i) (fr i)
    · have hg := gr (p i) (by rw [hp i]; exact ne_of_not_le h)
      rw [hp i] at hg
      simpa only [M, if_neg h] using hg
  · intro j
    apply full _ _ (hc j) _ (fun i => sub i j (mb i j))
    intro i k e
    change M i j = M k j at e
    by_cases he : k = i
    · exact he.symm
    by_cases hk : k = p i
    · subst k
      rcases lt_or_gt_of_ne he with h | h
      · exact (diff (p i) j (by rwa [hp i]) (by rw [hp i]; exact e.symm)).elim
      · exact (diff i j h e).elim
    · exact (disjoint_left.mp (sep i k j he hk) (mb i j) (e.symm ▸ mb k j)).elim
