import OMAStatements.S_mo_194006_c2

open scoped BigOperators
open OMA.S_mo_194006_c2

namespace OMA.P_mo_194006_c2

/-! ### Part 1: Parent `U_{2,3}` statement verbatim -/

lemma parent_u23 : ∀ B₁ B₂ : Finset (Fin 3), B₁.card = 2 → B₂.card = 2 →
    ∃ f : Equiv.Perm (Fin 3), B₁.image f = B₂ ∧
      ∀ X : Finset (Fin 3), X ⊆ B₁ → ((B₁ \ X) ∪ X.image f).card = 2 := by
  decide

/-! ### Part 2: General `IsSBO` / `IsBO` properties -/

lemma isSBO_iff_symm {α : Type} [DecidableEq α] (M : FinsetMatroid α) :
    M.IsSBO ↔ M.IsSBOSymm := by
  constructor
  · intro h B₁ B₂ h1 h2
    obtain ⟨f, hbij, hexch⟩ := h B₁ B₂ h1 h2
    refine ⟨f, hbij, fun X hX => ⟨hexch X hX, ?_⟩⟩
    have hY := hexch (B₁ \ X) Finset.sdiff_subset
    have heq : (B₁ \ (B₁ \ X)) ∪ (B₁ \ X).image f = (B₂ \ X.image f) ∪ X := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro (⟨hB1, hn⟩ | ⟨a, ⟨ha1, haX⟩, rfl⟩)
        · right; by_contra h; exact hn ⟨hB1, h⟩
        · left
          refine ⟨hbij.mapsTo ha1, ?_⟩
          rintro ⟨b, hbX, hfb⟩
          exact haX ((hbij.injOn (hX hbX) ha1 hfb) ▸ hbX)
      · rintro (⟨hz2, hnot⟩ | hzX)
        · right
          obtain ⟨a, ha1, rfl⟩ := hbij.surjOn hz2
          exact ⟨a, ⟨ha1, fun haX => hnot ⟨a, haX, rfl⟩⟩, rfl⟩
        · left; exact ⟨hX hzX, fun h => h.2 hzX⟩
    rwa [heq] at hY
  · intro h B₁ B₂ h1 h2
    obtain ⟨f, hbij, hexch⟩ := h B₁ B₂ h1 h2
    exact ⟨f, hbij, fun X hX => (hexch X hX).1⟩

lemma isSBO_to_isBO {α : Type} [DecidableEq α] (M : FinsetMatroid α) (h : M.IsSBO) :
    M.IsBO := by
  have hs := (isSBO_iff_symm M).mp h
  intro B₁ B₂ h1 h2
  obtain ⟨f, hbij, hexch⟩ := hs B₁ B₂ h1 h2
  refine ⟨f, hbij, fun e he => ?_⟩
  have heq := hexch {e} (Finset.singleton_subset_iff.mpr he)
  have hL : (B₁ \ {e}) ∪ ({e} : Finset α).image f = insert (f e) (B₁.erase e) := by
    ext x; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
  have hR : (B₂ \ ({e} : Finset α).image f) ∪ {e} = insert e (B₂.erase (f e)) := by
    ext x; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
  rwa [hL, hR] at heq

lemma isUniform_isSBO {α : Type} [DecidableEq α] (M : FinsetMatroid α) (r : ℕ)
    (hU : M.IsUniform r) : M.IsSBO := by
  intro B₁ B₂ h1 h2
  have hcard_base : ∀ B, M.IsBase B → B.card = min r M.ground.card := fun B hB => by
    have hsub : B ⊆ M.ground := M.indep_sub B hB.1
    have hle_r : B.card ≤ r := (hU B hsub).mp hB.1
    have hle_g : B.card ≤ M.ground.card := Finset.card_le_card hsub
    refine le_antisymm (le_min hle_r hle_g) ?_
    by_contra hlt
    push Not at hlt
    have hlt_r : B.card < r := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_g : B.card < M.ground.card := lt_of_lt_of_le hlt (min_le_right _ _)
    have hne : (M.ground \ B).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hsub]; omega)
    obtain ⟨e, he⟩ := hne
    have he' := Finset.mem_sdiff.mp he
    have hind : M.Indep (insert e B) := (hU _ (Finset.insert_subset he'.1 hsub)).mpr (by
      rw [Finset.card_insert_of_notMem he'.2]; omega)
    exact hB.2 e he'.1 he'.2 hind
  have hc1 := hcard_base B₁ h1
  have hc2 := hcard_base B₂ h2
  have hcard_eq : (B₁ \ B₂).card = (B₂ \ B₁).card := by
    have h1' : (B₁ \ B₂).card + (B₁ ∩ B₂).card = B₁.card := Finset.card_sdiff_add_card_inter B₁ B₂
    have h2' : (B₂ \ B₁).card + (B₁ ∩ B₂).card = B₂.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B₂ B₁
    omega
  have e : {x // x ∈ B₁ \ B₂} ≃ {y // y ∈ B₂ \ B₁} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcard_eq)
  classical
  let f : α → α := fun x => if hx : x ∈ B₁ \ B₂ then (e ⟨x, hx⟩).val else x
  have hbij : Set.BijOn f (B₁ : Set α) (B₂ : Set α) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · by_cases h2' : x ∈ B₂
      · simp [f, Finset.mem_sdiff, h2']
      · have hsd : x ∈ B₁ \ B₂ := Finset.mem_sdiff.mpr ⟨hx, h2'⟩
        simp only [f, dif_pos hsd]
        exact (Finset.mem_sdiff.mp (e ⟨x, hsd⟩).property).1
    · by_cases hxs : x ∈ B₁ \ B₂ <;> by_cases hys : y ∈ B₁ \ B₂
      · simp only [f, dif_pos hxs, dif_pos hys] at hxy
        exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
      · simp only [f, dif_pos hxs, dif_neg hys] at hxy
        exact absurd (hxy.symm ▸ hy) (Finset.mem_sdiff.mp (e ⟨x, hxs⟩).property).2
      · simp only [f, dif_neg hxs, dif_pos hys] at hxy
        exact absurd (hxy ▸ hx) (Finset.mem_sdiff.mp (e ⟨y, hys⟩).property).2
      · simpa only [f, dif_neg hxs, dif_neg hys] using hxy
    · by_cases hy1 : y ∈ B₁
      · exact ⟨y, hy1, by simp [f, Finset.mem_sdiff]; intro _ hnb; exact absurd hy hnb⟩
      · have hsd : y ∈ B₂ \ B₁ := Finset.mem_sdiff.mpr ⟨hy, hy1⟩
        refine ⟨(e.symm ⟨y, hsd⟩).val, (Finset.mem_sdiff.mp (e.symm ⟨y, hsd⟩).property).1, ?_⟩
        simp only [f, dif_pos (e.symm ⟨y, hsd⟩).property]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hsd⟩)
  refine ⟨f, hbij, fun X hX => ?_⟩
  let S := (B₁ \ X) ∪ X.image f
  have hsub : S ⊆ M.ground := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1' | h2'
    · exact M.indep_sub B₁ h1.1 (Finset.mem_sdiff.mp h1').1
    · rcases Finset.mem_image.mp h2' with ⟨a, ha, rfl⟩
      exact M.indep_sub B₂ h2.1 (hbij.mapsTo (hX ha))
  have hdisj : Disjoint (B₁ \ X) (X.image f) := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    have ⟨hzB1, hzX⟩ := Finset.mem_sdiff.mp hz1
    rcases Finset.mem_image.mp hz2 with ⟨a, haX, hfa⟩
    by_cases has : a ∈ B₁ \ B₂
    · simp only [f, dif_pos has] at hfa
      have hfz2 : z ∈ B₂ \ B₁ := hfa ▸ (e ⟨a, has⟩).property
      exact (Finset.mem_sdiff.mp hfz2).2 hzB1
    · simp only [f, dif_neg has] at hfa
      exact hzX (hfa ▸ haX)
  have hScard : S.card = B₁.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (hbij.injOn.mono hX),
      Finset.card_sdiff_add_card_eq_card hX]
  refine ⟨(hU S hsub).mpr (by rw [hScard, hc1]; exact min_le_left _ _), fun z hzG hzS hI => ?_⟩
  have hle_r := (hU _ (Finset.insert_subset hzG hsub)).mp hI
  rw [Finset.card_insert_of_notMem hzS, hScard, hc1] at hle_r
  have hle_g : (insert z S).card ≤ M.ground.card := Finset.card_le_card (Finset.insert_subset hzG hsub)
  rw [Finset.card_insert_of_notMem hzS, hScard, hc1] at hle_g
  omega

lemma isBO_fixes_inter {α : Type} [DecidableEq α] (M : FinsetMatroid α)
    (B₁ B₂ : Finset α) (f : α → α) (h1 : M.IsBase B₁) (_h2 : M.IsBase B₂)
    (hbij : Set.BijOn f (B₁ : Set α) (B₂ : Set α))
    (hexch : ∀ e ∈ B₁, M.IsBase (insert (f e) (B₁.erase e))) :
    ∀ e ∈ B₁ ∩ B₂, f e = e := by
  have hcard_le : ∀ B, M.IsBase B → B.card = B₁.card := fun B hB => by
    have hle : ∀ X Y, M.IsBase X → M.IsBase Y → X.card ≤ Y.card := fun X Y hX hY => by
      by_contra hlt
      push Not at hlt
      obtain ⟨e, he, hI⟩ := M.indep_aug Y X hY.1 hX.1 hlt
      exact hY.2 e (M.indep_sub X hX.1 (Finset.mem_sdiff.mp he).1) (Finset.mem_sdiff.mp he).2 hI
    exact le_antisymm (hle B B₁ hB h1) (hle B₁ B h1 hB)
  intro e he
  have he1 : e ∈ B₁ := (Finset.mem_inter.mp he).1
  have he2 : e ∈ B₂ := (Finset.mem_inter.mp he).2
  by_contra hne
  obtain ⟨e', he'1, hfe'⟩ := hbij.surjOn he2
  have he'_ne : e' ≠ e := fun h => hne (h ▸ hfe')
  have hmem : e ∈ B₁.erase e' := Finset.mem_erase.mpr ⟨he'_ne.symm, he1⟩
  have hbase := hexch e' he'1
  rw [hfe', Finset.insert_eq_of_mem hmem] at hbase
  have hc := hcard_le (B₁.erase e') hbase
  have hc_lt : (B₁.erase e').card < B₁.card := Finset.card_erase_lt_of_mem he'1
  omega

/-! ### Part 3: Cycle matroid `M(K_4)` -/

lemma isTriangleK4_iff (Z : Finset (Fin 6)) :
    isTriangleK4 Z = true ↔ Z = {0, 1, 3} ∨ Z = {0, 2, 4} ∨ Z = {1, 2, 5} ∨ Z = {3, 4, 5} := by
  simp [isTriangleK4]

lemma isTriangleK4_card (Z : Finset (Fin 6)) (h : isTriangleK4 Z = true) : Z.card = 3 := by
  rcases (isTriangleK4_iff Z).mp h with rfl | rfl | rfl | rfl <;> decide

lemma rankK4_mono (Z₁ Z₂ : Finset (Fin 6)) (hsub : Z₁ ⊆ Z₂) : rankK4 Z₁ ≤ rankK4 Z₂ := by
  have hc : Z₁.card ≤ Z₂.card := Finset.card_le_card hsub
  unfold rankK4
  by_cases h1 : Z₁.card ≤ 2
  · by_cases h2 : Z₂.card ≤ 2
    · simp only [h1, h2, ↓reduceIte]; exact hc
    · by_cases ht2 : isTriangleK4 Z₂ = true
      · simp only [h1, h2, ht2, ↓reduceIte]
      · simp only [h1, h2, ht2, Bool.false_eq_true, ↓reduceIte]; omega
  · have h2 : ¬ Z₂.card ≤ 2 := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases ht1 : isTriangleK4 Z₁ = true
    · simp only [ht1, ↓reduceIte]
      split_ifs <;> omega
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
      by_cases ht2 : isTriangleK4 Z₂ = true
      · have hcard2 : Z₂.card = 3 := isTriangleK4_card Z₂ ht2
        have heq : Z₁ = Z₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst heq; exact absurd ht2 ht1
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl

lemma rankK4_le_card : ∀ Z : Finset (Fin 6), rankK4 Z ≤ Z.card := by
  intro Z; unfold rankK4; split_ifs <;> omega

lemma rankK4_le_three : ∀ Z : Finset (Fin 6), rankK4 Z ≤ 3 := by
  intro Z; unfold rankK4; split_ifs <;> omega

lemma rankK4_insert_le (Z : Finset (Fin 6)) (e : Fin 6) :
    rankK4 (insert e Z) ≤ rankK4 Z + 1 := by
  by_cases he : e ∈ Z
  · rw [Finset.insert_eq_of_mem he]; omega
  · have hc : (insert e Z).card = Z.card + 1 := Finset.card_insert_of_notMem he
    unfold rankK4
    by_cases h1 : Z.card ≤ 2
    · split_ifs <;> omega
    · by_cases ht1 : isTriangleK4 Z = true
      · simp only [h1, ht1, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, ht1, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

lemma rankK4_sub_card_mono (Z₁ Z₂ : Finset (Fin 6)) (hsub : Z₁ ⊆ Z₂) :
    Z₁.card - rankK4 Z₁ ≤ Z₂.card - rankK4 Z₂ := by
  have hdiff : rankK4 Z₂ - rankK4 Z₁ ≤ (Z₂ \ Z₁).card := by
    have hgen : ∀ S : Finset (Fin 6), rankK4 (Z₁ ∪ S) - rankK4 Z₁ ≤ S.card := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 : Z₁ ∪ insert a s = insert a (Z₁ ∪ s) := by ext x; simp
        rw [h1, Finset.card_insert_of_notMem ha]
        have hstep := rankK4_insert_le (Z₁ ∪ s) a
        omega
    have hu : Z₁ ∪ (Z₂ \ Z₁) = Z₂ := Finset.union_sdiff_of_subset hsub
    simpa [hu] using hgen (Z₂ \ Z₁)
  have hsd : (Z₂ \ Z₁).card = Z₂.card - Z₁.card := Finset.card_sdiff_of_subset hsub
  have hc1 := rankK4_le_card Z₁
  have hc2 := rankK4_le_card Z₂
  have hc := Finset.card_le_card hsub
  omega

lemma two_le_tri_eq (T₁ T₂ : Finset (Fin 6)) (h₁ : isTriangleK4 T₁ = true)
    (h₂ : isTriangleK4 T₂ = true) (h : 2 ≤ (T₁ ∩ T₂).card) : T₁ = T₂ := by
  rcases (isTriangleK4_iff T₁).mp h₁ with rfl | rfl | rfl | rfl <;>
  rcases (isTriangleK4_iff T₂).mp h₂ with rfl | rfl | rfl | rfl <;>
  first | rfl | exact absurd h (by decide)

lemma rankK4_aug (X Y : Finset (Fin 6)) (hlt : rankK4 X < rankK4 Y) :
    ∃ e ∈ Y \ X, rankK4 (insert e X) = rankK4 X + 1 := by
  have hne_sdiff : (Y \ X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have := rankK4_mono Y X h; omega
  by_cases h1 : X.card ≤ 1
  · obtain ⟨e, he⟩ := hne_sdiff
    refine ⟨e, he, ?_⟩
    have hc : (insert e X).card = X.card + 1 := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2
    unfold rankK4
    rw [if_pos (by rw [hc]; omega), if_pos (by omega), hc]
  · by_cases h2 : X.card = 2
    · have hrX : rankK4 X = 2 := by unfold rankK4; simp [h2]
      have hrY : rankK4 Y = 3 := by have := rankK4_le_three Y; omega
      have hYcard : 3 ≤ Y.card := by
        have := rankK4_le_card Y; omega
      have hYnt : isTriangleK4 Y = false := by
        by_contra h
        have ht : isTriangleK4 Y = true := Bool.eq_true_of_not_eq_false h
        have hY3 : ¬ Y.card ≤ 2 := by omega
        unfold rankK4 at hrY; simp [hY3, ht] at hrY
      have hex : ∃ e ∈ Y \ X, isTriangleK4 (insert e X) = false := by
        by_contra hall
        push Not at hall
        have hall' : ∀ e ∈ Y \ X, isTriangleK4 (insert e X) = true :=
          fun e he => Bool.eq_true_of_not_eq_false (hall e he)
        obtain ⟨e₀, he₀⟩ := hne_sdiff
        have huniq : ∀ e ∈ Y \ X, e = e₀ := fun e he => by
          have hsub_i : X ⊆ insert e X ∩ insert e₀ X :=
            Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
          have heqT := two_le_tri_eq (insert e X) (insert e₀ X) (hall' e he) (hall' e₀ he₀)
            (le_trans (by omega : 2 ≤ X.card) (Finset.card_le_card hsub_i))
          have hmem : e ∈ insert e₀ X := heqT ▸ Finset.mem_insert_self e X
          exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp he).2
        have hYsub : Y ⊆ insert e₀ X := fun z hz => by
          by_cases hzX : z ∈ X
          · exact Finset.mem_insert_of_mem hzX
          · exact Finset.mem_insert.mpr (Or.inl (huniq z (Finset.mem_sdiff.mpr ⟨hz, hzX⟩)))
        have hYeq : Y = insert e₀ X := Finset.eq_of_subset_of_card_le hYsub (by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he₀).2]; omega)
        rw [hYeq] at hYnt; rw [hall' e₀ he₀] at hYnt; cases hYnt
      obtain ⟨e, he, hnt⟩ := hex
      refine ⟨e, he, ?_⟩
      have hc : (insert e X).card = 3 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2, h2]
      unfold rankK4; simp [hc, hnt, h2]
    · by_cases htX : isTriangleK4 X = true
      · have hrX : rankK4 X = 2 := by unfold rankK4; rw [if_neg (by omega : ¬ X.card ≤ 2), if_pos htX]
        have hXc : X.card = 3 := isTriangleK4_card X htX
        obtain ⟨e, he⟩ := hne_sdiff
        refine ⟨e, he, ?_⟩
        have hc : (insert e X).card = 4 := by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2, hXc]
        have hnt : isTriangleK4 (insert e X) = false := by
          by_contra h
          have := isTriangleK4_card _ (Bool.eq_true_of_not_eq_false h); omega
        unfold rankK4; simp [hc, hnt, hXc, htX]
      · have hrX : rankK4 X = 3 := by
          have hnt : isTriangleK4 X = false := Bool.eq_false_iff.mpr htX
          unfold rankK4; simp [show ¬ X.card ≤ 2 by omega, hnt]
        have := rankK4_le_three Y; omega

lemma rankK4_indep_iff_acyclic : ∀ Z : Finset (Fin 6),
    rankK4 Z = Z.card ↔ (k4Subgraph Z).IsAcyclic := by
  have edge_mem_of_sym2 : ∀ (Z : Finset (Fin 6)) (g : Sym2 (Fin 4) → Fin 6),
      g = (fun s =>
        if s = s(0, 1) then 0 else if s = s(0, 2) then 1 else if s = s(0, 3) then 2
        else if s = s(1, 2) then 3 else if s = s(1, 3) then 4 else 5) →
      ∀ s : Sym2 (Fin 4), (∀ u v, s = s(u, v) → (k4Subgraph Z).Adj u v) →
        g s ∈ Z ∧ ∃ u v, s = s(u, v) ∧ (edgeK4 (g s) = (u, v) ∨ edgeK4 (g s) = (v, u)) := by
    intro Z g hg s hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨e, he, hor⟩ := hs u v rfl
      have hge : g s(u, v) = e := by
        subst hg
        fin_cases e <;> rcases hor with h | h <;>
          cases Prod.mk.inj h with
          | intro hu hv => subst hu hv; decide
      exact ⟨hge ▸ he, u, v, rfl, hge ▸ hor⟩
  intro Z
  have hcard_le_3 : rankK4 Z = Z.card ↔ Z.card ≤ 2 ∨ (Z.card = 3 ∧ isTriangleK4 Z = false) := by
    revert Z; decide
  rw [hcard_le_3]
  constructor
  · intro h v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have he_inj : p.edges.Nodup := hp.edges_nodup
    let g : Sym2 (Fin 4) → Fin 6 := fun s =>
      if s = s(0, 1) then 0 else if s = s(0, 2) then 1 else if s = s(0, 3) then 2
      else if s = s(1, 2) then 3 else if s = s(1, 3) then 4 else 5
    have hedge_info : ∀ s ∈ p.edges, g s ∈ Z ∧
        ∃ u v', s = s(u, v') ∧ (edgeK4 (g s) = (u, v') ∨ edgeK4 (g s) = (v', u)) := fun s hs =>
      edge_mem_of_sym2 Z g rfl s fun u v' huv => by
        subst huv; exact SimpleGraph.Walk.adj_of_mem_edges p hs
    have hsub : p.edges.toFinset.card ≤ Z.card := by
      refine le_trans ?_ (Finset.card_le_card (Finset.image_subset_iff.mpr fun s hs =>
        (hedge_info s (List.mem_toFinset.mp hs)).1))
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      obtain ⟨_, u1, v1, ha_eq, h1⟩ := hedge_info a (List.mem_toFinset.mp ha)
      obtain ⟨_, u2, v2, hb_eq, h2⟩ := hedge_info b (List.mem_toFinset.mp hb)
      rw [ha_eq, hb_eq]
      rw [hab] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have := h1.symm.trans h2
        cases Prod.mk.inj this with | intro hu hv => rw [hu, hv]
      · have := h1.symm.trans h2
        cases Prod.mk.inj this with | intro hu hv => rw [hu, hv, Sym2.eq_swap]
      · have := h1.symm.trans h2
        cases Prod.mk.inj this with | intro hu hv => rw [hu, hv, Sym2.eq_swap]
      · have := h1.symm.trans h2
        cases Prod.mk.inj this with | intro hu hv => rw [hu, hv]
    have hpc : p.edges.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup he_inj, SimpleGraph.Walk.length_edges]
    rcases h with h2 | ⟨h3, hnt⟩
    · omega
    · have hlen3 : p.length = 3 := by omega
      have htri : isTriangleK4 Z = true := by
        cases p with
        | nil => simp at hlen3
        | @cons _ b _ h1 p1 =>
          cases p1 with
          | nil => simp at hlen3
          | @cons _ c _ h2 p2 =>
            cases p2 with
            | nil => simp at hlen3
            | @cons _ _ _ h3 p3 =>
              cases p3 with
              | cons _ _ => simp at hlen3
              | nil =>
                have hne_vb : v ≠ b := h1.ne
                have hne_bc : b ≠ c := h2.ne
                have hne_cv : c ≠ v := h3.ne
                have h3card : ({v, b, c} : Finset (Fin 4)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne_vb, hne_cv.symm]),
                    Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
                have hex_d : ∃ d : Fin 4, d ≠ v ∧ d ≠ b ∧ d ≠ c := by
                  have hne : (Finset.univ \ ({v, b, c} : Finset (Fin 4))).Nonempty :=
                    Finset.card_pos.mp (by
                      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h3card]; decide)
                  obtain ⟨d, hd⟩ := hne
                  have hd' := (Finset.mem_sdiff.mp hd).2
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
                  exact ⟨d, hd'.1, hd'.2.1, hd'.2.2⟩
                obtain ⟨d, hdv, hdb, hdc⟩ := hex_d
                obtain ⟨e1, he1, o1⟩ := h1
                obtain ⟨e2, he2, o2⟩ := h2
                obtain ⟨e3, he3, o3⟩ := h3
                let avoidEdge : Fin 4 → Finset (Fin 6)
                  | 0 => {3, 4, 5}
                  | 1 => {1, 2, 5}
                  | 2 => {0, 2, 4}
                  | 3 => {0, 1, 3}
                have havoid_mem : ∀ (e : Fin 6) (x y : Fin 4),
                    (edgeK4 e = (x, y) ∨ edgeK4 e = (y, x)) →
                    d ≠ x → d ≠ y → e ∈ avoidEdge d := fun e x y hor hdx hdy => by
                  have hpair : ∀ (e : Fin 6) (d : Fin 4),
                      d ≠ (edgeK4 e).1 → d ≠ (edgeK4 e).2 → e ∈ avoidEdge d := by decide
                  rcases hor with h | h
                  · exact hpair e d (by rw [h]; exact hdx) (by rw [h]; exact hdy)
                  · exact hpair e d (by rw [h]; exact hdy) (by rw [h]; exact hdx)
                have hsubA : ({e1, e2, e3} : Finset (Fin 6)) ⊆ avoidEdge d := fun e he => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl | rfl
                  · exact havoid_mem e v b o1 hdv hdb
                  · exact havoid_mem e b c o2 hdb hdc
                  · exact havoid_mem e c v o3 hdc hdv
                have hedge_sym : ∀ (e : Fin 6) (x y : Fin 4),
                    (edgeK4 e = (x, y) ∨ edgeK4 e = (y, x)) →
                    s(x, y) = s((edgeK4 e).1, (edgeK4 e).2) := fun e x y h => by
                  rcases h with h | h
                  · rw [h]
                  · rw [h, Sym2.eq_swap]
                have hne12 : e1 ≠ e2 := fun heq => by
                  have hs12 : s(v, b) = s(b, c) :=
                    (hedge_sym e1 v b o1).trans (heq ▸ (hedge_sym e2 b c o2).symm)
                  rcases Sym2.eq_iff.mp hs12 with ⟨h1', _⟩ | ⟨h1', _⟩
                  · exact hne_vb h1'
                  · exact hne_cv h1'.symm
                have hne13 : e1 ≠ e3 := fun heq => by
                  have hs13 : s(v, b) = s(c, v) :=
                    (hedge_sym e1 v b o1).trans (heq ▸ (hedge_sym e3 c v o3).symm)
                  rcases Sym2.eq_iff.mp hs13 with ⟨h1', _⟩ | ⟨_, h2'⟩
                  · exact hne_cv h1'.symm
                  · exact hne_bc h2'
                have hne23 : e2 ≠ e3 := fun heq => by
                  have hs23 : s(b, c) = s(c, v) :=
                    (hedge_sym e2 b c o2).trans (heq ▸ (hedge_sym e3 c v o3).symm)
                  rcases Sym2.eq_iff.mp hs23 with ⟨h1', _⟩ | ⟨h1', _⟩
                  · exact hne_bc h1'
                  · exact hne_vb h1'.symm
                have h3e : ({e1, e2, e3} : Finset (Fin 6)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
                    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
                have hZeq : Z = {e1, e2, e3} := (Finset.eq_of_subset_of_card_le (by
                  intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl | rfl <;> assumption) (by omega)).symm
                have hAeq : {e1, e2, e3} = avoidEdge d := Finset.eq_of_subset_of_card_le hsubA (by
                  have : (avoidEdge d).card = 3 := by fin_cases d <;> decide
                  omega)
                rw [hZeq, hAeq]
                fin_cases d <;> decide
      rw [hnt] at htri; cases htri
  · intro hacyc
    by_contra hnot
    -- Either `Z` contains a triangle or `Z.card ≥ 4` (which contains a triangle or 4-cycle!).
    have hcyc : (∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        (k4Subgraph Z).Adj a b ∧ (k4Subgraph Z).Adj b c ∧ (k4Subgraph Z).Adj c a) ∨
        (∃ a b c d : Fin 4, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
          (k4Subgraph Z).Adj a b ∧ (k4Subgraph Z).Adj b c ∧ (k4Subgraph Z).Adj c d ∧ (k4Subgraph Z).Adj d a) := by
      have hfin : ∀ Z' : Finset (Fin 6),
          ¬ (Z'.card ≤ 2 ∨ Z'.card = 3 ∧ isTriangleK4 Z' = false) →
          ({0, 1, 3} ⊆ Z' ∨ {0, 2, 4} ⊆ Z' ∨ {1, 2, 5} ⊆ Z' ∨ {3, 4, 5} ⊆ Z' ∨
           {0, 1, 4, 5} ⊆ Z' ∨ {0, 2, 3, 5} ⊆ Z' ∨ {1, 2, 3, 4} ⊆ Z') := by decide
      rcases hfin Z hnot with h | h | h | h | h | h | h
      · exact Or.inl ⟨0, 1, 2, by decide, by decide, by decide,
          ⟨0, h (by decide), Or.inl rfl⟩, ⟨3, h (by decide), Or.inl rfl⟩, ⟨1, h (by decide), Or.inr rfl⟩⟩
      · exact Or.inl ⟨0, 1, 3, by decide, by decide, by decide,
          ⟨0, h (by decide), Or.inl rfl⟩, ⟨4, h (by decide), Or.inl rfl⟩, ⟨2, h (by decide), Or.inr rfl⟩⟩
      · exact Or.inl ⟨0, 2, 3, by decide, by decide, by decide,
          ⟨1, h (by decide), Or.inl rfl⟩, ⟨5, h (by decide), Or.inl rfl⟩, ⟨2, h (by decide), Or.inr rfl⟩⟩
      · exact Or.inl ⟨1, 2, 3, by decide, by decide, by decide,
          ⟨3, h (by decide), Or.inl rfl⟩, ⟨5, h (by decide), Or.inl rfl⟩, ⟨4, h (by decide), Or.inr rfl⟩⟩
      · exact Or.inr ⟨0, 1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
          ⟨0, h (by decide), Or.inl rfl⟩, ⟨4, h (by decide), Or.inl rfl⟩,
          ⟨5, h (by decide), Or.inr rfl⟩, ⟨1, h (by decide), Or.inr rfl⟩⟩
      · exact Or.inr ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          ⟨0, h (by decide), Or.inl rfl⟩, ⟨3, h (by decide), Or.inl rfl⟩,
          ⟨5, h (by decide), Or.inl rfl⟩, ⟨2, h (by decide), Or.inr rfl⟩⟩
      · exact Or.inr ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          ⟨1, h (by decide), Or.inl rfl⟩, ⟨3, h (by decide), Or.inr rfl⟩,
          ⟨4, h (by decide), Or.inl rfl⟩, ⟨2, h (by decide), Or.inr rfl⟩⟩
    rcases hcyc with ⟨a, b, c, hab, hbc, hca, e1, e2, e3⟩ | ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd, e1, e2, e3, e4⟩
    · let p : (k4Subgraph Z).Walk a a := .cons e1 (.cons e2 (.cons e3 .nil))
      refine hacyc p ?_
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [p, SimpleGraph.Walk.edges_cons, hab, hbc, hca, hab.symm, hca.symm]
      · simp [p]
      · simp [p, SimpleGraph.Walk.support_cons, hbc, hca, hab.symm]
    · let p : (k4Subgraph Z).Walk a a := .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
      refine hacyc p ?_
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [p, SimpleGraph.Walk.edges_cons, hab, hbc, hcd, hda, hac, hbd,
          hab.symm, hda.symm, hac.symm]
      · simp [p]
      · simp [p, SimpleGraph.Walk.support_cons, hbc, hcd, hda, hbd,
          hab.symm, hac.symm]

def MK4 : FinsetMatroid (Fin 6) where
  ground := Finset.univ
  Indep Z := rankK4 Z = Z.card
  indep_sub _ _ := Finset.subset_univ _
  indep_empty := by decide
  indep_subset X Y hXY hY := by
    have h1 : rankK4 Y = Y.card := hY
    have h2 := rankK4_le_card X
    have h4 := rankK4_sub_card_mono X Y hXY
    omega
  indep_aug X Y hX hY hlt := by
    have h1 : rankK4 X < rankK4 Y := by rw [hX, hY]; exact hlt
    obtain ⟨e, he, hr⟩ := rankK4_aug X Y h1
    refine ⟨e, he, ?_⟩
    rw [hr, hX, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2]

lemma MK4_isPaving : MK4.IsPaving 3 := by
  refine ⟨fun B hB => ?_, fun X _ hX => ?_⟩
  · have hle : B.card ≤ 3 := by rw [← hB.1]; exact rankK4_le_three B
    by_contra hne
    have hlt : B.card < 3 := lt_of_le_of_ne hle hne
    have haug : ∀ S : Finset (Fin 6), rankK4 S = S.card → S.card < 3 →
        ∃ e : Fin 6, e ∉ S ∧ rankK4 (insert e S) = (insert e S).card := by
      have : ∀ S : Finset (Fin 6), rankK4 S = S.card → S.card < 3 →
          ∃ e : Fin 6, e ∉ S ∧ rankK4 (insert e S) = (insert e S).card := by
        intro S hS hSl
        obtain ⟨e, he, hr⟩ := rankK4_aug S ({0, 1, 2} : Finset (Fin 6)) (by
          have : rankK4 {0, 1, 2} = 3 := by decide
          omega)
        exact ⟨e, (Finset.mem_sdiff.mp he).2, by
          rw [hr, hS, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2]⟩
      exact this
    obtain ⟨e, he, hI⟩ := haug B hB.1 hlt
    exact hB.2 e (Finset.mem_univ e) he hI
  · change rankK4 X = X.card
    simp only [rankK4, show X.card ≤ 2 by omega, ↓reduceIte]

lemma MK4_not_isBO : ¬ MK4.IsBO := by
  intro hBO
  let B₁ : Finset (Fin 6) := {0, 1, 5}
  let B₂ : Finset (Fin 6) := {2, 3, 4}
  have hB1 : MK4.IsBase B₁ := by
    refine ⟨(by decide : rankK4 B₁ = B₁.card), fun e _ he hI => ?_⟩
    have hc : (insert e B₁).card = 4 := by
      rw [Finset.card_insert_of_notMem he]; decide
    have hr := rankK4_le_three (insert e B₁)
    change rankK4 (insert e B₁) = (insert e B₁).card at hI; omega
  have hB2 : MK4.IsBase B₂ := by
    refine ⟨(by decide : rankK4 B₂ = B₂.card), fun e _ he hI => ?_⟩
    have hc : (insert e B₂).card = 4 := by
      rw [Finset.card_insert_of_notMem he]; decide
    have hr := rankK4_le_three (insert e B₂)
    change rankK4 (insert e B₂) = (insert e B₂).card at hI; omega
  obtain ⟨f, hbij, hexch⟩ := hBO B₁ B₂ hB1 hB2
  have hf0_mem : f 0 ∈ B₂ := hbij.mapsTo (by decide : (0 : Fin 6) ∈ B₁)
  have hf5_mem : f 5 ∈ B₂ := hbij.mapsTo (by decide : (5 : Fin 6) ∈ B₁)
  have hf0_ne2 : f 0 ≠ 2 := by
    intro h
    have hi : rankK4 (insert (f 0) (B₁.erase 0)) = (insert (f 0) (B₁.erase 0)).card := (hexch 0 (by decide)).1.1
    rw [h] at hi
    exact absurd hi (by decide)
  have hf0_ne3 : f 0 ≠ 3 := by
    intro h
    have hi : rankK4 (insert 0 (B₂.erase (f 0))) = (insert 0 (B₂.erase (f 0))).card := (hexch 0 (by decide)).2.1
    rw [h] at hi
    exact absurd hi (by decide)
  have hf5_ne3 : f 5 ≠ 3 := by
    intro h
    have hi : rankK4 (insert (f 5) (B₁.erase 5)) = (insert (f 5) (B₁.erase 5)).card := (hexch 5 (by decide)).1.1
    rw [h] at hi
    exact absurd hi (by decide)
  have hf5_ne2 : f 5 ≠ 2 := by
    intro h
    have hi : rankK4 (insert 5 (B₂.erase (f 5))) = (insert 5 (B₂.erase (f 5))).card := (hexch 5 (by decide)).2.1
    rw [h] at hi
    exact absurd hi (by decide)
  have hf0_eq4 : f 0 = 4 := by
    simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hf0_mem
    rcases hf0_mem with h | h | h
    · exact absurd h hf0_ne2
    · exact absurd h hf0_ne3
    · exact h
  have hf5_eq4 : f 5 = 4 := by
    simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hf5_mem
    rcases hf5_mem with h | h | h
    · exact absurd h hf5_ne2
    · exact absurd h hf5_ne3
    · exact h
  have h05 : (0 : Fin 6) = 5 := hbij.injOn (by decide) (by decide) (hf0_eq4.trans hf5_eq4.symm)
  exact absurd h05 (by decide)

/-! ### Part 4: Seymour-Walton paving construction `M(A, B, E(K_4))` -/

lemma leftPart_insert_inl {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) (i : Fin (2 * t)) :
    leftPart (insert (Sum.inl i) X) = insert i (leftPart X) := by
  ext j; simp [leftPart]

lemma leftPart_insert_inr {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) (e : Fin 6) :
    leftPart (insert (Sum.inr e) X) = leftPart X := by
  ext j; simp [leftPart]

lemma rightPart_insert_inl {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) (i : Fin (2 * t)) :
    rightPart (insert (Sum.inl i) X) = rightPart X := by
  ext e; simp [rightPart]

lemma rightPart_insert_inr {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) (e : Fin 6) :
    rightPart (insert (Sum.inr e) X) = insert e (rightPart X) := by
  ext f; simp [rightPart]

lemma card_eq_left_add_right {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) :
    X.card = (leftPart X).card + (rightPart X).card := by
  have hpart : X = (leftPart X).image Sum.inl ∪ (rightPart X).image Sum.inr := by
    ext z; cases z <;> simp [leftPart, rightPart]
  have hdisj : Disjoint ((leftPart X).image Sum.inl) ((rightPart X).image Sum.inr) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

lemma leftPart_subset {t : ℕ} {X Y : Finset (Fin (2 * t) ⊕ Fin 6)} (h : X ⊆ Y) :
    leftPart X ⊆ leftPart Y := fun _ hi => by
  simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h hi

lemma rightPart_subset {t : ℕ} {X Y : Finset (Fin (2 * t) ⊕ Fin 6)} (h : X ⊆ Y) :
    rightPart X ⊆ rightPart Y := fun _ he => by
  simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact h he

lemma rankK4_add_card_mono (Z₁ Z₂ : Finset (Fin 6)) (h : Z₁ ⊆ Z₂) :
    (Z₂.card - Z₁.card) ≥ rankK4 Z₂ - rankK4 Z₁ := by
  have := rankK4_sub_card_mono Z₁ Z₂ h
  have h1 := rankK4_le_card Z₁
  have h2 := rankK4_le_card Z₂
  have h3 := Finset.card_le_card h
  omega

def swMatroid (t : ℕ) (A : Finset (Fin (2 * t))) (_hA : A.card = t) :
    FinsetMatroid (Fin (2 * t) ⊕ Fin 6) where
  ground := Finset.univ
  Indep := swIndep t A
  indep_sub _ _ := Finset.subset_univ _
  indep_empty := by simp [swIndep, leftPart, rightPart, rankK4]
  indep_subset X Y hXY hY := by
    refine ⟨?_, le_trans (Finset.card_le_card hXY) hY.2⟩
    have hL : (leftPart X ∩ A).card ≤ (leftPart Y ∩ A).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right (leftPart_subset hXY))
    have hR := rankK4_sub_card_mono (rightPart X) (rightPart Y) (rightPart_subset hXY)
    have h1 := rankK4_le_card (rightPart X)
    have h2 := rankK4_le_card (rightPart Y)
    have hY1 := hY.1
    omega
  indep_aug X Y hX hY hlt := by
    have hcard_lt : ∀ z, z ∈ Y \ X → (insert z X).card ≤ t + 3 := fun z hz => by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz).2]; have := hY.2; omega
    by_cases hstrict : (leftPart X ∩ A).card + (rightPart X).card < t + rankK4 (rightPart X)
    · have hne : (Y \ X).Nonempty := Finset.card_pos.mp (by
        have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Y) (s₂ := X))
        have h3 := Finset.card_sdiff_add_card_inter Y X
        omega)
      obtain ⟨z, hz⟩ := hne
      refine ⟨z, hz, ?_, hcard_lt z hz⟩
      cases z with
      | inl i =>
        rw [leftPart_insert_inl, rightPart_insert_inl]
        have hi_le : (insert i (leftPart X) ∩ A).card ≤ (leftPart X ∩ A).card + 1 := by
          by_cases hi : i ∈ A
          · rw [Finset.insert_inter_of_mem hi]; exact Finset.card_insert_le _ _
          · rw [Finset.insert_inter_of_notMem hi]; omega
        omega
      | inr e =>
        rw [leftPart_insert_inr, rightPart_insert_inr]
        have hr_le : rankK4 (rightPart X) ≤ rankK4 (insert e (rightPart X)) :=
          rankK4_mono _ _ (Finset.subset_insert _ _)
        have hc_le : (insert e (rightPart X)).card ≤ (rightPart X).card + 1 :=
          Finset.card_insert_le _ _
        omega
    · have heqX : (leftPart X ∩ A).card + (rightPart X).card = t + rankK4 (rightPart X) :=
        le_antisymm hX.1 (not_lt.mp hstrict)
      -- Case 1: there is an element of `Y \ X` in `(Aᶜ).inl` (i.e. `B`).
      by_cases hB : ∃ i : Fin (2 * t), i ∉ A ∧ Sum.inl i ∈ Y \ X
      · obtain ⟨i, hiA, hmem⟩ := hB
        refine ⟨Sum.inl i, hmem, ?_, hcard_lt _ hmem⟩
        rw [leftPart_insert_inl, rightPart_insert_inl, Finset.insert_inter_of_notMem hiA]
        exact hX.1
      · push Not at hB
        -- Then `leftPart Y \ A ⊆ leftPart X \ A`, so `(leftPart Y \ A).card ≤ (leftPart X \ A).card`.
        have hBsub : leftPart Y \ A ⊆ leftPart X \ A := fun i hi => by
          have hi' := Finset.mem_sdiff.mp hi
          refine Finset.mem_sdiff.mpr ⟨?_, hi'.2⟩
          by_contra hnx
          have hmem : Sum.inl i ∈ Y \ X := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp hi'.1).2, fun h => hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          exact hB i hi'.2 hmem
        have hBcard : (leftPart Y \ A).card ≤ (leftPart X \ A).card := Finset.card_le_card hBsub
        have hsplitX : (leftPart X).card = (leftPart X ∩ A).card + (leftPart X \ A).card :=
          (Finset.card_inter_add_card_sdiff (leftPart X) A).symm
        have hsplitY : (leftPart Y).card = (leftPart Y ∩ A).card + (leftPart Y \ A).card :=
          (Finset.card_inter_add_card_sdiff (leftPart Y) A).symm
        have hcX := card_eq_left_add_right X
        have hcY := card_eq_left_add_right Y
        have hY1 := hY.1
        have hrlt : rankK4 (rightPart X) < rankK4 (rightPart Y) := by omega
        obtain ⟨e, he, hre⟩ := rankK4_aug (rightPart X) (rightPart Y) hrlt
        have he' := Finset.mem_sdiff.mp he
        have hmem : Sum.inr e ∈ Y \ X := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp he'.1).2, fun h => he'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        refine ⟨Sum.inr e, hmem, ?_, hcard_lt _ hmem⟩
        rw [leftPart_insert_inr, rightPart_insert_inr, hre,
          Finset.card_insert_of_notMem he'.2]
        omega

lemma swMatroid_isPaving (t : ℕ) (A : Finset (Fin (2 * t))) (hA : A.card = t) :
    (swMatroid t A hA).IsPaving (t + 3) := by
  have hrank_ge2 : ∀ Z : Finset (Fin 6), 2 ≤ Z.card → 2 ≤ rankK4 Z := by decide
  refine ⟨fun B hB => ?_, fun X _ hX => ⟨?_, le_of_lt hX⟩⟩
  · have hle : B.card ≤ t + 3 := hB.1.2
    by_contra hne
    have hlt : B.card < t + 3 := lt_of_le_of_ne hle hne
    let B0 : Finset (Fin (2 * t) ⊕ Fin 6) := A.image Sum.inl ∪ ({0, 1, 2} : Finset (Fin 6)).image Sum.inr
    have hB0_ind : (swMatroid t A hA).Indep B0 := by
      have hL : leftPart B0 = A := by ext i; simp [B0, leftPart]
      have hR : rightPart B0 = {0, 1, 2} := by ext e; simp [B0, rightPart]
      have hc : B0.card = t + 3 := by
        have hrc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
        rw [card_eq_left_add_right, hL, hR, hA, hrc]
      refine ⟨?_, le_of_eq hc⟩
      rw [hL, hR, Finset.inter_self, hA]
      have hrc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
      have : rankK4 {0, 1, 2} = 3 := by decide
      rw [hrc, this]
    have hB0_card : B0.card = t + 3 := by
      have hL : leftPart B0 = A := by ext i; simp [B0, leftPart]
      have hR : rightPart B0 = {0, 1, 2} := by ext e; simp [B0, rightPart]
      have hrc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
      rw [card_eq_left_add_right, hL, hR, hA, hrc]
    obtain ⟨z, hz, hI⟩ := (swMatroid t A hA).indep_aug B B0 hB.1 hB0_ind (by omega)
    exact hB.2 z (Finset.mem_univ z) (Finset.mem_sdiff.mp hz).2 hI
  · by_cases h2 : (rightPart X).card ≤ 2
    · have hr : rankK4 (rightPart X) = (rightPart X).card := by simp [rankK4, h2]
      have hA_le : (leftPart X ∩ A).card ≤ t := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := leftPart X) (s₂ := A))
        omega
      omega
    · have hr : 2 ≤ rankK4 (rightPart X) := hrank_ge2 _ (by omega)
      have hc := card_eq_left_add_right X
      have hL : (leftPart X ∩ A).card ≤ (leftPart X).card := Finset.card_le_card Finset.inter_subset_left
      omega

lemma swMatroid_minor (t : ℕ) (A : Finset (Fin (2 * t))) (hA : A.card = t)
    (Y : Finset (Fin 6)) :
    (swMatroid t A hA).Indep (A.image Sum.inl ∪ Y.image Sum.inr) ↔ rankK4 Y = Y.card := by
  have hL : leftPart (A.image Sum.inl ∪ Y.image Sum.inr) = A := by ext i; simp [leftPart]
  have hR : rightPart (A.image Sum.inl ∪ Y.image Sum.inr) = Y := by ext e; simp [rightPart]
  have hc : (A.image Sum.inl ∪ Y.image Sum.inr).card = t + Y.card := by
    rw [card_eq_left_add_right, hL, hR, hA]
  change swIndep t A _ ↔ _
  simp only [swIndep, hL, hR, Finset.inter_self, hA, hc]
  have h1 := rankK4_le_card Y
  have h2 := rankK4_le_three Y
  omega

lemma swMatroid_not_isBO (t : ℕ) (A : Finset (Fin (2 * t))) (hA : A.card = t) :
    ¬ (swMatroid t A hA).IsBO := by
  intro hBO
  let M := swMatroid t A hA
  let B₁' : Finset (Fin 6) := {0, 1, 5}
  let B₂' : Finset (Fin 6) := {2, 3, 4}
  let B₁ := A.image Sum.inl ∪ B₁'.image Sum.inr
  let B₂ := A.image Sum.inl ∪ B₂'.image Sum.inr
  have mkBase : ∀ Y : Finset (Fin 6), Y.card = 3 → rankK4 Y = 3 →
      M.IsBase (A.image Sum.inl ∪ Y.image Sum.inr) := fun Y hYc hYr => by
    have hL : leftPart (A.image Sum.inl ∪ Y.image Sum.inr) = A := by ext i; simp [leftPart]
    have hR : rightPart (A.image Sum.inl ∪ Y.image Sum.inr) = Y := by ext e; simp [rightPart]
    have hc : (A.image Sum.inl ∪ Y.image Sum.inr).card = t + 3 := by
      rw [card_eq_left_add_right, hL, hR, hA, hYc]
    refine ⟨(swMatroid_minor t A hA Y).mpr (by omega), fun z _ hz hI => ?_⟩
    have := hI.2; rw [Finset.card_insert_of_notMem hz, hc] at this; omega
  have hB1 : M.IsBase B₁ := mkBase B₁' (by decide) (by decide)
  have hB2 : M.IsBase B₂ := mkBase B₂' (by decide) (by decide)
  obtain ⟨f, hbij, hexch⟩ := hBO B₁ B₂ hB1 hB2
  have hfix : ∀ i ∈ A, f (Sum.inl i) = Sum.inl i := fun i hi =>
    isBO_fixes_inter M B₁ B₂ f hB1 hB2 hbij (fun e he => (hexch e he).1) (Sum.inl i)
      (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩)
  have hmap_inr : ∀ e ∈ B₁', ∃ e' ∈ B₂', f (Sum.inr e) = Sum.inr e' := fun e he => by
    have hm := hbij.mapsTo (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    rcases Finset.mem_union.mp hm with hl | hr
    · rcases Finset.mem_image.mp hl with ⟨i, hi, heq⟩
      have hi_eq := hbij.injOn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) (heq.symm.trans (hfix i hi).symm)
      cases hi_eq
    · rcases Finset.mem_image.mp hr with ⟨e', he', heq⟩
      exact ⟨e', he', heq.symm⟩
  obtain ⟨g0, hg0_mem, hfg0⟩ := hmap_inr 0 (by decide)
  obtain ⟨g5, hg5_mem, hfg5⟩ := hmap_inr 5 (by decide)
  have hcheck_L : ∀ (e : Fin 6) (he : e ∈ B₁') (g : Fin 6), f (Sum.inr e) = Sum.inr g →
      rankK4 (insert g (B₁'.erase e)) = (insert g (B₁'.erase e)).card := fun e he g hfg => by
    have hmem : Sum.inr e ∈ B₁ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    have hbase := (hexch (Sum.inr e) hmem).1.1
    rw [hfg] at hbase
    have heq : insert (Sum.inr g) (B₁.erase (Sum.inr e)) =
        A.image Sum.inl ∪ (insert g (B₁'.erase e)).image Sum.inr := by
      ext z; cases z <;> simp [B₁, Finset.mem_erase]
    rw [heq] at hbase
    exact (swMatroid_minor t A hA _).mp hbase
  have hcheck_R : ∀ (e : Fin 6) (he : e ∈ B₁') (g : Fin 6), g ∈ B₂' → f (Sum.inr e) = Sum.inr g →
      rankK4 (insert e (B₂'.erase g)) = (insert e (B₂'.erase g)).card := fun e he g _ hfg => by
    have hmem : Sum.inr e ∈ B₁ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    have hbase := (hexch (Sum.inr e) hmem).2.1
    rw [hfg] at hbase
    have heq : insert (Sum.inr e) (B₂.erase (Sum.inr g)) =
        A.image Sum.inl ∪ (insert e (B₂'.erase g)).image Sum.inr := by
      ext z; cases z <;> simp [B₂, Finset.mem_erase]
    rw [heq] at hbase
    exact (swMatroid_minor t A hA _).mp hbase
  have hg0_eq4 : g0 = 4 := by
    simp only [B₂', Finset.mem_insert, Finset.mem_singleton] at hg0_mem
    rcases hg0_mem with h | h | h
    · subst h; exact absurd (hcheck_L 0 (by decide) 2 hfg0) (by decide)
    · subst h; exact absurd (hcheck_R 0 (by decide) 3 (by decide) hfg0) (by decide)
    · exact h
  have hg5_eq4 : g5 = 4 := by
    simp only [B₂', Finset.mem_insert, Finset.mem_singleton] at hg5_mem
    rcases hg5_mem with h | h | h
    · subst h; exact absurd (hcheck_R 5 (by decide) 2 (by decide) hfg5) (by decide)
    · subst h; exact absurd (hcheck_L 5 (by decide) 3 hfg5) (by decide)
    · exact h
  have h05 : (Sum.inr 0 : Fin (2 * t) ⊕ Fin 6) = Sum.inr 5 :=
    hbij.injOn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by decide : (0 : Fin 6) ∈ B₁')))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by decide : (5 : Fin 6) ∈ B₁')))
      (by rw [hfg0, hfg5, hg0_eq4, hg5_eq4])
  cases h05

/-! ### Part 5: Exponential adaptive oracle lower bound -/

def unifMatroid (t : ℕ) : FinsetMatroid (Fin (2 * t) ⊕ Fin 6) where
  ground := Finset.univ
  Indep X := X.card ≤ t + 3
  indep_sub _ _ := Finset.subset_univ _
  indep_empty := by simp
  indep_subset _ _ hXY hY := le_trans (Finset.card_le_card hXY) hY
  indep_aug X Y _ hY hlt := by
    have hne : (Y \ X).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter Y X
      have : (Y ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
      omega)
    obtain ⟨e, he⟩ := hne
    exact ⟨e, he, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2]; omega⟩

lemma unifMatroid_isPaving (t : ℕ) : (unifMatroid t).IsPaving (t + 3) := by
  refine ⟨fun B hB => ?_, fun X _ hX => le_of_lt hX⟩
  have hle : B.card ≤ t + 3 := hB.1
  by_contra hne
  have hlt : B.card < t + 3 := lt_of_le_of_ne hle hne
  have hcard_univ : (Finset.univ : Finset (Fin (2 * t) ⊕ Fin 6)).card = 2 * t + 6 := by simp
  have hne_s : (Finset.univ \ B).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), hcard_univ]; omega)
  obtain ⟨e, he⟩ := hne_s
  have he' := Finset.mem_sdiff.mp he
  exact hB.2 e he'.1 he'.2 (by
    change (insert e B).card ≤ t + 3
    rw [Finset.card_insert_of_notMem he'.2]; omega)

lemma unifMatroid_isUniform (t : ℕ) : (unifMatroid t).IsUniform (t + 3) := fun _ _ => Iff.rfl

/-- Computable Boolean version of `swIndep`. -/
def swIndepB (t : ℕ) (A : Finset (Fin (2 * t))) (X : Finset (Fin (2 * t) ⊕ Fin 6)) : Bool :=
  decide ((leftPart X ∩ A).card + (rightPart X).card ≤ t + rankK4 (rightPart X)) &&
  decide (X.card ≤ t + 3)

lemma swIndepB_eq_true_iff (t : ℕ) (A : Finset (Fin (2 * t))) (X : Finset (Fin (2 * t) ⊕ Fin 6)) :
    swIndepB t A X = true ↔ swIndep t A X := by
  simp [swIndepB, swIndep]

/-- Every single query distinguishes at most `(2t + 1)^3` balanced partitions `A` from `U_{t+3, 2t+6}`. -/
lemma card_killed_le (t : ℕ) (X : Finset (Fin (2 * t) ⊕ Fin 6)) :
    (Finset.univ.filter (fun A : Finset (Fin (2 * t)) =>
      A.card = t ∧ swIndepB t A X ≠ decide (X.card ≤ t + 3))).card ≤ (2 * t + 1) ^ 3 := by
  let killed := Finset.univ.filter (fun A : Finset (Fin (2 * t)) =>
    A.card = t ∧ swIndepB t A X ≠ decide (X.card ≤ t + 3))
  let small := Finset.univ.filter (fun U : Finset (Fin (2 * t)) => U.card ≤ 3)
  have hrank_ge2 : ∀ Z : Finset (Fin 6), rankK4 Z < Z.card → 2 ≤ rankK4 Z := by decide
  have hsmall_le : small.card ≤ (2 * t + 1) ^ 3 := by
    let decode : (Fin 3 → Option (Fin (2 * t))) → Finset (Fin (2 * t)) :=
      fun f => Finset.univ.biUnion fun i => (f i).toFinset
    have hsub : small ⊆ Finset.univ.image decode := fun U hU => by
      have hUc : U.card ≤ 3 := (Finset.mem_filter.mp hU).2
      let f : Fin 3 → Option (Fin (2 * t)) := fun i => U.toList[i.val]?
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
      ext x
      simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
        Option.mem_def, f]
      constructor
      · rintro ⟨i, hi⟩
        exact Finset.mem_toList.mp (List.mem_of_getElem? hi)
      · intro hx
        have hmem := Finset.mem_toList.mpr hx
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        have hlen : U.toList.length = U.card := Finset.length_toList U
        refine ⟨⟨k, by omega⟩, ?_⟩
        rw [List.getElem?_eq_getElem hk, hget]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by
      simp [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]))
  have hsub_of_killed : ∀ A ∈ killed, leftPart X ⊆ A ∧ (A \ leftPart X).card ≤ 3 := fun A hA => by
    have ⟨hAc, hdiff⟩ := (Finset.mem_filter.mp hA).2
    have hXle : X.card ≤ t + 3 := by
      by_contra hgt
      simp [swIndepB, hgt] at hdiff
    have hnot : ¬ swIndep t A X := fun hind => by
      have hb : swIndepB t A X = true := (swIndepB_eq_true_iff t A X).mpr hind
      simp [hb, hXle] at hdiff
    have hgt : t + rankK4 (rightPart X) < (leftPart X ∩ A).card + (rightPart X).card := by
      unfold swIndep at hnot
      by_contra hle
      exact hnot ⟨not_lt.mp hle, hXle⟩
    have hLA_le : (leftPart X ∩ A).card ≤ t := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := leftPart X) (s₂ := A))
      omega
    have hR_lt : rankK4 (rightPart X) < (rightPart X).card := by omega
    have hR2 : 2 ≤ rankK4 (rightPart X) := hrank_ge2 _ hR_lt
    have hR6 : (rightPart X).card ≤ 6 := by
      simpa using Finset.card_le_univ (rightPart X)
    have hcX := card_eq_left_add_right X
    have hsub_LA : leftPart X ⊆ A := by
      have h1 : (leftPart X ∩ A).card = (leftPart X).card := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := leftPart X) (s₂ := A))
        omega
      have heq_LA : leftPart X ∩ A = leftPart X :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq h1.symm)
      intro i hi
      exact (Finset.mem_inter.mp (heq_LA ▸ hi)).2
    have hLcard : (leftPart X).card = (leftPart X ∩ A).card := by
      have := Finset.inter_eq_left.mpr hsub_LA
      rw [this]
    have hsd : (A \ leftPart X).card = A.card - (leftPart X).card :=
      Finset.card_sdiff_of_subset hsub_LA
    exact ⟨hsub_LA, by omega⟩
  have hcard_inj : killed.card ≤ small.card := by
    refine Finset.card_le_card_of_injOn (fun A => A \ leftPart X) ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub_of_killed A hA).2⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      have h1 := (hsub_of_killed A₁ hA₁).1
      have h2 := (hsub_of_killed A₂ hA₂).1
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
  exact le_trans hcard_inj hsmall_le

/-- Trace of queries asked by `alg` when run against `oracle`. -/
def qtrace {α : Type} (oracle : Finset α → Bool) : QueryAlg α → List (Finset α)
  | .answer _ => []
  | .query S t f => S :: (if oracle S then qtrace oracle t else qtrace oracle f)

lemma qtrace_length_le_depth {α : Type} (oracle : Finset α → Bool) (alg : QueryAlg α) :
    (qtrace oracle alg).length ≤ alg.depth := by
  induction alg with
  | answer _ => simp [qtrace, QueryAlg.depth]
  | query S t f iht ihf =>
    simp only [qtrace, QueryAlg.depth, List.length_cons]
    split_ifs <;> omega

lemma eval_eq_of_agree_on_qtrace {α : Type} (o₁ o₂ : Finset α → Bool) (alg : QueryAlg α)
    (h : ∀ S ∈ qtrace o₁ alg, o₁ S = o₂ S) :
    alg.eval o₁ = alg.eval o₂ := by
  induction alg with
  | answer b => rfl
  | query S t f iht ihf =>
    simp only [qtrace, List.mem_cons, forall_eq_or_imp] at h
    simp only [QueryAlg.eval, h.1]
    split_ifs with hb
    · rw [← h.1] at hb; exact iht (by simpa [hb] using h.2)
    · rw [← h.1] at hb; exact ihf (by simpa [hb] using h.2)

lemma sw_oracle_bound (t : ℕ) (alg : QueryAlg (Fin (2 * t) ⊕ Fin 6))
    (hcorr :
      (∀ (M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6)) (oracle : Finset (Fin (2 * t) ⊕ Fin 6) → Bool),
          M.ground = Finset.univ → M.IsPaving (t + 3) →
          (∀ X, oracle X = true ↔ M.Indep X) →
          (alg.eval oracle = true ↔ M.IsSBO)) ∨
       (∀ (M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6)) (oracle : Finset (Fin (2 * t) ⊕ Fin 6) → Bool),
          M.ground = Finset.univ → M.IsPaving (t + 3) →
          (∀ X, oracle X = true ↔ M.Indep X) →
          (alg.eval oracle = true ↔ M.IsBO))) :
    Nat.choose (2 * t) t ≤ alg.depth * (2 * t + 1) ^ 3 := by
  let oU : Finset (Fin (2 * t) ⊕ Fin 6) → Bool := fun X => decide (X.card ≤ t + 3)
  let Q := (qtrace oU alg).toFinset
  let parts := Finset.univ.filter (fun A : Finset (Fin (2 * t)) => A.card = t)
  have hparts_card : parts.card = Nat.choose (2 * t) t := by
    have heq : parts = Finset.powersetCard t (Finset.univ : Finset (Fin (2 * t))) := by
      ext A; simp [parts, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcover : parts ⊆ Q.biUnion (fun X =>
      Finset.univ.filter (fun A : Finset (Fin (2 * t)) =>
        A.card = t ∧ swIndepB t A X ≠ oU X)) := by
    intro A hA
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hnot
    have hAc : A.card = t := (Finset.mem_filter.mp hA).2
    have hagree : ∀ X ∈ qtrace oU alg, oU X = swIndepB t A X := fun X hX => by
      by_contra hne
      exact hnot X (List.mem_toFinset.mpr hX) hAc (Ne.symm hne)
    have hev := eval_eq_of_agree_on_qtrace oU (swIndepB t A) alg hagree
    rcases hcorr with hS | hB
    · have hu := (hS (unifMatroid t) oU rfl (unifMatroid_isPaving t) (fun _ => by simp [oU, unifMatroid])).mpr
        (isUniform_isSBO _ _ (unifMatroid_isUniform t))
      have hm := (hS (swMatroid t A hAc) (swIndepB t A) rfl
        (swMatroid_isPaving t A hAc) (fun X => swIndepB_eq_true_iff t A X)).mp (hev ▸ hu)
      exact swMatroid_not_isBO t A hAc (isSBO_to_isBO _ hm)
    · have hu := (hB (unifMatroid t) oU rfl (unifMatroid_isPaving t) (fun _ => by simp [oU, unifMatroid])).mpr
        (isSBO_to_isBO _ (isUniform_isSBO _ _ (unifMatroid_isUniform t)))
      have hm := (hB (swMatroid t A hAc) (swIndepB t A) rfl
        (swMatroid_isPaving t A hAc) (fun X => swIndepB_eq_true_iff t A X)).mp (hev ▸ hu)
      exact swMatroid_not_isBO t A hAc hm
  calc Nat.choose (2 * t) t
      = parts.card := hparts_card.symm
    _ ≤ (Q.biUnion (fun X => Finset.univ.filter (fun A : Finset (Fin (2 * t)) =>
          A.card = t ∧ swIndepB t A X ≠ oU X))).card := Finset.card_le_card hcover
    _ ≤ ∑ X ∈ Q, (Finset.univ.filter (fun A : Finset (Fin (2 * t)) =>
          A.card = t ∧ swIndepB t A X ≠ oU X)).card := Finset.card_biUnion_le
    _ ≤ ∑ _X ∈ Q, (2 * t + 1) ^ 3 := Finset.sum_le_sum fun X _ => card_killed_le t X
    _ = Q.card * (2 * t + 1) ^ 3 := by simp
    _ ≤ alg.depth * (2 * t + 1) ^ 3 :=
        Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le _) (qtrace_length_le_depth oU alg))

lemma two_pow_le_choose_mul (t : ℕ) :
    2 ^ (2 * t) ≤ Nat.choose (2 * t) t * (2 * t + 1) := by
  have hsum : ∑ k ∈ Finset.range (2 * t + 1), Nat.choose (2 * t) k = 2 ^ (2 * t) :=
    Nat.sum_range_choose (2 * t)
  rw [← hsum]
  calc ∑ k ∈ Finset.range (2 * t + 1), Nat.choose (2 * t) k
      ≤ ∑ _k ∈ Finset.range (2 * t + 1), Nat.choose (2 * t) t :=
        Finset.sum_le_sum fun k _ => by
          simpa [Nat.mul_div_cancel_left t (by omega : 0 < 2)] using Nat.choose_le_middle k (2 * t)
    _ = Nat.choose (2 * t) t * (2 * t + 1) := by simp [mul_comm]

lemma superpoly_exists (C d : ℕ) :
    ∃ t : ℕ, C * (2 * t + 6) ^ d * (2 * t + 1) ^ 4 < 2 ^ (2 * t) := by
  have hpow_bound : ∀ k : ℕ, ∃ t : ℕ, (C * 6 ^ k) * (t + 1) ^ k < 4 ^ t := fun k => by
    have hlim : (fun n : ℕ => (n : ℝ) ^ k) =o[Filter.atTop] fun n : ℕ => (4 : ℝ) ^ n :=
      isLittleO_pow_const_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 4)
    have hpos : (0 : ℝ) < (1 : ℝ) / ((C * 6 ^ k + 1 : ℕ) * 2 ^ k : ℝ) := by positivity
    have hev := (hlim.bound hpos).and (Filter.eventually_ge_atTop (1 : ℕ))
    obtain ⟨t, ht, ht1⟩ := hev.exists
    refine ⟨t, ?_⟩
    have hcast : ((t : ℝ) ^ k) ≤ ((1 : ℝ) / ((C * 6 ^ k + 1 : ℕ) * 2 ^ k : ℝ)) * (4 : ℝ) ^ t := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ t)] using ht
    have h2 : ((t + 1 : ℕ) : ℝ) ^ k ≤ (2 * (t : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by push_cast; exact_mod_cast (by omega : t + 1 ≤ 2 * t)) k
    have hlt_r : ((C * 6 ^ k : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ k < (4 : ℝ) ^ t := by
      have hden_pos : (0 : ℝ) < ((C * 6 ^ k + 1 : ℕ) * 2 ^ k : ℝ) := by positivity
      have hmul : ((C * 6 ^ k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (t : ℝ) ^ k ≤ (4 : ℝ) ^ t := by
        have := mul_le_mul_of_nonneg_left hcast hden_pos.le
        field_simp [hden_pos.ne'] at this
        linarith
      calc ((C * 6 ^ k : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ k
          ≤ ((C * 6 ^ k : ℕ) : ℝ) * (2 * (t : ℝ)) ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((C * 6 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k * (t : ℝ) ^ k := by rw [mul_pow]; ring
        _ < ((C * 6 ^ k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (t : ℝ) ^ k := by
              have htp : (0 : ℝ) < (2 : ℝ) ^ k * (t : ℝ) ^ k := by
                have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
                positivity
              push_cast; nlinarith
        _ ≤ (4 : ℝ) ^ t := hmul
    exact_mod_cast hlt_r
  obtain ⟨t, ht⟩ := hpow_bound (d + 4)
  refine ⟨t, ?_⟩
  have h1 : (2 * t + 6) ^ d * (2 * t + 1) ^ 4 ≤ (2 * t + 6) ^ (d + 4) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  have h2 : (2 * t + 6) ^ (d + 4) ≤ (6 * (t + 1)) ^ (d + 4) :=
    Nat.pow_le_pow_left (by omega) (d + 4)
  calc C * (2 * t + 6) ^ d * (2 * t + 1) ^ 4
      = C * ((2 * t + 6) ^ d * (2 * t + 1) ^ 4) := by ring
    _ ≤ C * (6 * (t + 1)) ^ (d + 4) := Nat.mul_le_mul_left C (le_trans h1 h2)
    _ = (C * 6 ^ (d + 4)) * (t + 1) ^ (d + 4) := by rw [mul_pow]; ring
    _ < 4 ^ t := ht
    _ = 2 ^ (2 * t) := by rw [pow_mul]; norm_num

end OMA.P_mo_194006_c2

theorem OMA.solution : type_of% @OMA.S_mo_194006_c2.main := by
  refine ⟨OMA.P_mo_194006_c2.parent_u23,
    fun α _ M => ⟨OMA.P_mo_194006_c2.isSBO_iff_symm M,
      OMA.P_mo_194006_c2.isSBO_to_isBO M,
      fun r hU => OMA.P_mo_194006_c2.isUniform_isSBO M r hU,
      fun B₁ B₂ f h1 h2 hbij hexch => OMA.P_mo_194006_c2.isBO_fixes_inter M B₁ B₂ f h1 h2 hbij hexch⟩,
    ⟨OMA.P_mo_194006_c2.MK4, rfl, fun _ => Iff.rfl, OMA.P_mo_194006_c2.rankK4_indep_iff_acyclic,
      OMA.P_mo_194006_c2.MK4_isPaving, OMA.P_mo_194006_c2.MK4_not_isBO,
      fun h => OMA.P_mo_194006_c2.MK4_not_isBO (OMA.P_mo_194006_c2.isSBO_to_isBO _ h)⟩,
    fun t A hA => ⟨OMA.P_mo_194006_c2.swMatroid t A hA, rfl, fun _ => Iff.rfl,
      OMA.P_mo_194006_c2.swMatroid_isPaving t A hA,
      OMA.P_mo_194006_c2.swMatroid_minor t A hA,
      OMA.P_mo_194006_c2.swMatroid_not_isBO t A hA,
      fun h => OMA.P_mo_194006_c2.swMatroid_not_isBO t A hA (OMA.P_mo_194006_c2.isSBO_to_isBO _ h)⟩,
    OMA.P_mo_194006_c2.sw_oracle_bound,
    fun C d => by
      obtain ⟨t, ht⟩ := OMA.P_mo_194006_c2.superpoly_exists C d
      refine ⟨t, fun alg hcorr => ?_⟩
      have hb := OMA.P_mo_194006_c2.sw_oracle_bound t alg hcorr
      have hc := OMA.P_mo_194006_c2.two_pow_le_choose_mul t
      have h1 : 2 ^ (2 * t) ≤ alg.depth * (2 * t + 1) ^ 4 := by
        calc 2 ^ (2 * t)
            ≤ Nat.choose (2 * t) t * (2 * t + 1) := hc
          _ ≤ (alg.depth * (2 * t + 1) ^ 3) * (2 * t + 1) := Nat.mul_le_mul_right _ hb
          _ = alg.depth * (2 * t + 1) ^ 4 := by ring
      by_contra hle
      push Not at hle
      have h2 : alg.depth * (2 * t + 1) ^ 4 ≤ C * (2 * t + 6) ^ d * (2 * t + 1) ^ 4 :=
        Nat.mul_le_mul_right _ hle
      omega⟩
