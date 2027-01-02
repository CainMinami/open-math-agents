import FormalConjectures.Wikipedia.conjecture_1_3_to_2_3
import Mathlib

/-
# 1/3-2/3 Conjecture: concrete Fin n, ordinal-indecomposable, twin-free reduction (n >= 5)

Reduces `Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3` with zero over-strengthening:
1. Reindexes the arbitrary finite poset `P : Type` onto `Fin n` with a decidable partial order
   relation `R : Fin n -> Fin n -> Prop`, establishing a bijection between `total_ext`
   (`OrderHom P Nat` with range `Icc 1 n`) and the Finset `E` of linear extensions in
   `Equiv.Perm (Fin n)`.
2. Proves topological sort (`E.Nonempty`) and converts the rational interval `[1/3, 2/3]`
   membership to the pure natural-number inequality `E.card <= 3 * k /\ 3 * k <= 2 * E.card`.
3. Eliminates ordinal sums `A + B` (`forall a in A, b not in A, R a b`) unconditionally by
   strong induction on `n` via the product bijection `E ~= E_A x E_B`, and closes `n <= 2`.
4. Splits cleanly into:
   - `H1`: Twin-pair symmetry theorem (`Pr = 1/2` whenever two incomparable elements share
     identical strict lower and upper sets).
   - `H2`: Exact small-order classification for ordinal-indecomposable twin-free posets of
     size `n = 3` (`C_2 + C_1`) and `n = 4` (`2 + 2`, `N`, `C_3 + C_1`).
   - `H3`: The open core on `Fin n` (`5 <= n`, ordinal-indecomposable, twin-free, pure Nat).
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R5

private def linExt {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)

private lemma exists_minimal_rel {α : Type} [DecidableEq α] (R : α → α → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hanti : ∀ a b, R a b → R b a → a = b)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, R x m → x = m := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases h : R a m
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx hxa => ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · rfl
        · have hxm : R x m := htrans x a m hxa h
          have hx_eq_m : x = m := hmin x hxs hxm
          subst hx_eq_m
          exact hanti x a hxa h
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact (h hxm).elim
        · exact hmin x hxs hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun x hx _ => Finset.mem_singleton.mp hx⟩

private lemma linExt_nonempty : ∀ (n : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R],
    (∀ a, R a a) →
    (∀ a b c, R a b → R b c → R a c) →
    (∀ a b, R a b → R b a → a = b) →
    (linExt R).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro R _ _ _ _
    refine ⟨Equiv.refl (Fin 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => a.elim0⟩⟩
  | succ k ih =>
    intro R _ hrefl htrans hanti
    obtain ⟨m, _, hm⟩ := exists_minimal_rel R htrans hanti Finset.univ ⟨0, Finset.mem_univ _⟩
    let S : Finset (Fin (k + 1)) := Finset.univ.erase m
    have hScard : S.card = k := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ m)]
    let eS : Fin k ≃ {x : Fin (k + 1) // x ∈ S} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let R' : Fin k → Fin k → Prop := fun i j => R (eS i).1 (eS j).1
    haveI : DecidableRel R' := fun i j => inferInstanceAs (Decidable (R (eS i).1 (eS j).1))
    obtain ⟨τ, hτ⟩ := ih R' (fun i => hrefl _) (fun a b c => htrans _ _ _)
      (fun a b h1 h2 => eS.injective (Subtype.ext (hanti _ _ h1 h2)))
    have hτ_mono : ∀ i j : Fin k, R' i j → (τ i).val ≤ (τ j).val := (Finset.mem_filter.mp hτ).2
    let f : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx : x = m then 0 else (τ (eS.symm ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩)).succ
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      split_ifs at hxy with hx hy hy
      · exact hx.trans hy.symm
      · exact (Fin.succ_ne_zero _ hxy.symm).elim
      · exact (Fin.succ_ne_zero _ hxy).elim
      · have h1 := Fin.succ_injective _ hxy
        have h2 := eS.symm.injective (τ.injective h1)
        exact congrArg Subtype.val h2
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩⟩
    change (f a).val ≤ (f b).val
    dsimp only [f]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Nat.zero_le _
    · exfalso
      exact ha (hm a (Finset.mem_univ _) (hb ▸ hab))
    · have hrel : R' (eS.symm ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩)
          (eS.symm ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩) := by
        dsimp only [R']
        simpa [Equiv.apply_symm_apply] using hab
      have hle := hτ_mono _ _ hrel
      simp only [Fin.val_succ]
      omega

private lemma ordinal_cut_card {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hanti : ∀ a b, R a b → R b a → a = b)
    (A : Finset (Fin n)) (hcut : ∀ a ∈ A, ∀ b ∉ A, R a b)
    (eA : Fin A.card ≃ {x : Fin n // x ∈ A})
    (eB : Fin (Finset.univ \ A).card ≃ {x : Fin n // x ∈ Finset.univ \ A}) :
    let RA : Fin A.card → Fin A.card → Prop := fun i j => R (eA i).1 (eA j).1
    let RB : Fin (Finset.univ \ A).card → Fin (Finset.univ \ A).card → Prop :=
      fun i j => R (eB i).1 (eB j).1
    letI : DecidableRel RA := fun i j => inferInstanceAs (Decidable (R (eA i).1 (eA j).1))
    letI : DecidableRel RB := fun i j => inferInstanceAs (Decidable (R (eB i).1 (eB j).1))
    (linExt R).card = (linExt RA).card * (linExt RB).card ∧
    (∀ i j : Fin A.card,
      ((linExt R).filter (fun σ => (σ (eA i).1).val < (σ (eA j).1).val)).card =
        ((linExt RA).filter (fun σA => (σA i).val < (σA j).val)).card * (linExt RB).card) ∧
    (∀ i j : Fin (Finset.univ \ A).card,
      ((linExt R).filter (fun σ => (σ (eB i).1).val < (σ (eB j).1).val)).card =
        (linExt RA).card *
          ((linExt RB).filter (fun σB => (σB i).val < (σB j).val)).card) := by
  intro RA RB
  let kA : ℕ := A.card
  let B : Finset (Fin n) := Finset.univ \ A
  let kB : ℕ := B.card
  have hsum : kA + kB = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change kB + kA = n at h1
    omega
  have hsplit : ∀ σ ∈ linExt R,
      (∀ a ∈ A, (σ a).val < kA) ∧ (∀ b ∈ B, kA ≤ (σ b).val) := by
    intro σ hσ
    have hmono := (Finset.mem_filter.mp hσ).2
    have hA_lt : ∀ a ∈ A, (σ a).val < kA := by
      intro a ha
      by_contra hge
      push Not at hge
      have hB_gt : ∀ b ∈ B, (σ a).val < (σ b).val := by
        intro b hb
        have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
        have hab : R a b := hcut a ha b hbA
        have hle : (σ a).val ≤ (σ b).val := hmono a b hab
        have hne : σ a ≠ σ b := fun h => hbA (σ.injective h ▸ ha)
        have hvne : (σ a).val ≠ (σ b).val := fun h => hne (Fin.ext h)
        omega
      let hi : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => (σ a).val < z.val)
      have hsub : B.image σ ⊆ hi := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_gt b hb⟩
      have hcard_img : (B.image σ).card = kB :=
        Finset.card_image_of_injective B σ.injective
      have hcard_hi : hi.card ≤ n - (σ a).val - 1 := by
        have hsub2 : hi.image Fin.val ⊆ Finset.Ico ((σ a).val + 1) n := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
          have hz' := (Finset.mem_filter.mp hz).2
          exact Finset.mem_Ico.mpr ⟨by omega, z.isLt⟩
        have h1 : hi.card = (hi.image Fin.val).card :=
          (Finset.card_image_of_injective hi Fin.val_injective).symm
        have h2 := Finset.card_le_card hsub2
        rw [Nat.card_Ico] at h2
        omega
      have hle := Finset.card_le_card hsub
      rw [hcard_img] at hle
      omega
    have hB_ge : ∀ b ∈ B, kA ≤ (σ b).val := by
      intro b hb
      by_contra hlt
      push Not at hlt
      let lo : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => z.val < kA)
      have hsub : (insert b A).image σ ⊆ lo := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxA
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_lt x hxA⟩
      have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
      have hcard_img : ((insert b A).image σ).card = kA + 1 := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_insert_of_notMem hbA]
      have hcard_lo : lo.card ≤ kA := by
        have hsub2 : lo.image Fin.val ⊆ Finset.range kA := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
        have h1 : lo.card = (lo.image Fin.val).card :=
          (Finset.card_image_of_injective lo Fin.val_injective).symm
        have h2 := Finset.card_le_card hsub2
        rw [Finset.card_range] at h2
        omega
      have hle := Finset.card_le_card hsub
      rw [hcard_img] at hle
      omega
    exact ⟨hA_lt, hB_ge⟩
  -- Construct glue map (σA, σB) -> σ in linExt R
  let glueFun : Equiv.Perm (Fin kA) → Equiv.Perm (Fin kB) → Fin n → Fin n :=
    fun σA σB x =>
      if hx : x ∈ A then
        ⟨(σA (eA.symm ⟨x, hx⟩)).val, by have := (σA (eA.symm ⟨x, hx⟩)).isLt; omega⟩
      else
        ⟨kA + (σB (eB.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)).val,
          by have := (σB (eB.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)).isLt; omega⟩
  have hglue_inj : ∀ σA σB, Function.Injective (glueFun σA σB) := by
    intro σA σB x y hxy
    dsimp only [glueFun] at hxy
    split_ifs at hxy with hx hy hy
    · have hv := congrArg Fin.val hxy
      dsimp only at hv
      have h1 := eA.symm.injective (σA.injective (Fin.ext hv))
      exact congrArg Subtype.val h1
    · exfalso
      have hv := congrArg Fin.val hxy
      dsimp only at hv
      have hlt := (σA (eA.symm ⟨x, hx⟩)).isLt
      omega
    · exfalso
      have hv := congrArg Fin.val hxy
      dsimp only at hv
      have hlt := (σA (eA.symm ⟨y, hy⟩)).isLt
      omega
    · have hv := congrArg Fin.val hxy
      dsimp only at hv
      have hv' : (σB (eB.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)).val =
          (σB (eB.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩)).val := by omega
      have h1 := eB.symm.injective (σB.injective (Fin.ext hv'))
      exact congrArg Subtype.val h1
  let glue : Equiv.Perm (Fin kA) × Equiv.Perm (Fin kB) → Equiv.Perm (Fin n) :=
    fun p => Equiv.ofBijective (glueFun p.1 p.2) (Finite.injective_iff_bijective.mp (hglue_inj p.1 p.2))
  have hglue_valA : ∀ p (i : Fin kA), (glue p (eA i).1).val = (p.1 i).val := by
    intro p i
    change (glueFun p.1 p.2 (eA i).1).val = (p.1 i).val
    dsimp only [glueFun]
    rw [dif_pos (eA i).2]
    dsimp only
    have hsymm : eA.symm ⟨(eA i).1, (eA i).2⟩ = i := by simp
    rw [hsymm]
  have hglue_valB : ∀ p (j : Fin kB), (glue p (eB j).1).val = kA + (p.2 j).val := by
    intro p j
    change (glueFun p.1 p.2 (eB j).1).val = kA + (p.2 j).val
    have hjB : (eB j).1 ∉ A := (Finset.mem_sdiff.mp (eB j).2).2
    dsimp only [glueFun]
    rw [dif_neg hjB]
    dsimp only
    have hsymm : eB.symm ⟨(eB j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ = j := by simp
    rw [hsymm]
  have hglue_mem : ∀ p ∈ linExt RA ×ˢ linExt RB, glue p ∈ linExt R := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpA, hpB⟩
    have hmA := (Finset.mem_filter.mp hpA).2
    have hmB := (Finset.mem_filter.mp hpB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y hxy => ?_⟩
    change (glueFun p.1 p.2 x).val ≤ (glueFun p.1 p.2 y).val
    dsimp only [glueFun]
    split_ifs with hx hy hy
    · dsimp only
      have hrel : RA (eA.symm ⟨x, hx⟩) (eA.symm ⟨y, hy⟩) := by
        dsimp only [RA]; simpa [Equiv.apply_symm_apply] using hxy
      exact hmA _ _ hrel
    · dsimp only
      have hlt := (p.1 (eA.symm ⟨x, hx⟩)).isLt
      omega
    · exfalso
      exact hx ((hanti x y hxy (hcut y hy x hx)) ▸ hy)
    · dsimp only
      have hrel : RB (eB.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
          (eB.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩) := by
        dsimp only [RB]; simpa [Equiv.apply_symm_apply] using hxy
      have hle := hmB _ _ hrel
      omega
  have hglue_inj_prod : Set.InjOn glue (linExt RA ×ˢ linExt RB : Finset _) := by
    intro p1 _ p2 _ heq
    ext1
    · ext i
      have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ (eA i).1).val) heq
      rw [hglue_valA, hglue_valA] at h1
      exact h1
    · ext j
      have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ (eB j).1).val) heq
      rw [hglue_valB, hglue_valB] at h1
      omega
  have hglue_surj : ∀ σ ∈ linExt R, ∃ p ∈ linExt RA ×ˢ linExt RB, glue p = σ := by
    intro σ hσ
    obtain ⟨hA_lt, hB_ge⟩ := hsplit σ hσ
    have hmono := (Finset.mem_filter.mp hσ).2
    let fA : Fin kA → Fin kA := fun i => ⟨(σ (eA i).1).val, hA_lt _ (eA i).2⟩
    have hfA_inj : Function.Injective fA := by
      intro i j hij
      have hv : (fA i).val = (fA j).val := congrArg Fin.val hij
      dsimp only [fA] at hv
      exact eA.injective (Subtype.ext (σ.injective (Fin.ext hv)))
    let σA : Equiv.Perm (Fin kA) :=
      Equiv.ofBijective fA (Finite.injective_iff_bijective.mp hfA_inj)
    let fB : Fin kB → Fin kB := fun j =>
      ⟨(σ (eB j).1).val - kA, by
        have hlt := (σ (eB j).1).isLt
        have hge := hB_ge _ (eB j).2
        omega⟩
    have hfB_inj : Function.Injective fB := by
      intro i j hij
      have h1 := congrArg Fin.val hij
      dsimp only [fB] at h1
      have hi := hB_ge _ (eB i).2
      have hj := hB_ge _ (eB j).2
      exact eB.injective (Subtype.ext (σ.injective (Fin.ext (by omega))))
    let σB : Equiv.Perm (Fin kB) :=
      Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
    have hσA : σA ∈ linExt RA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
      exact hmono _ _ hij
    have hσB : σB ∈ linExt RB := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
      have hle := hmono _ _ hij
      have hi := hB_ge _ (eB i).2
      have hj := hB_ge _ (eB j).2
      change (σ (eB i).1).val - kA ≤ (σ (eB j).1).val - kA
      omega
    refine ⟨(σA, σB), Finset.mem_product.mpr ⟨hσA, hσB⟩, ?_⟩
    ext x
    by_cases hx : x ∈ A
    · have h1 := hglue_valA (σA, σB) (eA.symm ⟨x, hx⟩)
      simp only [Equiv.apply_symm_apply] at h1
      change (glue (σA, σB) x).val = (σ x).val
      rw [h1]
      change (σ (eA (eA.symm ⟨x, hx⟩)).1).val = (σ x).val
      simp only [Equiv.apply_symm_apply]
    · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      have h1 := hglue_valB (σA, σB) (eB.symm ⟨x, hxB⟩)
      simp only [Equiv.apply_symm_apply] at h1
      have hge := hB_ge x hxB
      change (glue (σA, σB) x).val = (σ x).val
      rw [h1]
      change kA + ((σ (eB (eB.symm ⟨x, hxB⟩)).1).val - kA) = (σ x).val
      simp only [Equiv.apply_symm_apply]
      omega
  have himg_eq : (linExt RA ×ˢ linExt RB).image glue = linExt R := by
    ext σ
    simp only [Finset.mem_image]
    exact ⟨fun ⟨p, hp, hpeq⟩ => hpeq ▸ hglue_mem p hp, hglue_surj σ⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg_eq, Finset.card_image_of_injOn hglue_inj_prod, Finset.card_product]
  · intro i j
    have hfilt :
        (((linExt RA).filter (fun σA => (σA i).val < (σA j).val)) ×ˢ linExt RB).image glue =
          (linExt R).filter (fun σ => (σ (eA i).1).val < (σ (eA j).1).val) := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨⟨hpA, hlt⟩, hpB⟩, rfl⟩
        refine ⟨hglue_mem p (Finset.mem_product.mpr ⟨hpA, hpB⟩), ?_⟩
        rw [hglue_valA, hglue_valA]
        exact hlt
      · rintro ⟨hσ, hlt⟩
        obtain ⟨p, hp, rfl⟩ := hglue_surj σ hσ
        rcases Finset.mem_product.mp hp with ⟨hpA, hpB⟩
        rw [hglue_valA, hglue_valA] at hlt
        exact ⟨p, ⟨⟨hpA, hlt⟩, hpB⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injOn (hglue_inj_prod.mono (by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩)), Finset.card_product]
  · intro i j
    have hfilt :
        (linExt RA ×ˢ ((linExt RB).filter (fun σB => (σB i).val < (σB j).val))).image glue =
          (linExt R).filter (fun σ => (σ (eB i).1).val < (σ (eB j).1).val) := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpA, ⟨hpB, hlt⟩⟩, rfl⟩
        refine ⟨hglue_mem p (Finset.mem_product.mpr ⟨hpA, hpB⟩), ?_⟩
        rw [hglue_valB, hglue_valB]
        omega
      · rintro ⟨hσ, hlt⟩
        obtain ⟨p, hp, rfl⟩ := hglue_surj σ hσ
        rcases Finset.mem_product.mp hp with ⟨hpA, hpB⟩
        rw [hglue_valB, hglue_valB] at hlt
        exact ⟨p, ⟨hpA, ⟨hpB, by omega⟩⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injOn (hglue_inj_prod.mono (by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨h1, (Finset.mem_filter.mp h2).1⟩)), Finset.card_product]

/-- Twin-pair symmetry theorem: if two incomparable elements have identical strict lower and
upper sets, then half of all linear extensions put one before the other. -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R],
    (∀ a, R a a) →
    (∀ a b c, R a b → R b c → R a c) →
    (∀ a b, R a b → R b a → a = b) →
    (∃ x y : Fin n, x ≠ y ∧ ¬ R x y ∧ ¬ R y x ∧
      ∀ z : Fin n, z ≠ x → z ≠ y → (R z x ↔ R z y) ∧ (R x z ↔ R y z)) →
    let E : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin n,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card

/-- Exact small-order classification for ordinal-indecomposable twin-free non-total posets of
size `n = 3` and `n = 4`. -/
def H2 : Prop :=
  ∀ (n : ℕ), (n = 3 ∨ n = 4) →
    ∀ (R : Fin n → Fin n → Prop) [DecidableRel R],
      (∀ a, R a a) →
      (∀ a b c, R a b → R b c → R a c) →
      (∀ a b, R a b → R b a → a = b) →
      (∃ a b : Fin n, ¬ R a b ∧ ¬ R b a) →
      (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
        ¬ (∀ a ∈ A, ∀ b ∉ A, R a b)) →
      (∀ x y : Fin n, x ≠ y → ¬ R x y → ¬ R y x →
        ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ¬ ((R z x ↔ R z y) ∧ (R x z ↔ R y z))) →
      let E : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)
      ∃ x y : Fin n,
        E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
        3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card

/-- Open core of the 1/3-2/3 conjecture: concrete non-total partial orders on `Fin n` with
`5 <= n`, ordinal-indecomposable, twin-free, pure natural-number linear-extension counts. -/
def H3 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    ∀ (R : Fin n → Fin n → Prop) [DecidableRel R],
      (∀ a, R a a) →
      (∀ a b c, R a b → R b c → R a c) →
      (∀ a b, R a b → R b a → a = b) →
      (∃ a b : Fin n, ¬ R a b ∧ ¬ R b a) →
      (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
        ¬ (∀ a ∈ A, ∀ b ∉ A, R a b)) →
      (∀ x y : Fin n, x ≠ y → ¬ R x y → ¬ R y x →
        ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ¬ ((R z x ↔ R z y) ∧ (R x z ↔ R y z))) →
      let E : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)
      ∃ x y : Fin n,
        E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
        3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card

theorem main : H1 → H2 → H3 →
    type_of% @Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3 := by
  intro h1 h2 h3 P _ _ hnot_total total_ext htotal_ext_def
  have solve_fin :
      ∀ (n : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R],
        (∀ a, R a a) →
        (∀ a b c, R a b → R b c → R a c) →
        (∀ a b, R a b → R b a → a = b) →
        (∃ a b : Fin n, ¬ R a b ∧ ¬ R b a) →
        ∃ x y : Fin n,
          (linExt R).card ≤ 3 * ((linExt R).filter (fun σ => (σ x).val < (σ y).val)).card ∧
          3 * ((linExt R).filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * (linExt R).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R _ hrefl htrans hanti hnot_tot
      by_cases hcut : ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧
          ∀ a ∈ A, ∀ b ∉ A, R a b
      · obtain ⟨A, hAne, hAnu, hAcut⟩ := hcut
        let B : Finset (Fin n) := Finset.univ \ A
        have hBne : B.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hBe
          apply hAnu
          ext x
          simp only [Finset.mem_univ, iff_true]
          by_contra hx
          have : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          rw [hBe] at this
          exact Finset.notMem_empty x this
        have hsum : A.card + B.card = n := by
          have h1' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
          simp only [Finset.card_univ, Fintype.card_fin] at h1'
          change B.card + A.card = n at h1'
          omega
        have hAlt : A.card < n := by have := hBne.card_pos; omega
        have hBlt : B.card < n := by have := hAne.card_pos; omega
        let eA : Fin A.card ≃ {x : Fin n // x ∈ A} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
        let eB : Fin B.card ≃ {x : Fin n // x ∈ B} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
        let RA : Fin A.card → Fin A.card → Prop := fun i j => R (eA i).1 (eA j).1
        let RB : Fin B.card → Fin B.card → Prop := fun i j => R (eB i).1 (eB j).1
        let _ : DecidableRel RA := fun i j => inferInstanceAs (Decidable (R (eA i).1 (eA j).1))
        let _ : DecidableRel RB := fun i j => inferInstanceAs (Decidable (R (eB i).1 (eB j).1))
        obtain ⟨hcard_tot, hcard_A, hcard_B⟩ := ordinal_cut_card R hanti A hAcut eA eB
        rcases hnot_tot with ⟨u, v, huv, hvu⟩
        by_cases huA : u ∈ A
        · have hvA : v ∈ A := by
            by_contra hvA
            exact huv (hAcut u huA v hvA)
          have hRA_nt : ∃ i j : Fin A.card, ¬ RA i j ∧ ¬ RA j i := by
            refine ⟨eA.symm ⟨u, huA⟩, eA.symm ⟨v, hvA⟩, ?_, ?_⟩ <;>
              simp [RA, Equiv.apply_symm_apply, huv, hvu]
          obtain ⟨i, j, hij1, hij2⟩ := ih A.card hAlt RA (fun _ => hrefl _)
            (fun _ _ _ => htrans _ _ _)
            (fun a b h1' h2' => eA.injective (Subtype.ext (hanti _ _ h1' h2'))) hRA_nt
          refine ⟨(eA i).1, (eA j).1, ?_, ?_⟩
          · rw [hcard_tot, hcard_A i j]
            calc
              (linExt RA).card * (linExt RB).card
                  ≤ (3 * ((linExt RA).filter (fun σA => (σA i).val < (σA j).val)).card) *
                      (linExt RB).card := Nat.mul_le_mul_right _ hij1
              _ = 3 * (((linExt RA).filter (fun σA => (σA i).val < (σA j).val)).card *
                      (linExt RB).card) := by ring
          · rw [hcard_tot, hcard_A i j]
            calc
              3 * (((linExt RA).filter (fun σA => (σA i).val < (σA j).val)).card *
                    (linExt RB).card)
                  = (3 * ((linExt RA).filter (fun σA => (σA i).val < (σA j).val)).card) *
                      (linExt RB).card := by ring
              _ ≤ (2 * (linExt RA).card) * (linExt RB).card := Nat.mul_le_mul_right _ hij2
              _ = 2 * ((linExt RA).card * (linExt RB).card) := by ring
        · have hvA : v ∉ A := by
            intro hvA
            exact hvu (hAcut v hvA u huA)
          have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩
          have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
          have hRB_nt : ∃ i j : Fin B.card, ¬ RB i j ∧ ¬ RB j i := by
            refine ⟨eB.symm ⟨u, huB⟩, eB.symm ⟨v, hvB⟩, ?_, ?_⟩ <;>
              simp [RB, Equiv.apply_symm_apply, huv, hvu]
          obtain ⟨i, j, hij1, hij2⟩ := ih B.card hBlt RB (fun _ => hrefl _)
            (fun _ _ _ => htrans _ _ _)
            (fun a b h1' h2' => eB.injective (Subtype.ext (hanti _ _ h1' h2'))) hRB_nt
          refine ⟨(eB i).1, (eB j).1, ?_, ?_⟩
          · rw [hcard_tot, hcard_B i j]
            calc
              (linExt RA).card * (linExt RB).card
                  ≤ (linExt RA).card *
                      (3 * ((linExt RB).filter (fun σB => (σB i).val < (σB j).val)).card) :=
                    Nat.mul_le_mul_left _ hij1
              _ = 3 * ((linExt RA).card *
                      ((linExt RB).filter (fun σB => (σB i).val < (σB j).val)).card) := by ring
          · rw [hcard_tot, hcard_B i j]
            calc
              3 * ((linExt RA).card *
                    ((linExt RB).filter (fun σB => (σB i).val < (σB j).val)).card)
                  = (linExt RA).card *
                      (3 * ((linExt RB).filter (fun σB => (σB i).val < (σB j).val)).card) := by ring
              _ ≤ (linExt RA).card * (2 * (linExt RB).card) := Nat.mul_le_mul_left _ hij2
              _ = 2 * ((linExt RA).card * (linExt RB).card) := by ring
      · have hcut' : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
            ¬ (∀ a ∈ A, ∀ b ∉ A, R a b) := fun A h1' h2' h3' => hcut ⟨A, h1', h2', h3'⟩
        by_cases htwin : ∃ x y : Fin n, x ≠ y ∧ ¬ R x y ∧ ¬ R y x ∧
            ∀ z : Fin n, z ≠ x → z ≠ y → (R z x ↔ R z y) ∧ (R x z ↔ R y z)
        · exact h1 n R hrefl htrans hanti htwin
        · have hnotwin : ∀ x y : Fin n, x ≠ y → ¬ R x y → ¬ R y x →
              ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ¬ ((R z x ↔ R z y) ∧ (R x z ↔ R y z)) := by
            intro x y hne hxy hyx
            by_contra hall
            push Not at hall
            exact htwin ⟨x, y, hne, hxy, hyx, hall⟩
          by_cases hn2 : n ≤ 2
          · exfalso
            rcases hnot_tot with ⟨a, b, hab, hba⟩
            have hne : a ≠ b := fun h => hab (h ▸ hrefl a)
            obtain ⟨z, hza, hzb, _⟩ := hnotwin a b hne hab hba
            have ha := a.isLt
            have hb := b.isLt
            have hz := z.isLt
            have h1' : a.val ≠ b.val := fun h => hne (Fin.ext h)
            have h2' : z.val ≠ a.val := fun h => hza (Fin.ext h)
            have h3' : z.val ≠ b.val := fun h => hzb (Fin.ext h)
            omega
          · by_cases hn34 : n = 3 ∨ n = 4
            · exact h2 n hn34 R hrefl htrans hanti hnot_tot hcut' hnotwin
            · exact h3 n (by omega) R hrefl htrans hanti hnot_tot hcut' hnotwin
  letI : Fintype P := Fintype.ofFinite P
  classical
  let n : ℕ := Nat.card P
  have hn_card : Fintype.card P = n := (Nat.card_eq_fintype_card).symm
  let e : Fin n ≃ P := (Fintype.equivFinOfCardEq hn_card).symm
  let R : Fin n → Fin n → Prop := fun a b => e a ≤ e b
  haveI : DecidableRel R := fun a b => inferInstanceAs (Decidable (e a ≤ e b))
  have hrefl : ∀ a, R a a := fun a => le_refl _
  have htrans : ∀ a b c, R a b → R b c → R a c := fun _ _ _ h1 h2 => le_trans h1 h2
  have hanti : ∀ a b, R a b → R b a → a = b := fun a b h1 h2 => e.injective (le_antisymm h1 h2)
  have hnot_tot_R : ∃ a b : Fin n, ¬ R a b ∧ ¬ R b a := by
    by_contra htot
    push Not at htot
    apply hnot_total
    refine ⟨fun u v => ?_⟩
    by_cases h : e (e.symm u) ≤ e (e.symm v)
    · left; simpa using h
    · right
      have := htot (e.symm u) (e.symm v) h
      simpa [R] using this
  obtain ⟨x, y, hlo, hhi⟩ := solve_fin n R hrefl htrans hanti hnot_tot_R
  -- Establish bijection between linExt R and total_ext
  let toExt : Equiv.Perm (Fin n) → OrderHom P ℕ := fun σ =>
    if hσ : σ ∈ linExt R then
      ⟨fun p => (σ (e.symm p)).val + 1, fun p q hpq => by
        have hrel : R (e.symm p) (e.symm q) := by simpa [R] using hpq
        have hle := (Finset.mem_filter.mp hσ).2 _ _ hrel
        dsimp only
        omega⟩
    else
      ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have htoExt_apply : ∀ σ ∈ linExt R, ∀ p : P, toExt σ p = (σ (e.symm p)).val + 1 := by
    intro σ hσ p
    simp only [toExt, dif_pos hσ]
    rfl
  have htoExt_mem : ∀ σ ∈ linExt R, toExt σ ∈ total_ext := by
    intro σ hσ
    rw [htotal_ext_def]
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨p, rfl⟩
      rw [htoExt_apply σ hσ p]
      have hlt := (σ (e.symm p)).isLt
      omega
    · rintro ⟨hk1, hkn⟩
      refine ⟨e (σ.symm ⟨k - 1, by omega⟩), ?_⟩
      rw [htoExt_apply σ hσ]
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      omega
  have htoExt_inj : Set.InjOn toExt (linExt R : Set (Equiv.Perm (Fin n))) := by
    intro σ1 hσ1 σ2 hσ2 heq
    ext i
    have hval := congrArg (fun f : OrderHom P ℕ => f (e i)) heq
    rw [htoExt_apply σ1 hσ1, htoExt_apply σ2 hσ2] at hval
    simp only [Equiv.symm_apply_apply] at hval
    omega
  have htoExt_surj : ∀ f ∈ total_ext, ∃ σ ∈ linExt R, toExt σ = f := by
    intro f hf
    have hrange : Set.range f = Set.Icc 1 n := (htotal_ext_def f).mp hf
    have hf_mem : ∀ p : P, 1 ≤ f p ∧ f p ≤ n := fun p => by
      have : f p ∈ Set.Icc 1 n := hrange ▸ ⟨p, rfl⟩
      exact this
    let g : Fin n → Fin n := fun i => ⟨f (e i) - 1, by have := hf_mem (e i); omega⟩
    have hg_surj : Function.Surjective g := by
      intro k
      have hk : k.val + 1 ∈ Set.range f := by
        rw [hrange]
        exact ⟨by omega, by have := k.isLt; omega⟩
      rcases hk with ⟨p, hp⟩
      refine ⟨e.symm p, Fin.ext ?_⟩
      dsimp only [g]
      rw [Equiv.apply_symm_apply, hp]
      omega
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hg_surj)
    have hσ_mem : σ ∈ linExt R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
      have hle : f (e a) ≤ f (e b) := f.monotone hab
      have ha := hf_mem (e a)
      have hb := hf_mem (e b)
      change f (e a) - 1 ≤ f (e b) - 1
      omega
    refine ⟨σ, hσ_mem, ?_⟩
    ext p
    rw [htoExt_apply σ hσ_mem p]
    change f (e (e.symm p)) - 1 + 1 = f p
    rw [Equiv.apply_symm_apply]
    have hp := hf_mem p
    omega
  have htotal_eq : total_ext = toExt '' (linExt R : Set (Equiv.Perm (Fin n))) := by
    ext f
    exact ⟨fun hf => let ⟨σ, hσ, hfeq⟩ := htoExt_surj f hf; ⟨σ, hσ, hfeq⟩,
      fun ⟨σ, hσ, hfeq⟩ => hfeq ▸ htoExt_mem σ hσ⟩
  have hfilt_eq :
      {f ∈ total_ext | f (e x) < f (e y)} =
        toExt '' (((linExt R).filter (fun σ => (σ x).val < (σ y).val) : Finset _) :
          Set (Equiv.Perm (Fin n))) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hf, hlt⟩
      obtain ⟨σ, hσ, rfl⟩ := htoExt_surj f hf
      rw [htoExt_apply σ hσ, htoExt_apply σ hσ] at hlt
      simp only [Equiv.symm_apply_apply] at hlt
      exact ⟨σ, ⟨hσ, by omega⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, hlt⟩, rfl⟩
      refine ⟨htoExt_mem σ hσ, ?_⟩
      rw [htoExt_apply σ hσ, htoExt_apply σ hσ]
      simp only [Equiv.symm_apply_apply]
      omega
  have hcard_tot : total_ext.ncard = (linExt R).card := by
    rw [htotal_eq, htoExt_inj.ncard_image, Set.ncard_coe_finset]
  have hcard_filt :
      {f ∈ total_ext | f (e x) < f (e y)}.ncard =
        ((linExt R).filter (fun σ => (σ x).val < (σ y).val)).card := by
    rw [hfilt_eq, (htoExt_inj.mono (by
      intro σ hσ
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).1)).ncard_image, Set.ncard_coe_finset]
  have hpos : 0 < (linExt R).card := (linExt_nonempty n R hrefl htrans hanti).card_pos
  refine ⟨e x, e y, ?_⟩
  rw [hcard_tot, hcard_filt, Set.mem_Icc]
  have hposQ : (0 : ℚ) < ((linExt R).card : ℚ) := Nat.cast_pos.mpr hpos
  have hloQ : ((linExt R).card : ℚ) ≤
      3 * (((linExt R).filter (fun σ => (σ x).val < (σ y).val)).card : ℚ) := by
    exact_mod_cast hlo
  have hhiQ : 3 * (((linExt R).filter (fun σ => (σ x).val < (σ y).val)).card : ℚ) ≤
      2 * ((linExt R).card : ℚ) := by
    exact_mod_cast hhi
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hposQ]
    linarith
  · rw [div_le_div_iff₀ hposQ (by norm_num : (0 : ℚ) < 3)]
    linarith

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R5
