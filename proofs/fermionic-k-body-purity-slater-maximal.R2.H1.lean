-- Credit: @CainMinami
import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R2

open scoped BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal

namespace OMA.FermionicPurityR2H1

/-! ### Section 1: Permutation sign via inversions -/

private def permInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

private def sgnProd {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    if σ p.2 < σ p.1 then (-1 : ℤ) else 1

private lemma sgnProd_eq_neg_one_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sgnProd σ = (-1 : ℤ) ^ permInvCount σ := by
  unfold sgnProd permInvCount
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_filter]

private def mkOrdPair {n : ℕ} (x y : Fin n) : Fin n × Fin n :=
  if x < y then (x, y) else (y, x)

private lemma sgnProd_mul_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a < b) :
    sgnProd (σ * Equiv.swap a b) = - sgnProd σ := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let g : Equiv.Perm (Fin n) → Fin n × Fin n → ℤ :=
    fun τ p => if τ p.2 < τ p.1 then (-1 : ℤ) else 1
  have hab_mem : (a, b) ∈ S := by simp [S, hab]
  have hS_split : ∀ τ : Equiv.Perm (Fin n),
      sgnProd τ = g τ (a, b) * ∏ p ∈ S.erase (a, b), g τ p := fun τ =>
    (Finset.mul_prod_erase S (g τ) hab_mem).symm
  rw [hS_split (σ * Equiv.swap a b), hS_split σ]
  have hflip : g (σ * Equiv.swap a b) (a, b) = - g σ (a, b) := by
    simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hne : σ a ≠ σ b := σ.injective.ne (ne_of_lt hab)
    by_cases h1 : σ a < σ b
    · have h2 : ¬ σ b < σ a := not_lt.mpr (le_of_lt h1)
      simp [h1, h2]
    · have h2 : σ b < σ a := lt_of_le_of_ne (not_lt.mp h1) hne.symm
      simp [h1, h2]
  rw [hflip, neg_mul]
  apply congrArg Neg.neg
  apply congrArg (g σ (a, b) * ·)
  let S0 := (S.erase (a, b)).filter (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b)
  let S1 := (S.erase (a, b)).filter (fun p => ¬ (p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b))
  have hpart : ∀ τ : Equiv.Perm (Fin n),
      ∏ p ∈ S.erase (a, b), g τ p = (∏ p ∈ S0, g τ p) * (∏ p ∈ S1, g τ p) := fun τ =>
    (Finset.prod_filter_mul_prod_filter_not (S.erase (a, b))
      (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b) (g τ)).symm
  rw [hpart (σ * Equiv.swap a b), hpart σ]
  have hS0 : ∏ p ∈ S0, g (σ * Equiv.swap a b) p = ∏ p ∈ S0, g σ p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [S0, Finset.mem_filter] at hp
    obtain ⟨_, h1a, h1b, h2a, h2b⟩ := hp
    simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1a h1b,
      Equiv.swap_apply_of_ne_of_ne h2a h2b]
  rw [hS0]
  apply congrArg ((∏ p ∈ S0, g σ p) * ·)
  let C : Finset (Fin n) := (Finset.univ.erase a).erase b
  let pairSet : Fin n → Finset (Fin n × Fin n) := fun c => {mkOrdPair c a, mkOrdPair c b}
  have hS1_eq : S1 = C.biUnion pairSet := by
    ext ⟨u, v⟩
    simp only [S1, S, C, pairSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hneq, huv⟩, hnot⟩
      have hcases : u = a ∨ u = b ∨ v = a ∨ v = b := by tauto
      rcases hcases with hu | hu | hv | hv
      · have hav : a < v := hu ▸ huv
        have hvb : v ≠ b := fun h => hneq (by rw [hu, h])
        have hva : v ≠ a := ne_of_gt hav
        refine ⟨v, ⟨hvb, hva⟩, Or.inl ?_⟩
        rw [hu]
        simp [mkOrdPair, not_lt.mpr (le_of_lt hav)]
      · have hbv : b < v := hu ▸ huv
        have hva : v ≠ a := ne_of_gt (lt_trans hab hbv)
        have hvb : v ≠ b := ne_of_gt hbv
        refine ⟨v, ⟨hvb, hva⟩, Or.inr ?_⟩
        rw [hu]
        simp [mkOrdPair, not_lt.mpr (le_of_lt hbv)]
      · have hua_lt : u < a := hv ▸ huv
        have hua : u ≠ a := ne_of_lt hua_lt
        have hub : u ≠ b := ne_of_lt (lt_trans hua_lt hab)
        refine ⟨u, ⟨hub, hua⟩, Or.inl ?_⟩
        rw [hv]
        simp [mkOrdPair, hua_lt]
      · have hub_lt : u < b := hv ▸ huv
        have hua : u ≠ a := fun h => hneq (by rw [h, hv])
        have hub : u ≠ b := ne_of_lt hub_lt
        refine ⟨u, ⟨hub, hua⟩, Or.inr ?_⟩
        rw [hv]
        simp [mkOrdPair, hub_lt]
    · rintro ⟨c, ⟨hcb, hca⟩, h | h⟩
      · simp only [mkOrdPair] at h
        split_ifs at h with hlt
        · have hu : u = c := (Prod.mk.inj h).1
          have hv : v = a := (Prod.mk.inj h).2
          rw [hu, hv]
          exact ⟨⟨fun h' => hca (Prod.mk.inj h').1, hlt⟩, by tauto⟩
        · have hu : u = a := (Prod.mk.inj h).1
          have hv : v = c := (Prod.mk.inj h).2
          have hgt : a < c := lt_of_le_of_ne (not_lt.mp hlt) hca.symm
          rw [hu, hv]
          exact ⟨⟨fun h' => hcb (Prod.mk.inj h').2, hgt⟩, by tauto⟩
      · simp only [mkOrdPair] at h
        split_ifs at h with hlt
        · have hu : u = c := (Prod.mk.inj h).1
          have hv : v = b := (Prod.mk.inj h).2
          rw [hu, hv]
          exact ⟨⟨fun h' => hca (Prod.mk.inj h').1, hlt⟩, by tauto⟩
        · have hu : u = b := (Prod.mk.inj h).1
          have hv : v = c := (Prod.mk.inj h).2
          have hgt : b < c := lt_of_le_of_ne (not_lt.mp hlt) hcb.symm
          rw [hu, hv]
          exact ⟨⟨fun h' => (ne_of_lt hab) (Prod.mk.inj h').1.symm, hgt⟩, by tauto⟩
  have hdisj : Set.PairwiseDisjoint (↑C : Set (Fin n)) pairSet := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe] at hc₁ hc₂
    simp only [C, Finset.mem_erase, Finset.mem_univ, and_true] at hc₁ hc₂
    show Disjoint (pairSet c₁) (pairSet c₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    have extract : ∀ c, c ≠ a → c ≠ b → ∀ q, (q = mkOrdPair c a ∨ q = mkOrdPair c b) →
        (q.1 = c ∧ (q.2 = a ∨ q.2 = b)) ∨ (q.2 = c ∧ (q.1 = a ∨ q.1 = b)) := by
      intro c hca hcb q hq
      rcases hq with rfl | rfl <;> unfold mkOrdPair <;> split_ifs <;> simp
    have e1 := extract c₁ hc₁.2 hc₁.1 p hp₁
    have e2 := extract c₂ hc₂.2 hc₂.1 p hp₂
    rcases e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases e2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hne (h1.symm.trans h3)
    · rcases h2 with h2 | h2 <;> [exact hc₂.2 (h3.symm.trans h2); exact hc₂.1 (h3.symm.trans h2)]
    · rcases h4 with h4 | h4 <;> [exact hc₁.2 (h1.symm.trans h4); exact hc₁.1 (h1.symm.trans h4)]
    · exact hne (h1.symm.trans h3)
  rw [hS1_eq, Finset.prod_biUnion hdisj, Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro c hc
  simp only [C, Finset.mem_erase, Finset.mem_univ, and_true] at hc
  obtain ⟨hcb, hca⟩ := hc
  have hne_pair : mkOrdPair c a ≠ mkOrdPair c b := by
    intro h
    unfold mkOrdPair at h
    split_ifs at h with h1 h2 h2
    · exact (ne_of_lt hab) (Prod.mk.inj h).2
    · exact hcb (Prod.mk.inj h).1
    · exact hcb (Prod.mk.inj h).2
    · exact (ne_of_lt hab) (Prod.mk.inj h).1
  simp only [pairSet, Finset.prod_pair hne_pair]
  have hσca : σ c ≠ σ a := σ.injective.ne hca
  have hσcb : σ c ≠ σ b := σ.injective.ne hcb
  by_cases hca_lt : c < a <;> by_cases hcb_lt : c < b
  · simp only [g, mkOrdPair, hca_lt, hcb_lt, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · exact absurd (lt_trans hca_lt hab) hcb_lt
  · simp only [g, mkOrdPair, hca_lt, hcb_lt, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases h1 : σ c < σ a <;> by_cases h2 : σ c < σ b
    · have h3 : ¬ σ a < σ c := not_lt.mpr (le_of_lt h1)
      have h4 : ¬ σ b < σ c := not_lt.mpr (le_of_lt h2)
      simp [h1, h2, h3, h4]
    · have h3 : ¬ σ a < σ c := not_lt.mpr (le_of_lt h1)
      have h4 : σ b < σ c := lt_of_le_of_ne (not_lt.mp h2) hσcb.symm
      simp [h1, h2, h3, h4]
    · have h3 : σ a < σ c := lt_of_le_of_ne (not_lt.mp h1) hσca.symm
      have h4 : ¬ σ b < σ c := not_lt.mpr (le_of_lt h2)
      simp [h1, h2, h3, h4]
    · have h3 : σ a < σ c := lt_of_le_of_ne (not_lt.mp h1) hσca.symm
      have h4 : σ b < σ c := lt_of_le_of_ne (not_lt.mp h2) hσcb.symm
      simp [h1, h2, h3, h4]
  · simp only [g, mkOrdPair, hca_lt, hcb_lt, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

private lemma perm_sign_eq_neg_one_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ permInvCount σ := by
  rw [← sgnProd_eq_neg_one_pow]
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    simp only [map_one, Units.val_one, sgnProd]
    symm
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [not_lt.mpr (le_of_lt hp)]
  | swap_mul f x y hxy ih =>
    have hconj : Equiv.swap x y * f = f * Equiv.swap (f.symm x) (f.symm y) := by
      ext i
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases h1 : i = f.symm x
      · subst h1; simp
      · by_cases h2 : i = f.symm y
        · subst h2; simp [hxy.symm]
        · have hf1 : f i ≠ x := fun h => h1 (by simp [← h])
          have hf2 : f i ≠ y := fun h => h2 (by simp [← h])
          simp [h1, h2, hf1, hf2]
    rw [map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
      ih, hconj]
    have hne : f.symm x ≠ f.symm y := f.symm.injective.ne hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (sgnProd_mul_swap f hlt).symm
    · rw [Equiv.swap_comm]
      exact (sgnProd_mul_swap f hgt).symm

/-! ### Section 2: Antisymmetric functions, `coeff`, and RDM / purity expansion -/

private lemma antisymm_eq_zero_of_not_injective {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) {f : Fin N → Fin d} (hf : ¬ Function.Injective f) : Ψ f = 0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨i, j, hfeq, hij⟩ := hf
  have hcomp : f ∘ Equiv.swap i j = f := by
    funext x
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hfeq]
    · rw [h2, hfeq]
    · rfl
  have h := hA (Equiv.swap i j) f
  rw [hcomp, Equiv.Perm.sign_swap hij] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have h2 : (2 : ℂ) * Ψ f = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma image_orderEmbOfFin {n d : ℕ} (A : Finset (Fin d)) (hA : A.card = n) :
    Finset.univ.image (A.orderEmbOfFin hA) = A := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hr := Finset.range_orderEmbOfFin A hA
  change x ∈ Set.range (A.orderEmbOfFin hA) ↔ x ∈ (A : Set (Fin d))
  rw [hr]

private lemma exists_perm_of_image_eq {n d : ℕ} {A : Finset (Fin d)} (hA : A.card = n)
    {f : Fin n → Fin d} (hf : Finset.univ.image f = A) :
    ∃ σ : Equiv.Perm (Fin n), f = (A.orderEmbOfFin hA) ∘ σ := by
  have hfinj : Function.Injective f := by
    have hc : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
      rw [hf, hA, Finset.card_fin]
    have hinjOn := Finset.card_image_iff.mp hc
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hmem : ∀ i : Fin n, ∃ j : Fin n, A.orderEmbOfFin hA j = f i := by
    intro i
    have hfi : f i ∈ A := by
      rw [← hf]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    have hr := Finset.range_orderEmbOfFin A hA
    have : f i ∈ Set.range (A.orderEmbOfFin hA) := by
      rw [hr]; exact hfi
    exact this
  let g : Fin n → Fin n := fun i => Classical.choose (hmem i)
  have hg : ∀ i, A.orderEmbOfFin hA (g i) = f i := fun i => Classical.choose_spec (hmem i)
  have hginj : Function.Injective g := by
    intro i₁ i₂ h
    apply hfinj
    rw [← hg i₁, ← hg i₂, h]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  funext i
  exact (hg i).symm

private lemma sum_filter_image_eq_perm {n d : ℕ} {M : Type*} [AddCommMonoid M]
    (A : Finset (Fin d)) (hA : A.card = n) (F : (Fin n → Fin d) → M) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin d => Finset.univ.image f = A), F f =
      ∑ σ : Equiv.Perm (Fin n), F ((A.orderEmbOfFin hA) ∘ σ) := by
  symm
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin n) => ((A.orderEmbOfFin hA) ∘ σ : Fin n → Fin d))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.image_image, Finset.image_univ_of_surjective σ.surjective, image_orderEmbOfFin]
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext fun i => (A.orderEmbOfFin hA).injective (congrFun h i)
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq hA hf
    exact ⟨σ, Finset.mem_coe.mpr (Finset.mem_univ σ), hσ.symm⟩

private noncomputable def coeff {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (A : Finset (Fin d)) : ℂ :=
  if h : A.card = N then
    ((Nat.factorial N : ℝ).sqrt : ℂ) * Ψ (A.orderEmbOfFin h)
  else 0

private lemma norm_sign_mul {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ} (hA : Antisymmetric Ψ)
    (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin d) :
    ‖Ψ (f ∘ σ)‖ = ‖Ψ f‖ := by
  rw [hA σ f, norm_mul]
  have h1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, one_mul]

private lemma norm_coeff_sq {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ} (hA : Antisymmetric Ψ)
    (A : Finset (Fin d)) :
    ‖coeff Ψ A‖ ^ 2 =
      ∑ f : Fin N → Fin d, if Finset.univ.image f = A then ‖Ψ f‖ ^ 2 else 0 := by
  rw [← Finset.sum_filter]
  by_cases hcard : A.card = N
  · rw [sum_filter_image_eq_perm A hcard (fun f => ‖Ψ f‖ ^ 2)]
    simp only [coeff, dif_pos hcard, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcongr : ∀ σ : Equiv.Perm (Fin N),
        ‖Ψ ((A.orderEmbOfFin hcard) ∘ σ)‖ ^ 2 = ‖Ψ (A.orderEmbOfFin hcard)‖ ^ 2 := fun σ => by
      rw [norm_sign_mul hA σ]
    simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  · simp only [coeff, dif_neg hcard, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    symm
    apply Finset.sum_eq_zero
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      apply hcard
      rw [← hf, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    simp [antisymm_eq_zero_of_not_injective hA hnotinj]

private lemma sum_norm_coeff_sq {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ} (hA : Antisymmetric Ψ)
    (hnorm : ∑ f, ‖Ψ f‖ ^ 2 = 1) :
    ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard N, ‖coeff Ψ A‖ ^ 2 = 1 := by
  have h1 : ∑ A : Finset (Fin d), ‖coeff Ψ A‖ ^ 2 =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard N, ‖coeff Ψ A‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro A _ hnotmem
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hnotmem
    simp [coeff, hnotmem]
  rw [← h1]
  simp_rw [norm_coeff_sq hA]
  rw [Finset.sum_comm]
  simp [hnorm]

private def invCount {d : ℕ} (A B : Finset (Fin d)) : ℕ :=
  ∑ i ∈ A, (B.filter (fun j => j < i)).card

private def appendPerm {k R : ℕ} (σ₁ : Equiv.Perm (Fin k)) (σ₂ : Equiv.Perm (Fin R)) :
    Equiv.Perm (Fin (k + R)) :=
  finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr σ₁ σ₂).trans finSumFinEquiv)

private lemma append_comp_appendPerm {k R d : ℕ} (u : Fin k → Fin d) (v : Fin R → Fin d)
    (σ₁ : Equiv.Perm (Fin k)) (σ₂ : Equiv.Perm (Fin R)) :
    Fin.append (u ∘ σ₁) (v ∘ σ₂) = (Fin.append u v) ∘ (appendPerm σ₁ σ₂) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp [appendPerm, Fin.append_left, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_apply_left]
  · simp [appendPerm, Fin.append_right, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_apply_right]

private lemma sign_appendPerm {k R : ℕ} (σ₁ : Equiv.Perm (Fin k)) (σ₂ : Equiv.Perm (Fin R)) :
    Equiv.Perm.sign (appendPerm σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  change Equiv.Perm.sign (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ₁ σ₂)) = _
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma sqrt_fact_mul_append_orderEmbOfFin {k R d : ℕ} {Ψ : (Fin (k + R) → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) {A B : Finset (Fin d)} (hcA : A.card = k) (hcB : B.card = R)
    (hdisj : Disjoint A B) :
    ((Nat.factorial (k + R) : ℝ).sqrt : ℂ) *
      Ψ (Fin.append (A.orderEmbOfFin hcA) (B.orderEmbOfFin hcB)) =
      (-1 : ℂ) ^ invCount A B * coeff Ψ (A ∪ B) := by
  have hcAB : (A ∪ B).card = k + R := by
    rw [Finset.card_union_of_disjoint hdisj, hcA, hcB]
  let f : Fin (k + R) → Fin d := Fin.append (A.orderEmbOfFin hcA) (B.orderEmbOfFin hcB)
  have hf_img : Finset.univ.image f = A ∪ B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨p, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · left; simp [f, Fin.append_left, Finset.orderEmbOfFin_mem]
      · right; simp [f, Fin.append_right, Finset.orderEmbOfFin_mem]
    · rintro (hx | hx)
      · have hr := Finset.range_orderEmbOfFin A hcA
        have : x ∈ Set.range (A.orderEmbOfFin hcA) := by rw [hr]; exact hx
        obtain ⟨i, rfl⟩ := this
        exact ⟨Fin.castAdd R i, by simp [f, Fin.append_left]⟩
      · have hr := Finset.range_orderEmbOfFin B hcB
        have : x ∈ Set.range (B.orderEmbOfFin hcB) := by rw [hr]; exact hx
        obtain ⟨j, rfl⟩ := this
        exact ⟨Fin.natAdd k j, by simp [f, Fin.append_right]⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq hcAB hf_img
  have hinv_eq : permInvCount σ = invCount A B := by
    unfold permInvCount invCount
    have hcard_sigma :
        (Finset.univ.filter (fun p : Fin (k + R) × Fin (k + R) => p.1 < p.2 ∧ σ p.2 < σ p.1)).card =
        (Finset.univ.filter (fun p : Fin k × Fin R =>
          B.orderEmbOfFin hcB p.2 < A.orderEmbOfFin hcA p.1)).card := by
      symm
      refine Finset.card_bij
        (fun (p : Fin k × Fin R) _ => (Fin.castAdd R p.1, Fin.natAdd k p.2)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨?_, ?_⟩
        · rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
        · have h1 : (A ∪ B).orderEmbOfFin hcAB (σ (Fin.natAdd k j)) = B.orderEmbOfFin hcB j := by
            have := congrFun hσ (Fin.natAdd k j)
            simpa [f, Fin.append_right] using this.symm
          have h2 : (A ∪ B).orderEmbOfFin hcAB (σ (Fin.castAdd R i)) = A.orderEmbOfFin hcA i := by
            have := congrFun hσ (Fin.castAdd R i)
            simpa [f, Fin.append_left] using this.symm
          rw [← ((A ∪ B).orderEmbOfFin hcAB).lt_iff_lt, h1, h2]
          exact hp
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castAdd_injective k R h.1) (Fin.natAdd_injective R k h.2)
      · intro ⟨p₁, p₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨hlt, hσlt⟩ := hp
        have hflt : f p₂ < f p₁ := by
          rw [hσ]
          exact ((A ∪ B).orderEmbOfFin hcAB).strictMono hσlt
        revert hlt hflt
        refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) p₁
        · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) p₂
          · intro hlt hflt
            exfalso
            have hi : i₁ < i₂ := by
              rw [Fin.lt_def] at hlt ⊢
              simpa [Fin.val_castAdd] using hlt
            have h' : A.orderEmbOfFin hcA i₂ < A.orderEmbOfFin hcA i₁ := by
              simpa [f, Fin.append_left] using hflt
            exact lt_asymm h' ((A.orderEmbOfFin hcA).strictMono hi)
          · intro _ hflt
            refine ⟨(i₁, j₂), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [f, Fin.append_left, Fin.append_right] using hflt
        · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) p₂
          · intro hlt _
            exfalso
            rw [Fin.lt_def] at hlt
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt
            omega
          · intro hlt hflt
            exfalso
            have hj : j₁ < j₂ := by
              rw [Fin.lt_def] at hlt ⊢
              simp only [Fin.val_natAdd] at hlt
              omega
            have h' : B.orderEmbOfFin hcB j₂ < B.orderEmbOfFin hcB j₁ := by
              simpa [f, Fin.append_right] using hflt
            exact lt_asymm h' ((B.orderEmbOfFin hcB).strictMono hj)
    rw [hcard_sigma]
    have hcard_prod :
        (Finset.univ.filter (fun p : Fin k × Fin R =>
          B.orderEmbOfFin hcB p.2 < A.orderEmbOfFin hcA p.1)).card =
        ∑ i : Fin k, (Finset.univ.filter (fun j : Fin R =>
          B.orderEmbOfFin hcB j < A.orderEmbOfFin hcA i)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp; simp_all
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp_all
      · intro ⟨i, j⟩ hp; exact ⟨(i, j), by simp_all, rfl⟩
    rw [hcard_prod]
    refine Finset.sum_nbij (fun i : Fin k => A.orderEmbOfFin hcA i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem A hcA i
    · intro i₁ _ i₂ _ h; exact (A.orderEmbOfFin hcA).injective h
    · intro a ha
      rw [Finset.mem_coe] at ha
      have hr := Finset.range_orderEmbOfFin A hcA
      have : a ∈ Set.range (A.orderEmbOfFin hcA) := by rw [hr]; exact ha
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    · intro i _
      refine Finset.card_nbij (fun j : Fin R => B.orderEmbOfFin hcB j) ?_ ?_ ?_
      · intro j hj
        have hj' : B.orderEmbOfFin hcB j < A.orderEmbOfFin hcA i := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem B hcB j, hj'⟩
      · intro j₁ _ j₂ _ h; exact (B.orderEmbOfFin hcB).injective h
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb
        have hr := Finset.range_orderEmbOfFin B hcB
        have : b ∈ Set.range (B.orderEmbOfFin hcB) := by rw [hr]; exact hb.1
        obtain ⟨j, rfl⟩ := this
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb.2⟩), rfl⟩
  have hΨ : Ψ f = (-1 : ℂ) ^ invCount A B * Ψ ((A ∪ B).orderEmbOfFin hcAB) := by
    rw [hσ, hA σ, perm_sign_eq_neg_one_pow, hinv_eq]
    push_cast
    rfl
  change ((Nat.factorial (k + R) : ℝ).sqrt : ℂ) * Ψ f = _
  rw [hΨ]
  simp only [coeff, dif_pos hcAB]
  ring

private lemma rdm_eq_zero_of_not_inj_left {k R d : ℕ} {Ψ : (Fin (k + R) → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) {I J : Fin k → Fin d} (hI : ¬ Function.Injective I) :
    rdm Ψ I J = 0 := by
  unfold rdm
  apply Finset.sum_eq_zero
  intro L _
  have hnotinj : ¬ Function.Injective (Fin.append I L) := by
    intro hinj
    apply hI
    intro i₁ i₂ h
    exact Fin.castAdd_injective k R (hinj (by simpa [Fin.append_left] using h))
  rw [antisymm_eq_zero_of_not_injective hA hnotinj, zero_mul]

private lemma rdm_eq_zero_of_not_inj_right {k R d : ℕ} {Ψ : (Fin (k + R) → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) {I J : Fin k → Fin d} (hJ : ¬ Function.Injective J) :
    rdm Ψ I J = 0 := by
  unfold rdm
  apply Finset.sum_eq_zero
  intro L _
  have hnotinj : ¬ Function.Injective (Fin.append J L) := by
    intro hinj
    apply hJ
    intro i₁ i₂ h
    exact Fin.castAdd_injective k R (hinj (by simpa [Fin.append_left] using h))
  rw [antisymm_eq_zero_of_not_injective hA hnotinj, star_zero, mul_zero]

private lemma norm_rdm_comp_perm {k R d : ℕ} {Ψ : (Fin (k + R) → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) (I J : Fin k → Fin d) (σI σJ : Equiv.Perm (Fin k)) :
    ‖rdm Ψ (I ∘ σI) (J ∘ σJ)‖ = ‖rdm Ψ I J‖ := by
  have h : rdm Ψ (I ∘ σI) (J ∘ σJ) =
      (((Equiv.Perm.sign σI : ℤ) : ℂ) * star ((Equiv.Perm.sign σJ : ℤ) : ℂ)) * rdm Ψ I J := by
    unfold rdm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    have h1 : Ψ (Fin.append (I ∘ σI) L) = ((Equiv.Perm.sign σI : ℤ) : ℂ) * Ψ (Fin.append I L) := by
      have heq : Fin.append (I ∘ σI) L = (Fin.append I L) ∘ appendPerm σI 1 := by
        simpa using append_comp_appendPerm I L σI (1 : Equiv.Perm (Fin R))
      rw [heq, hA, sign_appendPerm, map_one, mul_one]
    have h2 : Ψ (Fin.append (J ∘ σJ) L) = ((Equiv.Perm.sign σJ : ℤ) : ℂ) * Ψ (Fin.append J L) := by
      have heq : Fin.append (J ∘ σJ) L = (Fin.append J L) ∘ appendPerm σJ 1 := by
        simpa using append_comp_appendPerm J L σJ (1 : Equiv.Perm (Fin R))
      rw [heq, hA, sign_appendPerm, map_one, mul_one]
    rw [h1, h2, star_mul]
    ring
  rw [h, norm_mul, norm_mul, norm_star]
  have hs : ∀ σ : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs σI, hs σJ, one_mul, one_mul]

private lemma fact_mul_rdm_orderEmbOfFin {k R d : ℕ} {Ψ : (Fin (k + R) → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) {A_I A_J : Finset (Fin d)} (hI : A_I.card = k) (hJ : A_J.card = k) :
    ((Nat.factorial (k + R) : ℝ) : ℂ) *
      rdm Ψ (A_I.orderEmbOfFin hI) (A_J.orderEmbOfFin hJ) =
    (Nat.factorial R : ℂ) *
      ∑ B ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
        (-1 : ℂ) ^ (invCount A_I B + invCount A_J B) *
        coeff Ψ (A_I ∪ B) * star (coeff Ψ (A_J ∪ B)) := by
  unfold rdm
  rw [← Finset.sum_fiberwise Finset.univ (fun L : Fin R → Fin d => Finset.univ.image L)]
  have hsubset :
      ∑ B : Finset (Fin d),
        ∑ L ∈ Finset.univ.filter (fun L : Fin R → Fin d => Finset.univ.image L = B),
          Ψ (Fin.append (A_I.orderEmbOfFin hI) L) * star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) L)) =
      ∑ B ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
        ∑ L ∈ Finset.univ.filter (fun L : Fin R → Fin d => Finset.univ.image L = B),
          Ψ (Fin.append (A_I.orderEmbOfFin hI) L) * star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) L)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro B _ hnotmem
    apply Finset.sum_eq_zero
    intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    by_cases hcard : B.card = R
    · have hnotdisj : ¬ Disjoint B (A_I ∪ A_J) := by
        intro hdisj
        apply hnotmem
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hcard⟩
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
      rw [Finset.not_disjoint_iff] at hnotdisj
      obtain ⟨x, hxB, hxIJ⟩ := hnotdisj
      rw [← hL, Finset.mem_image] at hxB
      obtain ⟨j, _, hLj⟩ := hxB
      rw [Finset.mem_union] at hxIJ
      rcases hxIJ with hxI | hxJ
      · have hr := Finset.range_orderEmbOfFin A_I hI
        have : x ∈ Set.range (A_I.orderEmbOfFin hI) := by rw [hr]; exact hxI
        obtain ⟨i, hi⟩ := this
        have hnotinj : ¬ Function.Injective (Fin.append (A_I.orderEmbOfFin hI) L) := by
          intro hinj
          have heq : Fin.castAdd R i = Fin.natAdd k j :=
            hinj (by simp [Fin.append_left, Fin.append_right, hi, hLj])
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        rw [antisymm_eq_zero_of_not_injective hA hnotinj, zero_mul]
      · have hr := Finset.range_orderEmbOfFin A_J hJ
        have : x ∈ Set.range (A_J.orderEmbOfFin hJ) := by rw [hr]; exact hxJ
        obtain ⟨i, hi⟩ := this
        have hnotinj : ¬ Function.Injective (Fin.append (A_J.orderEmbOfFin hJ) L) := by
          intro hinj
          have heq : Fin.castAdd R i = Fin.natAdd k j :=
            hinj (by simp [Fin.append_left, Fin.append_right, hi, hLj])
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        rw [antisymm_eq_zero_of_not_injective hA hnotinj, star_zero, mul_zero]
    · have hnotinjL : ¬ Function.Injective L := by
        intro hinj
        apply hcard
        rw [← hL, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hnotinj : ¬ Function.Injective (Fin.append (A_I.orderEmbOfFin hI) L) := by
        intro hinj
        apply hnotinjL
        intro j₁ j₂ h
        exact Fin.natAdd_injective R k (hinj (by simpa [Fin.append_right] using h))
      rw [antisymm_eq_zero_of_not_injective hA hnotinj, zero_mul]
  rw [hsubset, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [Finset.mem_powersetCard] at hB
  obtain ⟨hBsub, hBcard⟩ := hB
  have hdisjI : Disjoint A_I B := by
    rw [Finset.disjoint_right]
    intro x hxB hxI
    have := hBsub hxB
    rw [Finset.mem_sdiff] at this
    exact this.2 (Finset.mem_union_left _ hxI)
  have hdisjJ : Disjoint A_J B := by
    rw [Finset.disjoint_right]
    intro x hxB hxJ
    have := hBsub hxB
    rw [Finset.mem_sdiff] at this
    exact this.2 (Finset.mem_union_right _ hxJ)
  rw [sum_filter_image_eq_perm B hBcard]
  have hperm_const : ∀ σ : Equiv.Perm (Fin R),
      Ψ (Fin.append (A_I.orderEmbOfFin hI) ((B.orderEmbOfFin hBcard) ∘ σ)) *
        star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) ((B.orderEmbOfFin hBcard) ∘ σ))) =
      Ψ (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)) *
        star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard))) := by
    intro σ
    have h1 : Ψ (Fin.append (A_I.orderEmbOfFin hI) ((B.orderEmbOfFin hBcard) ∘ σ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Ψ (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)) := by
      have heq : Fin.append (A_I.orderEmbOfFin hI) ((B.orderEmbOfFin hBcard) ∘ σ) =
          (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)) ∘ appendPerm 1 σ := by
        simpa using append_comp_appendPerm (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)
          (1 : Equiv.Perm (Fin k)) σ
      rw [heq, hA, sign_appendPerm, map_one, one_mul]
    have h2 : Ψ (Fin.append (A_J.orderEmbOfFin hJ) ((B.orderEmbOfFin hBcard) ∘ σ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Ψ (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard)) := by
      have heq : Fin.append (A_J.orderEmbOfFin hJ) ((B.orderEmbOfFin hBcard) ∘ σ) =
          (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard)) ∘ appendPerm 1 σ := by
        simpa using append_comp_appendPerm (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard)
          (1 : Equiv.Perm (Fin k)) σ
      rw [heq, hA, sign_appendPerm, map_one, one_mul]
    rw [h1, h2, star_mul]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * star ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)) *
          (star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard))) *
            star ((Equiv.Perm.sign σ : ℤ) : ℂ))
        = (((Equiv.Perm.sign σ : ℤ) : ℂ) * star ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          (Ψ (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)) *
            star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard)))) := by ring
      _ = _ := by rw [hsq, one_mul]
  simp only [hperm_const, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hsqrt : ((Nat.factorial (k + R) : ℝ) : ℂ) =
      (((Nat.factorial (k + R) : ℝ).sqrt : ℂ)) * star (((Nat.factorial (k + R) : ℝ).sqrt : ℂ)) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hI_eq := sqrt_fact_mul_append_orderEmbOfFin hA hI hBcard hdisjI
  have hJ_eq := congrArg star (sqrt_fact_mul_append_orderEmbOfFin hA hJ hBcard hdisjJ)
  simp only [star_mul, star_pow, star_neg, star_one] at hJ_eq
  calc ((Nat.factorial (k + R) : ℝ) : ℂ) *
        ((Nat.factorial R : ℂ) *
          (Ψ (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard)) *
            star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard)))))
      = (Nat.factorial R : ℂ) *
        ((((Nat.factorial (k + R) : ℝ).sqrt : ℂ) *
            Ψ (Fin.append (A_I.orderEmbOfFin hI) (B.orderEmbOfFin hBcard))) *
          (star (Ψ (Fin.append (A_J.orderEmbOfFin hJ) (B.orderEmbOfFin hBcard))) *
            star (((Nat.factorial (k + R) : ℝ).sqrt : ℂ)))) := by
        rw [hsqrt]; ring
    _ = (Nat.factorial R : ℂ) *
        (((-1 : ℂ) ^ invCount A_I B * coeff Ψ (A_I ∪ B)) *
          (star (coeff Ψ (A_J ∪ B)) * (-1 : ℂ) ^ invCount A_J B)) := by
        rw [hI_eq, hJ_eq]
    _ = (Nat.factorial R : ℂ) *
        ((-1 : ℂ) ^ (invCount A_I B + invCount A_J B) *
          coeff Ψ (A_I ∪ B) * star (coeff Ψ (A_J ∪ B))) := by
        rw [pow_add]; ring

private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 = ∑ x ∈ s, ∑ y ∈ s, (f x * star (f y)).re := by
  have h1 : ‖∑ x ∈ s, f x‖ ^ 2 = ((∑ x ∈ s, f x) * star (∑ y ∈ s, f y)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [h1, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

private lemma choose_sq_mul_purity {k R d : ℕ} {Ψ : (Fin (k + R) → Fin d) → ℂ}
    (hA : Antisymmetric Ψ) :
    ((k + R).choose k : ℝ) ^ 2 * purity Ψ =
      ∑ A_I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ∑ A_J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          ∑ B₁ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
            ∑ B₂ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
              ((-1 : ℂ) ^ (invCount A_I B₁ + invCount A_J B₁ + invCount A_I B₂ + invCount A_J B₂) *
                (coeff Ψ (A_I ∪ B₁) * coeff Ψ (A_J ∪ B₂) *
                  star (coeff Ψ (A_J ∪ B₁) * coeff Ψ (A_I ∪ B₂)))).re := by
  unfold purity
  have hpartI : ∀ F : (Fin k → Fin d) → ℝ,
      (∀ I, ¬ Function.Injective I → F I = 0) →
      (∀ (A : Finset (Fin d)) (hA' : A.card = k) (σ : Equiv.Perm (Fin k)),
        F ((A.orderEmbOfFin hA') ∘ σ) = F (A.orderEmbOfFin hA')) →
      ∑ I : Fin k → Fin d, F I =
        (Nat.factorial k : ℝ) *
          ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            if h : A.card = k then F (A.orderEmbOfFin h) else 0 := by
    intro F hzero hinv
    rw [← Finset.sum_fiberwise Finset.univ (fun I : Fin k → Fin d => Finset.univ.image I)]
    have hsub :
        ∑ A : Finset (Fin d),
          ∑ I ∈ Finset.univ.filter (fun I : Fin k → Fin d => Finset.univ.image I = A), F I =
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          ∑ I ∈ Finset.univ.filter (fun I : Fin k → Fin d => Finset.univ.image I = A), F I := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro A _ hnotmem
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hnotmem
      apply Finset.sum_eq_zero
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      apply hzero
      intro hinj
      apply hnotmem
      rw [← hI, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hAmem
    rw [Finset.mem_powersetCard] at hAmem
    have hcard : A.card = k := hAmem.2
    rw [dif_pos hcard, sum_filter_image_eq_perm A hcard]
    simp only [hinv A hcard, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have houter : ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d, ‖rdm Ψ I J‖ ^ 2 =
      (Nat.factorial k : ℝ) *
        ∑ A_I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          if hI : A_I.card = k then
            ∑ J : Fin k → Fin d, ‖rdm Ψ (A_I.orderEmbOfFin hI) J‖ ^ 2
          else 0 := by
    apply hpartI
    · intro I hI
      apply Finset.sum_eq_zero
      intro J _
      simp [rdm_eq_zero_of_not_inj_left hA hI]
    · intro A hcard σ
      apply Finset.sum_congr rfl
      intro J _
      have h := norm_rdm_comp_perm hA (A.orderEmbOfFin hcard) J σ 1
      have h' : ‖rdm Ψ ((A.orderEmbOfFin hcard) ∘ σ) J‖ = ‖rdm Ψ (A.orderEmbOfFin hcard) J‖ := by
        simpa using h
      rw [h']
  rw [houter, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A_I hAI
  have hcI : A_I.card = k := (Finset.mem_powersetCard.mp hAI).2
  rw [dif_pos hcI]
  have hinner : ∑ J : Fin k → Fin d, ‖rdm Ψ (A_I.orderEmbOfFin hcI) J‖ ^ 2 =
      (Nat.factorial k : ℝ) *
        ∑ A_J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          if hJ : A_J.card = k then
            ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A_J.orderEmbOfFin hJ)‖ ^ 2
          else 0 := by
    apply hpartI
    · intro J hJ
      simp [rdm_eq_zero_of_not_inj_right hA hJ]
    · intro A hcard σ
      have h := norm_rdm_comp_perm hA (A_I.orderEmbOfFin hcI) (A.orderEmbOfFin hcard) 1 σ
      have h' : ‖rdm Ψ (A_I.orderEmbOfFin hcI) ((A.orderEmbOfFin hcard) ∘ σ)‖ =
          ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A.orderEmbOfFin hcard)‖ := by
        simpa using h
      rw [h']
  rw [hinner, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A_J hAJ
  have hcJ : A_J.card = k := (Finset.mem_powersetCard.mp hAJ).2
  rw [dif_pos hcJ]
  have hRpos : (Nat.factorial R : ℝ) ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R))
  have hchoose_id : ((k + R).choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial R : ℝ) =
      (Nat.factorial (k + R) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k R)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hnorm_eq :
      ((k + R).choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) *
        ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A_J.orderEmbOfFin hcJ)‖ ^ 2 =
      ‖∑ B ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
        (-1 : ℂ) ^ (invCount A_I B + invCount A_J B) *
        coeff Ψ (A_I ∪ B) * star (coeff Ψ (A_J ∪ B))‖ ^ 2 := by
    apply mul_left_cancel₀ hRpos
    have hfact := congrArg (fun z : ℂ => ‖z‖ ^ 2) (fact_mul_rdm_orderEmbOfFin hA hcI hcJ)
    simp only [norm_mul, mul_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      sq_abs] at hfact
    calc (Nat.factorial R : ℝ) ^ 2 *
          (((k + R).choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) *
            ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A_J.orderEmbOfFin hcJ)‖ ^ 2)
        = (((k + R).choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial R : ℝ)) ^ 2 *
          ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A_J.orderEmbOfFin hcJ)‖ ^ 2 := by ring
      _ = (Nat.factorial (k + R) : ℝ) ^ 2 *
          ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A_J.orderEmbOfFin hcJ)‖ ^ 2 := by rw [hchoose_id]
      _ = (Nat.factorial R : ℝ) ^ 2 *
          ‖∑ B ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
            (-1 : ℂ) ^ (invCount A_I B + invCount A_J B) *
            coeff Ψ (A_I ∪ B) * star (coeff Ψ (A_J ∪ B))‖ ^ 2 := hfact
  calc ((k + R).choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) *
        ‖rdm Ψ (A_I.orderEmbOfFin hcI) (A_J.orderEmbOfFin hcJ)‖ ^ 2
      = ‖∑ B ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
          (-1 : ℂ) ^ (invCount A_I B + invCount A_J B) *
          coeff Ψ (A_I ∪ B) * star (coeff Ψ (A_J ∪ B))‖ ^ 2 := hnorm_eq
    _ = ∑ B₁ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
          ∑ B₂ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
            (((-1 : ℂ) ^ (invCount A_I B₁ + invCount A_J B₁) *
                coeff Ψ (A_I ∪ B₁) * star (coeff Ψ (A_J ∪ B₁))) *
              star ((-1 : ℂ) ^ (invCount A_I B₂ + invCount A_J B₂) *
                coeff Ψ (A_I ∪ B₂) * star (coeff Ψ (A_J ∪ B₂)))).re :=
        norm_sq_sum_eq_re_double_sum _ _
    _ = _ := by
        apply Finset.sum_congr rfl
        intro B₁ _
        apply Finset.sum_congr rfl
        intro B₂ _
        congr 1
        simp only [star_mul, star_star, star_pow, star_neg, star_one]
        rw [pow_add, pow_add, pow_add]
        ring

/-! ### Section 3: Mod-2 inversion parity & 6-tuple bijection for purity -/

private lemma card_sdiff_eq_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    (s \ t).card = s.card - t.card := by
  have h1 := Finset.card_union_of_disjoint (disjoint_sdiff_self_right : Disjoint t (s \ t))
  rw [Finset.union_sdiff_of_subset h] at h1
  omega

private lemma inter_union_sdiff_eq {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t) ∪ (s \ t) = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma invCount_union_left {d : ℕ} {A₁ A₂ B : Finset (Fin d)} (h : Disjoint A₁ A₂) :
    invCount (A₁ ∪ A₂) B = invCount A₁ B + invCount A₂ B := by
  unfold invCount
  exact Finset.sum_union h

private lemma invCount_union_right {d : ℕ} {A B₁ B₂ : Finset (Fin d)} (h : Disjoint B₁ B₂) :
    invCount A (B₁ ∪ B₂) = invCount A B₁ + invCount A B₂ := by
  unfold invCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

private lemma invCount_eq_card_product_filter {d : ℕ} (A B : Finset (Fin d)) :
    invCount A B = ((A ×ˢ B).filter (fun p => p.2 < p.1)).card := by
  unfold invCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨⟨a, b⟩, by simp [hp.1.1, hp.1.2, hp.2], rfl⟩

private lemma invCount_add_comm {d : ℕ} {A B : Finset (Fin d)} (h : Disjoint A B) :
    invCount A B + invCount B A = A.card * B.card := by
  rw [invCount_eq_card_product_filter A B, invCount_eq_card_product_filter B A]
  have hswap : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p => ¬ p.2 < p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨b, a⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, not_lt.mpr (le_of_lt hp.2)⟩
    · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h'
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext h'.2 h'.1
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have hne : a ≠ b := fun heq => Finset.disjoint_left.mp h hp.1.1 (heq ▸ hp.1.2)
      have hlt : a < b := lt_of_le_of_ne (not_lt.mp hp.2) hne
      exact ⟨(b, a), by simp [hp.1.1, hp.1.2, hlt], rfl⟩
  rw [hswap]
  have hsum := Finset.sum_filter_add_sum_filter_not (A ×ˢ B) (fun p => p.2 < p.1) (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product] using hsum

private lemma neg_one_pow_invCount_four {d : ℕ} {A₀ B₀ E₁ E₂ F₁ F₂ : Finset (Fin d)}
    (hA0E1 : Disjoint A₀ E₁) (hA0E2 : Disjoint A₀ E₂)
    (hB0F1 : Disjoint B₀ F₁) (hB0F2 : Disjoint B₀ F₂)
    (hE1E2 : Disjoint E₁ E₂) (hE1F1 : Disjoint E₁ F₁) (hE1F2 : Disjoint E₁ F₂)
    (hE2F1 : Disjoint E₂ F₁) (hE2F2 : Disjoint E₂ F₂)
    (hEcard : E₁.card = E₂.card) :
    (-1 : ℂ) ^ (invCount (A₀ ∪ E₁) (B₀ ∪ F₁) + invCount (A₀ ∪ E₂) (B₀ ∪ F₁) +
        invCount (A₀ ∪ E₁) (B₀ ∪ F₂) + invCount (A₀ ∪ E₂) (B₀ ∪ F₂)) =
    (-1 : ℂ) ^ (invCount (E₁ ∪ F₁) (E₂ ∪ F₂) + invCount (E₂ ∪ F₁) (E₁ ∪ F₂) + E₁.card) := by
  have hmod :
      (invCount (A₀ ∪ E₁) (B₀ ∪ F₁) + invCount (A₀ ∪ E₂) (B₀ ∪ F₁) +
        invCount (A₀ ∪ E₁) (B₀ ∪ F₂) + invCount (A₀ ∪ E₂) (B₀ ∪ F₂)) % 2 =
      (invCount (E₁ ∪ F₁) (E₂ ∪ F₂) + invCount (E₂ ∪ F₁) (E₁ ∪ F₂) + E₁.card) % 2 := by
    simp only [invCount_union_left hA0E1, invCount_union_left hA0E2,
        invCount_union_right hB0F1, invCount_union_right hB0F2,
        invCount_union_left hE1F1, invCount_union_left hE2F1,
        invCount_union_right hE2F2, invCount_union_right hE1F2]
    have h1 := invCount_add_comm hE1E2
    have h2 := invCount_add_comm hE1F1
    have h3 := invCount_add_comm hE2F1
    rw [← hEcard] at h1 h3
    rcases Nat.even_or_odd E₁.card with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm] at h1 ⊢
      have hm2 : (m + m) * (m + m) = 4 * (m * m) := by ring
      omega
    · rw [hm] at h1 ⊢
      have hm2 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
      omega
  conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  rw [hmod]

private def yTerm {d : ℕ} (c : Finset (Fin d) → ℂ) (C T X : Finset (Fin d)) : ℂ :=
  (-1 : ℂ) ^ invCount X (T \ X) * c (C ∪ X) * c (C ∪ (T \ X))

private def A0set {d : ℕ} (k : ℕ) (C X Y : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  if (X \ Y).card ≤ k then C.powersetCard (k - (X \ Y).card) else ∅

private abbrev LTuple (d : ℕ) :=
  Σ _ : Finset (Fin d), Σ _ : Finset (Fin d), Σ _ : Finset (Fin d), Finset (Fin d)

private abbrev RTuple (d : ℕ) :=
  Σ _ : ℕ, Σ _ : Finset (Fin d), Σ _ : Finset (Fin d),
    Σ _ : Finset (Fin d), Σ _ : Finset (Fin d), Finset (Fin d)

private def LIdx (d k R : ℕ) : Finset (LTuple d) :=
  ((Finset.univ : Finset (Fin d)).powersetCard k).sigma fun A_I =>
    ((Finset.univ : Finset (Fin d)).powersetCard k).sigma fun A_J =>
      ((Finset.univ \ (A_I ∪ A_J)).powersetCard R).sigma fun _B₁ =>
        (Finset.univ \ (A_I ∪ A_J)).powersetCard R

private def RIdx (d k R : ℕ) : Finset (RTuple d) :=
  (Finset.range (k + R + 1)).sigma fun r =>
    ((Finset.univ : Finset (Fin d)).powersetCard (k + R - r)).sigma fun C =>
      ((Finset.univ \ C).powersetCard (2 * r)).sigma fun T =>
        (T.powersetCard r).sigma fun X =>
          (T.powersetCard r).sigma fun Y =>
            A0set k C X Y

private def toR {d : ℕ} : LTuple d → RTuple d
  | ⟨A_I, A_J, B₁, B₂⟩ =>
      ⟨(A_I \ A_J).card + (B₁ \ B₂).card,
       (A_I ∩ A_J) ∪ (B₁ ∩ B₂),
       ((A_I \ A_J) ∪ (A_J \ A_I)) ∪ ((B₁ \ B₂) ∪ (B₂ \ B₁)),
       (A_I \ A_J) ∪ (B₁ \ B₂),
       (A_J \ A_I) ∪ (B₁ \ B₂),
       A_I ∩ A_J⟩

private def toL {d : ℕ} : RTuple d → LTuple d
  | ⟨_, C, T, X, Y, A₀⟩ =>
      ⟨A₀ ∪ (X \ Y), A₀ ∪ (Y \ X), (C \ A₀) ∪ (X ∩ Y), (C \ A₀) ∪ (T \ (X ∪ Y))⟩

private lemma toR_mem {d k R : ℕ} {p : LTuple d} (hp : p ∈ LIdx d k R) :
    toR p ∈ RIdx d k R := by
  rcases p with ⟨A_I, A_J, B₁, B₂⟩
  simp only [LIdx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
  obtain ⟨hAIc, hAJc, ⟨hB1sub, hB1c⟩, ⟨hB2sub, hB2c⟩⟩ := hp
  have hdisj1 : Disjoint (A_I ∪ A_J) B₁ := by
    rw [Finset.disjoint_right]
    intro x hx; exact (Finset.mem_sdiff.mp (hB1sub hx)).2
  have hdisj2 : Disjoint (A_I ∪ A_J) B₂ := by
    rw [Finset.disjoint_right]
    intro x hx; exact (Finset.mem_sdiff.mp (hB2sub hx)).2
  have hA0B0 : Disjoint (A_I ∩ A_J) (B₁ ∩ B₂) :=
    hdisj1.mono (Finset.inter_subset_left.trans Finset.subset_union_left) Finset.inter_subset_left
  have hE1F1 : Disjoint (A_I \ A_J) (B₁ \ B₂) :=
    hdisj1.mono (Finset.sdiff_subset.trans Finset.subset_union_left) Finset.sdiff_subset
  have hE2F1 : Disjoint (A_J \ A_I) (B₁ \ B₂) :=
    hdisj1.mono (Finset.sdiff_subset.trans Finset.subset_union_right) Finset.sdiff_subset
  have hE1E2 : Disjoint (A_I \ A_J) (A_J \ A_I) := disjoint_sdiff_sdiff
  have hF1F2 : Disjoint (B₁ \ B₂) (B₂ \ B₁) := disjoint_sdiff_sdiff
  have hEF : Disjoint ((A_I \ A_J) ∪ (A_J \ A_I)) ((B₁ \ B₂) ∪ (B₂ \ B₁)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x ∈ A_I ∪ A_J := by
      rcases Finset.mem_union.mp hx1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
    rcases Finset.mem_union.mp hx2 with h | h
    · exact Finset.disjoint_left.mp hdisj1 h1 (Finset.mem_sdiff.mp h).1
    · exact Finset.disjoint_left.mp hdisj2 h1 (Finset.mem_sdiff.mp h).1
  have hA_split1 : (A_I ∩ A_J).card + (A_I \ A_J).card = k := by
    rw [Finset.card_inter_add_card_sdiff, hAIc]
  have hA_split2 : (A_I ∩ A_J).card + (A_J \ A_I).card = k := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hAJc]
  have hB_split1 : (B₁ ∩ B₂).card + (B₁ \ B₂).card = R := by
    rw [Finset.card_inter_add_card_sdiff, hB1c]
  have hB_split2 : (B₁ ∩ B₂).card + (B₂ \ B₁).card = R := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hB2c]
  have hCcard : ((A_I ∩ A_J) ∪ (B₁ ∩ B₂)).card = k + R - ((A_I \ A_J).card + (B₁ \ B₂).card) := by
    rw [Finset.card_union_of_disjoint hA0B0]; omega
  have hTcard : (((A_I \ A_J) ∪ (A_J \ A_I)) ∪ ((B₁ \ B₂) ∪ (B₂ \ B₁))).card =
      2 * ((A_I \ A_J).card + (B₁ \ B₂).card) := by
    rw [Finset.card_union_of_disjoint hEF, Finset.card_union_of_disjoint hE1E2,
        Finset.card_union_of_disjoint hF1F2]
    omega
  have hXcard : ((A_I \ A_J) ∪ (B₁ \ B₂)).card = (A_I \ A_J).card + (B₁ \ B₂).card :=
    Finset.card_union_of_disjoint hE1F1
  have hYcard : ((A_J \ A_I) ∪ (B₁ \ B₂)).card = (A_I \ A_J).card + (B₁ \ B₂).card := by
    rw [Finset.card_union_of_disjoint hE2F1]; omega
  have hXsY : ((A_I \ A_J) ∪ (B₁ \ B₂)) \ ((A_J \ A_I) ∪ (B₁ \ B₂)) = A_I \ A_J := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have hxb : x ∈ A_I → x ∉ B₁ := fun h =>
      Finset.disjoint_left.mp hdisj1 (Finset.mem_union_left _ h)
    tauto
  simp only [RIdx, toR, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  refine ⟨by omega, hCcard, ⟨?_, hTcard⟩, ⟨?_, hXcard⟩, ⟨?_, hYcard⟩, ?_⟩
  · intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    have h1 : x ∈ A_I ∪ A_J → x ∉ B₁ := fun h => Finset.disjoint_left.mp hdisj1 h
    have h2 : x ∈ A_I ∪ A_J → x ∉ B₂ := fun h => Finset.disjoint_left.mp hdisj2 h
    rcases hx with (⟨h, hn⟩ | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩)
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact hn h'
      · exact h1 (Finset.mem_union_left _ h) h'
    · rintro (⟨h', _⟩ | ⟨h', _⟩)
      · exact hn h'
      · exact h1 (Finset.mem_union_right _ h) h'
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · exact h1 (Finset.mem_union_left _ h') h
      · exact hn h'
    · rintro (⟨h', _⟩ | ⟨h', _⟩)
      · exact h2 (Finset.mem_union_left _ h') h
      · exact hn h'
  · intro x hx
    simp only [Finset.mem_union] at hx ⊢
    tauto
  · intro x hx
    simp only [Finset.mem_union] at hx ⊢
    tauto
  · unfold A0set
    rw [hXsY, if_pos (by omega)]
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_union_left, by omega⟩

private lemma toL_mem {d k R : ℕ} {q : RTuple d} (hq : q ∈ RIdx d k R) :
    toL q ∈ LIdx d k R := by
  rcases q with ⟨r, C, T, X, Y, A₀⟩
  simp only [RIdx, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and] at hq
  obtain ⟨hr, hCc, ⟨hTsub, hTc⟩, ⟨hXsub, hXc⟩, ⟨hYsub, hYc⟩, hA0mem⟩ := hq
  unfold A0set at hA0mem
  have htle : (X \ Y).card ≤ k := by
    by_contra hlt
    rw [if_neg hlt] at hA0mem
    exact Finset.notMem_empty _ hA0mem
  rw [if_pos htle, Finset.mem_powersetCard] at hA0mem
  obtain ⟨hA0sub, hA0c⟩ := hA0mem
  have hCT : Disjoint C T := by
    rw [Finset.disjoint_right]
    intro x hx; exact (Finset.mem_sdiff.mp (hTsub hx)).2
  have hA0E1 : Disjoint A₀ (X \ Y) :=
    hCT.mono hA0sub (Finset.sdiff_subset.trans hXsub)
  have hA0E2 : Disjoint A₀ (Y \ X) :=
    hCT.mono hA0sub (Finset.sdiff_subset.trans hYsub)
  have hB0F1 : Disjoint (C \ A₀) (X ∩ Y) :=
    hCT.mono Finset.sdiff_subset (Finset.inter_subset_left.trans hXsub)
  have hB0F2 : Disjoint (C \ A₀) (T \ (X ∪ Y)) :=
    hCT.mono Finset.sdiff_subset Finset.sdiff_subset
  have hX_split : (X ∩ Y).card + (X \ Y).card = r := by
    rw [Finset.card_inter_add_card_sdiff, hXc]
  have hY_split : (X ∩ Y).card + (Y \ X).card = r := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hYc]
  have hXY_union : (X ∪ Y).card + (X ∩ Y).card = 2 * r := by
    rw [Finset.card_union_add_card_inter, hXc, hYc]; omega
  have hXYsubT : X ∪ Y ⊆ T := Finset.union_subset hXsub hYsub
  have hF2c : (T \ (X ∪ Y)).card = (X ∩ Y).card := by
    have := card_sdiff_eq_sub hXYsubT
    omega
  have hB0c : (C \ A₀).card = (k + R - r) - (k - (X \ Y).card) := by
    rw [card_sdiff_eq_sub hA0sub, hCc, hA0c]
  have hA0leC : k - (X \ Y).card ≤ k + R - r := by
    rw [← hA0c, ← hCc]; exact Finset.card_le_card hA0sub
  simp only [LIdx, toL, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Finset.card_union_of_disjoint hA0E1, hA0c]; omega
  · rw [Finset.card_union_of_disjoint hA0E2, hA0c]; omega
  · intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    have hdisj : x ∈ C → x ∉ T := fun hC' => Finset.disjoint_left.mp hCT hC'
    rcases hx with ⟨hxC, hxnA0⟩ | ⟨hxX, hxY⟩
    · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩))
      · exact hxnA0 h
      · exact hdisj hxC (hXsub h)
      · exact hxnA0 h
      · exact hdisj hxC (hYsub h)
    · rintro ((h | ⟨_, hn⟩) | (h | ⟨_, hn⟩))
      · exact hdisj (hA0sub h) (hXsub hxX)
      · exact hn hxY
      · exact hdisj (hA0sub h) (hXsub hxX)
      · exact hn hxX
  · rw [Finset.card_union_of_disjoint hB0F1, hB0c]; omega
  · intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    have hdisj : x ∈ C → x ∉ T := fun hC' => Finset.disjoint_left.mp hCT hC'
    rcases hx with ⟨hxC, hxnA0⟩ | ⟨hxT, hxnXY⟩
    · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩))
      · exact hxnA0 h
      · exact hdisj hxC (hXsub h)
      · exact hxnA0 h
      · exact hdisj hxC (hYsub h)
    · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩))
      · exact hdisj (hA0sub h) hxT
      · exact hxnXY (Or.inl h)
      · exact hdisj (hA0sub h) hxT
      · exact hxnXY (Or.inr h)
  · rw [Finset.card_union_of_disjoint hB0F2, hB0c, hF2c]; omega

private lemma toL_toR {d k R : ℕ} {p : LTuple d} (hp : p ∈ LIdx d k R) :
    toL (toR p) = p := by
  rcases p with ⟨A_I, A_J, B₁, B₂⟩
  simp only [LIdx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
  obtain ⟨_, _, ⟨hB1sub, _⟩, ⟨hB2sub, _⟩⟩ := hp
  have h1 : ∀ x, (x ∈ A_I ∨ x ∈ A_J) → x ∉ B₁ := fun x h hxB1 =>
    (Finset.mem_sdiff.mp (hB1sub hxB1)).2 (Finset.mem_union.mpr h)
  have h2 : ∀ x, (x ∈ A_I ∨ x ∈ A_J) → x ∉ B₂ := fun x h hxB2 =>
    (Finset.mem_sdiff.mp (hB2sub hxB2)).2 (Finset.mem_union.mpr h)
  have hAI : (A_I ∩ A_J) ∪ (((A_I \ A_J) ∪ (B₁ \ B₂)) \ ((A_J \ A_I) ∪ (B₁ \ B₂))) = A_I := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    have hx1 := h1 x; tauto
  have hAJ : (A_I ∩ A_J) ∪ (((A_J \ A_I) ∪ (B₁ \ B₂)) \ ((A_I \ A_J) ∪ (B₁ \ B₂))) = A_J := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    have hx1 := h1 x; tauto
  have hB1 : (((A_I ∩ A_J) ∪ (B₁ ∩ B₂)) \ (A_I ∩ A_J)) ∪
      (((A_I \ A_J) ∪ (B₁ \ B₂)) ∩ ((A_J \ A_I) ∪ (B₁ \ B₂))) = B₁ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    have hx1 := h1 x; have hx2 := h2 x; tauto
  have hB2 : (((A_I ∩ A_J) ∪ (B₁ ∩ B₂)) \ (A_I ∩ A_J)) ∪
      ((((A_I \ A_J) ∪ (A_J \ A_I)) ∪ ((B₁ \ B₂) ∪ (B₂ \ B₁))) \
        (((A_I \ A_J) ∪ (B₁ \ B₂)) ∪ ((A_J \ A_I) ∪ (B₁ \ B₂)))) = B₂ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    have hx1 := h1 x; have hx2 := h2 x; tauto
  simp only [toL, toR, hAI, hAJ, hB1, hB2]

private lemma toR_toL {d k R : ℕ} {q : RTuple d} (hq : q ∈ RIdx d k R) :
    toR (toL q) = q := by
  rcases q with ⟨r, C, T, X, Y, A₀⟩
  simp only [RIdx, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and] at hq
  obtain ⟨_, _, ⟨hTsub, _⟩, ⟨hXsub, hXc⟩, ⟨hYsub, _⟩, hA0mem⟩ := hq
  unfold A0set at hA0mem
  have htle : (X \ Y).card ≤ k := by
    by_contra hlt; rw [if_neg hlt] at hA0mem; exact Finset.notMem_empty _ hA0mem
  rw [if_pos htle, Finset.mem_powersetCard] at hA0mem
  obtain ⟨hA0sub, _⟩ := hA0mem
  have hct : ∀ x, x ∈ C → x ∉ T := fun x hxC hxT =>
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxC
  have hA_I_sdiff : (A₀ ∪ (X \ Y)) \ (A₀ ∪ (Y \ X)) = X \ Y := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    have := hct x; have := @hA0sub x; have := @hXsub x; have := @hYsub x; tauto
  have hA_J_sdiff : (A₀ ∪ (Y \ X)) \ (A₀ ∪ (X \ Y)) = Y \ X := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    have := hct x; have := @hA0sub x; have := @hXsub x; have := @hYsub x; tauto
  have hA_inter : (A₀ ∪ (X \ Y)) ∩ (A₀ ∪ (Y \ X)) = A₀ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    have := hct x; have := @hA0sub x; have := @hXsub x; have := @hYsub x; tauto
  have hB1_sdiff : ((C \ A₀) ∪ (X ∩ Y)) \ ((C \ A₀) ∪ (T \ (X ∪ Y))) = X ∩ Y := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have := hct x; have := @hA0sub x; have := @hXsub x; have := @hYsub x; tauto
  have hB2_sdiff : ((C \ A₀) ∪ (T \ (X ∪ Y))) \ ((C \ A₀) ∪ (X ∩ Y)) = T \ (X ∪ Y) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have := hct x; have := @hA0sub x; have := @hXsub x; have := @hYsub x; tauto
  have hB_inter : ((C \ A₀) ∪ (X ∩ Y)) ∩ ((C \ A₀) ∪ (T \ (X ∪ Y))) = C \ A₀ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    have := hct x; have := @hA0sub x; have := @hXsub x; have := @hYsub x; tauto
  have hr_eq : (X \ Y).card + (X ∩ Y).card = r := by
    rw [add_comm, Finset.card_inter_add_card_sdiff, hXc]
  have hC_eq : A₀ ∪ (C \ A₀) = C := Finset.union_sdiff_of_subset hA0sub
  have hT_eq : ((X \ Y) ∪ (Y \ X)) ∪ ((X ∩ Y) ∪ (T \ (X ∪ Y))) = T := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have := @hXsub x; have := @hYsub x; tauto
  have hX_eq : (X \ Y) ∪ (X ∩ Y) = X := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hY_eq : (Y \ X) ∪ (X ∩ Y) = Y := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  simp only [toR, toL, hA_I_sdiff, hA_J_sdiff, hA_inter, hB1_sdiff, hB2_sdiff, hB_inter,
    hr_eq, hC_eq, hT_eq, hX_eq, hY_eq]

private lemma purity_summand_eq {d k R : ℕ} (c : Finset (Fin d) → ℂ) {p : LTuple d}
    (hp : p ∈ LIdx d k R) :
    ((-1 : ℂ) ^ (invCount p.1 p.2.2.1 + invCount p.2.1 p.2.2.1 +
        invCount p.1 p.2.2.2 + invCount p.2.1 p.2.2.2) *
      (c (p.1 ∪ p.2.2.1) * c (p.2.1 ∪ p.2.2.2) *
        star (c (p.2.1 ∪ p.2.2.1) * c (p.1 ∪ p.2.2.2)))).re =
    (-1 : ℝ) ^ ((toR p).2.2.2.1 \ (toR p).2.2.2.2.1).card *
      (yTerm c (toR p).2.1 (toR p).2.2.1 (toR p).2.2.2.1 *
        star (yTerm c (toR p).2.1 (toR p).2.2.1 (toR p).2.2.2.2.1)).re := by
  rcases p with ⟨A_I, A_J, B₁, B₂⟩
  simp only [LIdx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
  obtain ⟨hAIc, hAJc, ⟨hB1sub, _⟩, ⟨hB2sub, _⟩⟩ := hp
  have hdisj1 : Disjoint (A_I ∪ A_J) B₁ := by
    rw [Finset.disjoint_right]; intro x hx; exact (Finset.mem_sdiff.mp (hB1sub hx)).2
  have hdisj2 : Disjoint (A_I ∪ A_J) B₂ := by
    rw [Finset.disjoint_right]; intro x hx; exact (Finset.mem_sdiff.mp (hB2sub hx)).2
  let A₀ := A_I ∩ A_J
  let B₀ := B₁ ∩ B₂
  let E₁ := A_I \ A_J
  let E₂ := A_J \ A_I
  let F₁ := B₁ \ B₂
  let F₂ := B₂ \ B₁
  let C := A₀ ∪ B₀
  let T := (E₁ ∪ E₂) ∪ (F₁ ∪ F₂)
  let X := E₁ ∪ F₁
  let Y := E₂ ∪ F₁
  have hAI_eq : A_I = A₀ ∪ E₁ := (inter_union_sdiff_eq A_I A_J).symm
  have hAJ_eq : A_J = A₀ ∪ E₂ := by
    rw [show A₀ = A_J ∩ A_I from Finset.inter_comm A_I A_J]
    exact (inter_union_sdiff_eq A_J A_I).symm
  have hB1_eq : B₁ = B₀ ∪ F₁ := (inter_union_sdiff_eq B₁ B₂).symm
  have hB2_eq : B₂ = B₀ ∪ F₂ := by
    rw [show B₀ = B₂ ∩ B₁ from Finset.inter_comm B₁ B₂]
    exact (inter_union_sdiff_eq B₂ B₁).symm
  have h1 : ∀ x, (x ∈ A_I ∨ x ∈ A_J) → x ∉ B₁ := fun x h hxB1 =>
    (Finset.mem_sdiff.mp (hB1sub hxB1)).2 (Finset.mem_union.mpr h)
  have h2 : ∀ x, (x ∈ A_I ∨ x ∈ A_J) → x ∉ B₂ := fun x h hxB2 =>
    (Finset.mem_sdiff.mp (hB2sub hxB2)).2 (Finset.mem_union.mpr h)
  have hTX : T \ X = E₂ ∪ F₂ := by
    ext x; simp only [T, X, E₁, E₂, F₁, F₂, Finset.mem_sdiff, Finset.mem_union]
    have := h1 x; have := h2 x; tauto
  have hTY : T \ Y = E₁ ∪ F₂ := by
    ext x; simp only [T, Y, E₁, E₂, F₁, F₂, Finset.mem_sdiff, Finset.mem_union]
    have := h1 x; have := h2 x; tauto
  have hXsY : X \ Y = E₁ := by
    ext x; simp only [X, Y, E₁, E₂, F₁, Finset.mem_sdiff, Finset.mem_union]
    have := h1 x; tauto
  have hCX : C ∪ X = A_I ∪ B₁ := by
    ext x; simp only [C, X, A₀, B₀, E₁, F₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hCTX : C ∪ (T \ X) = A_J ∪ B₂ := by
    rw [hTX]; ext x; simp only [C, A₀, B₀, E₂, F₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hCY : C ∪ Y = A_J ∪ B₁ := by
    ext x; simp only [C, Y, A₀, B₀, E₂, F₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hCTY : C ∪ (T \ Y) = A_I ∪ B₂ := by
    rw [hTY]; ext x; simp only [C, A₀, B₀, E₁, F₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hEcard : E₁.card = E₂.card := by
    have ha1 := Finset.card_inter_add_card_sdiff A_I A_J
    have ha2 := Finset.card_inter_add_card_sdiff A_J A_I
    rw [Finset.inter_comm] at ha2
    dsimp only [E₁, E₂]
    omega
  have hsign := neg_one_pow_invCount_four
    (A₀ := A₀) (B₀ := B₀) (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)
    (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)
    (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1)
    (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)
    (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1)
    disjoint_sdiff_sdiff
    (hdisj1.mono (Finset.sdiff_subset.trans Finset.subset_union_left) Finset.sdiff_subset)
    (hdisj2.mono (Finset.sdiff_subset.trans Finset.subset_union_left) Finset.sdiff_subset)
    (hdisj1.mono (Finset.sdiff_subset.trans Finset.subset_union_right) Finset.sdiff_subset)
    (hdisj2.mono (Finset.sdiff_subset.trans Finset.subset_union_right) Finset.sdiff_subset)
    hEcard
  change ((-1 : ℂ) ^ (invCount A_I B₁ + invCount A_J B₁ + invCount A_I B₂ + invCount A_J B₂) *
      (c (A_I ∪ B₁) * c (A_J ∪ B₂) * star (c (A_J ∪ B₁) * c (A_I ∪ B₂)))).re =
    (-1 : ℝ) ^ (X \ Y).card * (yTerm c C T X * star (yTerm c C T Y)).re
  rw [hXsY]
  have hre_mul : (-1 : ℝ) ^ E₁.card * (yTerm c C T X * star (yTerm c C T Y)).re =
      ((-1 : ℂ) ^ E₁.card * (yTerm c C T X * star (yTerm c C T Y))).re := by
    have : ((-1 : ℂ) ^ E₁.card) = (((-1 : ℝ) ^ E₁.card : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hre_mul]
  congr 1
  unfold yTerm
  simp only [star_mul, star_pow, star_neg, star_one]
  rw [hCX, hCTX, hCY, hCTY, hTX, hTY]
  rw [← hAI_eq, ← hAJ_eq, ← hB1_eq, ← hB2_eq] at hsign
  calc (-1 : ℂ) ^ (invCount A_I B₁ + invCount A_J B₁ + invCount A_I B₂ + invCount A_J B₂) *
        (c (A_I ∪ B₁) * c (A_J ∪ B₂) * (star (c (A_I ∪ B₂)) * star (c (A_J ∪ B₁))))
      = (-1 : ℂ) ^ (invCount (E₁ ∪ F₁) (E₂ ∪ F₂) + invCount (E₂ ∪ F₁) (E₁ ∪ F₂) + E₁.card) *
        (c (A_I ∪ B₁) * c (A_J ∪ B₂) * (star (c (A_I ∪ B₂)) * star (c (A_J ∪ B₁)))) := by
        rw [hsign]
    _ = (-1 : ℂ) ^ E₁.card *
        ((-1 : ℂ) ^ invCount (E₁ ∪ F₁) (E₂ ∪ F₂) * c (A_I ∪ B₁) * c (A_J ∪ B₂) *
          (star (c (A_I ∪ B₂)) * (star (c (A_J ∪ B₁)) * (-1 : ℂ) ^ invCount (E₂ ∪ F₁) (E₁ ∪ F₂)))) := by
        rw [pow_add, pow_add]; ring

private lemma purity_reindexed {k R d : ℕ} (c : Finset (Fin d) → ℂ) :
    ∑ A_I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
      ∑ A_J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ∑ B₁ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
          ∑ B₂ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
            ((-1 : ℂ) ^ (invCount A_I B₁ + invCount A_J B₁ + invCount A_I B₂ + invCount A_J B₂) *
              (c (A_I ∪ B₁) * c (A_J ∪ B₂) *
                star (c (A_J ∪ B₁) * c (A_I ∪ B₂)))).re =
    ∑ r ∈ Finset.range (k + R + 1),
      ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (k + R - r),
        ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
          ∑ t ∈ Finset.range (r + 1),
            (if t ≤ k then ((k + R - r).choose (k - t) : ℝ) else 0) *
              ((-1 : ℝ) ^ t *
                ∑ X ∈ T.powersetCard r,
                  ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
                    (yTerm c C T X * star (yTerm c C T Y)).re) := by
  let N := k + R
  have hRHS_expand :
      ∑ r ∈ Finset.range (N + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            ∑ t ∈ Finset.range (r + 1),
              (if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0) *
                ((-1 : ℝ) ^ t *
                  ∑ X ∈ T.powersetCard r,
                    ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
                      (yTerm c C T X * star (yTerm c C T Y)).re) =
      ∑ r ∈ Finset.range (N + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            ∑ X ∈ T.powersetCard r,
              ∑ Y ∈ T.powersetCard r,
                ∑ _A₀ ∈ A0set k C X Y,
                  ((-1 : ℝ) ^ (X \ Y).card * (yTerm c C T X * star (yTerm c C T Y)).re) := by
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro C hC
    have hCcard : C.card = N - r := (Finset.mem_powersetCard.mp hC).2
    apply Finset.sum_congr rfl; intro T _
    trans (∑ X ∈ T.powersetCard r,
        ∑ t ∈ Finset.range (r + 1),
          ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
            (if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0) *
              ((-1 : ℝ) ^ t * (yTerm c C T X * star (yTerm c C T Y)).re))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro X _
      rw [Finset.mul_sum, Finset.mul_sum]
    · apply Finset.sum_congr rfl; intro X hX
      have hXcard : X.card = r := (Finset.mem_powersetCard.mp hX).2
      have hfib :
          ∑ t ∈ Finset.range (r + 1),
            ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
              (if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0) *
                ((-1 : ℝ) ^ t * (yTerm c C T X * star (yTerm c C T Y)).re) =
          ∑ Y ∈ T.powersetCard r,
            (if (X \ Y).card ≤ k then ((N - r).choose (k - (X \ Y).card) : ℝ) else 0) *
              ((-1 : ℝ) ^ (X \ Y).card * (yTerm c C T X * star (yTerm c C T Y)).re) := by
        have hstep :
            ∑ t ∈ Finset.range (r + 1),
              ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
                (if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0) *
                  ((-1 : ℝ) ^ t * (yTerm c C T X * star (yTerm c C T Y)).re) =
            ∑ t ∈ Finset.range (r + 1),
              ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
                (if (X \ Y).card ≤ k then ((N - r).choose (k - (X \ Y).card) : ℝ) else 0) *
                  ((-1 : ℝ) ^ (X \ Y).card * (yTerm c C T X * star (yTerm c C T Y)).re) := by
          apply Finset.sum_congr rfl; intro t _
          apply Finset.sum_congr rfl; intro Y hY
          rw [(Finset.mem_filter.mp hY).2]
        rw [hstep]
        apply Finset.sum_fiberwise_of_maps_to
        intro Y _
        rw [Finset.mem_range]
        have : (X \ Y).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
        omega
      rw [hfib]
      apply Finset.sum_congr rfl; intro Y _
      rw [Finset.sum_const, nsmul_eq_mul]
      unfold A0set
      split_ifs with hle
      · rw [Finset.card_powersetCard, hCcard]
      · simp
  change _ = _
  rw [hRHS_expand]
  have hL_eq :
      ∑ A_I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ∑ A_J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          ∑ B₁ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
            ∑ B₂ ∈ (Finset.univ \ (A_I ∪ A_J)).powersetCard R,
              ((-1 : ℂ) ^ (invCount A_I B₁ + invCount A_J B₁ + invCount A_I B₂ + invCount A_J B₂) *
                (c (A_I ∪ B₁) * c (A_J ∪ B₂) *
                  star (c (A_J ∪ B₁) * c (A_I ∪ B₂)))).re =
      ∑ p ∈ LIdx d k R,
        ((-1 : ℂ) ^ (invCount p.1 p.2.2.1 + invCount p.2.1 p.2.2.1 +
            invCount p.1 p.2.2.2 + invCount p.2.1 p.2.2.2) *
          (c (p.1 ∪ p.2.2.1) * c (p.2.1 ∪ p.2.2.2) *
            star (c (p.2.1 ∪ p.2.2.1) * c (p.1 ∪ p.2.2.2)))).re := by
    simp only [LIdx, Finset.sum_sigma']
  have hR_eq :
      ∑ r ∈ Finset.range (N + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            ∑ X ∈ T.powersetCard r,
              ∑ Y ∈ T.powersetCard r,
                ∑ _A₀ ∈ A0set k C X Y,
                  ((-1 : ℝ) ^ (X \ Y).card * (yTerm c C T X * star (yTerm c C T Y)).re) =
      ∑ q ∈ RIdx d k R,
        ((-1 : ℝ) ^ (q.2.2.2.1 \ q.2.2.2.2.1).card *
          (yTerm c q.2.1 q.2.2.1 q.2.2.2.1 * star (yTerm c q.2.1 q.2.2.1 q.2.2.2.2.1)).re) := by
    simp only [RIdx, N, Finset.sum_sigma']
  rw [hL_eq, hR_eq]
  refine Finset.sum_nbij toR (fun p hp => toR_mem hp) ?_ ?_ (fun p hp => purity_summand_eq c hp)
  · intro p₁ hp₁ p₂ hp₂ h
    rw [← toL_toR (Finset.mem_coe.mp hp₁), ← toL_toR (Finset.mem_coe.mp hp₂), h]
  · intro q hq
    exact ⟨toL q, Finset.mem_coe.mpr (toL_mem (Finset.mem_coe.mp hq)),
      toR_toL (Finset.mem_coe.mp hq)⟩

/-! ### Section 4: Pair bijection, Vandermonde, `t = 0` vanishing, `t = 1` incidence identity -/

private lemma norm_sq_reindexed {N d : ℕ} (c : Finset (Fin d) → ℂ) :
    (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard N, ‖c A‖ ^ 2) ^ 2 =
    ∑ r ∈ Finset.range (N + 1),
      ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
        ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
          ∑ X ∈ T.powersetCard r, ‖yTerm c C T X‖ ^ 2 := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let PIdx := ((Finset.univ : Finset (Fin d)).powersetCard N).sigma fun _ =>
    (Finset.univ : Finset (Fin d)).powersetCard N
  let QIdx := (Finset.range (N + 1)).sigma fun r =>
    ((Finset.univ : Finset (Fin d)).powersetCard (N - r)).sigma fun C =>
      ((Finset.univ \ C).powersetCard (2 * r)).sigma fun T =>
        T.powersetCard r
  have hP : ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard N,
      ∑ A' ∈ (Finset.univ : Finset (Fin d)).powersetCard N, ‖c A‖ ^ 2 * ‖c A'‖ ^ 2 =
      ∑ p ∈ PIdx, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
    simp only [PIdx, Finset.sum_sigma']
  have hQ : ∑ r ∈ Finset.range (N + 1),
      ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
        ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
          ∑ X ∈ T.powersetCard r, ‖yTerm c C T X‖ ^ 2 =
      ∑ q ∈ QIdx, ‖yTerm c q.2.1 q.2.2.1 q.2.2.2‖ ^ 2 := by
    simp only [QIdx, Finset.sum_sigma']
  rw [hP, hQ]
  let toQ : (Σ _ : Finset (Fin d), Finset (Fin d)) →
      (Σ _ : ℕ, Σ _ : Finset (Fin d), Σ _ : Finset (Fin d), Finset (Fin d)) :=
    fun ⟨A, A'⟩ => ⟨(A \ A').card, A ∩ A', (A \ A') ∪ (A' \ A), A \ A'⟩
  let toP : (Σ _ : ℕ, Σ _ : Finset (Fin d), Σ _ : Finset (Fin d), Finset (Fin d)) →
      (Σ _ : Finset (Fin d), Finset (Fin d)) :=
    fun ⟨_, C, T, X⟩ => ⟨C ∪ X, C ∪ (T \ X)⟩
  have htoQ_mem : ∀ p ∈ PIdx, toQ p ∈ QIdx := by
    rintro ⟨A, A'⟩ hp
    simp only [PIdx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
    obtain ⟨hAc, hA'c⟩ := hp
    have h1 := Finset.card_inter_add_card_sdiff A A'
    have h2 := Finset.card_inter_add_card_sdiff A' A
    rw [Finset.inter_comm] at h2
    simp only [QIdx, toQ, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨by omega, by omega, ⟨?_, ?_⟩, ⟨Finset.subset_union_left, trivial⟩⟩
    · intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
      tauto
    · rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
  have htoP_mem : ∀ q ∈ QIdx, toP q ∈ PIdx := by
    rintro ⟨r, C, T, X⟩ hq
    simp only [QIdx, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hq
    obtain ⟨hr, hCc, ⟨hTsub, hTc⟩, ⟨hXsub, hXc⟩⟩ := hq
    have hCT : Disjoint C T := by
      rw [Finset.disjoint_right]; intro x hx; exact (Finset.mem_sdiff.mp (hTsub hx)).2
    have hCX : Disjoint C X := Finset.disjoint_of_subset_right hXsub hCT
    have hCTX : Disjoint C (T \ X) := Finset.disjoint_of_subset_right Finset.sdiff_subset hCT
    simp only [PIdx, toP, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hCX, hCc, hXc]; omega
    · rw [Finset.card_union_of_disjoint hCTX, hCc, card_sdiff_eq_sub hXsub, hTc, hXc]; omega
  have htoP_toQ : ∀ p ∈ PIdx, toP (toQ p) = p := by
    rintro ⟨A, A'⟩ _
    simp only [toP, toQ]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have htoQ_toP : ∀ q ∈ QIdx, toQ (toP q) = q := by
    rintro ⟨r, C, T, X⟩ hq
    simp only [QIdx, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hq
    obtain ⟨_, _, ⟨hTsub, _⟩, ⟨hXsub, hXc⟩⟩ := hq
    have hCT : Disjoint C T := by
      rw [Finset.disjoint_right]; intro x hx; exact (Finset.mem_sdiff.mp (hTsub hx)).2
    have hct : ∀ x, x ∈ C → x ∉ T := fun x h => Finset.disjoint_left.mp hCT h
    have hs1 : (C ∪ X) \ (C ∪ (T \ X)) = X := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      have := hct x; have := @hXsub x; tauto
    have hs2 : (C ∪ (T \ X)) \ (C ∪ X) = T \ X := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      have := hct x; have := @hXsub x; tauto
    have hi : (C ∪ X) ∩ (C ∪ (T \ X)) = C := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      have := hct x; have := @hXsub x; tauto
    have hu : X ∪ (T \ X) = T := Finset.union_sdiff_of_subset hXsub
    simp only [toQ, toP, hs1, hs2, hi, hu, hXc]
  refine Finset.sum_nbij toQ htoQ_mem ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ h
    rw [← htoP_toQ p₁ (Finset.mem_coe.mp hp₁), ← htoP_toQ p₂ (Finset.mem_coe.mp hp₂), h]
  · intro q hq
    exact ⟨toP q, Finset.mem_coe.mpr (htoP_mem q (Finset.mem_coe.mp hq)),
      htoQ_toP q (Finset.mem_coe.mp hq)⟩
  · rintro ⟨A, A'⟩ _
    simp only [toQ, yTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow]
    have h1 : (A ∩ A') ∪ (A \ A') = A := inter_union_sdiff_eq A A'
    have h2 : (A ∩ A') ∪ (((A \ A') ∪ (A' \ A)) \ (A \ A')) = A' := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [h1, h2]

private lemma vandermonde_w {N k r : ℕ} (hr : r ≤ N) :
    (N.choose k : ℝ) =
      ∑ t ∈ Finset.range (r + 1),
        (if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0) * (r.choose t : ℝ) := by
  have hnat : N.choose k =
      ∑ t ∈ Finset.range (r + 1),
        (if t ≤ k then (N - r).choose (k - t) else 0) * r.choose t := by
    have hadd : N = r + (N - r) := (Nat.add_sub_of_le hr).symm
    have hv : N.choose k = ∑ t ∈ Finset.range (k + 1), r.choose t * (N - r).choose (k - t) := by
      conv_lhs => rw [hadd]
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r.choose i * (N - r).choose j)]
    rw [hv]
    let M := max k r
    have h1 : ∑ t ∈ Finset.range (k + 1), r.choose t * (N - r).choose (k - t) =
        ∑ t ∈ Finset.range (M + 1), (if t ≤ k then (N - r).choose (k - t) else 0) * r.choose t := by
      have hsub : Finset.range (k + 1) ⊆ Finset.range (M + 1) :=
        Finset.range_mono (Nat.succ_le_succ (le_max_left k r))
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro t ht
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [if_pos htk, mul_comm]
      · intro t _ hnot
        have hgt : ¬ t ≤ k := by
          rw [Finset.mem_range] at hnot; omega
        rw [if_neg hgt, zero_mul]
    have h2 : ∑ t ∈ Finset.range (r + 1), (if t ≤ k then (N - r).choose (k - t) else 0) * r.choose t =
        ∑ t ∈ Finset.range (M + 1), (if t ≤ k then (N - r).choose (k - t) else 0) * r.choose t := by
      have hsub : Finset.range (r + 1) ⊆ Finset.range (M + 1) :=
        Finset.range_mono (Nat.succ_le_succ (le_max_right k r))
      apply Finset.sum_subset hsub
      intro t _ hnot
      have hgt : r < t := by rw [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    rw [h1, ← h2]
  have hcast : (N.choose k : ℝ) =
      ((∑ t ∈ Finset.range (r + 1),
        (if t ≤ k then (N - r).choose (k - t) else 0) * r.choose t : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.cast_mul]
  split_ifs <;> simp

private lemma term_zero_vanishes {d : ℕ} (r : ℕ) (T : Finset (Fin d)) (y : Finset (Fin d) → ℂ) :
    (r.choose 0 : ℝ) * (∑ X ∈ T.powersetCard r, ‖y X‖ ^ 2) -
      (-1 : ℝ) ^ 0 *
        (∑ X ∈ T.powersetCard r,
          ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = 0),
            (y X * star (y Y)).re) = 0 := by
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
  suffices h : ∑ X ∈ T.powersetCard r,
      ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = 0), (y X * star (y Y)).re =
      ∑ X ∈ T.powersetCard r, ‖y X‖ ^ 2 by linarith
  apply Finset.sum_congr rfl
  intro X hX
  have hfilt : (T.powersetCard r).filter (fun Y => (X \ Y).card = 0) = {X} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hY, h0⟩
      have hsub : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have hXc : X.card = r := (Finset.mem_powersetCard.mp hX).2
      have hYc : Y.card = r := (Finset.mem_powersetCard.mp hY).2
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · rintro rfl
      exact ⟨hX, by simp⟩
  rw [hfilt, Finset.sum_singleton, ← Complex.normSq_eq_norm_sq, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]

private lemma inc_eq_term_one {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (T : Finset (Fin d))
    (y : Finset (Fin d) → ℂ) :
    ∑ U ∈ T.powersetCard (r - 1), ‖∑ X ∈ (T.powersetCard r).filter (fun X => U ⊆ X), y X‖ ^ 2 =
      (r.choose 1 : ℝ) * (∑ X ∈ T.powersetCard r, ‖y X‖ ^ 2) -
        (-1 : ℝ) ^ 1 *
          (∑ X ∈ T.powersetCard r,
            ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = 1),
              (y X * star (y Y)).re) := by
  let F := T.powersetCard r
  have h1 :
      ∑ U ∈ T.powersetCard (r - 1), ‖∑ X ∈ F.filter (fun X => U ⊆ X), y X‖ ^ 2 =
      ∑ X ∈ F, ∑ Y ∈ F,
        (((T.powersetCard (r - 1)).filter (fun U => U ⊆ X ∧ U ⊆ Y)).card : ℝ) *
          (y X * star (y Y)).re := by
    simp_rw [norm_sq_sum_eq_re_double_sum]
    calc ∑ U ∈ T.powersetCard (r - 1),
          ∑ X ∈ F.filter (fun X => U ⊆ X), ∑ Y ∈ F.filter (fun Y => U ⊆ Y),
            (y X * star (y Y)).re
        = ∑ U ∈ T.powersetCard (r - 1),
            ∑ X ∈ F, ∑ Y ∈ F, if U ⊆ X ∧ U ⊆ Y then (y X * star (y Y)).re else 0 := by
          apply Finset.sum_congr rfl; intro U _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro X _
          split_ifs with hUX
          · rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro Y _
            simp [hUX]
          · simp [hUX]
      _ = ∑ X ∈ F, ∑ Y ∈ F,
            ∑ U ∈ T.powersetCard (r - 1), if U ⊆ X ∧ U ⊆ Y then (y X * star (y Y)).re else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro X _
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro X _
          apply Finset.sum_congr rfl; intro Y _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  simp only [Nat.choose_one_right, pow_one, neg_mul, one_mul, sub_neg_eq_add]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X hX
  have hXsub : X ⊆ T := (Finset.mem_powersetCard.mp hX).1
  have hXc : X.card = r := (Finset.mem_powersetCard.mp hX).2
  have hinner :
      ∑ Y ∈ F,
        (((T.powersetCard (r - 1)).filter (fun U => U ⊆ X ∧ U ⊆ Y)).card : ℝ) *
          (y X * star (y Y)).re =
      ∑ Y ∈ F,
        ((if Y = X then (r : ℝ) * (y X * star (y Y)).re else 0) +
         (if (X \ Y).card = 1 then (y X * star (y Y)).re else 0)) := by
    apply Finset.sum_congr rfl
    intro Y hY
    have hYc : Y.card = r := (Finset.mem_powersetCard.mp hY).2
    have hfilt_eq :
        (T.powersetCard (r - 1)).filter (fun U => U ⊆ X ∧ U ⊆ Y) = (X ∩ Y).powersetCard (r - 1) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
      exact ⟨fun ⟨⟨_, hc⟩, h⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ => ⟨⟨h.1.trans hXsub, hc⟩, h⟩⟩
    rw [hfilt_eq, Finset.card_powersetCard]
    have hsplit := Finset.card_inter_add_card_sdiff X Y
    by_cases hYX : Y = X
    · subst Y
      have hchoose : (X ∩ X).card.choose (r - 1) = r := by
        rw [Finset.inter_self, hXc]
        have hsym := Nat.choose_symm hr
        rw [Nat.choose_one_right] at hsym
        exact hsym
      rw [hchoose]
      simp
    · have hpos : 0 < (X \ Y).card := by
        by_contra h0
        have h0' : (X \ Y).card = 0 := by omega
        have hsub : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0')
        exact hYX (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      by_cases h1' : (X \ Y).card = 1
      · have hinter : (X ∩ Y).card = r - 1 := by omega
        simp [hYX, h1', hinter]
      · have hinter : (X ∩ Y).card < r - 1 := by omega
        simp [hYX, h1', Nat.choose_eq_zero_of_lt hinter]
  rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq' F X, if_pos hX, ← Finset.sum_filter]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-! ### Section 5: Final assembly -/

theorem main_proof : OMA.R_fermionic_k_body_purity_slater_maximal_R2.H1 := by
  intro d k R hk hR
  dsimp only
  intro Ψ hA hnorm
  refine ⟨coeff Ψ, fun A => norm_coeff_sq hA A, ?_⟩
  let N := k + R
  let w : ℕ → ℕ → ℝ := fun r t => if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0
  have h1 : (N.choose k : ℝ) =
      ∑ r ∈ Finset.range (N + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            ∑ t ∈ Finset.range (r + 1),
              w r t * ((r.choose t : ℝ) * ∑ X ∈ T.powersetCard r, ‖yTerm (coeff Ψ) C T X‖ ^ 2) := by
    have hsq1 : (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard N, ‖coeff Ψ A‖ ^ 2) ^ 2 = 1 := by
      rw [sum_norm_coeff_sq hA hnorm]; norm_num
    calc (N.choose k : ℝ)
        = (N.choose k : ℝ) *
            (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard N, ‖coeff Ψ A‖ ^ 2) ^ 2 := by
          rw [hsq1, mul_one]
      _ = (N.choose k : ℝ) *
            ∑ r ∈ Finset.range (N + 1),
              ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
                ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
                  ∑ X ∈ T.powersetCard r, ‖yTerm (coeff Ψ) C T X‖ ^ 2 := by
          rw [norm_sq_reindexed]
      _ = ∑ r ∈ Finset.range (N + 1),
            ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
              ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
                (N.choose k : ℝ) * ∑ X ∈ T.powersetCard r, ‖yTerm (coeff Ψ) C T X‖ ^ 2 := by
          simp_rw [Finset.mul_sum]
      _ = _ := by
          apply Finset.sum_congr rfl; intro r hr
          have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          apply Finset.sum_congr rfl; intro C _
          apply Finset.sum_congr rfl; intro T _
          rw [vandermonde_w hrle, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro t _
          dsimp only [w]; ring
  have h2 : (N.choose k : ℝ) ^ 2 * purity Ψ =
      ∑ r ∈ Finset.range (N + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            ∑ t ∈ Finset.range (r + 1),
              w r t * ((-1 : ℝ) ^ t *
                ∑ X ∈ T.powersetCard r,
                  ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
                    (yTerm (coeff Ψ) C T X * star (yTerm (coeff Ψ) C T Y)).re) := by
    rw [choose_sq_mul_purity hA, purity_reindexed (coeff Ψ)]
  have hdiff : (N.choose k : ℝ) * (1 - (N.choose k : ℝ) * purity Ψ) =
      ∑ r ∈ Finset.range (N + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            ∑ t ∈ Finset.range (r + 1),
              w r t * ((r.choose t : ℝ) * (∑ X ∈ T.powersetCard r, ‖yTerm (coeff Ψ) C T X‖ ^ 2) -
                (-1 : ℝ) ^ t *
                  ∑ X ∈ T.powersetCard r,
                    ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
                      (yTerm (coeff Ψ) C T X * star (yTerm (coeff Ψ) C T Y)).re) := by
    have hmul : (N.choose k : ℝ) * (1 - (N.choose k : ℝ) * purity Ψ) =
        (N.choose k : ℝ) - (N.choose k : ℝ) ^ 2 * purity Ψ := by ring
    rw [hmul, h2, h1]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hdiff, Finset.sum_range_succ']
  have hr0 :
      ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - 0),
        ∑ T ∈ (Finset.univ \ C).powersetCard (2 * 0),
          ∑ t ∈ Finset.range (0 + 1),
            w 0 t * ((Nat.choose 0 t : ℝ) * (∑ X ∈ T.powersetCard 0, ‖yTerm (coeff Ψ) C T X‖ ^ 2) -
              (-1 : ℝ) ^ t *
                ∑ X ∈ T.powersetCard 0,
                  ∑ Y ∈ (T.powersetCard 0).filter (fun Y => (X \ Y).card = t),
                    (yTerm (coeff Ψ) C T X * star (yTerm (coeff Ψ) C T Y)).re) = 0 := by
    apply Finset.sum_eq_zero; intro C _
    apply Finset.sum_eq_zero; intro T _
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [term_zero_vanishes 0 T (yTerm (coeff Ψ) C T), mul_zero]
  rw [hr0, add_zero]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro C _
  apply Finset.sum_congr rfl; intro T _
  let r := b + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le b)
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ t ∈ Finset.range (r + 1), f t =
        f 0 + f 1 + ∑ t ∈ (Finset.range (r + 1)).filter (fun t => 2 ≤ t), f t := by
    intro f
    have hge2 : (Finset.range (r + 1)).filter (fun t => ¬ 2 ≤ t) = {0, 1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun t => 2 ≤ t), hge2,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), add_comm]
  change
    w r 1 * (∑ U ∈ T.powersetCard (r - 1),
      ‖∑ X ∈ (T.powersetCard r).filter (fun X => U ⊆ X), yTerm (coeff Ψ) C T X‖ ^ 2) +
    ∑ t ∈ (Finset.range (r + 1)).filter (fun t => 2 ≤ t),
      w r t * ((r.choose t : ℝ) * (∑ X ∈ T.powersetCard r, ‖yTerm (coeff Ψ) C T X‖ ^ 2) -
        (-1 : ℝ) ^ t *
          ∑ X ∈ T.powersetCard r,
            ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
              (yTerm (coeff Ψ) C T X * star (yTerm (coeff Ψ) C T Y)).re) =
    ∑ t ∈ Finset.range (r + 1),
      w r t * ((r.choose t : ℝ) * (∑ X ∈ T.powersetCard r, ‖yTerm (coeff Ψ) C T X‖ ^ 2) -
        (-1 : ℝ) ^ t *
          ∑ X ∈ T.powersetCard r,
            ∑ Y ∈ (T.powersetCard r).filter (fun Y => (X \ Y).card = t),
              (yTerm (coeff Ψ) C T X * star (yTerm (coeff Ψ) C T Y)).re)
  rw [hsplit, term_zero_vanishes r T (yTerm (coeff Ψ) C T), mul_zero, zero_add,
    inc_eq_term_one hr1 T (yTerm (coeff Ψ) C T)]

end OMA.FermionicPurityR2H1

theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R2.H1 :=
  OMA.FermionicPurityR2H1.main_proof
