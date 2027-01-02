-- Credit: @CainMinami
import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2

namespace OMA.P_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H3

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open scoped BigOperators
open Matrix

private abbrev BIdx (M p : ℕ) := {s : Finset (Fin M) // s.card = p}

private def emb {M p : ℕ} (s : BIdx M p) : Fin p → Fin M :=
  fun i => s.val.orderEmbOfFin s.prop i

private lemma emb_injective {M p : ℕ} (s : BIdx M p) : Function.Injective (emb s) :=
  (s.val.orderEmbOfFin s.prop).injective

private lemma emb_strictMono {M p : ℕ} (s : BIdx M p) : StrictMono (emb s) :=
  (s.val.orderEmbOfFin s.prop).strictMono

private lemma emb_mem {M p : ℕ} (s : BIdx M p) (i : Fin p) : emb s i ∈ s.val :=
  Finset.orderEmbOfFin_mem s.val s.prop i

private lemma image_emb_univ {M p : ℕ} (s : BIdx M p) :
    Finset.image (emb s) Finset.univ = s.val :=
  Finset.image_orderEmbOfFin_univ s.val s.prop

private lemma int_unit_cast_mul_self (u : ℤˣ) :
    ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma int_unit_cast_norm (u : ℤˣ) :
    ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma int_unit_cast_star (u : ℤˣ) :
    star ((u : ℤ) : ℂ) = ((u : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private def appendPerm {K R : ℕ} (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin R)) :
    Equiv.Perm (Fin (K + R)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ)

private lemma appendPerm_sign {K R : ℕ} (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin R)) :
    (appendPerm σ τ).sign = σ.sign * τ.sign := by
  simp [appendPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma append_comp_appendPerm {K R M : ℕ} (I : Fin K → Fin M) (L : Fin R → Fin M)
    (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin R)) :
    Fin.append (I ∘ σ) (L ∘ τ) = Fin.append I L ∘ appendPerm σ τ := by
  ext x
  cases x using Fin.addCases <;> simp [appendPerm]

private lemma antisym_append_comp {K R M : ℕ} {Ψ : (Fin (K + R) → Fin M) → ℂ}
    (hΨ : Antisymmetric Ψ) (I : Fin K → Fin M) (L : Fin R → Fin M)
    (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin R)) :
    Ψ (Fin.append (I ∘ σ) (L ∘ τ)) =
      ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * Ψ (Fin.append I L) := by
  rw [append_comp_appendPerm, hΨ, appendPerm_sign, Units.val_mul, Int.cast_mul]

private lemma antisym_eq_zero_of_not_injective {p M : ℕ} {T : (Fin p → Fin M) → ℂ}
    (hT : Antisymmetric T) {f : Fin p → Fin M} (hf : ¬ Function.Injective f) :
    T f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  rcases hf with ⟨i, j, hij_eq, hij_ne⟩
  have hcomp : f ∘ Equiv.swap i j = f := by
    ext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [hij_eq]
    · by_cases hkj : k = j
      · subst hkj; simp [hij_eq]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := hT (Equiv.swap i j) f
  rw [hcomp, Equiv.Perm.sign_swap hij_ne] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  have h2 : T f + T f = 0 := by linear_combination h
  exact (add_self_eq_zero.mp h2)

private lemma pack_injective {p M : ℕ} :
    Function.Injective (fun x : BIdx M p × Equiv.Perm (Fin p) => emb x.1 ∘ x.2) := by
  rintro ⟨s₁, σ₁⟩ ⟨s₂, σ₂⟩ h
  dsimp only at h
  have himg : s₁.val = s₂.val := by
    have h1 : Finset.image (emb s₁ ∘ σ₁) Finset.univ = s₁.val := by
      rw [← Finset.image_image, Finset.image_univ_of_surjective σ₁.surjective, image_emb_univ]
    have h2 : Finset.image (emb s₂ ∘ σ₂) Finset.univ = s₂.val := by
      rw [← Finset.image_image, Finset.image_univ_of_surjective σ₂.surjective, image_emb_univ]
    rw [← h1, ← h2, h]
  have hs : s₁ = s₂ := Subtype.ext himg
  subst hs
  have hσ : σ₁ = σ₂ := by
    apply Equiv.ext
    intro i
    exact emb_injective s₁ (congrFun h i)
  subst hσ
  rfl

private lemma exists_perm_of_injective {p M : ℕ} {f : Fin p → Fin M} (hf : Function.Injective f) :
    ∃ (s : BIdx M p) (σ : Equiv.Perm (Fin p)), emb s ∘ σ = f := by
  let s : BIdx M p :=
    ⟨Finset.image f Finset.univ, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
  let g : Fin p → Fin p := fun i =>
    (s.val.orderIsoOfFin s.prop).symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Injective g := by
    intro i j hij
    have hsub := (s.val.orderIsoOfFin s.prop).symm.injective hij
    exact hf (congrArg Subtype.val hsub)
  refine ⟨s, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
  ext i
  simp only [Function.comp_apply, Equiv.ofBijective_apply, emb, g]
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp

private lemma sum_eq_sum_bidx_perm {p M : ℕ} {α : Type*} [AddCommMonoid α]
    (F : (Fin p → Fin M) → α) (hF : ∀ f, ¬ Function.Injective f → F f = 0) :
    ∑ f : Fin p → Fin M, F f =
      ∑ s : BIdx M p, ∑ σ : Equiv.Perm (Fin p), F (emb s ∘ σ) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
    by_contra hnot; exact hf (hF f hnot))]
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun (x : BIdx M p × Equiv.Perm (Fin p)) _ => emb x.1 ∘ x.2) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb_injective x.1).comp x.2.injective⟩
  · intro x _ y _ hxy
    exact pack_injective hxy
  · intro f hf
    obtain ⟨s, σ, hcomp⟩ := exists_perm_of_injective (Finset.mem_filter.mp hf).2
    exact ⟨(s, σ), Finset.mem_univ _, hcomp⟩
  · intro _ _
    rfl

private lemma sum_norm_sq_antisym {p M : ℕ} {T : (Fin p → Fin M) → ℂ} (hT : Antisymmetric T) :
    ∑ f : Fin p → Fin M, ‖T f‖ ^ 2 = (p.factorial : ℝ) * ∑ s : BIdx M p, ‖T (emb s)‖ ^ 2 := by
  rw [sum_eq_sum_bidx_perm (fun f => ‖T f‖ ^ 2) (fun f hf => by
    rw [antisym_eq_zero_of_not_injective hT hf]; simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hterm : ∀ σ : Equiv.Perm (Fin p), ‖T (emb s ∘ σ)‖ ^ 2 = ‖T (emb s)‖ ^ 2 := by
    intro σ
    rw [hT σ (emb s), norm_mul, int_unit_cast_norm, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private def invCount {M : ℕ} (s t : Finset (Fin M)) : ℕ :=
  ∑ i ∈ s, (t.filter (fun j => j < i)).card

private lemma antisym_append_emb {K R M : ℕ} {Ψ : (Fin (K + R) → Fin M) → ℂ}
    (hΨ : Antisymmetric Ψ) (s : BIdx M K) (t : BIdx M R) (hdisj : Disjoint s.val t.val) :
    Ψ (Fin.append (emb s) (emb t)) =
      (-1 : ℂ) ^ (invCount s.val t.val) *
        Ψ (emb ⟨s.val ∪ t.val, by rw [Finset.card_union_of_disjoint hdisj, s.prop, t.prop]⟩) := by
  let st : BIdx M (K + R) :=
    ⟨s.val ∪ t.val, by rw [Finset.card_union_of_disjoint hdisj, s.prop, t.prop]⟩
  have hne : ∀ (i : Fin K) (j : Fin R), emb s i ≠ emb t j := by
    intro i j h
    exact Finset.disjoint_left.mp hdisj (emb_mem s i) (h ▸ emb_mem t j)
  have hinj : Function.Injective (Fin.append (emb s) (emb t)) :=
    Fin.append_injective_iff.mpr ⟨emb_injective s, emb_injective t, hne⟩
  have hmem : ∀ x : Fin (K + R), Fin.append (emb s) (emb t) x ∈ st.val := by
    intro x
    cases x using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact Finset.mem_union_left _ (emb_mem s i)
    | right j =>
      rw [Fin.append_right]
      exact Finset.mem_union_right _ (emb_mem t j)
  let g : Fin (K + R) → Fin (K + R) := fun x =>
    (st.val.orderIsoOfFin st.prop).symm ⟨Fin.append (emb s) (emb t) x, hmem x⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hsub := (st.val.orderIsoOfFin st.prop).symm.injective hxy
    exact hinj (congrArg Subtype.val hsub)
  let π : Equiv.Perm (Fin (K + R)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have hcomp : Fin.append (emb s) (emb t) = emb st ∘ π := by
    ext x
    simp only [Function.comp_apply, π, Equiv.ofBijective_apply, emb, g]
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp
  have hlt_iff : ∀ a b : Fin (K + R),
      π a < π b ↔ Fin.append (emb s) (emb t) a < Fin.append (emb s) (emb t) b := by
    intro a b
    rw [← (emb_strictMono st).lt_iff_lt, hcomp]
    rfl
  have hsign : π.sign = (-1 : ℤˣ) ^ (invCount s.val t.val) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    have hIoi : ∀ i : Fin (K + R),
        ∏ j ∈ Finset.Ioi i, (if π i < π j then (1 : ℤˣ) else -1) =
        ∏ j : Fin (K + R), if i < j then (if Fin.append (emb s) (emb t) i <
          Fin.append (emb s) (emb t) j then (1 : ℤˣ) else -1) else 1 := by
      intro i
      have hset : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
        ext j; simp
      rw [hset, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp_rw [hlt_iff]
    simp_rw [hIoi]
    rw [Fin.prod_univ_add]
    have hright :
        ∏ i : Fin R, ∏ j : Fin (K + R),
          (if Fin.natAdd K i < j then
            (if Fin.append (emb s) (emb t) (Fin.natAdd K i) <
              Fin.append (emb s) (emb t) j then (1 : ℤˣ) else -1)
          else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
      cases j using Fin.addCases with
      | left j' =>
        have hnot : ¬ Fin.natAdd K i < Fin.castAdd R j' := by
          simp [Fin.lt_def]
          omega
        simp [hnot]
      | right j' =>
        split_ifs with hlt hlt2
        · rfl
        · exfalso
          have hij : i < j' := by
            simp only [Fin.lt_def, Fin.val_natAdd] at hlt
            exact Fin.lt_def.mpr (by omega)
          rw [Fin.append_right, Fin.append_right] at hlt2
          exact hlt2 (emb_strictMono t hij)
        · rfl
    rw [hright, mul_one]
    have hleft : ∀ i : Fin K,
        (∏ j : Fin (K + R),
          if Fin.castAdd R i < j then
            (if Fin.append (emb s) (emb t) (Fin.castAdd R i) <
              Fin.append (emb s) (emb t) j then (1 : ℤˣ) else -1)
          else 1) = (-1 : ℤˣ) ^ (t.val.filter (fun b => b < emb s i)).card := by
      intro i
      rw [Fin.prod_univ_add]
      have hll :
          ∏ j : Fin K,
            (if Fin.castAdd R i < Fin.castAdd R j then
              (if Fin.append (emb s) (emb t) (Fin.castAdd R i) <
                Fin.append (emb s) (emb t) (Fin.castAdd R j) then (1 : ℤˣ) else -1)
            else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        split_ifs with hlt hlt2
        · rfl
        · exfalso
          have hij : i < j := by
            simp only [Fin.lt_def, Fin.val_castAdd] at hlt
            exact Fin.lt_def.mpr hlt
          rw [Fin.append_left, Fin.append_left] at hlt2
          exact hlt2 (emb_strictMono s hij)
        · rfl
      rw [hll, one_mul]
      have hlr :
          (∏ j : Fin R,
            if Fin.castAdd R i < Fin.natAdd K j then
              (if Fin.append (emb s) (emb t) (Fin.castAdd R i) <
                Fin.append (emb s) (emb t) (Fin.natAdd K j) then (1 : ℤˣ) else -1)
            else 1) =
          ∏ j : Fin R, if emb t j < emb s i then (-1 : ℤˣ) else 1 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : Fin.castAdd R i < Fin.natAdd K j := by
          simp [Fin.lt_def]; omega
        rw [if_pos hlt, Fin.append_left, Fin.append_right]
        rcases lt_trichotomy (emb s i) (emb t j) with h1 | h2 | h3
        · rw [if_pos h1, if_neg (not_lt_of_gt h1)]
        · exact absurd h2 (hne i j)
        · rw [if_neg (not_lt_of_gt h3), if_pos h3]
      rw [hlr, ← Finset.prod_filter, Finset.prod_const]
      congr 1
      refine Finset.card_bij (fun j _ => emb t j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨emb_mem t j, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h
        exact emb_injective t h
      · intro b hb
        obtain ⟨hbt, hblt⟩ := Finset.mem_filter.mp hb
        rw [← image_emb_univ t] at hbt
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbt
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
    simp_rw [hleft, Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold invCount
    rw [← image_emb_univ s, Finset.sum_image (fun a _ b _ hab => emb_injective s hab)]
  rw [hcomp, hΨ π (emb st), hsign]
  push_cast
  rfl

private noncomputable def antisymmetrize {K M : ℕ} (v : (Fin K → Fin M) → ℂ) :
    (Fin K → Fin M) → ℂ :=
  fun I => ((K.factorial : ℂ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v (I ∘ σ)

private lemma antisymmetrize_antisym {K M : ℕ} (v : (Fin K → Fin M) → ℂ) :
    Antisymmetric (antisymmetrize v) := by
  intro τ I
  unfold antisymmetrize
  have h1 :
      ∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v ((I ∘ τ) ∘ σ) =
      ((τ.sign : ℤ) : ℂ) * ∑ ρ : Equiv.Perm (Fin K), ((ρ.sign : ℤ) : ℂ) * v (I ∘ ρ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    have hcomp : (I ∘ τ) ∘ σ = I ∘ (τ * σ : Equiv.Perm (Fin K)) := rfl
    change ((σ.sign : ℤ) : ℂ) * v ((I ∘ τ) ∘ σ) =
      ((τ.sign : ℤ) : ℂ) * (((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) * v (I ∘ (τ * σ : Equiv.Perm (Fin K))))
    rw [hcomp, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have hmul : ((τ.sign : ℤ) : ℂ) * (((τ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ)) =
        ((σ.sign : ℤ) : ℂ) := by
      rw [← mul_assoc, int_unit_cast_mul_self, one_mul]
    linear_combination -v (I ∘ ⇑(τ * σ)) * hmul
  rw [h1]
  ring

private lemma sum_norm_sq_antisymmetrize_le {K M : ℕ} (v : (Fin K → Fin M) → ℂ) :
    ∑ I : Fin K → Fin M, ‖antisymmetrize v I‖ ^ 2 ≤ ∑ I : Fin K → Fin M, ‖v I‖ ^ 2 := by
  have hKpos : (0 : ℝ) < (K.factorial : ℝ) := by positivity
  have hpt : ∀ I : Fin K → Fin M,
      ‖antisymmetrize v I‖ ^ 2 ≤
        (K.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ ^ 2 := by
    intro I
    unfold antisymmetrize
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    have htri :
        ‖∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v (I ∘ σ)‖ ^ 2 ≤
        (∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖) ^ 2 := by
      have hle : ‖∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v (I ∘ σ)‖ ≤
          ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ := by
        calc ‖∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v (I ∘ σ)‖
            ≤ ∑ σ : Equiv.Perm (Fin K), ‖((σ.sign : ℤ) : ℂ) * v (I ∘ σ)‖ := norm_sum_le _ _
          _ = ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [norm_mul, int_unit_cast_norm, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hcs :
        (∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖) ^ 2 ≤
        (K.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin K))))
        (f := fun σ => ‖v (I ∘ σ)‖)
      simpa [Fintype.card_perm, Fintype.card_fin] using h
    have hmul :
        ((K.factorial : ℝ) ^ 2)⁻¹ *
          ‖∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v (I ∘ σ)‖ ^ 2 ≤
        ((K.factorial : ℝ) ^ 2)⁻¹ *
          ((K.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (htri.trans hcs) (by positivity)
    calc ((K.factorial : ℝ) ^ 2)⁻¹ *
          ‖∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * v (I ∘ σ)‖ ^ 2
        ≤ ((K.factorial : ℝ) ^ 2)⁻¹ *
          ((K.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ ^ 2) := hmul
      _ = (K.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ ^ 2 := by
          field_simp [hKpos.ne']
  calc ∑ I : Fin K → Fin M, ‖antisymmetrize v I‖ ^ 2
      ≤ ∑ I : Fin K → Fin M,
          (K.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ‖v (I ∘ σ)‖ ^ 2 :=
        Finset.sum_le_sum fun I _ => hpt I
    _ = (K.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin K), ∑ I : Fin K → Fin M, ‖v (I ∘ σ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (K.factorial : ℝ)⁻¹ *
          ∑ _σ : Equiv.Perm (Fin K), ∑ I : Fin K → Fin M, ‖v I‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ (fun I => rfl)
    _ = ∑ I : Fin K → Fin M, ‖v I‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hKpos.ne']

private lemma contraction_antisymmetrize {K R M : ℕ}
    {Ψ : (Fin (K + R) → Fin M) → ℂ} (hΨ : Antisymmetric Ψ)
    (v : (Fin K → Fin M) → ℂ) (L : Fin R → Fin M) :
    ∑ I : Fin K → Fin M, star (antisymmetrize v I) * Ψ (Fin.append I L) =
      ∑ I : Fin K → Fin M, star (v I) * Ψ (Fin.append I L) := by
  have hKne : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  have hstar : ∀ I : Fin K → Fin M,
      star (antisymmetrize v I) =
        ((K.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin K), ((σ.sign : ℤ) : ℂ) * star (v (I ∘ σ)) := by
    intro I
    unfold antisymmetrize
    simp only [star_mul', star_inv₀, star_natCast, star_sum, int_unit_cast_star]
  simp_rw [hstar, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin K),
      ∑ I : Fin K → Fin M, ((σ.sign : ℤ) : ℂ) * star (v (I ∘ σ)) * Ψ (Fin.append I L) =
      ∑ I : Fin K → Fin M, star (v I) * Ψ (Fin.append I L) := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun I => ?_
    change ((σ.sign : ℤ) : ℂ) * star (v (I ∘ σ)) * Ψ (Fin.append I L) =
      star (v (I ∘ σ)) * Ψ (Fin.append (I ∘ σ) L)
    have hcomp := antisym_append_comp hΨ I L σ 1
    simp only [Equiv.Perm.coe_one, Function.comp_id, map_one, Units.val_one, Int.cast_one,
      mul_one] at hcomp
    rw [hcomp]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hKne]

private lemma contraction_antisym {K R M : ℕ}
    {Ψ : (Fin (K + R) → Fin M) → ℂ} (hΨ : Antisymmetric Ψ) (v : (Fin K → Fin M) → ℂ) :
    Antisymmetric (fun L : Fin R → Fin M => ∑ I : Fin K → Fin M, star (v I) * Ψ (Fin.append I L)) := by
  intro τ L
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hcomp := antisym_append_comp hΨ I L 1 τ
  simp only [Equiv.Perm.coe_one, Function.comp_id, map_one, Units.val_one, Int.cast_one,
    one_mul] at hcomp
  rw [hcomp]
  ring

private lemma rayleigh_num_eq {K R M : ℕ} (Ψ : (Fin (K + R) → Fin M) → ℂ)
    (v : (Fin K → Fin M) → ℂ) :
    (star v ⬝ᵥ rdm Ψ *ᵥ v).re =
      ∑ L : Fin R → Fin M, ‖∑ I : Fin K → Fin M, star (v I) * Ψ (Fin.append I L)‖ ^ 2 := by
  let w : (Fin R → Fin M) → ℂ := fun L => ∑ I : Fin K → Fin M, star (v I) * Ψ (Fin.append I L)
  have hquad : star v ⬝ᵥ rdm Ψ *ᵥ v = ∑ L : Fin R → Fin M, w L * star (w L) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, rdm, w, star_sum, star_mul', star_star]
    trans ∑ I : Fin K → Fin M, ∑ J : Fin K → Fin M, ∑ L : Fin R → Fin M,
        star (v I) * (Ψ (Fin.append I L) * star (Ψ (Fin.append J L)) * v J)
    · refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    · symm
      trans ∑ L : Fin R → Fin M, ∑ I : Fin K → Fin M, ∑ J : Fin K → Fin M,
          star (v I) * Ψ (Fin.append I L) * (v J * star (Ψ (Fin.append J L)))
      · refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => by ring
  rw [hquad, Complex.re_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hre : (w L * star (w L)).re = ‖w L‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact hre

private lemma rayleigh_den_eq {K M : ℕ} (v : (Fin K → Fin M) → ℂ) :
    (star v ⬝ᵥ v).re = ∑ I : Fin K → Fin M, ‖v I‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma double_sum_antisym {K R M : ℕ}
    {A : (Fin K → Fin M) → ℂ} {B : (Fin R → Fin M) → ℂ} {Ψ : (Fin (K + R) → Fin M) → ℂ}
    (hA : Antisymmetric A) (hB : Antisymmetric B) (hΨ : Antisymmetric Ψ) :
    ∑ I : Fin K → Fin M, ∑ L : Fin R → Fin M, star (A I) * star (B L) * Ψ (Fin.append I L) =
      (K.factorial : ℂ) * (R.factorial : ℂ) *
        ∑ s : BIdx M K, ∑ t : BIdx M R,
          if Disjoint s.val t.val then
            star (A (emb s)) * star (B (emb t)) * Ψ (Fin.append (emb s) (emb t))
          else 0 := by
  classical
  rw [sum_eq_sum_bidx_perm
    (fun I => ∑ L : Fin R → Fin M, star (A I) * star (B L) * Ψ (Fin.append I L))
    (fun I hI => by simp [antisym_eq_zero_of_not_injective hA hI])]
  have hinner : ∀ (s : BIdx M K) (σ : Equiv.Perm (Fin K)),
      ∑ L : Fin R → Fin M, star (A (emb s ∘ σ)) * star (B L) * Ψ (Fin.append (emb s ∘ σ) L) =
      (R.factorial : ℂ) * ∑ t : BIdx M R,
        if Disjoint s.val t.val then
          star (A (emb s)) * star (B (emb t)) * Ψ (Fin.append (emb s) (emb t))
        else 0 := by
    intro s σ
    rw [sum_eq_sum_bidx_perm
      (fun L => star (A (emb s ∘ σ)) * star (B L) * Ψ (Fin.append (emb s ∘ σ) L))
      (fun L hL => by simp [antisym_eq_zero_of_not_injective hB hL])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hterm : ∀ τ : Equiv.Perm (Fin R),
        star (A (emb s ∘ σ)) * star (B (emb t ∘ τ)) * Ψ (Fin.append (emb s ∘ σ) (emb t ∘ τ)) =
        if Disjoint s.val t.val then
          star (A (emb s)) * star (B (emb t)) * Ψ (Fin.append (emb s) (emb t))
        else 0 := by
      intro τ
      rw [hA σ (emb s), hB τ (emb t), antisym_append_comp hΨ (emb s) (emb t) σ τ]
      simp only [star_mul', int_unit_cast_star]
      have hsimp :
          ((σ.sign : ℤ) : ℂ) * star (A (emb s)) * (((τ.sign : ℤ) : ℂ) * star (B (emb t))) *
            (((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * Ψ (Fin.append (emb s) (emb t))) =
          star (A (emb s)) * star (B (emb t)) * Ψ (Fin.append (emb s) (emb t)) := by
        have hσ := int_unit_cast_mul_self σ.sign
        have hτ := int_unit_cast_mul_self τ.sign
        calc ((σ.sign : ℤ) : ℂ) * star (A (emb s)) * (((τ.sign : ℤ) : ℂ) * star (B (emb t))) *
              (((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * Ψ (Fin.append (emb s) (emb t)))
            = (((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ)) *
              (((τ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ)) *
              (star (A (emb s)) * star (B (emb t)) * Ψ (Fin.append (emb s) (emb t))) := by ring
          _ = star (A (emb s)) * star (B (emb t)) * Ψ (Fin.append (emb s) (emb t)) := by
              rw [hσ, hτ, one_mul, one_mul]
      rw [hsimp]
      split_ifs with hdisj
      · rfl
      · have hnotinj : ¬ Function.Injective (Fin.append (emb s) (emb t)) := by
          rw [Fin.append_injective_iff]
          intro ⟨_, _, hne⟩
          apply hdisj
          rw [Finset.disjoint_left]
          intro a has hat
          rw [← image_emb_univ s] at has
          rw [← image_emb_univ t] at hat
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp has
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hat
          exact hne i j hj.symm
        rw [antisym_eq_zero_of_not_injective hΨ hnotinj, mul_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma yangBound_nonneg (m n k : ℕ) (even : Bool) : 0 ≤ yangBound m n k even := by
  cases even <;> simp [yangBound] <;> positivity

private lemma compl_equiv_card {m n K R : ℕ} (hnm : n ≤ m) (hKR : K + R = 2 * n)
    (u : BIdx (2 * m) (2 * (m - n))) : u.valᶜ.card = K + R := by
  rw [Finset.card_compl, Fintype.card_fin, u.prop]
  omega

private lemma union_compl_card {m n K R : ℕ} (hnm : n ≤ m) (hKR : K + R = 2 * n)
    (s : BIdx (2 * m) K) (t : BIdx (2 * m) R) (hdisj : Disjoint s.val t.val) :
    (s.val ∪ t.val)ᶜ.card = 2 * (m - n) := by
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, s.prop, t.prop]
  omega

end OMA.P_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H3

theorem OMA.solution : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2.H3 := by
  classical
  open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
    OMA.P_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H3 in
  unfold OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2.H3
  intro BasisIndex Form UnitForm topOverlap m n K R hn hnm hK hKR Ψ hΨ hΨnorm htop
  dsimp only [BasisIndex, Form, UnitForm, topOverlap] at htop
  have hBnonneg : 0 ≤ yangBound m n (K / 2) (K % 2 == 0) :=
    yangBound_nonneg m n (K / 2) (K % 2 == 0)
  have hCpos : (0 : ℝ) < ((2 * n).choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos (show K ≤ 2 * n by omega)
  rw [← le_div_iff₀' hCpos]
  unfold maxEigenvalue
  apply Real.sSup_le
  · rintro r ⟨v, hv_ne, rfl⟩
    rw [le_div_iff₀' hCpos]
    rw [rayleigh_num_eq, rayleigh_den_eq]
    let v_alt := antisymmetrize v
    let w : (Fin R → Fin (2 * m)) → ℂ := fun L =>
      ∑ I : Fin K → Fin (2 * m), star (v I) * Ψ (Fin.append I L)
    change ((2 * n).choose K : ℝ) * ((∑ L, ‖w L‖ ^ 2) / (∑ I, ‖v I‖ ^ 2)) ≤
      yangBound m n (K / 2) (K % 2 == 0)
    have hv_sum_pos : 0 < ∑ I : Fin K → Fin (2 * m), ‖v I‖ ^ 2 := by
      have hex : ∃ I, v I ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      obtain ⟨I₀, hI₀⟩ := hex
      exact Finset.sum_pos' (fun I _ => sq_nonneg _)
        ⟨I₀, Finset.mem_univ _, by positivity⟩
    by_cases hw_zero : ∑ L, ‖w L‖ ^ 2 = 0
    · rw [hw_zero, zero_div, mul_zero]
      exact hBnonneg
    have hw_sum_pos : 0 < ∑ L, ‖w L‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun L _ => sq_nonneg _) (Ne.symm hw_zero)
    have hw_alt : ∀ L, w L = ∑ I : Fin K → Fin (2 * m), star (v_alt I) * Ψ (Fin.append I L) :=
      fun L => (contraction_antisymmetrize hΨ v L).symm
    have hvalt_sum_pos : 0 < ∑ I : Fin K → Fin (2 * m), ‖v_alt I‖ ^ 2 := by
      by_contra hle
      have hzero : ∑ I : Fin K → Fin (2 * m), ‖v_alt I‖ ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hvalt0 : ∀ I, v_alt I = 0 := by
        intro I
        have hI := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero I
          (Finset.mem_univ I)
        simpa using hI
      have hw0 : ∑ L, ‖w L‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun L _ => ?_
        rw [hw_alt L]
        simp [hvalt0]
      exact hw_zero hw0
    have hvalt_le : ∑ I : Fin K → Fin (2 * m), ‖v_alt I‖ ^ 2 ≤ ∑ I, ‖v I‖ ^ 2 :=
      sum_norm_sq_antisymmetrize_le v
    let Nv : ℝ := Real.sqrt (∑ I, ‖v_alt I‖ ^ 2)
    let Nw : ℝ := Real.sqrt (∑ L, ‖w L‖ ^ 2)
    have hNv_pos : 0 < Nv := Real.sqrt_pos.mpr hvalt_sum_pos
    have hNw_pos : 0 < Nw := Real.sqrt_pos.mpr hw_sum_pos
    let x : BIdx (2 * m) K → ℂ := fun s =>
      ((Real.sqrt (K.factorial : ℝ) / Nv : ℝ) : ℂ) * star (v_alt (emb s))
    let y : BIdx (2 * m) R → ℂ := fun t =>
      ((Real.sqrt (R.factorial : ℝ) / Nw : ℝ) : ℂ) * star (w (emb t))
    let z : BIdx (2 * m) (2 * (m - n)) → ℂ := fun u =>
      (-1 : ℂ) ^ (invCount u.valᶜ u.val) *
        ((Real.sqrt ((K + R).factorial : ℝ) : ℝ) : ℂ) *
        Ψ (emb ⟨u.valᶜ, compl_equiv_card hnm hKR u⟩)
    have hx_unit : ∑ s, ‖x s‖ ^ 2 = 1 := by
      have hK_nonneg : (0 : ℝ) ≤ (K.factorial : ℝ) := by positivity
      calc ∑ s : BIdx (2 * m) K, ‖x s‖ ^ 2
          = ∑ s : BIdx (2 * m) K,
              ((Real.sqrt (K.factorial : ℝ) / Nv) ^ 2 * ‖v_alt (emb s)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [x, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow,
              sq_abs]
        _ = (Real.sqrt (K.factorial : ℝ) / Nv) ^ 2 * ∑ s : BIdx (2 * m) K, ‖v_alt (emb s)‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((K.factorial : ℝ) * ∑ s : BIdx (2 * m) K, ‖v_alt (emb s)‖ ^ 2) / Nv ^ 2 := by
            rw [div_pow, Real.sq_sqrt hK_nonneg]; ring
        _ = (∑ I, ‖v_alt I‖ ^ 2) / (∑ I, ‖v_alt I‖ ^ 2) := by
            rw [← sum_norm_sq_antisym (antisymmetrize_antisym v),
              Real.sq_sqrt hvalt_sum_pos.le]
        _ = 1 := div_self hvalt_sum_pos.ne'
    have hy_unit : ∑ t, ‖y t‖ ^ 2 = 1 := by
      have hR_nonneg : (0 : ℝ) ≤ (R.factorial : ℝ) := by positivity
      calc ∑ t : BIdx (2 * m) R, ‖y t‖ ^ 2
          = ∑ t : BIdx (2 * m) R,
              ((Real.sqrt (R.factorial : ℝ) / Nw) ^ 2 * ‖w (emb t)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [y, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow,
              sq_abs]
        _ = (Real.sqrt (R.factorial : ℝ) / Nw) ^ 2 * ∑ t : BIdx (2 * m) R, ‖w (emb t)‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((R.factorial : ℝ) * ∑ t : BIdx (2 * m) R, ‖w (emb t)‖ ^ 2) / Nw ^ 2 := by
            rw [div_pow, Real.sq_sqrt hR_nonneg]; ring
        _ = (∑ L, ‖w L‖ ^ 2) / (∑ L, ‖w L‖ ^ 2) := by
            rw [← sum_norm_sq_antisym (contraction_antisym hΨ v),
              Real.sq_sqrt hw_sum_pos.le]
        _ = 1 := div_self hw_sum_pos.ne'
    have hz_unit : ∑ u, ‖z u‖ ^ 2 = 1 := by
      have hKR_nonneg : (0 : ℝ) ≤ ((K + R).factorial : ℝ) := by positivity
      let eCompl : BIdx (2 * m) (2 * (m - n)) ≃ BIdx (2 * m) (K + R) :=
        { toFun := fun u => ⟨u.valᶜ, compl_equiv_card hnm hKR u⟩
          invFun := fun st => ⟨st.valᶜ, by
            rw [Finset.card_compl, Fintype.card_fin, st.prop]; omega⟩
          left_inv := fun u => Subtype.ext (compl_compl u.val)
          right_inv := fun st => Subtype.ext (compl_compl st.val) }
      calc ∑ u : BIdx (2 * m) (2 * (m - n)), ‖z u‖ ^ 2
          = ∑ u : BIdx (2 * m) (2 * (m - n)),
              ((K + R).factorial : ℝ) * ‖Ψ (emb (eCompl u))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [z, eCompl, Equiv.coe_fn_mk, norm_mul, norm_pow, norm_neg, norm_one,
              one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
              Real.sq_sqrt hKR_nonneg]
        _ = ((K + R).factorial : ℝ) * ∑ u, ‖Ψ (emb (eCompl u))‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((K + R).factorial : ℝ) * ∑ st : BIdx (2 * m) (K + R), ‖Ψ (emb st)‖ ^ 2 := by
            congr 1
            exact Fintype.sum_equiv eCompl _ _ (fun _ => rfl)
        _ = ∑ f, ‖Ψ f‖ ^ 2 := (sum_norm_sq_antisym hΨ).symm
        _ = 1 := hΨnorm
    have hbound := htop x y z hx_unit hy_unit hz_unit
    let Cpre : ℝ :=
      (Real.sqrt (K.factorial : ℝ) / Nv) * (Real.sqrt (R.factorial : ℝ) / Nw) *
        Real.sqrt ((K + R).factorial : ℝ)
    have hoverlap_eq :
        (∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R, ∑ u : BIdx (2 * m) (2 * (m - n)),
          if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
              s.val ∪ t.val ∪ u.val = Finset.univ then
            (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u.val + invCount t.val u.val) *
              x s * y t * z u
          else 0) =
        ((Cpre / ((K.factorial : ℝ) * (R.factorial : ℝ)) * (∑ L, ‖w L‖ ^ 2) : ℝ) : ℂ) := by
      have hcollapse :
          (∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R, ∑ u : BIdx (2 * m) (2 * (m - n)),
            if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
                s.val ∪ t.val ∪ u.val = Finset.univ then
              (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u.val + invCount t.val u.val) *
                x s * y t * z u
            else 0) =
          (Cpre : ℂ) * ∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R,
            if Disjoint s.val t.val then
              star (v_alt (emb s)) * star (w (emb t)) * Ψ (Fin.append (emb s) (emb t))
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hdisj : Disjoint s.val t.val
        · rw [if_pos hdisj]
          let u₀ : BIdx (2 * m) (2 * (m - n)) :=
            ⟨(s.val ∪ t.val)ᶜ, union_compl_card hnm hKR s t hdisj⟩
          rw [Finset.sum_eq_single u₀]
          · have hcond : Disjoint s.val t.val ∧ Disjoint s.val u₀.val ∧
                Disjoint t.val u₀.val ∧ s.val ∪ t.val ∪ u₀.val = Finset.univ := by
              refine ⟨hdisj, ?_, ?_, ?_⟩
              · exact Finset.disjoint_left.mpr fun a ha hau =>
                  (Finset.mem_compl.mp hau) (Finset.mem_union_left _ ha)
              · exact Finset.disjoint_left.mpr fun a ha hau =>
                  (Finset.mem_compl.mp hau) (Finset.mem_union_right _ ha)
              · exact Finset.union_compl (s.val ∪ t.val)
            rw [if_pos hcond]
            have hinv_add : invCount s.val u₀.val + invCount t.val u₀.val =
                invCount u₀.valᶜ u₀.val := by
              unfold invCount
              rw [← Finset.sum_union hdisj]
              congr 1
              exact (compl_compl (s.val ∪ t.val)).symm
            have hsign_cancel :
                (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u₀.val + invCount t.val u₀.val) *
                  (-1 : ℂ) ^ (invCount u₀.valᶜ u₀.val) =
                (-1 : ℂ) ^ (invCount s.val t.val) := by
              rw [add_assoc, hinv_add, pow_add, mul_assoc, ← mul_pow]
              simp
            have hst_eq :
                (⟨u₀.valᶜ, compl_equiv_card hnm hKR u₀⟩ : BIdx (2 * m) (K + R)) =
                ⟨s.val ∪ t.val, by rw [Finset.card_union_of_disjoint hdisj, s.prop, t.prop]⟩ :=
              Subtype.ext (compl_compl (s.val ∪ t.val))
            have hΨ_eq :
                Ψ (Fin.append (emb s) (emb t)) =
                (-1 : ℂ) ^ (invCount s.val t.val) *
                  Ψ (emb ⟨u₀.valᶜ, compl_equiv_card hnm hKR u₀⟩) := by
              rw [hst_eq]
              exact antisym_append_emb hΨ s t hdisj
            simp only [x, y, z, Cpre, Complex.ofReal_mul, hΨ_eq]
            calc (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u₀.val + invCount t.val u₀.val) *
                    (((Real.sqrt (K.factorial : ℝ) / Nv : ℝ) : ℂ) * star (v_alt (emb s))) *
                    (((Real.sqrt (R.factorial : ℝ) / Nw : ℝ) : ℂ) * star (w (emb t))) *
                    ((-1 : ℂ) ^ (invCount u₀.valᶜ u₀.val) *
                      ((Real.sqrt ((K + R).factorial : ℝ) : ℝ) : ℂ) *
                      Ψ (emb ⟨u₀.valᶜ, compl_equiv_card hnm hKR u₀⟩))
                = ((Real.sqrt (K.factorial : ℝ) / Nv : ℝ) : ℂ) *
                    ((Real.sqrt (R.factorial : ℝ) / Nw : ℝ) : ℂ) *
                    ((Real.sqrt ((K + R).factorial : ℝ) : ℝ) : ℂ) *
                    (star (v_alt (emb s)) * star (w (emb t)) *
                      (((-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u₀.val +
                          invCount t.val u₀.val) *
                        (-1 : ℂ) ^ (invCount u₀.valᶜ u₀.val)) *
                        Ψ (emb ⟨u₀.valᶜ, compl_equiv_card hnm hKR u₀⟩))) := by ring
              _ = ((Real.sqrt (K.factorial : ℝ) / Nv : ℝ) : ℂ) *
                    ((Real.sqrt (R.factorial : ℝ) / Nw : ℝ) : ℂ) *
                    ((Real.sqrt ((K + R).factorial : ℝ) : ℝ) : ℂ) *
                    (star (v_alt (emb s)) * star (w (emb t)) *
                      ((-1 : ℂ) ^ (invCount s.val t.val) *
                        Ψ (emb ⟨u₀.valᶜ, compl_equiv_card hnm hKR u₀⟩))) := by
                  rw [hsign_cancel]
          · intro u _ hu_ne
            rw [if_neg]
            rintro ⟨_, hsu, htu, huniv⟩
            apply hu_ne
            apply Subtype.ext
            ext a
            simp only [u₀, Finset.mem_compl, Finset.mem_union]
            constructor
            · intro hau
              rintro (has | hat)
              · exact Finset.disjoint_left.mp hsu has hau
              · exact Finset.disjoint_left.mp htu hat hau
            · intro hnot
              have ha : a ∈ s.val ∪ t.val ∪ u.val := by
                rw [huniv]; exact Finset.mem_univ a
              rcases Finset.mem_union.mp ha with hst | hau
              · exact absurd (Finset.mem_union.mp hst) hnot
              · exact hau
          · intro hu0
            exact absurd (Finset.mem_univ u₀) hu0
        · rw [if_neg hdisj, mul_zero]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [if_neg (fun h => hdisj h.1)]
      rw [hcollapse]
      have hdouble := double_sum_antisym (antisymmetrize_antisym v) (contraction_antisym hΨ v) hΨ
      have hdouble_lhs :
          ∑ I : Fin K → Fin (2 * m), ∑ L : Fin R → Fin (2 * m),
            star (v_alt I) * star (w L) * Ψ (Fin.append I L) =
          ((∑ L : Fin R → Fin (2 * m), ‖w L‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        have hstep : ∀ L : Fin R → Fin (2 * m),
            ∑ I : Fin K → Fin (2 * m), star (v_alt I) * star (w L) * Ψ (Fin.append I L) =
            star (w L) * w L := by
          intro L
          rw [hw_alt L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => by ring
        simp_rw [hstep, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_sum]
      have hKRfac_ne : (K.factorial : ℂ) * (R.factorial : ℂ) ≠ 0 := by
        have h1 : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
        have h2 : (R.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos R).ne'
        exact mul_ne_zero h1 h2
      have hsum_eq :
          (∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R,
            if Disjoint s.val t.val then
              star (v_alt (emb s)) * star (w (emb t)) * Ψ (Fin.append (emb s) (emb t))
            else 0) =
          ((∑ L, ‖w L‖ ^ 2 : ℝ) : ℂ) / ((K.factorial : ℂ) * (R.factorial : ℂ)) := by
        rw [eq_div_iff hKRfac_ne, mul_comm, ← hdouble, hdouble_lhs]
      rw [hsum_eq]
      push_cast
      ring
    have htop_eq :
        ‖(∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R, ∑ u : BIdx (2 * m) (2 * (m - n)),
          if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
              s.val ∪ t.val ∪ u.val = Finset.univ then
            (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u.val + invCount t.val u.val) *
              x s * y t * z u
          else 0)‖ ^ 2 =
        ((2 * n).choose K : ℝ) * ((∑ L, ‖w L‖ ^ 2) / (∑ I, ‖v_alt I‖ ^ 2)) := by
      rw [hoverlap_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hKfac : (0 : ℝ) < (K.factorial : ℝ) := by positivity
      have hRfac : (0 : ℝ) < (R.factorial : ℝ) := by positivity
      have hKRfac : (0 : ℝ) ≤ ((K + R).factorial : ℝ) := by positivity
      have hchoose : ((2 * n).choose K : ℝ) * (K.factorial : ℝ) * (R.factorial : ℝ) =
          ((K + R).factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show K ≤ 2 * n by omega)
        have hsub : 2 * n - K = R := by omega
        rw [hsub] at hnat
        rw [hKR]
        exact_mod_cast hnat
      have hCpre_sq : Cpre ^ 2 =
          ((K.factorial : ℝ) * (R.factorial : ℝ) * ((K + R).factorial : ℝ)) /
            ((∑ I, ‖v_alt I‖ ^ 2) * (∑ L, ‖w L‖ ^ 2)) := by
        dsimp only [Cpre]
        rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hKfac.le, Real.sq_sqrt hRfac.le,
          Real.sq_sqrt hKRfac, Real.sq_sqrt hvalt_sum_pos.le, Real.sq_sqrt hw_sum_pos.le]
        ring
      have hval :
          (Cpre / ((K.factorial : ℝ) * (R.factorial : ℝ)) * (∑ L, ‖w L‖ ^ 2)) ^ 2 =
          Cpre ^ 2 * (∑ L, ‖w L‖ ^ 2) ^ 2 / ((K.factorial : ℝ) * (R.factorial : ℝ)) ^ 2 := by ring
      rw [hval, hCpre_sq]
      field_simp [hKfac.ne', hRfac.ne', hvalt_sum_pos.ne', hw_sum_pos.ne']
      nlinarith [hchoose]
    have hmatch :
        (∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R, ∑ u : BIdx (2 * m) (2 * (m - n)),
          if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
              s.val ∪ t.val ∪ u.val = Finset.univ then
            (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u.val + invCount t.val u.val) *
              x s * y t * z u
          else 0) =
        (∑ s : {s : Finset (Fin (2 * m)) // s.card = K},
          ∑ t : {s : Finset (Fin (2 * m)) // s.card = R},
          ∑ u : {s : Finset (Fin (2 * m)) // s.card = 2 * (m - n)},
          if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
              s.val ∪ t.val ∪ u.val = Finset.univ then
            (-1 : ℂ) ^ ((∑ i ∈ s.val, (t.val.filter (fun j => j < i)).card) +
              (∑ i ∈ s.val, (u.val.filter (fun j => j < i)).card) +
              (∑ i ∈ t.val, (u.val.filter (fun j => j < i)).card)) *
              x s * y t * z u
          else 0) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun u _ => ?_
      exact if_congr Iff.rfl rfl rfl
    have hle_alt :
        ((2 * n).choose K : ℝ) * ((∑ L, ‖w L‖ ^ 2) / (∑ I, ‖v I‖ ^ 2)) ≤
        ((2 * n).choose K : ℝ) * ((∑ L, ‖w L‖ ^ 2) / (∑ I, ‖v_alt I‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCpos.le
      exact div_le_div_of_nonneg_left hw_sum_pos.le hvalt_sum_pos hvalt_le
    calc ((2 * n).choose K : ℝ) * ((∑ L, ‖w L‖ ^ 2) / (∑ I, ‖v I‖ ^ 2))
        ≤ ((2 * n).choose K : ℝ) * ((∑ L, ‖w L‖ ^ 2) / (∑ I, ‖v_alt I‖ ^ 2)) := hle_alt
      _ = ‖∑ s : BIdx (2 * m) K, ∑ t : BIdx (2 * m) R, ∑ u : BIdx (2 * m) (2 * (m - n)),
            if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
                s.val ∪ t.val ∪ u.val = Finset.univ then
              (-1 : ℂ) ^ (invCount s.val t.val + invCount s.val u.val + invCount t.val u.val) *
                x s * y t * z u
            else 0‖ ^ 2 := htop_eq.symm
      _ ≤ yangBound m n (K / 2) (K % 2 == 0) := by
          rw [hmatch]
          exact hbound
  · exact div_nonneg hBnonneg hCpos.le
