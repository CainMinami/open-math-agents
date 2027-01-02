import OMAStatements.S_arxiv_1801_05674_c2

namespace OMA.P_arxiv_1801_05674_c2

open CategoryTheory Abelian Limits

private lemma isArtinianRing_of_artin {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (h : OMA.S_arxiv_1801_05674_c2.IsArtinAlgebra R A) : IsArtinianRing A := by
  have := h.1; have := h.2
  exact IsArtinianRing.of_finite R A

private lemma isNoetherianRing_of_artin {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (h : OMA.S_arxiv_1801_05674_c2.IsArtinAlgebra R A) : IsNoetherianRing A := by
  have := h.1; have := h.2
  exact isNoetherian_of_tower R (inferInstance : IsNoetherian R A)

private lemma ext_sub_proj {A : Type} [Ring A]
    (P Y : ModuleCat.{0} A) [Projective P] {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (Ext.{0} P Y i) := by
  have : HasProjectiveDimensionLT P 1 := projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  exact HasProjectiveDimensionLT.subsingleton P 1 i hi Y

private lemma ext_sub_inj {A : Type} [Ring A]
    (X Q : ModuleCat.{0} A) [Injective Q] {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (Ext.{0} X Q i) := by
  have : HasInjectiveDimensionLT Q 1 := injective_iff_hasInjectiveDimensionLT_one.mp inferInstance
  exact HasInjectiveDimensionLT.subsingleton Q 1 i hi X

private lemma sub_ext_zero {α : Type*} [Zero α] (h : ∀ x : α, x = 0) :
    Subsingleton α := ⟨fun a b => by rw [h a, h b]⟩

private lemma leftGlobalDimension_le_iff_inj {A : Type} [Ring A] (n : ℕ) :
    OMA.S_arxiv_1801_05674_c2.leftGlobalDimension A ≤ n ↔
      ∀ N : ModuleCat.{0} A, injectiveDimension N ≤ n := by
  simp only [OMA.S_arxiv_1801_05674_c2.leftGlobalDimension, iSup_le_iff,
    projectiveDimension_le_iff, injectiveDimension_le_iff,
    hasProjectiveDimensionLT_iff, hasInjectiveDimensionLT_iff]
  exact ⟨fun h N i hi M e => h M i hi e, fun h M i hi N e => h N i hi e⟩

private lemma injDim_le_gldim {A : Type} [Ring A] [Nontrivial A] (N : ModuleCat.{0} A) :
    injectiveDimension N ≤ OMA.S_arxiv_1801_05674_c2.leftGlobalDimension A := by
  refine le_of_forall_ge fun x hx => ?_
  induction x with
  | bot =>
    have hz : IsZero (ModuleCat.of A A) :=
      (projectiveDimension_eq_bot_iff _).mp (le_bot_iff.mp ((iSup_le_iff.mp hx) (ModuleCat.of A A)))
    exact absurd (ModuleCat.isZero_iff_subsingleton.mp hz) (not_subsingleton A)
  | coe x =>
    induction x with
    | top => simp
    | coe n => exact (leftGlobalDimension_le_iff_inj n).mp hx N

private lemma shortExact_sub {A : Type} [Ring A] {M : Type}
    [AddCommGroup M] [Module A M] (N : Submodule A M) :
    (ModuleCat.shortComplexOfCompEqZero
      (M := ModuleCat.of A N) (N := ModuleCat.of A M) (L := ModuleCat.of A (M ⧸ N))
      N.subtype N.mkQ
      (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero N).mpr (by exact x.2))).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    ((LinearMap.exact_iff (f := N.subtype) (g := N.mkQ)).mpr
      (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))
    (Submodule.subtype_injective N) (Submodule.mkQ_surjective N)

private lemma shortExact_le {A : Type} [Ring A] {M : Type}
    [AddCommGroup M] [Module A M] {N₁ N₂ : Submodule A M} (hle : N₁ ≤ N₂) :
    (ModuleCat.shortComplexOfCompEqZero (Submodule.inclusion hle)
      (N₁.comap N₂.subtype).mkQ
      (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).mpr (by exact x.2))).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (by
      dsimp [ModuleCat.shortComplexOfCompEqZero]
      refine LinearMap.exact_iff.mpr ?_
      rw [Submodule.ker_mkQ]; ext ⟨x, hx⟩
      exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨a, ha⟩, heq⟩ => by
        have : a = x := congrArg Subtype.val heq; exact this ▸ ha⟩)
    (Submodule.inclusion_injective hle) (Submodule.mkQ_surjective _)

private lemma ext_sub_equiv_left {A : Type} [Ring A]
    {M N : ModuleCat.{0} A} (e : M ≃ₗ[A] N) (Y : ModuleCat.{0} A) (i : ℕ)
    (h : Subsingleton (Ext.{0} M Y i)) : Subsingleton (Ext.{0} N Y i) :=
  sub_ext_zero fun x => by
    have hx : (Ext.mk₀ e.toModuleIso.hom).comp x (zero_add i) = 0 := h.elim _ _
    have h1 := congrArg (fun z => (Ext.mk₀ e.toModuleIso.inv).comp z (zero_add i)) hx
    rw [Ext.comp_zero, ← Ext.comp_assoc (Ext.mk₀ e.toModuleIso.inv) (Ext.mk₀ e.toModuleIso.hom) x
      (zero_add 0) (zero_add i) (by omega), Ext.mk₀_comp_mk₀, e.toModuleIso.inv_hom_id,
      Ext.mk₀_id_comp] at h1
    exact h1

private lemma ext_sub_equiv_right {A : Type} [Ring A]
    (X : ModuleCat.{0} A) {M N : ModuleCat.{0} A} (e : M ≃ₗ[A] N) (i : ℕ)
    (h : Subsingleton (Ext.{0} X M i)) : Subsingleton (Ext.{0} X N i) :=
  sub_ext_zero fun x => by
    have hx : x.comp (Ext.mk₀ e.toModuleIso.inv) (add_zero i) = 0 := h.elim _ _
    have h1 := congrArg (fun z => z.comp (Ext.mk₀ e.toModuleIso.hom) (add_zero i)) hx
    rw [Ext.zero_comp, Ext.comp_assoc x (Ext.mk₀ e.toModuleIso.inv) (Ext.mk₀ e.toModuleIso.hom)
      (add_zero i) (zero_add 0) (by omega), Ext.mk₀_comp_mk₀, e.toModuleIso.inv_hom_id,
      Ext.comp_mk₀_id] at h1
    exact h1

private lemma isSimple_quot_of_covBy {A : Type} [Ring A] {M : Type}
    [AddCommGroup M] [Module A M] {N₁ N₂ : Submodule A M} (hcov : N₁ ⋖ N₂) :
    IsSimpleModule A (↥N₂ ⧸ N₁.comap N₂.subtype) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨fun heq => hcov.ne (le_antisymm hcov.le fun x hx =>
    show (⟨x, hx⟩ : ↥N₂) ∈ N₁.comap N₂.subtype by rw [heq]; trivial), fun K hK => ?_⟩
  have hle1 : N₁ ≤ K.map N₂.subtype := fun x hx => ⟨⟨x, hcov.le hx⟩, hK.le hx, rfl⟩
  have hle2 : K.map N₂.subtype ≤ N₂ := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  rcases hcov.eq_or_eq hle1 hle2 with h | h
  · exfalso; refine hK.ne (le_antisymm hK.le fun ⟨x, hx⟩ hxK => ?_)
    exact show x ∈ N₁ by rw [← h]; exact ⟨⟨x, hx⟩, hxK, rfl⟩
  · ext ⟨x, hx⟩; simp only [Submodule.mem_top, iff_true]
    obtain ⟨⟨y, _⟩, hyK, hyx⟩ := show x ∈ K.map N₂.subtype by rw [h]; exact hx
    cases hyx; exact hyK

private lemma ext_sub_comp_left {A : Type} [Ring A]
    {M : Type} [AddCommGroup M] [Module A M] (Y : ModuleCat.{0} A) (i : ℕ)
    (hS : ∀ S : ModuleCat.{0} A, IsSimpleModule A S → Subsingleton (Ext.{0} S Y i))
    [IsNoetherian A M] [IsArtinian A M] :
    Subsingleton (Ext.{0} (ModuleCat.of A M) Y i) := by
  obtain ⟨s, hsbot, hstop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  have hstep : ∀ k (hk : k ≤ s.length),
      Subsingleton (Ext.{0} (ModuleCat.of A ↥(s ⟨k, Nat.lt_succ_of_le hk⟩)) Y i) := by
    intro k; induction k with
    | zero =>
      intro _
      have hz : IsZero (ModuleCat.of A ↥(s ⟨0, Nat.zero_lt_succ _⟩)) := by
        rw [ModuleCat.isZero_iff_subsingleton]; change Subsingleton ↥s.head; rw [hsbot]; infer_instance
      exact sub_ext_zero fun x => by
        rw [← Ext.mk₀_id_comp x, hz.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.zero_comp]
    | succ k ih =>
      intro hk
      have hcov := s.step ⟨k, hk⟩
      have h1 := ih (Nat.le_of_succ_le hk)
      have h3 := hS (ModuleCat.of A (↥(s ⟨k + 1, Nat.lt_succ_of_le hk⟩) ⧸
        (s ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).comap _)) (isSimple_quot_of_covBy hcov)
      exact sub_ext_zero fun e => by
        obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₂ (shortExact_le hcov.le) Y e (h1.elim _ _)
        have hz : e' = 0 := h3.elim e' 0
        rw [hz, Ext.comp_zero] at he'; exact he'.symm
  exact ext_sub_equiv_left ((LinearEquiv.ofEq _ _ hstop).trans Submodule.topEquiv) Y i
    (hstep s.length le_rfl)

private lemma ext_sub_comp_right {A : Type} [Ring A]
    (X : ModuleCat.{0} A) {M : Type} [AddCommGroup M] [Module A M] (i : ℕ)
    (hS : ∀ S : ModuleCat.{0} A, IsSimpleModule A S → Subsingleton (Ext.{0} X S i))
    [IsNoetherian A M] [IsArtinian A M] :
    Subsingleton (Ext.{0} X (ModuleCat.of A M) i) := by
  obtain ⟨s, hsbot, hstop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  have hstep : ∀ k (hk : k ≤ s.length),
      Subsingleton (Ext.{0} X (ModuleCat.of A ↥(s ⟨k, Nat.lt_succ_of_le hk⟩)) i) := by
    intro k; induction k with
    | zero =>
      intro _
      have hz : IsZero (ModuleCat.of A ↥(s ⟨0, Nat.zero_lt_succ _⟩)) := by
        rw [ModuleCat.isZero_iff_subsingleton]; change Subsingleton ↥s.head; rw [hsbot]; infer_instance
      exact sub_ext_zero fun x => by
        rw [← Ext.comp_mk₀_id x, hz.eq_zero_of_tgt (𝟙 _), Ext.mk₀_zero, Ext.comp_zero]
    | succ k ih =>
      intro hk
      have hcov := s.step ⟨k, hk⟩
      have h1 := ih (Nat.le_of_succ_le hk)
      have h3 := hS (ModuleCat.of A (↥(s ⟨k + 1, Nat.lt_succ_of_le hk⟩) ⧸
        (s ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).comap _)) (isSimple_quot_of_covBy hcov)
      exact sub_ext_zero fun e => by
        obtain ⟨e', he'⟩ := Ext.covariant_sequence_exact₂ X (shortExact_le hcov.le) e (h3.elim _ _)
        have hz : e' = 0 := h1.elim e' 0
        rw [hz, Ext.zero_comp] at he'; exact he'.symm
  exact ext_sub_equiv_right X ((LinearEquiv.ofEq _ _ hstop).trans Submodule.topEquiv) i
    (hstep s.length le_rfl)

private lemma mk₀_comp_homEquiv₀ {A : Type} [Ring A] {X Y Z : ModuleCat.{0} A}
    (f : X ⟶ Y) (ψ : Ext.{0} Y Z 0) :
    (Ext.mk₀ f).comp ψ (zero_add 0) = Ext.mk₀ (f ≫ Ext.homEquiv₀ ψ) := by
  rw [← Ext.mk₀_comp_mk₀]
  congr 1
  exact (Ext.homEquiv₀.symm_apply_apply ψ).symm

private lemma hasInjDimLE_iff_quot {A : Type} [Ring A] (Q : ModuleCat.{0} A) (n : ℕ) :
    HasInjectiveDimensionLE Q n ↔
      ∀ I : Ideal A, Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ I)) Q (n + 1)) := by
  induction n generalizing Q with
  | zero =>
    refine ⟨fun _ _ => HasInjectiveDimensionLT.subsingleton Q 1 1 le_rfl _, fun h => ?_⟩
    have hB : Module.Baer A Q := fun I g => by
      have hS := shortExact_sub I
      obtain ⟨ψ, hψ⟩ := Ext.contravariant_sequence_exact₁ hS Q (Ext.mk₀ (ModuleCat.ofHom g))
        (hn₁ := zero_add 1) ((h I).elim _ _)
      refine ⟨(Ext.homEquiv₀ ψ).hom, fun x hx => ?_⟩
      have heq : ModuleCat.ofHom I.subtype ≫ Ext.homEquiv₀ ψ = ModuleCat.ofHom g :=
        Ext.homEquiv₀.symm.injective (by
          simp only [Ext.homEquiv₀_symm_apply]
          rw [← mk₀_comp_homEquiv₀]; exact hψ)
      exact congrArg (fun f : ModuleCat.of A I ⟶ Q => f.hom ⟨x, hx⟩) heq
    have : Module.Injective A Q := Module.Baer.injective hB
    have : Injective Q := Module.injective_object_of_injective_module A Q
    exact injective_iff_hasInjectiveDimensionLT_one.mp this
  | succ n ih =>
    obtain ⟨E, _, f, _⟩ := EnoughInjectives.presentation Q
    have injf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
    let S := ModuleCat.shortComplexOfCompEqZero f.hom f.hom.range.mkQ
      (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (LinearMap.exact_iff.mpr (Submodule.ker_mkQ f.hom.range)) injf (Submodule.mkQ_surjective _)
    change HasInjectiveDimensionLT S.X₁ (n + 2) ↔ _
    rw [← hS.hasInjectiveDimensionLT_X₃_iff n inferInstance]
    change HasInjectiveDimensionLE S.X₃ n ↔ _
    rw [ih S.X₃]
    refine forall_congr' fun I => ⟨fun hC => sub_ext_zero fun x => ?_,
      fun hQ => sub_ext_zero fun x => ?_⟩
    · have hE := ext_sub_inj (ModuleCat.of A (A ⧸ I)) E (by omega : 1 ≤ n + 2)
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x (hE.elim _ _) (n₀ := n + 1) rfl
      rw [hC.elim y 0, Ext.zero_comp] at hy; exact hy.symm
    · obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS x rfl (hQ.elim _ _)
      have hE := ext_sub_inj (ModuleCat.of A (A ⧸ I)) E (by omega : 1 ≤ n + 1)
      rw [hE.elim y 0, Ext.zero_comp] at hy; exact hy.symm

private lemma ext_sub_finite_syzygy {A : Type} [Ring A] [IsNoetherianRing A]
    (n : ℕ) (K : ModuleCat.{0} A) [Module.Finite A K]
    (h : ∀ M : ModuleCat.{0} A, Module.Finite A M → Subsingleton (Ext.{0} K M (n + 1))) :
    ∀ Y : ModuleCat.{0} A, Subsingleton (Ext.{0} K Y (n + 1)) := by
  induction n generalizing K with
  | zero =>
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := K)
    let π : (s → A) →ₗ[A] K := Fintype.linearCombination A (fun x : s => (x : K))
    have hsurj : Function.Surjective π := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      convert hs; ext x; simp
    let K' := LinearMap.ker π
    have : Module.Finite A K' := inferInstance
    have hS : (ModuleCat.shortComplexOfCompEqZero K'.subtype π
        (by ext x; exact LinearMap.mem_ker.mp x.2)).ShortExact :=
      ModuleCat.shortComplex_shortExact _
        (LinearMap.exact_iff.mpr (Submodule.range_subtype K').symm)
        (Submodule.subtype_injective _) hsurj
    obtain ⟨r, hr⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of A K')
      (Ext.mk₀ (𝟙 _)) (hn₁ := zero_add 1) ((h _ inferInstance).elim _ _)
    have hret : ModuleCat.ofHom K'.subtype ≫ Ext.homEquiv₀ r = 𝟙 (ModuleCat.of A K') :=
      Ext.homEquiv₀.symm.injective (by
        simp only [Ext.homEquiv₀_symm_apply]
        rw [← mk₀_comp_homEquiv₀]; exact hr)
    intro Y; refine sub_ext_zero fun e => ?_
    have hF := ext_sub_proj (ModuleCat.of A (s → A)) Y le_rfl
    obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ hS Y e (hF.elim _ _) (n₀ := 0) (by omega)
    have hgf : (Ext.mk₀ (ModuleCat.ofHom K'.subtype)).comp
        (Ext.mk₀ (Ext.homEquiv₀ r ≫ Ext.homEquiv₀ f)) (zero_add 0) = f := by
      rw [Ext.mk₀_comp_mk₀, ← Category.assoc, hret, Category.id_comp,
        ← Ext.homEquiv₀_symm_apply, Equiv.symm_apply_apply]
    rw [← hf, ← hgf, ← Ext.comp_assoc hS.extClass (Ext.mk₀ (ModuleCat.ofHom K'.subtype))
      (Ext.mk₀ (Ext.homEquiv₀ r ≫ Ext.homEquiv₀ f)) (add_zero 1) (zero_add 0) (by omega),
      hS.extClass_comp, Ext.zero_comp]
  | succ n ih =>
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := K)
    let π : (s → A) →ₗ[A] K := Fintype.linearCombination A (fun x : s => (x : K))
    have hsurj : Function.Surjective π := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      convert hs; ext x; simp
    let K' := LinearMap.ker π
    have : Module.Finite A K' := inferInstance
    have hS : (ModuleCat.shortComplexOfCompEqZero K'.subtype π
        (by ext x; exact LinearMap.mem_ker.mp x.2)).ShortExact :=
      ModuleCat.shortComplex_shortExact _
        (LinearMap.exact_iff.mpr (Submodule.range_subtype K').symm)
        (Submodule.subtype_injective _) hsurj
    have hK' : ∀ M : ModuleCat.{0} A, Module.Finite A M →
        Subsingleton (Ext.{0} (ModuleCat.of A K') M (n + 1)) := fun M hM =>
      sub_ext_zero fun e => by
        obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS M e
          (hn₁ := by omega) ((h M hM).elim _ _)
        have hF := ext_sub_proj (ModuleCat.of A (s → A)) M (by omega : 1 ≤ n + 1)
        rw [hF.elim y 0, Ext.comp_zero] at hy; exact hy.symm
    have hK'all := ih (ModuleCat.of A K') hK'
    intro Y; refine sub_ext_zero fun e => ?_
    have hF := ext_sub_proj (ModuleCat.of A (s → A)) Y (by omega : 1 ≤ n + 2)
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS Y e (hF.elim _ _) (n₀ := n + 1) (by omega)
    rw [(hK'all Y).elim y 0, Ext.comp_zero] at hy; exact hy.symm

private lemma gldim_le_of_simple_inj {A : Type} [Ring A] [IsArtinianRing A] [IsNoetherianRing A]
    (n : ℕ) (h : ∀ S : ModuleCat.{0} A, IsSimpleModule A S → injectiveDimension S ≤ n) :
    OMA.S_arxiv_1801_05674_c2.leftGlobalDimension A ≤ n := by
  rw [leftGlobalDimension_le_iff_inj]
  have hSS : ∀ S S' : ModuleCat.{0} A, IsSimpleModule A S → IsSimpleModule A S' →
      Subsingleton (Ext.{0} S S' (n + 1)) := fun S S' _ hS' => by
    have : HasInjectiveDimensionLE S' n := (injectiveDimension_le_iff S' n).mp (h S' hS')
    exact HasInjectiveDimensionLT.subsingleton S' (n + 1) (n + 1) le_rfl S
  intro Q
  rw [injectiveDimension_le_iff, hasInjDimLE_iff_quot]
  intro I
  exact ext_sub_finite_syzygy n (ModuleCat.of A (A ⧸ I)) (fun M _ => by
    exact ext_sub_comp_right (ModuleCat.of A (A ⧸ I)) (n + 1)
      (fun S' hS' => ext_sub_comp_left S' (n + 1) (fun S hS => hSS S S' hS hS'))) Q

private lemma lift_idempotent {A : Type} [Ring A] (J : Ideal A) [J.IsTwoSided]
    (hJ : IsNilpotent J) (x : A) (hx : x * x - x ∈ J) :
    ∃ e : A, e * e = e ∧ e - x ∈ J := by
  have hstep : ∀ (m : ℕ) (hm : m ≠ 0) (a : A), a * a - a ∈ J ^ m →
      ∃ y : A, y * y - y ∈ J ^ (2 * m) ∧ y - a ∈ J ^ m := fun m hm a ha => by
    set d := a * a - a with hd
    have hda : d * a = a * d := by rw [hd]; noncomm_ring
    refine ⟨a + d - 2 * (a * d), ?_, ?_⟩
    · have h1 : (a + d - 2 * (a * d)) * (a + d - 2 * (a * d)) - (a + d - 2 * (a * d)) =
          (4 * a * a - 4 * a - 3) * (d * d) := by
        have h2 : a * d * a = a * a * d := by rw [mul_assoc, hda, ← mul_assoc]
        have h3 : d * (a * d) = a * (d * d) := by rw [← mul_assoc, hda, mul_assoc]
        have h4 : a * d * d = a * (d * d) := mul_assoc _ _ _
        have h5 : a * d * (a * d) = a * a * (d * d) := by
          calc a * d * (a * d) = a * (d * a) * d := by simp only [mul_assoc]
            _ = a * (a * d) * d := by rw [hda]
            _ = a * a * (d * d) := by simp only [mul_assoc]
        have h6 : d * d = a * a * d - a * d := by rw [hd]; noncomm_ring
        calc (a + d - 2 * (a * d)) * (a + d - 2 * (a * d)) - (a + d - 2 * (a * d))
            = d + (a * d + d * a - d) - 2 * (a * (a * d) + a * d * a - a * d)
                + (d * d - 2 * (d * (a * d)) - 2 * (a * d * d) + 4 * (a * d * (a * d))) := by
                  rw [hd]; noncomm_ring
          _ = -4 * (a * a * d - a * d) + (d * d - 4 * (a * (d * d)) + 4 * (a * a * (d * d))) := by
                rw [hda, h2, h3, h4, h5]; noncomm_ring
          _ = (4 * a * a - 4 * a - 3) * (d * d) := by rw [← h6]; noncomm_ring
      rw [h1, show 2 * m = m + m by omega, Submodule.pow_add]
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha ha)
      · exact hm
    · rw [show a + d - 2 * (a * d) - a = (1 - 2 * a) * d by noncomm_ring]
      exact Ideal.mul_mem_left _ _ ha
  obtain ⟨k, hk⟩ := hJ
  have hiter : ∀ t : ℕ, ∃ y : A, y * y - y ∈ J ^ (2 ^ t) ∧ y - x ∈ J := by
    intro t; induction t with
    | zero => exact ⟨x, by simpa [Submodule.pow_one] using hx, by simp⟩
    | succ t ih =>
      obtain ⟨y, hy, hyx⟩ := ih
      obtain ⟨z, hz, hzy⟩ := hstep (2 ^ t) (by positivity) y hy
      refine ⟨z, by rwa [pow_succ, mul_comm], ?_⟩
      have := J.add_mem (Ideal.pow_le_self (by positivity) hzy) hyx
      rwa [sub_add_sub_cancel] at this
  obtain ⟨e, he, hex⟩ := hiter k
  have hbot : J ^ (2 ^ k) = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_of_lt Nat.lt_two_pow_self)).trans hk.le)
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at he
  exact ⟨e, he, hex⟩

private lemma injDim_le_of_retract {A : Type} [Ring A]
    {M N : ModuleCat.{0} A} (i : M →ₗ[A] N) (r : N →ₗ[A] M) (hr : r.comp i = LinearMap.id) :
    injectiveDimension M ≤ injectiveDimension N := by
  refine le_of_forall_ge fun x hx => ?_
  induction x with
  | bot =>
    have hsub := ModuleCat.isZero_iff_subsingleton.mp ((injectiveDimension_eq_bot_iff N).mp (le_bot_iff.mp hx))
    have hsubM : Subsingleton M := ⟨fun a b => by
      have ha : r (i a) = a := congrFun (congrArg DFunLike.coe hr) a
      have hb : r (i b) = b := congrFun (congrArg DFunLike.coe hr) b
      rw [← ha, ← hb, hsub.elim (i a) (i b)]⟩
    exact ((injectiveDimension_eq_bot_iff M).mpr (ModuleCat.isZero_iff_subsingleton.mpr hsubM)).le
  | coe x =>
    induction x with
    | top => simp
    | coe n =>
      have hx' : injectiveDimension N ≤ (n : WithBot ℕ∞) := hx
      have hM : injectiveDimension M ≤ (n : WithBot ℕ∞) := by
        rw [injectiveDimension_le_iff]; unfold HasInjectiveDimensionLE; rw [hasInjectiveDimensionLT_iff]
        have : HasInjectiveDimensionLE N n := (injectiveDimension_le_iff N n).mp hx'
        intro k hk Y e
        have hcomp : e.comp (Ext.mk₀ (ModuleCat.ofHom i)) (add_zero k) = 0 :=
          (HasInjectiveDimensionLT.subsingleton N (n + 1) k hk Y).elim _ _
        have h1 := congrArg (fun z => z.comp (Ext.mk₀ (ModuleCat.ofHom r)) (add_zero k)) hcomp
        rw [Ext.zero_comp, Ext.comp_assoc e (Ext.mk₀ (ModuleCat.ofHom i)) (Ext.mk₀ (ModuleCat.ofHom r))
          (add_zero k) (zero_add 0) (by omega), Ext.mk₀_comp_mk₀] at h1
        have hid : ModuleCat.ofHom i ≫ ModuleCat.ofHom r = 𝟙 M := by
          ext m; exact congrFun (congrArg DFunLike.coe hr) m
        rwa [hid, Ext.comp_mk₀_id] at h1
      exact hM

private lemma isNilpotent_jacobson_of_artinian {A : Type} [Ring A] [IsArtinianRing A] :
    IsNilpotent (Ring.jacobson A) := by
  set J : Ideal A := Ring.jacobson A
  have : J.IsTwoSided := inferInstance
  obtain ⟨K, ⟨k, hk1, hk2⟩, hminK⟩ := IsArtinian.set_has_minimal (R := A) (M := A)
    {I : Submodule A A | ∃ n : ℕ, 1 ≤ n ∧ I = (J ^ n : Ideal A)} ⟨J ^ 1, 1, le_rfl, rfl⟩
  have hk_ne : k ≠ 0 := by omega
  have hpow_eq : J ^ (k + 1) = J ^ k := by
    have hle : J ^ (k + 1) ≤ J ^ k := by rw [Submodule.pow_succ]; exact Ideal.mul_le_left
    have hge : K ≤ J ^ (k + 1) := by
      by_contra hnot
      exact hminK (J ^ (k + 1)) ⟨k + 1, by omega, rfl⟩ (lt_of_le_of_ne (hk2 ▸ hle) fun heq =>
        hnot (hk2 ▸ heq.symm.le))
    exact le_antisymm hle (hk2 ▸ hge)
  have h2k : J ^ k * J ^ k = J ^ k := by
    have hstep : ∀ t : ℕ, J ^ (k + t) = J ^ k := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [← add_assoc, Submodule.pow_succ, ih, ← Submodule.pow_succ, hpow_eq]
    rw [← Submodule.pow_add J hk_ne, hstep k]
  use k
  change J ^ k = ⊥
  by_contra hne
  let bad : Set (Submodule A A) := {I | ∃ c ∈ J ^ k, ∃ x ∈ I, c * x ≠ 0}
  have hbad_ne : bad.Nonempty := by
    have : ∃ c ∈ J ^ k, c ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (le_bot_iff.mp fun c hc => hall c hc)
    obtain ⟨c, hc, hc0⟩ := this
    exact ⟨⊤, c, hc, 1, trivial, by simpa using hc0⟩
  obtain ⟨I, hIbad, hImin⟩ := IsArtinian.set_has_minimal bad hbad_ne
  obtain ⟨c, hc, x, hxI, hcx⟩ := hIbad
  let L : Ideal A :=
    { carrier := {z | ∃ a ∈ J ^ k, a * x = z}
      add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, (J ^ k).add_mem ha hb, add_mul a b x⟩
      zero_mem' := ⟨0, (J ^ k).zero_mem, zero_mul x⟩
      smul_mem' := by rintro r _ ⟨a, ha, rfl⟩; exact ⟨r * a, (J ^ k).mul_mem_left r ha, mul_assoc r a x⟩ }
  have hL_le : L ≤ I := by rintro _ ⟨a, _, rfl⟩; exact I.smul_mem a hxI
  have hL_bad : L ∈ bad := by
    have hc_in : c ∈ J ^ k * J ^ k := h2k.symm ▸ hc
    by_contra hnot
    have hnot' : ∀ a ∈ J ^ k, ∀ z ∈ L, a * z = 0 := fun a ha z hz => by
      by_contra hne0; exact hnot ⟨a, ha, z, hz, hne0⟩
    refine hcx (Submodule.mul_induction_on hc_in
      (fun a ha b hb => by rw [mul_assoc]; exact hnot' a ha (b * x) ⟨b, hb, rfl⟩)
      (fun u v hu hv => by rw [add_mul, hu, hv, add_zero]))
  have hLI : L = I := le_antisymm hL_le (by
    by_contra hnot; exact hImin L hL_bad (lt_of_le_of_ne hL_le fun heq => hnot (heq ▸ le_rfl)))
  have hxL : x ∈ L := hLI.symm ▸ hxI
  obtain ⟨a, ha, hax⟩ := hxL
  have haJ : a ∈ J := Ideal.pow_le_self hk_ne ha
  have hspan_top : Ideal.span ({1 - a} : Set A) = ⊤ := by
    by_contra hnt
    obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal _ hnt
    have haM : a ∈ M := (show Ring.jacobson A ≤ M by
      rw [Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le hMmax) haJ
    have h1M : (1 : A) ∈ M := by
      rw [show (1 : A) = (1 - a) + a by abel]
      exact M.add_mem (hleM (Ideal.subset_span rfl)) haM
    exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
  have h1mem : (1 : A) ∈ Ideal.span ({1 - a} : Set A) := by rw [hspan_top]; trivial
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1mem
  have hzero : x = 0 := by
    have : (1 - a) * x = 0 := by rw [sub_mul, one_mul, hax, sub_self]
    calc x = 1 * x := (one_mul x).symm
      _ = (b * (1 - a)) * x := by rw [hb]
      _ = b * ((1 - a) * x) := mul_assoc _ _ _
      _ = 0 := by rw [this, mul_zero]
  exact hcx (by rw [hzero, mul_zero])

private lemma injDim_le_rad_quot_of_not_inj {A : Type} [Ring A]
    [IsArtinianRing A] [IsNoetherianRing A]
    (S : ModuleCat.{0} A) [IsSimpleModule A S] (hni : ¬ Injective S) :
    let J := Ring.jacobson A
    let J2 : Submodule A ↥J := Submodule.comap (Submodule.subtype J) (J * J)
    injectiveDimension S ≤ injectiveDimension (ModuleCat.of A (↥J ⧸ J2)) := by
  intro J J2
  have hne : ¬ HasInjectiveDimensionLE S 0 := fun h =>
    hni (injective_iff_hasInjectiveDimensionLT_one.mpr h)
  rw [hasInjDimLE_iff_quot] at hne; push Not at hne
  obtain ⟨I, hI⟩ := hne
  have hexT : ∃ T : ModuleCat.{0} A, IsSimpleModule A T ∧ ¬ Subsingleton (Ext.{0} T S 1) := by
    by_contra hall; push Not at hall
    exact not_subsingleton_iff_nontrivial.mpr hI (ext_sub_comp_left S 1 hall)
  obtain ⟨T, hT, hExtT⟩ := hexT
  have : IsSimpleModule A T := hT
  have : Nontrivial T := IsSimpleModule.nontrivial A T
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  let σ : A →ₗ[A] T := LinearMap.toSpanSingleton A T v
  have hσ_surj : Function.Surjective σ := by
    rw [← LinearMap.range_eq_top]
    exact (eq_bot_or_eq_top (LinearMap.range σ)).resolve_left fun hb => by
      have : v ∈ LinearMap.range σ := ⟨1, one_smul A v⟩
      rw [hb, Submodule.mem_bot] at this; exact hv this
  let m : Ideal A := LinearMap.ker σ
  let em : (A ⧸ m) ≃ₗ[A] T := LinearMap.quotKerEquivOfSurjective σ hσ_surj
  have hmax : m.IsMaximal :=
    ⟨isSimpleModule_iff_isCoatom.mp ((LinearEquiv.isSimpleModule_iff em).mpr hT)⟩
  have hExt : ¬ Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ m)) S 1) :=
    fun h => hExtT (ext_sub_equiv_left em S 1 h)
  have hS := shortExact_sub m
  have hex : ∃ φ : m →ₗ[A] S, ¬ ∃ ψ : A →ₗ[A] S, ∀ x (hx : x ∈ m), ψ x = φ ⟨x, hx⟩ := by
    by_contra hall; push Not at hall; apply hExt; refine sub_ext_zero fun e => ?_
    obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ hS S e
      ((ext_sub_proj (ModuleCat.of A A) S le_rfl).elim _ _) (n₀ := 0) (by omega)
    obtain ⟨ψ, hψ⟩ := hall (Ext.homEquiv₀ f).hom
    have hcomp : ModuleCat.ofHom m.subtype ≫ ModuleCat.ofHom ψ = Ext.homEquiv₀ f := by
      ext ⟨x, hx⟩; exact hψ x hx
    rw [← hf, ← Ext.homEquiv₀.symm_apply_apply f, ← hcomp, Ext.homEquiv₀_symm_apply,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc hS.extClass (Ext.mk₀ (ModuleCat.ofHom m.subtype))
        (Ext.mk₀ (ModuleCat.ofHom ψ)) (add_zero 1) (zero_add 0) (by omega),
      hS.extClass_comp, Ext.zero_comp]
  obtain ⟨φ, hφ⟩ := hex
  have hJ_le_m : J ≤ m := by
    show Ring.jacobson A ≤ m; rw [Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le hmax
  have : IsSemisimpleRing (A ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)
  let q : A →+* A ⧸ J := Ideal.Quotient.mk J
  let mBar : Submodule (A ⧸ J) (A ⧸ J) := m.map q
  obtain ⟨T', hcompl⟩ := exists_isCompl mBar
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ :=
    Submodule.mem_sup.mp (show (1 : A ⧸ J) ∈ mBar ⊔ T' by rw [hcompl.sup_eq_top]; trivial)
  have hidemBar : u₁ * u₁ - u₁ = 0 := by
    have : u₁ * u₁ - u₁ ∈ mBar ⊓ T' := ⟨by
      rw [show u₁ * u₁ - u₁ = (u₁ - 1) • u₁ by simp [sub_mul]]; exact mBar.smul_mem _ hu₁, by
      have hu2 : u₂ = 1 - u₁ := eq_sub_of_add_eq' hu_sum
      rw [show u₁ * u₁ - u₁ = (-u₁) • u₂ by
        rw [hu2, smul_eq_mul, neg_mul, mul_sub, mul_one, neg_sub]]
      exact T'.smul_mem _ hu₂⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
  obtain ⟨x, hxm, hqx⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hu₁
  obtain ⟨e₁, he₁_idem, he₁_sub⟩ := lift_idempotent J isNilpotent_jacobson_of_artinian x
    (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hqx, hidemBar])
  have he₁_m : e₁ ∈ m := by
    rw [show e₁ = (e₁ - x) + x by abel]; exact m.add_mem (hJ_le_m he₁_sub) hxm
  have hqe₂ : q (1 - e₁) = u₂ := by
    have hqe₁ : q e₁ = u₁ := by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr he₁_sub
      rw [map_sub, sub_eq_zero] at this; exact this.trans hqx
    rw [map_sub, map_one, hqe₁]; exact (eq_sub_of_add_eq' hu_sum).symm
  have hJ_nz : ∃ j : J, φ ⟨j.1, hJ_le_m j.2⟩ ≠ 0 := by
    by_contra hz; push Not at hz; apply hφ
    refine ⟨LinearMap.toSpanSingleton A S (φ ⟨e₁, he₁_m⟩), fun y hy => ?_⟩
    have hye₂_J : y * (1 - e₁) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have : q (y * (1 - e₁)) ∈ mBar ⊓ T' := ⟨by
        rw [show y * (1 - e₁) = y - y * e₁ by simp [mul_sub], map_sub]
        exact mBar.sub_mem (Ideal.mem_map_of_mem q hy) (Ideal.mem_map_of_mem q (m.mul_mem_left y he₁_m)), by
        rw [map_mul, hqe₂]; exact T'.smul_mem (q y) hu₂⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
    have hsplit : (⟨y, hy⟩ : m) = y • ⟨e₁, he₁_m⟩ + ⟨y * (1 - e₁), hJ_le_m hye₂_J⟩ := by
      ext; simp [mul_sub]
    rw [hsplit, map_add, map_smul, hz ⟨y * (1 - e₁), hye₂_J⟩, add_zero]; rfl
  let φJ : ↥J →ₗ[A] S := φ.comp (Submodule.inclusion hJ_le_m)
  have hφJ_surj : Function.Surjective φJ := by
    rw [← LinearMap.range_eq_top]
    exact (eq_bot_or_eq_top (LinearMap.range φJ)).resolve_left fun hb => by
      obtain ⟨j, hj⟩ := hJ_nz
      have : φJ j ∈ LinearMap.range φJ := ⟨j, rfl⟩
      rw [hb, Submodule.mem_bot] at this; exact hj this
  have hJ_ann : ∀ a ∈ J, ∀ v : S, a • v = 0 := fun a ha v => by
    by_cases hv : v = 0
    · rw [hv, smul_zero]
    · let τ : A →ₗ[A] S := LinearMap.toSpanSingleton A S v
      have hτ : Function.Surjective τ := by
        rw [← LinearMap.range_eq_top]
        exact (eq_bot_or_eq_top (LinearMap.range τ)).resolve_left fun hb => by
          have : v ∈ LinearMap.range τ := ⟨1, one_smul A v⟩
          rw [hb, Submodule.mem_bot] at this; exact hv this
      have hkm : Ideal.IsMaximal (LinearMap.ker τ) :=
        ⟨isSimpleModule_iff_isCoatom.mp ((LinearEquiv.isSimpleModule_iff
          (LinearMap.quotKerEquivOfSurjective τ hτ)).mpr inferInstance)⟩
      have hJk : J ≤ LinearMap.ker τ := by
        show Ring.jacobson A ≤ _; rw [Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le hkm
      exact hJk ha
  have hJ2_ker : J2 ≤ LinearMap.ker φJ := fun ⟨x, hxJ⟩ hxJ2 => by
    change φJ ⟨x, hxJ⟩ = 0
    have hall : ∀ z ∈ J * J, ∃ hz : z ∈ J, φJ ⟨z, hz⟩ = 0 := fun z hz =>
      Submodule.mul_induction_on hz
        (fun a ha b hb => ⟨J.mul_mem_right b ha, by
          have : (⟨a * b, J.mul_mem_right b ha⟩ : ↥J) = a • ⟨b, hb⟩ := rfl
          rw [this, map_smul]; exact hJ_ann a ha _⟩)
        (fun u v ⟨huJ, hu0⟩ ⟨hvJ, hv0⟩ => ⟨J.add_mem huJ hvJ, by
          rw [show (⟨u + v, J.add_mem huJ hvJ⟩ : ↥J) = ⟨u, huJ⟩ + ⟨v, hvJ⟩ from rfl,
            map_add, hu0, hv0, add_zero]⟩)
    obtain ⟨_, h0⟩ := hall x hxJ2; exact h0
  let ψ : (↥J ⧸ J2) →ₗ[A] S := J2.liftQ φJ hJ2_ker
  have hψ_surj : Function.Surjective ψ := fun s => by
    obtain ⟨j, rfl⟩ := hφJ_surj s; exact ⟨Submodule.Quotient.mk j, rfl⟩
  let modQ : Module (A ⧸ J) (↥J ⧸ J2) :=
    { smul := fun r v => Quotient.liftOn' r (fun a => a • v) fun a b hab => by
        induction v using Submodule.Quotient.induction_on with
        | _ j =>
          rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          have hab' : a - b ∈ J := by
            have := J.neg_mem (QuotientAddGroup.leftRel_apply.mp hab)
            rwa [neg_add, neg_neg, ← sub_eq_add_neg] at this
          exact Ideal.mul_mem_mul hab' j.2
      one_smul := one_smul A
      mul_smul := fun r s v => Quotient.inductionOn₂' r s fun a b => mul_smul a b v
      smul_zero := fun r => Quotient.inductionOn' r fun a => smul_zero a
      smul_add := fun r u v => Quotient.inductionOn' r fun a => smul_add a u v
      add_smul := fun r s v => Quotient.inductionOn₂' r s fun a b => add_smul a b v
      zero_smul := zero_smul A }
  let Kbar : Submodule (A ⧸ J) (↥J ⧸ J2) :=
    { carrier := LinearMap.ker ψ, add_mem' := (LinearMap.ker ψ).add_mem,
      zero_mem' := (LinearMap.ker ψ).zero_mem,
      smul_mem' := fun r _ hv => Quotient.inductionOn' r fun a => (LinearMap.ker ψ).smul_mem a hv }
  obtain ⟨Cbar, hC⟩ := exists_isCompl Kbar
  let C : Submodule A (↥J ⧸ J2) :=
    { carrier := Cbar, add_mem' := Cbar.add_mem, zero_mem' := Cbar.zero_mem,
      smul_mem' := fun a _ hv => Cbar.smul_mem (q a) hv }
  let e : ↥C ≃ₗ[A] S := LinearEquiv.ofBijective (ψ.comp C.subtype) ⟨by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have hmem : u - v ∈ Kbar ⊓ Cbar :=
      ⟨by change ψ (u - v) = 0; rw [map_sub, sub_eq_zero]; exact huv, Cbar.sub_mem hu hv⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem; exact Subtype.ext hmem, by
    intro s; obtain ⟨v, rfl⟩ := hψ_surj s
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.mp (show v ∈ Kbar ⊔ Cbar by rw [hC.sup_eq_top]; trivial)
    refine ⟨⟨b, hb⟩, ?_⟩
    change ψ b = ψ v; rw [← hab, map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
  refine injDim_le_of_retract (C.subtype.comp e.symm.toLinearMap) ψ ?_
  ext s; exact e.apply_symm_apply s

private theorem main_proof :
    ∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A],
      OMA.S_arxiv_1801_05674_c2.IsArtinAlgebra R A →
      Ring.jacobson A ≠ ⊥ →
      OMA.S_arxiv_1801_05674_c2.leftGlobalDimension A < ⊤ →
        injectiveDimension (ModuleCat.of A (↥(Ring.jacobson A))) =
          OMA.S_arxiv_1801_05674_c2.leftGlobalDimension A := by
  intro R A _ _ _ hArt hJne hfin
  have := isArtinianRing_of_artin hArt
  have := isNoetherianRing_of_artin hArt
  have hnotss : ¬ IsSemisimpleRing A := fun hss =>
    hJne (IsArtinianRing.isSemisimpleRing_iff_jacobson.mp hss)
  have : Nontrivial A := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hJne (Subsingleton.elim _ _)
  set g := OMA.S_arxiv_1801_05674_c2.leftGlobalDimension A
  have hg_ge_one : (1 : WithBot ℕ∞) ≤ g := by
    by_contra hlt; push Not at hlt
    have hg0 : g ≤ ((0 : ℕ) : WithBot ℕ∞) := by
      cases hg : g with
      | bot => exact bot_le
      | coe x =>
        cases x with
        | top => rw [hg] at hlt; exact absurd hlt (not_lt.mpr (le_top : (1 : WithBot ℕ∞) ≤ ⊤))
        | coe n =>
          rw [hg] at hlt
          have hn : n < 1 := by exact_mod_cast hlt
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ hn))
    apply hnotss
    change IsSemisimpleModule A A
    rw [isSemisimpleModule_iff]
    refine ⟨fun I => ?_⟩
    have : Projective (ModuleCat.of A (A ⧸ I)) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr
        ((projectiveDimension_le_iff _ 0).mp ((iSup_le_iff.mp hg0) (ModuleCat.of A (A ⧸ I))))
    have : Epi (ModuleCat.ofHom I.mkQ) :=
      (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective I)
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 (ModuleCat.of A (A ⧸ I))) (ModuleCat.ofHom I.mkQ)
    have hsi : ∀ x, I.mkQ (s.hom (I.mkQ x)) = I.mkQ x := fun x =>
      congrArg (fun f : ModuleCat.of A (A ⧸ I) ⟶ ModuleCat.of A (A ⧸ I) => f.hom (I.mkQ x)) hs
    refine ⟨LinearMap.ker (LinearMap.id - s.hom.comp I.mkQ), IsCompl.symm ⟨?_, ?_⟩⟩
    · rw [disjoint_iff]; ext x; simp only [Submodule.mem_inf, Submodule.mem_bot,
        LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      refine ⟨fun ⟨hx1, hx2⟩ => ?_, fun hx => by subst hx; simp⟩
      have : I.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx2
      rw [this, map_zero, sub_zero] at hx1; exact hx1
    · rw [codisjoint_iff]; ext x; simp only [Submodule.mem_top, iff_true]
      refine Submodule.mem_sup.mpr ⟨s.hom (I.mkQ x), ?_, x - s.hom (I.mkQ x), ?_, add_sub_cancel _ _⟩
      · change s.hom (I.mkQ x) - s.hom (I.mkQ (s.hom (I.mkQ x))) = 0; rw [hsi, sub_self]
      · change x - s.hom (I.mkQ x) ∈ I
        rw [← Submodule.Quotient.mk_eq_zero]
        change I.mkQ (x - s.hom (I.mkQ x)) = 0
        rw [map_sub, hsi, sub_self]
  obtain ⟨d, hd, hd_pos⟩ : ∃ d : ℕ, g = (d : WithBot ℕ∞) ∧ 1 ≤ d := by
    cases h : g with
    | bot => rw [h] at hg_ge_one; exact absurd hg_ge_one (by decide)
    | coe x =>
      cases x with
      | top => rw [h] at hfin; exact absurd hfin (lt_irrefl _)
      | coe d =>
        exact ⟨d, rfl, by rw [h] at hg_ge_one; exact_mod_cast hg_ge_one⟩
  have hexS : ∃ S : ModuleCat.{0} A, IsSimpleModule A S ∧ injectiveDimension S = (d : WithBot ℕ∞) := by
    by_contra hall; push Not at hall
    have hle : g ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := gldim_le_of_simple_inj (d - 1) fun S hS => by
      have hlt : injectiveDimension S < (d : WithBot ℕ∞) :=
        lt_of_le_of_ne (hd ▸ injDim_le_gldim S) (hall S hS)
      cases hv : injectiveDimension S with
      | bot => exact bot_le
      | coe x =>
        cases x with
        | top => rw [hv] at hlt; exact absurd hlt (not_lt.mpr le_top)
        | coe k =>
          rw [hv] at hlt
          have hk : k < d := by exact_mod_cast hlt
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    rw [hd] at hle
    have hbad : d ≤ d - 1 := by exact_mod_cast hle
    omega
  obtain ⟨S, hS, hSdim⟩ := hexS
  have := hS
  have hni : ¬ Injective S := fun hinj => by
    have h0 : injectiveDimension S ≤ ((0 : ℕ) : WithBot ℕ∞) :=
      (injectiveDimension_le_iff S 0).mpr (injective_iff_hasInjectiveDimensionLT_one.mp hinj)
    rw [hSdim] at h0
    have hd0 : d ≤ 0 := by exact_mod_cast h0
    omega
  set J : Ideal A := Ring.jacobson A
  set J2 : Submodule A ↥J := Submodule.comap (Submodule.subtype J) (J * J)
  have hJ2_eq : injectiveDimension (ModuleCat.of A (↥J ⧸ J2)) = (d : WithBot ℕ∞) :=
    le_antisymm (hd ▸ injDim_le_gldim _) (hSdim ▸ injDim_le_rad_quot_of_not_inj S hni)
  have hge : (d : WithBot ℕ∞) ≤ injectiveDimension (ModuleCat.of A ↥J) := by
    by_contra hlt; push Not at hlt
    have hJlt : HasInjectiveDimensionLT (ModuleCat.of A ↥J) d := by
      rw [← injectiveDimension_lt_iff]; exact hlt
    have hJ2le : HasInjectiveDimensionLE (ModuleCat.of A ↥J2) d :=
      (injectiveDimension_le_iff _ d).mp (hd ▸ injDim_le_gldim _)
    have hQlt : HasInjectiveDimensionLT (ModuleCat.of A (↥J ⧸ J2)) d :=
      (hasInjectiveDimensionLT_iff _ d).mpr fun k hk X e => by
        have hSE := shortExact_sub J2
        have h2 : Subsingleton (Ext.{0} X (ModuleCat.of A ↥J2) (k + 1)) :=
          HasInjectiveDimensionLT.subsingleton _ (d + 1) (k + 1) (by omega) X
        obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ X hSE e (h2.elim _ _) (hn₁ := rfl)
        have h1 : Subsingleton (Ext.{0} X (ModuleCat.of A ↥J) k) :=
          HasInjectiveDimensionLT.subsingleton _ d k hk X
        rw [h1.elim y 0, Ext.zero_comp] at hy; exact hy.symm
    have : injectiveDimension (ModuleCat.of A (↥J ⧸ J2)) < (d : WithBot ℕ∞) :=
      injectiveDimension_lt_iff.mpr hQlt
    rw [hJ2_eq] at this; exact lt_irrefl _ this
  exact le_antisymm (injDim_le_gldim (ModuleCat.of A ↥J)) (by rw [hd]; exact hge)

end OMA.P_arxiv_1801_05674_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_05674_c2.main :=
  OMA.P_arxiv_1801_05674_c2.main_proof
