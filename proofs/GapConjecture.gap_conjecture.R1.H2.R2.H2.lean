import OMAReductions.R_GapConjecture_gap_conjecture_R1_H2_R2

/-!
Proof of step
`GapConjecture.gap_conjecture.R1.H2.R2.H2`:
a finitely generated group `G` with a virtually nilpotent quotient `G ⧸ N`
has `N` the normal closure of a finite set.
-/

namespace GapH2Proof

open Subgroup

/-- `Q` is good if every surjection from a finitely generated group onto `Q`
has a kernel that is the normal closure of a finite set. -/
def Good (Q : Type) [Group Q] : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → ∀ f : G →* Q, Function.Surjective f →
    f.ker.IsFinitelyNormallyGenerated

lemma map_normalClosure_le {G H : Type} [Group G] [Group H] (f : G →* H) (s : Set G) :
    (normalClosure s).map f ≤ normalClosure (f '' s) := by
  rw [Subgroup.map_le_iff_le_comap]
  apply normalClosure_le_normal
  intro x hx
  exact subset_normalClosure (Set.mem_image_of_mem f hx)

/-- Step 1: finite groups are good (Schreier). -/
lemma good_of_finite (Q : Type) [Group Q] [Finite Q] : Good Q := by
  intro G _ hG f _
  have := hG
  exact Subgroup.IsFinitelyNormallyGenerated.of_FG _

/-- Cyclic groups are good. -/
lemma good_of_zpowers (Q : Type) [Group Q] (q : Q) (hq : zpowers q = ⊤) : Good Q := by
  intro G _ hG f hf
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hG
  obtain ⟨g0, hg0⟩ := hf q
  have hk : ∀ g : G, ∃ k : ℤ, q ^ k = f g := fun g =>
    mem_zpowers_iff.mp (hq ▸ mem_top (f g))
  choose k hk using hk
  let R : Set G := insert (g0 ^ (orderOf q : ℤ)) ((fun s => (g0 ^ k s)⁻¹ * s) '' S)
  have hRker : R ⊆ f.ker := by
    rintro x (rfl | ⟨s, -, rfl⟩) <;> simp only [SetLike.mem_coe, MonoidHom.mem_ker]
    · rw [map_zpow, hg0, zpow_natCast, pow_orderOf_eq_one]
    · rw [map_mul, map_inv, map_zpow, hg0, hk, inv_mul_cancel]
  have hNle : normalClosure R ≤ f.ker := normalClosure_le_normal hRker
  refine ⟨R, (hSfin.image _).insert _, le_antisymm hNle ?_⟩
  let p := QuotientGroup.mk' (normalClosure R)
  have hall : (⊤ : Subgroup G) ≤ (zpowers (p g0)).comap p := by
    rw [← hS, closure_le]
    intro s hs
    show p s ∈ zpowers (p g0)
    rw [mem_zpowers_iff]
    refine ⟨k s, ?_⟩
    rw [← map_zpow]
    exact QuotientGroup.eq.mpr (subset_normalClosure (Or.inr ⟨s, hs, rfl⟩))
  intro g hg
  have hgz : p g ∈ zpowers (p g0) := hall (mem_top g)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hgz
  rw [← map_zpow] at hj
  have hjN : (g0 ^ j)⁻¹ * g ∈ normalClosure R := QuotientGroup.eq.mp hj
  have hqj : q ^ j = 1 := by
    have h1 := hNle hjN
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hg0, MonoidHom.mem_ker.mp hg,
      mul_one, inv_eq_one] at h1
    exact h1
  obtain ⟨c, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hqj
  have hpow : g0 ^ ((orderOf q : ℤ) * c) ∈ normalClosure R := by
    rw [zpow_mul]
    exact zpow_mem (subset_normalClosure (Set.mem_insert _ _)) c
  have : g = g0 ^ ((orderOf q : ℤ) * c) * ((g0 ^ ((orderOf q : ℤ) * c))⁻¹ * g) := by group
  rw [this]
  exact mul_mem hpow hjN

/-- Step 3: the extension lemma. -/
lemma good_of_ext (Q : Type) [Group Q] (A : Subgroup Q) [hAn : A.Normal] (hAfg : A.FG)
    (hA : Good A) (hQA : Good (Q ⧸ A)) : Good Q := by
  intro G _ hG f hf
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hG
  let π : G →* Q ⧸ A := (QuotientGroup.mk' A).comp f
  have hπ : Function.Surjective π := (QuotientGroup.mk'_surjective A).comp hf
  obtain ⟨X, hXfin, hX⟩ := hQA G hG π hπ
  have hXA : ∀ x ∈ X, f x ∈ A := by
    intro x hx
    have h1 : x ∈ π.ker := hX ▸ subset_normalClosure hx
    rw [MonoidHom.mem_ker] at h1
    exact (QuotientGroup.eq_one_iff (f x)).mp h1
  obtain ⟨U, hU⟩ := hAfg
  let T : Set G := Function.surjInv hf '' (U : Set Q)
  have hfT : f '' T = U := by
    rw [Set.image_image]
    simp [Function.surjInv_eq hf]
  have hTfin : T.Finite := (U.finite_toSet).image _
  let H := closure T
  have hHmap : H.map f = A := by rw [MonoidHom.map_closure, hfT, hU]
  have hlift : ∀ g : G, ∃ w : G, f g ∈ A → w ∈ H ∧ f w = f g := by
    intro g
    by_cases h : f g ∈ A
    · rw [← hHmap] at h
      obtain ⟨w, hw, he⟩ := h
      exact ⟨w, fun _ => ⟨hw, he⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose lift hlift using hlift
  have hTA : ∀ t ∈ T, f t ∈ A := by
    intro t ht
    have h1 : f t ∈ f '' T := Set.mem_image_of_mem f ht
    rw [hfT] at h1
    rw [← hU]
    exact subset_closure h1
  have hconjA : ∀ g t : G, t ∈ T → f (g * t * g⁻¹) ∈ A := by
    intro g t ht
    rw [map_mul, map_mul, map_inv]
    exact hAn.conj_mem _ (hTA t ht) _
  let S2 : Set G := S ∪ (fun x => x⁻¹) '' S
  let R1 : Set G := (fun p : G × G => p.1 * p.2 * p.1⁻¹ * (lift (p.1 * p.2 * p.1⁻¹))⁻¹) ''
    (S2 ×ˢ T)
  let R2 : Set G := (fun x => x * (lift x)⁻¹) '' X
  let R : Set G := R1 ∪ R2
  have hRfin : R.Finite :=
    ((((hSfin.union (hSfin.image _)).prod hTfin)).image _).union (hXfin.image _)
  have hrel : ∀ y : G, f y ∈ A → y * (lift y)⁻¹ ∈ f.ker := by
    intro y hy
    rw [MonoidHom.mem_ker, map_mul, map_inv, (hlift y hy).2, mul_inv_cancel]
  have hRker : R ⊆ f.ker := by
    rintro x (⟨⟨g, t⟩, ⟨-, ht⟩, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hrel _ (hconjA g t ht)
    · exact hrel _ (hXA x hx)
  let M := normalClosure R
  have hMker : M ≤ f.ker := normalClosure_le_normal hRker
  let J := H ⊔ M
  have hJ_of : ∀ y : G, f y ∈ A → y * (lift y)⁻¹ ∈ M → y ∈ J := by
    intro y hy hm
    have e : y = y * (lift y)⁻¹ * lift y := by group
    rw [e]
    exact mul_mem (mem_sup_right hm) (mem_sup_left (hlift y hy).1)
  have hstab : ∀ g ∈ S2, ∀ y ∈ J, g * y * g⁻¹ ∈ J := by
    intro g hg y hy
    have hle : J ≤ J.comap (MulAut.conj g).toMonoidHom := by
      apply sup_le
      · rw [closure_le]
        intro t ht
        simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply]
        exact hJ_of _ (hconjA g t ht) (subset_normalClosure (Or.inl ⟨(g, t), ⟨hg, ht⟩, rfl⟩))
      · intro m hm
        simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact mem_sup_right ((normalClosure_normal (s := R)).conj_mem m hm g)
    have h1 := hle hy
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h1
  have hJn : J.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hS, closure_le]
    intro s hs
    rw [SetLike.mem_coe, mem_normalizer_iff]
    intro h
    constructor
    · exact hstab s (Or.inl hs) h
    · intro h'
      have h1 := hstab s⁻¹ (Or.inr ⟨s, hs, rfl⟩) _ h'
      have e : s⁻¹ * (s * h * s⁻¹) * s⁻¹⁻¹ = h := by group
      rwa [e] at h1
  have hKJ : π.ker ≤ J := by
    rw [← hX]
    exact normalClosure_le_normal fun x hx =>
      hJ_of x (hXA x hx) (subset_normalClosure (Or.inr ⟨x, hx, rfl⟩))
  have hkerK : f.ker ≤ π.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  -- restriction of `f` to `H`, onto `A`
  have hHA : ∀ h : H, f h ∈ A := fun h => hHmap ▸ mem_map_of_mem f h.2
  let fH : H →* A := (f.comp H.subtype).codRestrict A hHA
  have hfH : Function.Surjective fH := by
    rintro ⟨a, ha⟩
    rw [← hHmap] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    exact ⟨⟨w, hw⟩, rfl⟩
  have hHfg : Group.FG H :=
    (Group.fg_iff_subgroup_fg H).mpr ((Subgroup.fg_iff H).mpr ⟨T, rfl, hTfin⟩)
  obtain ⟨Y0, hY0fin, hY0⟩ := hA H hHfg fH hfH
  let Y : Set G := H.subtype '' Y0
  refine ⟨R ∪ Y, hRfin.union (hY0fin.image _), le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    apply Set.union_subset hRker
    rintro _ ⟨y, hy, rfl⟩
    have h1 : y ∈ fH.ker := hY0 ▸ subset_normalClosure hy
    rw [MonoidHom.mem_ker] at h1
    have h2 := congrArg Subtype.val h1
    exact h2
  · intro g hg
    have hgJ : g ∈ J := hKJ (hkerK hg)
    obtain ⟨h, hh, m, hm, rfl⟩ := mem_sup_of_normal_right.mp hgJ
    have hfm : f m = 1 := hMker hm
    have hfh : f h = 1 := by
      have h1 := MonoidHom.mem_ker.mp hg
      rwa [map_mul, hfm, mul_one] at h1
    have h3 : (⟨h, hh⟩ : H) ∈ fH.ker := by
      rw [MonoidHom.mem_ker]
      exact Subtype.ext hfh
    rw [← hY0] at h3
    have h4 : h ∈ normalClosure Y :=
      map_normalClosure_le H.subtype Y0 (mem_map_of_mem H.subtype h3)
    exact mul_mem (normalClosure_mono Set.subset_union_right h4)
      (normalClosure_mono Set.subset_union_left hm)

/-- Step 2: finitely generated abelian groups are good. -/
lemma good_of_comm_aux (k : ℕ) : ∀ (Q : Type) [Group Q], (∀ a b : Q, a * b = b * a) →
    ∀ U : Finset Q, U.card ≤ k → closure (U : Set Q) = ⊤ → Good Q := by
  classical
  induction k with
  | zero =>
    intro Q _ _ U hU hcl
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hU0
    apply good_of_zpowers Q 1
    rw [eq_top_iff, ← hcl]
    simp
  | succ k ih =>
    intro Q _ hc U hU hcl
    rcases U.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · apply good_of_zpowers Q 1
      rw [eq_top_iff, ← hcl]
      simp
    let A := zpowers q
    have : A.Normal := ⟨fun n hn g => by rwa [hc g n, mul_inv_cancel_right]⟩
    have hAfg : A.FG := ⟨{q}, by simp [A, zpowers_eq_closure]⟩
    have hAgood : Good A := by
      apply good_of_zpowers A ⟨q, mem_zpowers q⟩
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ -
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hx
      exact mem_zpowers_iff.mpr ⟨j, Subtype.ext (by simp)⟩
    have hQA : Good (Q ⧸ A) := by
      refine ih (Q ⧸ A) ?_ ((U.erase q).image (QuotientGroup.mk' A)) ?_ ?_
      · intro a b
        induction a using QuotientGroup.induction_on
        induction b using QuotientGroup.induction_on
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hc]
      · exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hq]; omega)
      · rw [eq_top_iff]
        have htop : (⊤ : Subgroup (Q ⧸ A)) = (closure (U : Set Q)).map (QuotientGroup.mk' A) := by
          rw [hcl, map_top_of_surjective _ (QuotientGroup.mk'_surjective A)]
        rw [htop, MonoidHom.map_closure, closure_le]
        rintro _ ⟨u, hu, rfl⟩
        by_cases huq : u = q
        · subst huq
          have h1 : QuotientGroup.mk' A u = 1 := (QuotientGroup.eq_one_iff u).mpr (mem_zpowers u)
          rw [h1]
          exact Subgroup.one_mem _
        · apply Subgroup.subset_closure
          simp only [Finset.coe_image, Finset.coe_erase]
          exact Set.mem_image_of_mem _ ⟨hu, huq⟩
    exact good_of_ext Q A hAfg hAgood hQA

lemma good_of_comm (Q : Type) [Group Q] (hc : ∀ a b : Q, a * b = b * a) [hfg : Group.FG Q] :
    Good Q := by
  obtain ⟨U, hU⟩ := hfg.out
  exact good_of_comm_aux U.card Q hc U le_rfl hU

/-- Step 4: finitely generated nilpotent groups are good. -/
theorem good_of_nilpotent : ∀ (Q : Type) [Group Q] [Group.IsNilpotent Q], Group.FG Q → Good Q := by
  intro Q _ _
  refine Group.nilpotent_center_quotient_ind (P := fun Q _ _ => Group.FG Q → Good Q) Q ?_ ?_
  · intro Q _ _ _
    have : Finite Q := Finite.of_subsingleton
    exact good_of_finite Q
  · intro Q _ _ ih hfg
    have := hfg
    have hZ : Good (Q ⧸ center Q) := ih inferInstance
    obtain ⟨X, hXfin, hX⟩ :=
      hZ Q hfg (QuotientGroup.mk' (center Q)) (QuotientGroup.mk'_surjective _)
    rw [QuotientGroup.ker_mk'] at hX
    have hXc : X ⊆ center Q := hX ▸ subset_normalClosure
    have hcl : closure X = center Q := by
      apply le_antisymm ((closure_le _).mpr hXc)
      rw [← hX]
      have : (closure X).Normal := ⟨fun n hn g => by
        have h1 : n ∈ center Q := (closure_le _).mpr hXc hn
        rw [mem_center_iff] at h1
        rwa [h1 g, mul_inv_cancel_right]⟩
      exact normalClosure_le_normal subset_closure
    have hZfg' : (center Q).FG := (Subgroup.fg_iff _).mpr ⟨X, hcl, hXfin⟩
    have : Group.FG (center Q) := (Group.fg_iff_subgroup_fg _).mpr hZfg'
    have hZgood : Good (center Q) :=
      good_of_comm (center Q) fun a b => Subtype.ext (mem_center_iff.mp b.2 a)
    exact good_of_ext Q (center Q) hZfg' hZgood hZ

/-- Step 5: finitely generated virtually nilpotent groups are good. -/
theorem good_of_virtNil (Q : Type) [Group Q] [Group.FG Q] (h : Group.IsVirtuallyNilpotent Q) :
    Good Q := by
  obtain ⟨N, hN, hNfi⟩ := h
  have hCle : N.normalCore ≤ N := normalCore_le N
  have : Group.IsNilpotent N.normalCore :=
    Subgroup.isNilpotent_of_ker_le_center (Subgroup.inclusion hCle) (by
      rw [(MonoidHom.ker_eq_bot_iff _).mpr (Subgroup.inclusion_injective hCle)]
      exact bot_le)
  exact good_of_ext Q N.normalCore
    ((Group.fg_iff_subgroup_fg _).mp inferInstance)
    (good_of_nilpotent _ inferInstance) (good_of_finite _)

theorem H2_standalone : ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    ∀ (N : Subgroup G) [N.Normal], Group.IsVirtuallyNilpotent (G ⧸ N) →
      N.IsFinitelyNormallyGenerated := by
  intro G _ S hS hgen N _ hv
  have hG : Group.FG G := Group.fg_iff.mpr ⟨S, hgen, hS⟩
  have h := good_of_virtNil (G ⧸ N) hv G hG (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk'] at h

end GapH2Proof

theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R1_H2_R2.H2 := by
  unfold OMA.R_GapConjecture_gap_conjecture_R1_H2_R2.H2
  exact GapH2Proof.H2_standalone
