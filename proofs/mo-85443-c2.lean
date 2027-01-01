import OMAStatements.S_mo_85443_c2
open OMA.S_mo_85443_c2
namespace Binary85443
variable {E R T : Type}

private theorem one : ∀ a : F, a ≠ 0 → a = 1 := by decide

private theorem transfer (A : Chains E →ₗ[F] (R → F))
    (B : Chains E →ₗ[F] (T → F)) (h : ∀ S, Indep A S ↔ Indep B S)
    (x : Chains E)
    (ih : ∀ y : Chains E, y.support.card < x.support.card → (A y = 0 ↔ B y = 0))
    (hx : A x = 0) : B x = 0 := by
  classical
  by_cases hz : x = 0
  · simp [hz]
  have hn : ¬ Indep B (↑x.support) := fun hb =>
    hz ((h _).mpr hb x (by exact Set.Subset.rfl) hx)
  unfold Indep at hn
  push Not at hn
  obtain ⟨y, hs, hy, hne⟩ := hn
  have sub : y.support ⊆ x.support := fun _ hi => hs hi
  have eq : ∀ i ∈ y.support, x i = y i := fun i hi =>
    (one _ (Finsupp.mem_support_iff.mp (sub hi))).trans
      (one _ (Finsupp.mem_support_iff.mp hi)).symm
  by_cases he : y.support = x.support
  · have ex : x = y := by
      ext i
      by_cases hi : i ∈ y.support
      · exact eq i hi
      · have hj : i ∉ x.support := he ▸ hi
        simp only [Finsupp.mem_support_iff, not_not] at hi hj
        exact hj.trans hi.symm
    exact ex.symm ▸ hy
  have ay := (ih y (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, he⟩))).mpr hy
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have lt : (x - y).support ⊂ x.support := by
    constructor
    · intro j hj
      by_contra hj'
      have hj'' : j ∉ y.support := fun h' => hj' (sub h')
      simp only [Finsupp.mem_support_iff, not_not] at hj' hj''
      exact Finsupp.mem_support_iff.mp hj (by simp [hj', hj''])
    · intro hc
      exact Finsupp.mem_support_iff.mp (hc (sub hi)) (by simp [eq i hi])
  have hb := (ih _ (Finset.card_lt_card lt)).mp (by rw [map_sub, hx, ay, sub_zero])
  rwa [map_sub, hy, sub_zero] at hb

private theorem kernels (A : Chains E →ₗ[F] (R → F))
    (B : Chains E →ₗ[F] (T → F)) (h : ∀ S, Indep A S ↔ Indep B S)
    (x : Chains E) : A x = 0 ↔ B x = 0 := by
  induction x using (measure (fun z : Chains E => z.support.card)).wf.induction with
  | h x ih =>
    exact ⟨transfer A B h x ih, transfer B A (fun S => (h S).symm) x
      (fun y lt => (ih y lt).symm)⟩

theorem factor (A : Chains E →ₗ[F] (R → F))
    (B : Chains E →ₗ[F] (T → F)) (h : ∀ S, Indep A S ↔ Indep B S) :
    ∃ L : (R → F) →ₗ[F] (T → F), (∀ x, L (A x) = B x) ∧
      ∀ x, B x = 0 → A x = 0 := by
  have sur : Function.Surjective A.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  obtain ⟨L, hl⟩ := (B.comp g).exists_extend
  refine ⟨L, ?_, fun x => (kernels A B h x).mpr⟩
  intro x
  have ha : A (g (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x))
  have he : L (A x) = B (g (A.rangeRestrict x)) :=
    LinearMap.congr_fun hl (A.rangeRestrict x)
  rw [he, ← sub_eq_zero, ← map_sub, ← kernels A B h, map_sub, ha, sub_self]

theorem unitEntry {I : Type} (a b : E → I) (e : E) (k : I) :
    incidence a b (Finsupp.single e 1) k ≠ 0 ↔ k = a e ∨ k = b e := by
  classical
  simp [incidence]
  tauto

end Binary85443
open Binary85443

theorem OMA.solution : type_of% @OMA.S_mo_85443_c2.main := by
  classical
  intro V K _ _ d
  constructor
  · rintro ⟨I, a, b, hab, h⟩
    obtain ⟨L, hl, hk⟩ := factor _ _ h
    refine ⟨I, fun i => (LinearMap.proj i).comp L, ?_, ?_⟩
    · intro x hx
      apply hk
      rw [← hl]
      exact funext hx
    · intro e
      refine ⟨a e, b e, hab e, fun k => ?_⟩
      change L (boundary K d (Finsupp.single e 1)) k ≠ 0 ↔ _
      rw [hl, unitEntry]
  · rintro ⟨I, c, sep, hc⟩
    choose a b hab ent using hc
    refine ⟨I, a, b, hab, ?_⟩
    have he : (LinearMap.pi c).comp (boundary K d) = incidence a b := by
      apply Finsupp.lhom_ext
      intro e r
      by_cases hr : r = 0
      · simp [hr]
      rw [one r hr]
      funext k
      change c k (boundary K d (Finsupp.single e 1)) = _
      have h := (ent e k).trans (unitEntry a b e k).symm
      by_cases hz : incidence a b (Finsupp.single e 1) k = 0
      · exact (not_ne_iff.mp (fun hn => h.mp hn hz)).trans hz.symm
      exact (one _ (h.mpr hz)).trans (one _ hz).symm
    intro S
    rw [← he]
    constructor
    · intro hi x hs hx
      exact hi x hs (sep x (fun i => congrFun hx i))
    · intro hi x hs hx
      exact hi x hs (by rw [LinearMap.comp_apply, hx, map_zero])
