import OMAStatements.S_mo_308953_c2

open Set

theorem OMA.solution : type_of% @OMA.S_mo_308953_c2.main := by
  intro X inst A
  constructor
  · intro H x
    let S := A ∩ connectedComponent x
    let K := closure (stoneCechUnit '' S)
    have hK : IsClosed K := isClosed_closure
    apply isPreconnected_closed_iff.mpr
    rintro U V hU hV cover ⟨p, hp, pu⟩ ⟨q, hq, qv⟩
    by_contra sep
    have hd : Disjoint (K ∩ U) (K ∩ V) :=
      disjoint_left.mpr fun a ha hb => sep ⟨a, ha.1, ha.2, hb.2⟩
    obtain ⟨g, gu, gv, _⟩ := exists_continuous_zero_one_of_isClosed
      (hK.inter hU) (hK.inter hV) hd
    have mem : ∀ y ∈ S, stoneCechUnit y ∈ K :=
      fun y hy => subset_closure (mem_image_of_mem _ hy)
    have binary : ∀ y ∈ S, g (stoneCechUnit y) = 0 ∨ g (stoneCechUnit y) = 1 := by
      intro y hy
      rcases cover (mem y hy) with hu | hv
      · exact Or.inl (gu ⟨mem y hy, hu⟩)
      · exact Or.inr (gv ⟨mem y hy, hv⟩)
    have eq := H x (g ∘ stoneCechUnit) (g.continuous.comp continuous_stoneCechUnit) binary
    obtain ⟨a, ha⟩ := Set.Nonempty.of_closure ⟨p, hp⟩
    obtain ⟨b, hb, rfl⟩ := ha
    have const : K ⊆ {t | g t = g (stoneCechUnit b)} := by
      apply closure_minimal _ (isClosed_eq g.continuous continuous_const)
      rintro _ ⟨y, hy, rfl⟩
      exact eq y hy b hb
    have gp : g p = 0 := gu ⟨hp, pu⟩
    have gq : g q = 1 := gv ⟨hq, qv⟩
    exact zero_ne_one (gp.symm.trans ((const hp).trans ((const hq).symm.trans gq)))
  · intro H x f hf binary y hy z hz
    let g : X → Icc (0 : ℝ) 1 := fun t =>
      ⟨max 0 (min (f t) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hg : Continuous g := (continuous_const.max (hf.min continuous_const)).subtype_mk _
    let F : StoneCech X → ℝ := fun t => (stoneCechExtend hg t).val
    have hF : Continuous F := continuous_subtype_val.comp (continuous_stoneCechExtend hg)
    let S := A ∩ connectedComponent x
    have ext : ∀ t ∈ S, F (stoneCechUnit t) = f t := by
      intro t ht
      unfold F
      rw [stoneCechExtend_stoneCechUnit]
      rcases binary t ht with h | h <;> simp [g, h]
    let U := {t | F t = 0}
    let V := {t | F t = 1}
    have hu : IsClosed U := isClosed_eq hF continuous_const
    have hv : IsClosed V := isClosed_eq hF continuous_const
    have cover : closure (stoneCechUnit '' S) ⊆ U ∪ V := by
      apply closure_minimal _ (hu.union hv)
      rintro _ ⟨t, ht, rfl⟩
      change F (stoneCechUnit t) = 0 ∨ F (stoneCechUnit t) = 1
      rw [ext t ht]
      exact binary t ht
    have excl : ∀ a ∈ S, ∀ b ∈ S, f a = 0 → f b = 1 → False := by
      intro a ha b hb ea eb
      obtain ⟨t, _, (e0 : F t = 0), (e1 : F t = 1)⟩ :=
        isPreconnected_closed_iff.mp (H x) U V hu hv cover
          ⟨_, subset_closure (mem_image_of_mem _ ha), (ext a ha).trans ea⟩
          ⟨_, subset_closure (mem_image_of_mem _ hb), (ext b hb).trans eb⟩
      exact zero_ne_one (e0.symm.trans e1)
    rcases binary y hy with ey | ey <;> rcases binary z hz with ez | ez
    · exact ey.trans ez.symm
    · exact (excl y hy z hz ey ez).elim
    · exact (excl z hz y hy ez ey).elim
    · exact ey.trans ez.symm
