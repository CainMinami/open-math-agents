import OMAStatements.S_mo_347840_c2

theorem OMA.solution : type_of% @OMA.S_mo_347840_c2.main := by
  constructor
  · refine ⟨⟨Prod.fst, continuous_fst⟩, isQuotientMap_fst, ?_⟩
    intro hinj
    have h : ((0, 0) : ℝ × ℝ) = (0, 1) := hinj rfl
    exact zero_ne_one (congrArg Prod.snd h : (0 : ℝ) = 1)
  intro A B _ _ _ _ _ _ f hf X _ _ _ K hK
  -- Restrict K to the closed condition of constancy on fibers.
  let F : Set C(A, X) := {u | ∀ a b : A, f a = f b → u a = u b}
  have hF : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const a) (continuous_eval_const b)
  let S := K ∩ F
  have : CompactSpace S := isCompact_iff_compactSpace.mp (hK.inter_right hF)
  choose s hs using hf.surjective
  have he (u : S) (a : A) : u.val (s (f a)) = u.val a :=
    u.property.2 _ _ (hs (f a))
  let d : S → C(B, X) := fun u => ⟨fun b => u.val (s b), by
    rw [hf.continuous_iff]
    exact u.val.continuous.congr (fun a => (he u a).symm)⟩
  -- The compact parameter space S lets evaluation descend jointly along f.
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply hf.continuous_lift_prod_right
    have hc : Continuous fun p : S × A => p.1.val p.2 :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact hc.congr fun p => (he p.1 p.2).symm
  have hr : (fun g : C(B, X) => g.comp f) ⁻¹' K = Set.range d := by
    ext g
    constructor
    · intro hg
      refine ⟨⟨g.comp f, hg, fun a b hab => congrArg g hab⟩, ?_⟩
      exact ContinuousMap.ext fun b => congrArg g (hs b)
    · rintro ⟨u, rfl⟩
      change (d u).comp f ∈ K
      rw [show (d u).comp f = u.val from ContinuousMap.ext (he u)]
      exact u.property.1
  rw [hr]
  exact isCompact_range hd
