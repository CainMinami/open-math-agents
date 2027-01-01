import OMAStatements.S_mo_354645_c2

open OMA.S_mo_354645_c2 SchwartzMap MeasureTheory

private theorem extendValues {ι : Type} (t : ι → Plane) (w : ι → ℂ)
    (p : Seminorm ℂ Plane) (hp : Continuous p)
    (bound : ∀ c, ‖Finsupp.linearCombination ℂ w c‖ ≤ p (Finsupp.linearCombination ℂ t c)) :
    ∃ K : Kernel, (∀ Φ, ‖K Φ‖ ≤ p Φ) ∧ ∀ i, K (t i) = w i := by
  let _ : PolynormableSpace ℂ Plane :=
    (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ).toPolynormableSpace
  let L := Finsupp.linearCombination ℂ t
  let W := Finsupp.linearCombination ℂ w
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have lift (x : L.range) : L (s x) = x := by
    exact congrArg Subtype.val (DFunLike.congr_fun hs x)
  have hb (x : L.range) : ‖(W.comp s) x‖ ≤ p (x : Plane) := by
    change ‖W (s x)‖ ≤ p (x : Plane)
    exact (bound (s x)).trans_eq (congrArg p (lift x))
  obtain ⟨F, hF, hnorm⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm L.range (W.comp s) hp hb
  have hw (c : ι →₀ ℂ) : F (L c) = W c := by
    let x := L.rangeRestrict c
    change F (x : Plane) = W c
    rw [hF]
    change W (s x) = W c
    have h : ‖W (s x - c)‖ ≤ p (L (s x - c)) := bound _
    rw [map_sub, map_sub, lift, show (x : Plane) = L c from rfl, sub_self, map_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ _ _ _ F, hnorm, fun i => ?_⟩
  change F (t i) = w i
  simpa only [L, W, Finsupp.linearCombination_single, one_smul] using
    hw (Finsupp.single i 1)

theorem OMA.solution : type_of% @OMA.S_mo_354645_c2.main := by
  intro T hT DA DB A B ha hb hab hadj KA KB hA hB p hp
  dsimp only
  choose a ha' using hadj
  let b : Test → H := fun f => B ⟨embed f, hb f⟩
  have sec : Sections T KA KB a b :=
    ⟨fun g h => (hA g h).trans (ha' g _), hB⟩
  have dense : DenseRange embed :=
    SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume) (by simp)
  have uniq (u v : Test → H) (h : Sections T KA KB u v) : u = a ∧ v = b := by
    constructor
    · funext g
      apply ext_inner_right ℂ
      have e : (fun z : H => inner ℂ (u g) z) = (fun z : H => inner ℂ (a g) z) :=
        dense.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
          (funext fun f => (h.1 g f).symm.trans (sec.1 g f))
      exact congrFun e
    · funext f
      apply ext_inner_left ℂ
      have e : (fun z : H => inner ℂ z (v f)) = (fun z : H => inner ℂ z (b f)) :=
        dense.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
          (funext fun g => (h.2 g f).symm.trans (sec.2 g f))
      exact congrFun e
  constructor
  · constructor
    · rintro ⟨u, v, huv, he⟩
      obtain ⟨hu, hv⟩ := uniq u v huv
      subst u v
      obtain ⟨K, hk, heq⟩ := extendValues (fun i : Test × Test => T i.1 i.2)
        (fun i => inner ℂ (a i.1) (b i.2)) p hp he
      exact ⟨K, hk, fun g f => (heq (g,f)).trans (ha' g ⟨_, hab f⟩).symm⟩
    · rintro ⟨K, hk, heq⟩
      refine ⟨a, b, sec, fun c => ?_⟩
      have he (g f : Test) : K (T g f) = inner ℂ (a g) (b f) :=
        (heq g f).trans (ha' g ⟨_, hab f⟩)
      have h := hk (Finsupp.linearCombination ℂ (fun i : Test × Test => T i.1 i.2) c)
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, he] using h
  · intro K hK u v huv g f Φ hΦ
    obtain ⟨hu, hv⟩ := uniq u v huv
    have eq : Φ = T g f := by
      ext ⟨x,y⟩
      exact (hΦ x y).trans (hT g f x y).symm
    rw [eq, hK, hu, hv]
    exact ha' g ⟨_, hab f⟩
