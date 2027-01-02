import OMAStatements.S_mo_91971_c2
open MeasureTheory OMA.S_mo_91971_c2
open scoped unitInterval

namespace ChainEstimate
variable {X : Type} [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)]

def B (f : X → ℂ) := Measurable f ∧ ∀ x, ‖f x‖ ≤ 1

lemma cs {f g : X → ℂ} (hf : B f) (hg : B g) :
    (∫ x, ‖f x‖ * ‖g x‖) ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2) * (∫ x, ‖g x‖ ^ 2) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (MemLp.of_bound hf.1.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf.2))
    (MemLp.of_bound hg.1.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg.2))
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  have t := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at t

noncomputable def E (f : Kernel) := ∫ p, ‖f p‖ ^ 2

lemma bounds {f : Kernel} (hf : B f) :
    meanMod f ^ 2 ≤ E f ∧ E f ≤ meanMod f ∧ meanMod f ≤ 1 := by
  have hi : Integrable f := (MemLp.of_bound (p := 1) hf.1.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hf.2)).integrable le_rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [meanMod, E] using cs hf (g := fun _ => 1) ⟨measurable_const, by simp⟩
  · apply integral_mono_of_nonneg (by filter_upwards with p; positivity) hi.norm
    filter_upwards with p
    exact pow_le_of_le_one (norm_nonneg _) (hf.2 p) (by decide)
  · simpa [meanMod] using integral_mono hi.norm (integrable_const (1 : ℝ)) hf.2

lemma closed {f g : Kernel} (hf : B f) (hg : B g) : B (compose f g) := by
  have mf := hf.1
  have mg := hg.1
  constructor
  · have m : Measurable (fun q : (I × I) × I => f (q.1.1,q.2) * g (q.2,q.1.2)) := by
      exact (mf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (mg.comp (measurable_snd.prodMk measurable_fst.snd))
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  · intro p
    unfold compose
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_one₀ (hf.2 _) (norm_nonneg _) (hg.2 _)

lemma sqInt {f : Kernel} (hf : B f) :
    Integrable (fun p => ‖f p‖ ^ 2) ((volume : Measure I).prod volume) := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (hf.1.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) (hf.2 _)

lemma step {f g : Kernel} (hf : B f) (hg : B g) :
    E (compose f g) ≤ E f * E g := by
  let a := fun x : I => ∫ z : I, ‖f (x,z)‖ ^ 2
  let b := fun y : I => ∫ z : I, ‖g (z,y)‖ ^ 2
  calc
    _ ≤ ∫ p : I × I, a p.1 * b p.2 := by
      apply integral_mono (sqInt (closed hf hg))
        ((sqInt hf).integral_prod_left.mul_prod (sqInt hg).integral_prod_right)
      intro p
      have t := norm_integral_le_integral_norm (μ := volume)
        (fun z : I => f (p.1,z) * g (z,p.2))
      simp only [norm_mul] at t
      exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
        (cs (f := fun z : I => f (p.1,z)) (g := fun z => g (z,p.2))
          ⟨hf.1.comp (measurable_const.prodMk measurable_id), fun _ => hf.2 _⟩
          ⟨hg.1.comp (measurable_id.prodMk measurable_const), fun _ => hg.2 _⟩)
    _ = _ := by
      exact (integral_prod_mul (μ := volume) (ν := volume) a b).trans
        (congrArg₂ (· * ·) (integral_prod _ (sqInt hf)).symm
          (integral_prod_symm _ (sqInt hg)).symm)

lemma chain (f : Kernel) (fs : List Kernel) (hf : B f) (hs : ∀ g ∈ fs, Good g) :
    B (fs.foldl compose f) ∧ E (fs.foldl compose f) ≤ E f * (fs.map E).prod := by
  induction fs generalizing f with
  | nil => simpa using hf
  | cons g gs ih =>
    have h := hs g (by simp)
    have hg : B g := ⟨h.1, fun p => (h.2 p).le⟩
    obtain ⟨hb, he⟩ := ih _ (closed hf hg) (fun k hk => hs k (by simp [hk]))
    refine ⟨hb, he.trans ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right (step hf hg)
    apply List.prod_nonneg
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    unfold E
    positivity
end ChainEstimate

open ChainEstimate
theorem OMA.solution : type_of% @OMA.S_mo_91971_c2.main := by
  refine ⟨E, fun f hf => bounds ⟨hf.1, fun p => (hf.2 p).le⟩, ?_⟩
  intro f fs hf hs
  obtain ⟨hb, he⟩ := chain f fs ⟨hf.1, fun p => (hf.2 p).le⟩ hs
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (bounds hb).1, he⟩
