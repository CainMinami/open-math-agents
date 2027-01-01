import OMAStatements.S_mo_380574_c2

open Topology unitInterval
namespace OMA.S_mo_380574_c2
noncomputable section

variable {G : Type}

def scale (t : I) (a : ℝ) := min ((2 - (t : ℝ)) * a) 1

lemma scale_mono (t : I) : Monotone (scale t) := by
  intro a b h
  exact min_le_min (mul_le_mul_of_nonneg_left h (by linarith [t.property.2])) le_rfl

lemma scale_full (t : I) : scale t 1 = 1 := by
  apply min_eq_right
  linarith [t.property.2]

def deform (t : I) (x : Rep G) : Rep G where
  c i := scale t (x.c i)
  start := by simp [x.start, scale]
  mono := (scale_mono t).comp x.mono
  bound _ := min_le_right _ _
  full := by
    obtain ⟨i, hi⟩ := x.full
    exact ⟨i, by rw [hi, scale_full]⟩
  label := x.label

lemma active (t : I) (x : Rep G) (i : ℕ)
    (h : (deform t x).c i < (deform t x).c (i+1)) : x.c i < x.c (i+1) :=
  lt_of_not_ge fun he => (not_le_of_gt h) (scale_mono t he)

section
variable [TopologicalSpace G]

lemma coord (i : ℕ) : Continuous (fun x : Rep G => x.c i) := by
  apply continuous_def.mpr
  intro u hu
  exact TopologicalSpace.GenerateOpen.basic (g := generators G) _
    (Or.inl ⟨i, u, hu, rfl⟩)

lemma deform_cont : Continuous (fun p : I × Rep G => deform p.1 p.2) := by
  have hc (i : ℕ) : Continuous (fun p : I × Rep G => (deform p.1 p.2).c i) := by
    change Continuous (fun p : I × Rep G => min ((2 - (p.1 : ℝ)) * p.2.c i) 1)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((coord i).comp continuous_snd)).min continuous_const
  apply continuous_generateFrom_iff.mpr
  rintro s (⟨i, u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩)
  · exact hu.preimage (hc i)
  · have ho : IsOpen {x : Rep G | x.c i < x.c (i+1) ∧ x.label i ∈ u} :=
      TopologicalSpace.GenerateOpen.basic (g := generators G) _ (Or.inr ⟨i, u, hu, rfl⟩)
    have eq : (fun p : I × Rep G => deform p.1 p.2) ⁻¹'
        {x | x.c i < x.c (i+1) ∧ x.label i ∈ u} =
        {p : I × Rep G | (deform p.1 p.2).c i < (deform p.1 p.2).c (i+1)} ∩
        Prod.snd ⁻¹' {x : Rep G | x.c i < x.c (i+1) ∧ x.label i ∈ u} := by
      ext p
      exact ⟨fun h => ⟨h.1, active _ _ _ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [eq]
    exact (isOpen_lt (hc i) (hc (i+1))).inter (ho.preimage continuous_snd)
end

variable [Group G]

def move (a b : Bool) (t : I) : Base G a → Base G b :=
  Quot.lift (fun x => project b (deform t x)) (by
    intro x y h
    obtain ⟨he, g, hg⟩ := h
    apply Quot.sound
    refine ⟨?_, g, fun i hi => hg i (active t x i hi)⟩
    funext i
    change scale t (x.c i) = scale t (y.c i)
    rw [he])

def forgetStages : Base G true → Base G false :=
  Quot.lift (project false) (fun _ _ h => Quot.sound h)

lemma project_surj (b : Bool) : Function.Surjective (project (G := G) b) :=
  Quot.mk_surjective

variable [TopologicalSpace G]

lemma coarse_q : IsQuotientMap (project (G := G) false) :=
  ⟨⟨rfl⟩, project_surj false⟩

lemma stages_q : IsQuotientMap (fromStages (G := G)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := project_surj true y
  obtain ⟨n, hn⟩ := x.full
  exact ⟨⟨n, x, hn⟩, rfl⟩

lemma stage_cont (n : ℕ) : Continuous (fun x : Stage G n => project true x.val) :=
  (stages_q (G := G)).continuous.comp (continuous_sigmaMk (i := n))

lemma forget_cont : Continuous (forgetStages (G := G)) := by
  apply stages_q.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro n
  exact coarse_q.continuous.comp (continuous_subtype_val (p := fun x : Rep G => x.c n = 1))

lemma truncate_cont : Continuous (move (G := G) false true 0) := by
  apply coarse_q.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n, hn⟩ := x.full
  let U := {y : Rep G | 1 < 2 * y.c n}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_const.mul (coord n))
  have hx : x ∈ U := by change 1 < 2 * x.c n; rw [hn]; norm_num
  refine ContinuousOn.continuousAt (s := U) ?_ (ho.mem_nhds hx)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h (y : U) : (deform 0 y.val).c n = 1 := by
    change min ((2 - ((0 : I) : ℝ)) * y.val.c n) 1 = 1
    apply min_eq_right
    simpa using (show 1 < 2 * y.val.c n from y.property).le
  have hd : Continuous (fun y : U => deform 0 y.val) :=
    deform_cont.comp (continuous_const.prodMk continuous_subtype_val)
  exact (stage_cont n).comp (hd.subtype_mk h)

lemma move_cont (b : Bool) :
    Continuous (fun p : I × Base G b => move b b p.1 p.2) := by
  cases b
  · apply coarse_q.continuous_lift_prod_right
    exact coarse_q.continuous.comp deform_cont
  · apply stages_q.continuous_lift_prod_right
    let F : (Σ n, Stage G n × I) → Base G true :=
      fun p => project true (deform p.2.2 p.2.1.val)
    have hf : Continuous F := by
      apply continuous_sigma_iff.mpr
      intro n
      have h (p : Stage G n × I) : (deform p.2 p.1.val).c n = 1 := by
        change scale p.2 (p.1.val.c n) = 1
        rw [p.1.property, scale_full]
      have hd : Continuous (fun p : Stage G n × I => deform p.2 p.1.val) :=
        deform_cont.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      exact (stage_cont n).comp (hd.subtype_mk h)
    exact (hf.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap

lemma homotopy (b : Bool) (f : C(Base G b, Base G b))
    (hf : ∀ x : Rep G, f (project b x) = project b (deform 0 x)) :
    f.Homotopic (ContinuousMap.id _) := by
  refine ⟨{ toFun := fun p => move b b p.1 p.2
            continuous_toFun := move_cont b
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro y
    obtain ⟨x, rfl⟩ := project_surj b y
    exact (hf x).symm
  · intro y
    obtain ⟨x, rfl⟩ := project_surj b y
    change project b (deform 1 x) = project b x
    apply Quot.sound
    refine ⟨?_, 1, fun i _ => (mul_one (x.label i)).symm⟩
    funext i
    change scale 1 (x.c i) = x.c i
    norm_num [scale]
    exact x.bound i

end
end OMA.S_mo_380574_c2

open OMA.S_mo_380574_c2

theorem OMA.solution : type_of% @OMA.S_mo_380574_c2.main := by
  intro G _ _ _
  exact ⟨{ toFun := ⟨forgetStages, forget_cont⟩
           invFun := ⟨move false true 0, truncate_cont⟩
           left_inv := homotopy true _ (fun _ => rfl)
           right_inv := homotopy false _ (fun _ => rfl) }, fun _ => rfl⟩
