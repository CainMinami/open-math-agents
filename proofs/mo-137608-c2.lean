import OMAStatements.S_mo_137608_c2

open OMA.S_mo_137608_c2 TopologicalSpace

namespace BundleCriterion

variable {N M I K A G : Type} [TopologicalSpace N] [TopologicalSpace M]
  [Group G] [TopologicalSpace G]

private theorem encode (W : Atlas M K G) :
    ∃ (c : M → K) (F : M → FrameSpace M G), Continuous F ∧
      (∀ a, F ⁻¹' patch a = W.U (c a)) ∧
      ∀ a b y, y ∈ W.U (c a) → y ∈ W.U (c b) →
        ratio a b (F y) = W.g (c a) (c b) y := by
  choose c hc using W.cover
  let F : M → FrameSpace M G := fun y =>
    ⟨{a | y ∈ W.U (c a)}, ⟨y, hc y⟩, fun a => W.g (c a) (c y) y⟩
  have rel : ∀ a b y, y ∈ W.U (c a) → y ∈ W.U (c b) →
      ratio a b (F y) = W.g (c a) (c b) y := by
    intro a b y ha hb
    exact mul_inv_eq_iff_eq_mul.mpr (W.coc _ _ _ y ha hb (hc y)).symm
  refine ⟨c, F, ?_, fun _ => rfl, rel⟩
  apply continuous_generateFrom_iff.mpr
  intro s hs
  rcases hs with ⟨a, rfl⟩ | ⟨a, b, t, ht, rfl⟩
  · exact W.op (c a)
  · have eq : F ⁻¹' ((patch a ∩ patch b) ∩ ratio a b ⁻¹' t) =
        (W.U (c a) ∩ W.U (c b)) ∩ W.g (c a) (c b) ⁻¹' t := by
      ext y
      change ((_ ∧ _) ∧ ratio a b (F y) ∈ t) ↔ ((_ ∧ _) ∧ W.g (c a) (c b) y ∈ t)
      exact and_congr_right fun h => by rw [rel a b y h.1 h.2]
    rw [eq]
    exact (continuousOn_open_iff ((W.op _).inter (W.op _))).mp (W.cont _ _) t ht

private def decode (F : M → FrameSpace A G) (hF : Continuous F) : Atlas M A G where
  U a := F ⁻¹' patch a
  op a := (isOpen_generateFrom_of_mem (g := subbasis A G) (s := patch a)
    (Or.inl ⟨a, rfl⟩)).preimage hF
  cover y := (F y).inhabitedSet
  g a b y := ratio a b (F y)
  cont a b := by
    have ho (i : A) : IsOpen (F ⁻¹' patch i) :=
      (isOpen_generateFrom_of_mem (g := subbasis A G) (s := patch i)
        (Or.inl ⟨i, rfl⟩)).preimage hF
    apply (continuousOn_open_iff ((ho a).inter (ho b))).mpr
    intro t ht
    exact (isOpen_generateFrom_of_mem (g := subbasis A G)
      (s := (patch a ∩ patch b) ∩ ratio a b ⁻¹' t)
      (Or.inr ⟨a, b, t, ht, rfl⟩)).preimage hF
  coc a b d y _ _ _ := by simp [ratio, mul_assoc]

private theorem criterion (V : Atlas N I G) (e : N → M) (he : Continuous e) :
    Extends V e ↔ ∃ f : N → FrameSpace M G, Represents V f ∧
      ∃ F : M → FrameSpace M G, Continuous F ∧ F ∘ e = f := by
  constructor
  · rintro ⟨K, W, h, hh, compat⟩
    obtain ⟨c, F, hF, hu, hg⟩ := encode W
    refine ⟨F ∘ e, ⟨hF.comp he, fun i a => h i (c a), ?_, ?_⟩, F, hF, rfl⟩
    · intro i a
      change ContinuousOn _ (V.U i ∩ e ⁻¹' (F ⁻¹' patch a))
      rw [hu]
      exact hh _ _
    · intro i j a b x hi hj ha hb
      have ha' : e x ∈ W.U (c a) := by rw [← hu]; exact ha
      have hb' : e x ∈ W.U (c b) := by rw [← hu]; exact hb
      rw [Function.comp_apply, hg a b _ ha' hb']
      exact compat _ _ _ _ _ hi hj ha' hb'
  · rintro ⟨f, ⟨_, h⟩, F, hF, rfl⟩
    exact ⟨M, decode F hF, h⟩

private theorem retract (V : Atlas N I G) (e : N → M) (r : M → N)
    (hr : Continuous r) (h : Function.LeftInverse r e) : Extends V e := by
  let W : Atlas M I G := {
    U := fun i => r ⁻¹' V.U i
    op := fun i => (V.op i).preimage hr
    cover := fun y => V.cover (r y)
    g := fun i j => V.g i j ∘ r
    cont := fun i j => (V.cont i j).comp hr.continuousOn (fun _ hx => hx)
    coc := fun i j k y => V.coc i j k (r y) }
  refine ⟨I, W, fun i a => V.g a i, ?_, ?_⟩
  · intro i a
    apply (V.cont a i).mono
    intro x hx
    have ha : r (e x) ∈ V.U a := hx.2
    rw [h x] at ha
    exact ⟨ha, hx.1⟩
  · intro i j a b x hi hj ha hb
    change r (e x) ∈ V.U a at ha
    change r (e x) ∈ V.U b at hb
    change V.g a i x * V.g i j x = V.g a b (r (e x)) * V.g b j x
    rw [h x] at ha hb ⊢
    rw [V.coc _ _ _ _ ha hi hj, V.coc _ _ _ _ ha hb hj]

end BundleCriterion

theorem OMA.solution : type_of% @OMA.S_mo_137608_c2.main := by
  intro 𝕜 _ n N M I _ _ e he V
  refine ⟨BundleCriterion.criterion V e he.continuous, ?_⟩
  rintro ⟨r, hr, h⟩
  exact BundleCriterion.retract V e r hr h
