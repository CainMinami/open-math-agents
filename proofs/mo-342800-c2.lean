import OMAStatements.S_mo_342800_c2

open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_342800_c2 Filter
open scoped ContDiff Manifold Topology
noncomputable section
namespace Crossing

/-- The derivative of the second coordinate vanishes at the crossing by
continuity from the first branch, contradicting a smooth second branch. -/
private theorem obstruction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (a b : ℝ → E) (hab : a 0 = b 0)
    (ha : ContinuousAt a 0) (hb : DifferentiableAt ℝ b 0)
    (hf : ∀ᶠ z in 𝓝 (b 0), ContinuousAt f z)
    (hg : ContDiffAt ℝ ∞ g (b 0))
    (hfg : ∀ z, f z * g z = 0)
    (hx : f ∘ a =ᶠ[𝓝 0] id) (hy : g ∘ b =ᶠ[𝓝 0] id) : False := by
  have hn : fderiv ℝ g (b 0) ≠ 0 := by
    intro h
    have d := hy.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hg.differentiableAt (by simp)) hb, h, fderiv_id] at d
    have := DFunLike.congr_fun d (1 : ℝ)
    simp at this
  have hd := (hg.continuousAt_fderiv (by simp)).eventually (isOpen_ne.eventually_mem hn)
  rw [← hab] at hd hf
  have he := (ha.eventually (hd.and hf)).and hx
  obtain ⟨t, ⟨⟨hder, hc⟩, ht⟩, ht0⟩ :=
    ((he.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  have hne : f (a t) ≠ 0 := by change f (a t) = t at ht; rwa [ht]
  have hz : g =ᶠ[𝓝 (a t)] fun _ => 0 := by
    filter_upwards [hc.eventually (isOpen_ne.eventually_mem hne)] with z hz
    exact (mul_eq_zero.mp (hfg z)).resolve_left hz
  exact hder (hz.fderiv_eq.trans (by simp))

private theorem noCrossing (M : Mfd) (u v : M.X → ℝ) (x y : ℝ → M.X)
    (hu : ContMDiff 𝓘(ℝ, M.E) 𝓘(ℝ) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, M.E) 𝓘(ℝ) ∞ v)
    (hx : ContMDiff 𝓘(ℝ) 𝓘(ℝ, M.E) ∞ x)
    (hy : ContMDiff 𝓘(ℝ) 𝓘(ℝ, M.E) ∞ y)
    (hxy : x 0 = y 0) (h : ∀ z, u z * v z = 0)
    (hux : ∀ t, u (x t) = t) (hvy : ∀ t, v (y t) = t) : False := by
  let c := chartAt M.E (y 0)
  have hs : y 0 ∈ c.source := mem_chart_source _ _
  have ht := c.open_target.mem_nhds (c.map_source hs)
  have hs' : x 0 ∈ c.source := hxy.symm ▸ hs
  have hc : ContMDiffAt 𝓘(ℝ, M.E) 𝓘(ℝ, M.E) ∞ c (y 0) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have hi : ContMDiffAt 𝓘(ℝ, M.E) 𝓘(ℝ, M.E) ∞ c.symm (c (y 0)) :=
    contMDiffOn_chart_symm.contMDiffAt ht
  refine obstruction (u ∘ c.symm) (v ∘ c.symm) (c ∘ x) (c ∘ y) (congrArg c hxy)
    ((c.continuousAt hs').comp (hx.continuous.continuousAt))
    ((hc.comp 0 (hy 0)).contDiffAt.differentiableAt (by simp)) ?_
    (((hv _).comp _ hi).contDiffAt) (fun z => h _) ?_ ?_
  · filter_upwards [ht] with z hz
    exact hu.continuous.continuousAt.comp (c.symm.continuousAt hz)
  · filter_upwards [hx.continuous.continuousAt.eventually (c.open_source.eventually_mem hs')] with t ht'
    simp only [Function.comp_apply, c.left_inv ht', hux, id_eq]
  · filter_upwards [hy.continuous.continuousAt.eventually (c.open_source.eventually_mem hs)] with t ht'
    simp only [Function.comp_apply, c.left_inv ht', hvy, id_eq]

def discrete (M : Mfd) : LieGpd where
  O := M
  A := M
  s := id
  t := id
  unit := id
  inv := id
  mul a _ _ := a
  sub_s := Manifold.IsSubmersion.id
  sub_t := Manifold.IsSubmersion.id
  sm_unit := contMDiff_id
  sm_inv := contMDiff_id
  sm_mul _ _ _ _ ha _ := ha
  su _ := rfl
  tu _ := rfl
  si _ := rfl
  ti _ := rfl
  sm _ _ _ := rfl
  tm _ _ h := h
  left _ := rfl
  right _ := rfl
  linv _ := rfl
  rinv _ := rfl
  assoc _ _ _ _ _ := rfl

def map {M N : Mfd} (f : M.X → N.X) (hf : Sm M N f) : discrete M ⟶ discrete N :=
  (⟨f, f, hf, hf, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl⟩ : SmoothFunctor _ _)

def line : Mfd where
  X := ℝ
  E := ℝ

def plane : Mfd where
  X := ℝ × ℝ
  E := ℝ × ℝ

private theorem ext {G H : LieGpd} {p q : G ⟶ H}
    (ho : (SmoothFunctor.obj p) = SmoothFunctor.obj q)
    (ha : (SmoothFunctor.arr p) = SmoothFunctor.arr q) : p = q := by
  change SmoothFunctor G H at p q
  cases p
  cases q
  congr

def prod : discrete plane ⟶ discrete line :=
  map (M := plane) (N := line) (fun z : ℝ × ℝ => z.1 * z.2)
    (ContDiff.contMDiff (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * z.2) by fun_prop))

def zeroMap : discrete plane ⟶ discrete line :=
  map (M := plane) (N := line) (fun _ => (0 : ℝ)) contMDiff_const

def horizontal : discrete line ⟶ discrete plane :=
  map (M := line) (N := plane) (fun t : ℝ => (t, (0 : ℝ)))
    (ContDiff.contMDiff (show ContDiff ℝ ∞ (fun t : ℝ => (t, (0 : ℝ))) by fun_prop))

def vertical : discrete line ⟶ discrete plane :=
  map (M := line) (N := plane) (fun t : ℝ => ((0 : ℝ), t))
    (ContDiff.contMDiff (show ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) by fun_prop))

def origin : discrete line ⟶ discrete line :=
  map (M := line) (N := line) (fun _ => (0 : ℝ)) contMDiff_const

private theorem impossible [HasEqualizer prod zeroMap] : False := by
  have hh : horizontal ≫ prod = horizontal ≫ zeroMap := by
    apply ext <;> funext t <;> exact @mul_zero ℝ _ t
  have hv : vertical ≫ prod = vertical ≫ zeroMap := by
    apply ext <;> funext t <;> exact @zero_mul ℝ _ t
  let P := equalizer prod zeroMap
  let i : P ⟶ discrete plane := equalizer.ι prod zeroMap
  let a : discrete line ⟶ P := equalizer.lift horizontal hh
  let b : discrete line ⟶ P := equalizer.lift vertical hv
  have ha : a ≫ i = horizontal := equalizer.lift_ι _ _
  have hb : b ≫ i = vertical := equalizer.lift_ι _ _
  have hab : origin ≫ a = origin ≫ b := by
    apply (cancel_mono (equalizer.ι prod zeroMap)).mp
    change (origin ≫ a) ≫ i = (origin ≫ b) ≫ i
    rw [Category.assoc, Category.assoc, ha, hb]
    exact ext rfl rfl
  let p : P.O.X → ℝ × ℝ := SmoothFunctor.obj i
  have hp : ContMDiff 𝓘(ℝ, P.O.E) 𝓘(ℝ, ℝ × ℝ) ∞ p := SmoothFunctor.smooth i
  have h₁ : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) := by fun_prop
  refine noCrossing P.O (Prod.fst ∘ p) (Prod.snd ∘ p) (SmoothFunctor.obj a)
    (SmoothFunctor.obj b) (h₁.contMDiff.comp hp) (h₂.contMDiff.comp hp)
    (SmoothFunctor.smooth a) (SmoothFunctor.smooth b) ?_ ?_ ?_ ?_
  · have h0 := congrArg (fun k : discrete line ⟶ P => SmoothFunctor.obj k (0 : ℝ)) hab
    exact h0
  · intro z
    exact congrArg (fun k : P ⟶ discrete line => SmoothFunctor.obj k z)
      (equalizer.condition prod zeroMap)
  · intro t
    exact congrArg (fun k : discrete line ⟶ discrete plane =>
      (SmoothFunctor.obj k t : ℝ × ℝ).1) ha
  · intro t
    exact congrArg (fun k : discrete line ⟶ discrete plane =>
      (SmoothFunctor.obj k t : ℝ × ℝ).2) hb

end Crossing

theorem OMA.solution : type_of% @OMA.S_mo_342800_c2.main := by
  rintro ⟨model⟩
  exact Crossing.impossible
