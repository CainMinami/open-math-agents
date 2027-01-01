import OMAStatements.S_mo_375223_c2

open MeasureTheory Filter Metric
open scoped Topology NNReal
open OMA.S_mo_375223_c2

namespace OMA.S_mo_375223_c2

variable {n m : ℕ} {L K : ℝ≥0} {f g : V n → V m} {E : Set (V n)}

private noncomputable def point (x : V n) (t : ℝ) (i : Fin n) : V n :=
  x + t • EuclideanSpace.single i 1

private noncomputable def diffSq (g : V n → V m) (x : V n) (t : ℝ) : ℝ :=
  energy (g x) (fun i ↦ g (point x t i)) t

/-- 在可微点，坐标差商的平方和收敛到 Jacobian 的 Frobenius 范数平方。 -/
private theorem diffSq_limit {x : V n} (hx : DifferentiableAt ℝ g x) :
    Tendsto (diffSq g x) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i : Fin n, ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ^ 2)) := by
  unfold diffSq energy point
  apply tendsto_finsetSum
  intro i _
  exact (hx.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i 1)).tendsto_slope_zero_right.norm.pow 2

private theorem finite_tests (hl : LipschitzWith L g) (he : Set.EqOn g f E)
    (hb : JacobianBound K g) : Global L K E f := by
  refine ⟨fun x ε ↦ {t | diffSq g x t ≤ (K : ℝ) ^ 2 + ε}, ?_, ?_⟩
  · filter_upwards [hb] with x hx
    intro ε hε
    exact ((diffSq_limit hx.1).eventually_lt_const
      (hx.2.trans_lt (lt_add_of_pos_right _ hε))).mono fun _ ht ↦ ht.le
  · intro S
    refine ⟨fun x ↦ g x.val, fun _ hx ↦ he hx,
      LipschitzWith.of_dist_le_mul (fun x y ↦ hl.dist_le_mul x.val y.val), ?_⟩
    intro x ε t _ ht y hy
    have h : (fun i ↦ g (y i).val) = (fun i ↦ g (point x.val t i)) :=
      funext fun i ↦ congrArg g (hy i)
    rw [h]
    exact ht

private theorem bound_of_tests (hl : LipschitzWith L g)
    {scales : V n → ℝ → Set ℝ}
    (hs : ∀ᵐ x ∂volume, ∀ ε : ℝ, 0 < ε → scales x ε ∈ 𝓝[>] (0 : ℝ))
    (ht : ∀ x ε t, 0 < ε → t ∈ scales x ε → diffSq g x t ≤ (K : ℝ) ^ 2 + ε) :
    JacobianBound K g := by
  filter_upwards [hs, hl.ae_differentiableAt (μ := volume)] with x hx hd
  refine ⟨hd, ?_⟩
  by_contra! h
  obtain ⟨b, h₁, h₂⟩ := exists_between h
  have hε := sub_pos.mpr h₁
  apply h₂.not_ge
  apply le_of_tendsto (diffSq_limit hd)
  filter_upwards [hx _ hε] with t hmem
  exact (ht x _ t hε hmem).trans_eq (by ring)

/-- 固定步长时，有限个点的逐点收敛足以传递差商约束。 -/
private theorem diffSq_cont {α : Type} {l : Filter α} {v : α → V n → V m}
    (hv : ∀ x, Tendsto (fun a ↦ v a x) l (𝓝 (g x))) (x : V n) (t : ℝ) :
    Tendsto (fun a ↦ diffSq (v a) x t) l (𝓝 (diffSq g x t)) := by
  unfold diffSq energy
  apply tendsto_finsetSum
  intro i _
  exact (((hv (point x t i)).sub (hv x)).const_smul t⁻¹).norm.pow 2

/-- 用同一个超滤子取各点的极限，使所有有限约束在极限下同时成立。 -/
private theorem interpolate (hE : E.Nonempty) (h : Global L K E f) :
    ∃ g : V n → V m, LipschitzWith L g ∧ Set.EqOn g f E ∧ JacobianBound K g := by
  classical
  obtain ⟨a, ha⟩ := hE
  obtain ⟨scales, hs, hfit⟩ := h
  choose u hu using hfit
  let U : Ultrafilter (Finset (V n)) := Ultrafilter.of atTop
  have large (x : V n) : ∀ᶠ S in (U : Filter (Finset (V n))), x ∈ S :=
    (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
  let v (S : Finset (V n)) (x : V n) : V m := if hx : x ∈ S then u S ⟨x, hx⟩ else 0
  have val_eq {S : Finset (V n)} {x : V n} (hx : x ∈ S) :
      v S x = u S ⟨x, hx⟩ := dif_pos hx
  have fixed (x : V n) (hx : x ∈ E) :
      ∀ᶠ S in (U : Filter (Finset (V n))), v S x = f x := by
    filter_upwards [large x] with S hS
    exact (val_eq hS).trans ((hu S).1 ⟨x, hS⟩ hx)
  have pairs (x y : V n) : ∀ᶠ S in (U : Filter (Finset (V n))),
      dist (v S x) (v S y) ≤ (L : ℝ) * dist x y := by
    filter_upwards [large x, large y] with S hx hy
    rw [val_eq hx, val_eq hy]
    exact (hu S).2.1.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have limits (x : V n) : ∃ z : V m,
      Tendsto (fun S ↦ v S x) (U : Filter (Finset (V n))) (𝓝 z) := by
    have hb : ∀ᶠ S in (U : Filter (Finset (V n))),
        v S x ∈ closedBall (f a) ((L : ℝ) * dist x a) := by
      filter_upwards [fixed a ha, pairs x a] with S he hp
      rw [mem_closedBall, ← he]
      exact hp
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (f a) ((L : ℝ) * dist x a)).ultrafilter_le_nhds'
      (U.map (fun S ↦ v S x)) hb
    exact ⟨z, hz⟩
  choose g hg using limits
  have gl : LipschitzWith L g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto ((hg x).dist (hg y)) (pairs x y)
  refine ⟨g, gl, ?_, bound_of_tests gl hs ?_⟩
  · intro x hx
    exact tendsto_nhds_unique_of_eventuallyEq (hg x) tendsto_const_nhds (fixed x hx)
  · intro x ε t hε ht
    apply le_of_tendsto (diffSq_cont hg x t)
    have hall : ∀ᶠ S in (U : Filter (Finset (V n))), ∀ i, point x t i ∈ S :=
      eventually_all.mpr fun i ↦ large (point x t i)
    filter_upwards [large x, hall] with S hx hy
    let y : Fin n → S := fun i ↦ ⟨point x t i, hy i⟩
    have he : (fun i ↦ v S (point x t i)) = (fun i ↦ u S (y i)) :=
      funext fun i ↦ val_eq (hy i)
    unfold diffSq
    rw [val_eq hx, he]
    exact (hu S).2.2 ⟨x, hx⟩ ε t hε ht y fun _ ↦ rfl

private theorem extension_iff :
    Global L K E f ↔ ∃ g : V n → V m, LipschitzWith L g ∧ Set.EqOn g f E ∧
      Global L K Set.univ g ∧ JacobianBound K g := by
  constructor
  · intro h
    suffices ∃ g : V n → V m, LipschitzWith L g ∧ Set.EqOn g f E ∧ JacobianBound K g by
      obtain ⟨g, hl, he, hb⟩ := this
      exact ⟨g, hl, he, finite_tests hl (fun _ _ ↦ rfl) hb, hb⟩
    rcases E.eq_empty_or_nonempty with he | he
    · subst E
      refine ⟨fun _ ↦ 0, (LipschitzWith.const (0 : V m)).weaken (by positivity),
        fun _ hx ↦ False.elim hx, ?_⟩
      filter_upwards with x
      exact ⟨differentiableAt_const _, by simp⟩
    · exact interpolate he h
  · rintro ⟨g, hl, he, _, hb⟩
    exact finite_tests hl he hb

end OMA.S_mo_375223_c2

theorem OMA.solution : type_of% @OMA.S_mo_375223_c2.main := by
  intro n m _ _ L K
  refine ⟨?_, fun E f _ ↦ extension_iff⟩
  intro f hl
  refine ⟨?_, finite_tests hl (fun _ _ ↦ rfl)⟩
  intro h
  obtain ⟨g, _, he, _, hb⟩ := extension_iff.mp h
  have hgf : g = f := funext fun x ↦ he (Set.mem_univ x)
  exact hgf ▸ hb
