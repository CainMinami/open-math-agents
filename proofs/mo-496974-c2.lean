import OMAStatements.S_mo_496974_c2

open OMA.S_mo_496974_c2
open scoped Real

namespace CircleDetection

noncomputable section

/- 沿立方的径向收缩提升到实直线。这样正方形的四条边可使用同一个提升。 -/
private theorem liftCube {q : ℕ} (x : C(Cube q, Circle)) :
    ∃ f : C(Cube q, ℝ), ∀ u, Circle.exp (f u) = x u := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0)
  let H : C(unitInterval × Cube q, Circle) :=
    ⟨fun z => x (fun i => z.1 * z.2 i),
      x.continuous.comp (continuous_pi fun i =>
        continuous_fst.mul ((continuous_apply i).comp continuous_snd))⟩
  let start := ContinuousMap.const (Cube q) a
  have h : ∀ u, H (0, u) = Circle.exp (start u) := by
    intro u
    change x (fun i => 0 * u i) = Circle.exp a
    simp only [zero_mul, ha]
    rfl
  let L := Circle.isCoveringMap_exp.liftHomotopy H start h
  refine ⟨⟨fun u => L (1, u), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro u
  change Circle.exp (L (1, u)) = x u
  have e : Circle.exp (L (1, u)) = x (fun i => 1 * u i) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H start h) (1, u)
  simpa only [one_mul] using e

/-- 提升后的辐角增量，以整圈为单位。 -/
private def turns (x : C(Cube 1, Circle)) : ℝ :=
  let f := (liftCube x).choose
  (f 1 - f 0) / (2 * π)

private theorem turns_eq (x : C(Cube 1, Circle)) (f : C(Cube 1, ℝ))
    (hf : ∀ u, Circle.exp (f u) = x u) :
    turns x = (f 1 - f 0) / (2 * π) := by
  let g := (liftCube x).choose
  have hg : ∀ u, Circle.exp (g u) = x u := (liftCube x).choose_spec
  have eq : (fun u => g u - f u) = fun _ => g 0 - f 0 := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (g.continuous.sub f.continuous)
      continuous_const _ 0 rfl
    funext u
    simp only [Function.comp_apply, Pi.sub_apply, Circle.exp_sub, hg, hf, div_self']
  change (g 1 - g 0) / (2 * π) = _
  have h : g 1 - f 1 = g 0 - f 0 := congrFun eq 1
  rw [show g 1 - g 0 = f 1 - f 0 by linarith]

private theorem turns_const (x : C(Cube 1, Circle)) (h : ∀ u, x u = x 0) :
    turns x = 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0)
  rw [turns_eq x (.const _ a) (fun u => ha.trans (h u).symm)]
  simp

private theorem turns_mul (x y : C(Cube 1, Circle)) :
    turns (x * y) = turns x + turns y := by
  obtain ⟨f, hf⟩ := liftCube x
  obtain ⟨g, hg⟩ := liftCube y
  rw [turns_eq x f hf, turns_eq y g hg, turns_eq (x * y) (f + g) (by
    intro u
    simp only [ContinuousMap.add_apply, Circle.exp_add, hf, hg, ContinuousMap.mul_apply])]
  simp only [ContinuousMap.add_apply]
  ring

private theorem square (x : C(Cube 2, Circle)) :
    turns (x.comp (face 0 1)) - turns (x.comp (face 0 0)) =
    turns (x.comp (face 1 1)) - turns (x.comp (face 1 0)) := by
  obtain ⟨f, hf⟩ := liftCube x
  have edge (i : Fin 2) (t : unitInterval) :
      turns (x.comp (face i t)) = (f (face i t 1) - f (face i t 0)) / (2 * π) :=
    turns_eq _ (f.comp (face i t)) (fun u => hf _)
  simp only [edge]
  have corner (a b : unitInterval) :
      face (q := 1) 0 a (fun _ => b) = face (q := 1) 1 b (fun _ => a) := by
    funext i
    fin_cases i <;> rfl
  rw [show face (q := 1) 0 1 1 = face 1 1 1 from corner 1 1,
      show face (q := 1) 0 1 0 = face 1 0 1 from corner 1 0,
      show face (q := 1) 0 0 1 = face 1 1 0 from corner 0 1,
      show face (q := 1) 0 0 0 = face 1 0 0 from corner 0 0]
  ring

/-- 圆群的辐角增量上链，仅在双次数 (1,1) 非零。按通常的定向约定，
它代表实系数第一 Chern 类。反证只需下面直接验证的闭性和非零性。 -/
private def chern : Cochains Circle ℝ
  | 1, 1, x => turns (x 0)
  | _, _, _ => 0

private theorem normalized_chern : Normalized chern := by
  intro p q x i h
  unfold chern
  split
  · apply turns_const
    intro u
    exact h u 0 (fun j hj => (hj (Subsingleton.elim _ _)).elim) 0
  · rfl

private theorem closed_chern : ClosedIn 2 chern := by
  intro p q hpq x
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (p = 0 ∧ q = 3) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 0) := by omega
  · simp [differential, horizontal, vertical, chern]
  · simp [differential, horizontal, vertical, chern, Fin.sum_univ_two, square]
  · simp [differential, horizontal, vertical, chern, Fin.sum_univ_three, barFace,
      turns_mul]
  · simp [differential, horizontal, vertical, chern]

/- 一周的闭路给出总次数二的循环。任意余边界在此处为零，辐角增量却为一。 -/
private theorem nonexact_chern : ¬ ExactIn 2 chern := by
  rintro ⟨b, _, hb⟩
  let f : C(Cube 1, ℝ) := ⟨fun u => 2 * π * (u 0 : ℝ), by fun_prop⟩
  let loop := Circle.exp.comp f
  have hloop : loop 1 = loop 0 := by
    change Circle.exp (2 * π * ((1 : unitInterval) : ℝ)) =
      Circle.exp (2 * π * ((0 : unitInterval) : ℝ))
    simp
  have hface : loop.comp (face (q := 0) 0 1) = loop.comp (face 0 0) := by
    apply ContinuousMap.ext
    intro u
    have he (t : unitInterval) : face (q := 0) 0 t u = fun _ => t := by
      funext j
      fin_cases j
      rfl
    simp only [ContinuousMap.comp_apply, he]
    exact hloop
  have hturn : turns loop = 1 := by
    rw [turns_eq loop f (fun _ => rfl)]
    change (2 * π * ((1 : unitInterval) : ℝ) - 2 * π * ((0 : unitInterval) : ℝ)) / (2 * π) = 1
    simp [Real.pi_ne_zero]
  have e := hb 1 1 rfl (fun _ => loop)
  have hz : b 0 1 (barFace (p := 0) (q := 1) (fun _ => loop) 0) =
      b 0 1 (barFace (p := 0) (q := 1) (fun _ => loop) 1) :=
    congrArg (b 0 1) (Subsingleton.elim _ _)
  simp [chern, hturn, differential, horizontal, vertical, Fin.sum_univ_two, hface, hz] at e

/- 对离散群的任意表示，诱导的平坦丛都检测不到这个类。
特别地，可以取带离散拓扑的整个圆群及其到圆群的恒等同态。 -/
private theorem discrete_pullback (D : Type) [Group D] [TopologicalSpace D]
    [DiscreteTopology D] (ρ : D →* Circle) :
    ExactIn 2 (G := D) (A := ℝ) (fun p q x =>
      chern p q fun k => (⟨ρ, continuous_of_discreteTopology⟩ : C(D, Circle)).comp (x k)) := by
  refine ⟨fun _ _ _ => 0, by intro p q x i h; rfl, ?_⟩
  intro p q _ x
  have hz : chern p q (fun k =>
      (⟨ρ, continuous_of_discreteTopology⟩ : C(D, Circle)).comp (x k)) = 0 := by
    unfold chern
    split
    · apply turns_const
      intro u
      exact congrArg ρ (PreconnectedSpace.constant
        (inferInstance : PreconnectedSpace (Cube 1)) (x 0).continuous)
    · rfl
  refine hz.trans ?_
  cases p <;> cases q <;> simp [differential, horizontal, vertical]

private theorem exact_restrict (F : Subgroup Circle) [Finite F] :
    ExactIn 2 (restrict F chern) :=
  discrete_pullback F F.subtype

end

end CircleDetection

open CircleDetection

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496974_c2.main) := by
  intro detection
  obtain ⟨F, hF, h⟩ := detection 1 Circle ℝ 2 chern normalized_chern closed_chern nonexact_chern
  exact h (exact_restrict F)
