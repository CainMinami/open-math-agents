import OMAStatements.S_mo_296971_c2

open Filter Topology
open OMA.S_mo_296971_c2

namespace TubeProof
noncomputable section
variable {m n : ℕ} {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma line (x : E) (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
  simpa using (hasDerivAt_id' t).smul_const x

lemma along (x : E) : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
  simpa using (line x 0).continuousAt.tendsto

lemma vary {F : E → E →L[ℝ] G} {p : E} (h : DifferentiableAt ℝ F p)
    (U Z W : E) : HasDerivAt (fun s : ℝ => F (p + s • U) (Z + s • W))
      (fderiv ℝ F p U Z + F p W) 0 := by
  have a := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((line U 0).const_add p) (by simp)
  simpa [Function.comp_def] using a.clm_apply ((line W 0).const_add Z)

lemma moving {F : E → E →L[ℝ] G} (X W Z : E) (t : ℝ)
    (h : DifferentiableAt ℝ F (t • Z)) :
    HasDerivAt (fun s : ℝ => F (s • Z) (X + s • W))
      (fderiv ℝ F (t • Z) Z (X + t • W) + F (t • Z) W) t := by
  have a := h.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • Z) t (line Z t)
  simpa only [Function.comp_apply] using a.clm_apply ((line W t).const_add X)

variable (D : Tube m n) {X W Z : V m n}

lemma path_eq (X W Z : V m n) (s t : ℝ) :
    path X W Z s t = t • Z + s • (X + t • W) := by
  rw [path, smul_add, smul_add, smul_comm t s]
  abel

lemma radialAlong (hx : tan X) (hw : nor W) (hz : nor Z) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0,
      let p := t • Z + s • (X + t • W)
      D.B p (Z + s • W) = Z + s • W ∧ D.ω p (Z + s • W) = 0 := by
  filter_upwards [(along Z).eventually (eventually_eventually_nhds.mpr D.radial)] with t ht
  have hc : Tendsto (fun s : ℝ => t • Z + s • (X + t • W)) (𝓝 0) (𝓝 (t • Z)) := by
    simpa using ((line (X + t • W) 0).const_add (t • Z)).continuousAt.tendsto
  filter_upwards [hc.eventually ht] with s hs
  apply hs (Z + s • W) (by intro i; simp [hz i, hw i]) t
  rw [← path_eq, path, add_sub_cancel_right]
  intro j
  simp [hx j]

/- 对变分参数求导。无挠性将速度的横向协变导数换成变分场的时间导数。
   对径向平行条件作同样的运算，得到联络项的时间导数。 -/
lemma variation (hx : tan X) (hw : nor W) (hz : nor Z) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (jacobi D X W Z) (W + D.ω (t • Z) (X + t • W) Z) t ∧
      HasDerivAt (fun s : ℝ => W + D.ω (s • Z) (X + s • W) Z)
        (curvature D (t • Z) Z (X + t • W) Z) t := by
  filter_upwards [radialAlong D hx hw hz, (along Z).eventually D.torsion,
    (along Z).eventually (D.smoothB.eventually (by simp)),
    (along Z).eventually (D.smoothω.eventually (by simp))] with t hr ht hb ho
  let p := t • Z
  let U := X + t • W
  have db : DifferentiableAt ℝ D.B p := hb.differentiableAt (by simp)
  have dw : DifferentiableAt ℝ D.ω p := ho.differentiableAt_one
  have h0 : D.B p Z = Z ∧ D.ω p Z = 0 := by
    simpa [p] using hr.self_of_nhds
  have b : fderiv ℝ D.B p U Z + D.B p W = W :=
    (vary db U Z W).unique (((line W 0).const_add Z).congr_of_eventuallyEq
      (hr.mono fun _ h => h.1))
  have o : fderiv ℝ D.ω p U Z + D.ω p W = 0 :=
    (vary dw U Z W).unique ((hasDerivAt_const (0 : ℝ) (0 : Op m n)).congr_of_eventuallyEq
      (hr.mono fun _ h => h.2))
  constructor
  · have a : fderiv ℝ D.B p Z U + D.ω p Z (D.B p U) =
        fderiv ℝ D.B p U Z + D.ω p U (D.B p Z) := ht Z U
    rw [h0.1, h0.2, zero_apply, add_zero] at a
    have key : fderiv ℝ D.B p Z U + D.B p W = W + D.ω p U Z := by
      rw [a, add_right_comm, b]
    exact key ▸ moving X W Z t db
  · have a : D.ω p W = -fderiv ℝ D.ω p U Z := eq_neg_of_add_eq_zero_right o
    have key : (fderiv ℝ D.ω p Z U + D.ω p W) Z + D.ω p U 0 =
        curvature D p Z U Z := by
      simp [curvature, h0.2, a, sub_eq_add_neg]
    have h := (moving X W Z t dw).clm_apply (hasDerivAt_const t Z)
    rw [show curvature D (t • Z) Z (X + t • W) Z = _ from key.symm]
    exact h.const_add W

lemma fields (hx : tan X) (hw : nor W) (hz : nor Z) :
    jacobi D X W Z 0 = X ∧
    HasDerivAt (jacobi D X W Z) (W + D.ω 0 X Z) 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (deriv (jacobi D X W Z))
        (curvature D (t • Z) Z (X + t • W) Z) t := by
  have h := variation D hx hw hz
  refine ⟨by simp [jacobi, D.adapted], by simpa using h.self_of_nhds.1, ?_⟩
  have a : deriv (jacobi D X W Z) =ᶠ[𝓝 0]
      (fun s : ℝ => W + D.ω (s • Z) (X + s • W) Z) :=
    h.mono fun _ hs => hs.1.deriv
  filter_upwards [h, eventually_eventually_nhds.mpr a] with t ht ha
  exact ht.2.congr_of_eventuallyEq ha

/- 若 J(t) = t b(t)，则 J''(0) = 2 b'(0)。 -/
lemma desingularize {b : ℝ → E} (hb : ContDiffAt ℝ 2 b 0)
    (hj : HasDerivAt (deriv (fun t : ℝ => t • b t)) 0 0) : HasDerivAt b 0 0 := by
  have h : deriv (fun t : ℝ => t • b t) =ᶠ[𝓝 0] fun t => t • deriv b t + b t := by
    filter_upwards [hb.eventually (by simp)] with t ht
    simpa using ((hasDerivAt_id' t).fun_smul
      (ht.differentiableAt (by simp)).hasDerivAt).deriv
  have hd : ContDiffAt ℝ 1 (deriv b) 0 := by
    have a : ContDiffAt ℝ 1 (fderiv ℝ b) 0 := hb.fderiv_right (by norm_num)
    exact a.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have d := (hb.differentiableAt (by simp)).hasDerivAt
  have dd := ((hasDerivAt_id' (0 : ℝ)).fun_smul hd.differentiableAt_one.hasDerivAt).fun_add d
  have hz : deriv b 0 + deriv b 0 = 0 := by
    simpa using (dd.congr_of_eventuallyEq h).unique hj
  have hzero : deriv b 0 = 0 := by
    simpa using (show (2 : ℝ) • deriv b 0 = 0 by rw [two_smul, hz])
  exact hzero ▸ d

lemma vertical (hw : nor W) (hz : nor Z) :
    HasDerivAt (fun t : ℝ => D.B (t • Z) W) 0 0 := by
  have hj := (fields D (X := 0) (fun _ => rfl) hw hz).2.2.self_of_nhds
  have hb : ContDiffAt ℝ 2 D.B ((0 : ℝ) • Z) := by simpa using D.smoothB
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => t • Z) 0 := contDiffAt_id.smul contDiffAt_const
  apply desingularize ((hb.comp 0 hc).clm_apply contDiffAt_const)
  unfold jacobi at hj
  simpa [curvature] using hj

lemma horizontal (hx : tan X) (hz : nor Z) :
    HasDerivAt (fun t : ℝ => D.B (t • Z) X) (D.ω 0 X Z) 0 := by
  have hj := (fields D hx (W := 0) (fun _ => rfl) hz).2.1
  unfold jacobi at hj
  simpa using hj

/- 在单位矩阵处对 Leibniz 展开式求导。非恒等置换至少移动两列。 -/
lemma detAtOne {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (L : Matrix ι ι ℝ) (h0 : A 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (L i j) 0) :
    HasDerivAt (fun t => |(A t).det|) (∑ i, L i i) 0 := by
  classical
  have hp (σ : Equiv.Perm ι) : HasDerivAt
      (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A t (σ i) i)
      (if σ = 1 then ∑ i, L i i else 0) 0 := by
    have a := (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => A t (σ i) i) (f' := fun i => L (σ i) i)
      (fun i _ => h (σ i) i)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    by_cases hs : σ = 1
    · subst σ
      simpa [h0] using a
    · have z (i : ι) : (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) = 0 := by
        have ex : ∃ j, j ≠ i ∧ σ j ≠ j := by
          by_contra! hh
          apply hs
          ext j
          change σ j = j
          by_cases hji : j = i
          · subst j
            by_contra hne
            exact hne (σ.injective (hh (σ i) hne))
          exact hh j hji
        obtain ⟨j,hji,hj⟩ := ex
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          (by simp [h0, hj])
      simpa [z, hs] using a
  have hd : HasDerivAt (fun t => (A t).det) (∑ i, L i i) 0 := by
    simp_rw [Matrix.det_apply']
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun σ : Equiv.Perm ι => fun t =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A t (σ i) i)
      (A' := fun σ => if σ = 1 then ∑ i, L i i else 0) (fun σ _ => hp σ)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds (show 0 < (A 0).det by simp [h0]))]
    with t ht using abs_of_pos ht

lemma densityDeriv (hz : nor Z) :
    HasDerivAt (fun t : ℝ => density D (t • Z))
      (∑ i : Fin m, D.ω 0 (e (.inl i)) Z (.inl i)) 0 := by
  let A := fun t : ℝ => Matrix.of fun i j : Idx m n => D.B (t • Z) (e j) i
  let col : Idx m n → V m n := Sum.elim
    (fun i => D.ω 0 (e (.inl i)) Z) (fun _ => 0)
  let L := Matrix.of fun i j : Idx m n => col j i
  have h0 : A 0 = 1 := by
    ext i j
    simp [A, D.adapted, e, Pi.single_apply, Matrix.one_apply]
  have h (j : Idx m n) : HasDerivAt (fun t : ℝ => D.B (t • Z) (e j)) (col j) 0 := by
    cases j with
    | inl i => exact horizontal D (X := e (.inl i)) (by intro k; simp [e]) hz
    | inr j => exact vertical D (W := e (.inr j)) (by intro k; simp [e]) hz
  have hd := detAtOne A L h0 (fun i j => (hasDerivAt_pi.mp (h j)) i)
  rw [Fintype.sum_sum_type] at hd
  simpa [density, L, col, A] using hd

lemma secondForm (hx : tan X) (hy : tan W) : II D X W = projN (D.ω 0 X W) := by
  have db := (D.smoothB.differentiableAt (by simp)).hasFDerivAt
  have d := (db.comp_hasDerivAt_of_eq 0 (line X 0) (by simp)).clm_apply (hasDerivAt_const 0 W)
  have dd : HasDerivAt (fun s : ℝ => D.B (s • X) W) (fderiv ℝ D.B 0 X W) 0 := by
    simpa [Function.comp_def] using d
  have ht : tan (fderiv ℝ D.B 0 X W) := by
    intro j
    apply (hasDerivAt_pi.mp dd (.inr j)).unique
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [(along X).eventually D.base] with s hs
    exact hs (by intro k; simp [hx k]) W hy j
  funext i
  cases i with
  | inl i => rfl
  | inr j => simp [II, projN, D.adapted, ht j]

lemma traceMean (hm : 0 < m) (hz : nor Z) :
    (∑ i : Fin m, D.ω 0 (e (.inl i)) Z (.inl i)) = -(m : ℝ) * (mean D ⬝ᵥ Z) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn (u : V m n) : projN u ⬝ᵥ Z = u ⬝ᵥ Z := by
    unfold nor at hz
    simp [dotProduct, Fintype.sum_sum_type, projN, hz]
  rw [mean, smul_dotProduct, smul_eq_mul, ← mul_assoc, neg_mul,
    mul_inv_cancel₀ hm', neg_one_mul, sum_dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : tan (e (Sum.inl i : Idx m n)) := by intro j; simp [e]
  rw [secondForm D ht ht, hn]
  have h := D.metric.self_of_nhds (e (.inl i)) (e (.inl i)) Z
  rw [e, single_dotProduct, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

lemma densityDiff : DifferentiableAt ℝ (density D) 0 := by
  let A := fun z => Matrix.of fun i j : Idx m n => D.B z (e j) i
  have h0 : A 0 = 1 := by
    ext i j
    simp [A, D.adapted, e, Pi.single_apply, Matrix.one_apply]
  have h (i j : Idx m n) : DifferentiableAt ℝ (fun z => A z i j) 0 := by
    have b := D.smoothB.differentiableAt (by simp)
    exact differentiableAt_pi.mp (b.clm_apply (differentiableAt_const (e j))) i
  have hd : DifferentiableAt ℝ (fun z => (A z).det) 0 := by
    simp_rw [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.mul
    · exact differentiableAt_const _
    exact (HasFDerivAt.finsetProd (u := Finset.univ)
      (g := fun j z => A z (σ j) j)
      (g' := fun j => fderiv ℝ (fun z => A z (σ j) j) 0)
      (fun j _ => (h (σ j) j).hasFDerivAt)).differentiableAt
  exact hd.abs (by simp [h0])

end
end TubeProof

open TubeProof

theorem OMA.solution : type_of% @OMA.S_mo_296971_c2.main := by
  intro m n hm D Z hz
  have hd := densityDeriv D hz
  have hf := densityDiff D
  refine ⟨?_, hd, hf, ?_⟩
  · intro X W hx hw
    refine ⟨?_, D.parallelN X Z hx hz, fields D hx hw hz⟩
    intro t
    simp_rw [path_eq]
    rw [((line (X + t • W) 0).const_add (t • Z)).deriv]
    simp [jacobi]
  · have g := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line Z 0) (by simp)
    exact (g.unique hd).trans (traceMean D hm hz)
