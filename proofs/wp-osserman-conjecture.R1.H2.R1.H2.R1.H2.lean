-- Credit: @Qwert-ly
import OMAReductions.R_wp_osserman_conjecture_R1_H2_R1_H2_R1

open Manifold Bundle
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture

noncomputable section

-- Chart calculus adapted from the R2.H3.R1 reduction by @bigdegenenergy.
section Smooth

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

private lemma push_smooth (p : M) (v : Model n) {x : Model n} (hx : x ∈ (chartAt (Model n) p).target) :
    ContMDiffWithinAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y => (TotalSpace.mk' (Model n) ((chartAt (Model n) p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm y v) : TangentBundle (𝓡 n) M))
      (chartAt (Model n) p).target x := by
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (Model n) p).symm (chartAt (Model n) p).target :=
    contMDiffOn_chart_symm
  have ho := (chartAt (Model n) p).open_target
  have hT := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn
  have hsec : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y : Model n => (TotalSpace.mk' (Model n) y v : TangentBundle (𝓡 n) (Model n))) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 := (hT.comp hsec.contMDiffOn (fun y hy => hy)) x hx
  refine h1.congr_of_mem (fun y hy => ?_) hx
  simp only [Function.comp, tangentMapWithin]
  rw [mfderivWithin_of_isOpen ho hy]

private lemma chartMetric_smooth (g : SmoothMetric n M) (p : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => chartMetric g p x i j) (chartAt (Model n) p).target := by
  intro x hx
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (Model n) p).symm (chartAt (Model n) p).target :=
    contMDiffOn_chart_symm
  have hg := ContMDiffAt.comp_contMDiffWithinAt x g.contMDiff.contMDiffAt (hs x hx)
  have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model n) (F₂ := Model n) (F₃ := ℝ)
    (E₃ := Bundle.Trivial M ℝ) hg
    (push_smooth p (EuclideanSpace.single i 1) hx) (push_smooth p (EuclideanSpace.single j 1) hx)
  rw [contMDiffWithinAt_totalSpace] at h
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 h.2

private lemma chartMetric_symm (g : SmoothMetric n M) (p : M) (x : Model n) (i j : Fin n) :
    chartMetric g p x i j = chartMetric g p x j i := g.symm _ _ _

private lemma chartMetric_pos (g : SmoothMetric n M) (p : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) p).target) (c : Fin n → ℝ) (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * chartMetric g p x i j := by
  have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm x) :=
    (mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv_injective hx
  let D : Model n →L[ℝ] Model n := mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm x
  let B : Model n →L[ℝ] Model n →L[ℝ] ℝ := g.inner ((chartAt (Model n) p).symm x)
  let w : Model n := ∑ i, c i • EuclideanSpace.single i (1 : ℝ)
  have hwi : ∀ i, w i = c i := by
    intro i
    simp [w, Finset.sum_apply, Pi.single_apply]
  have hw : w ≠ 0 := by
    intro h
    apply hc
    funext i
    rw [← hwi i, h]
    rfl
  have hDw : D w ≠ 0 := by
    intro h
    exact hw (hinj (h.trans (map_zero D).symm))
  have hp : 0 < B (D w) (D w) := g.pos _ (D w) hDw
  have e : ∀ i j : Fin n, chartMetric g p x i j =
    B (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)) := fun _ _ => rfl
  have hDe : D w = ∑ i, c i • D (EuclideanSpace.single i 1) := by
    simp only [w, map_sum, map_smul]
  refine lt_of_lt_of_eq hp ?_
  rw [hDe]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Smooth

section Local

variable {n : ℕ} {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}

private lemma cd_smooth (hU : IsOpen U) {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun y => coordinateDerivative i f y) U :=
  (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const

private lemma cd_diff (hU : IsOpen U) {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Model n}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private lemma cd_congr (hU : IsOpen U) {f h : Model n → ℝ} (he : ∀ y ∈ U, f y = h y) {x : Model n}
    (hx : x ∈ U) (i : Fin n) : coordinateDerivative i f x = coordinateDerivative i h x := by
  unfold coordinateDerivative
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) he)]

private lemma cd_comm (hU : IsOpen U) {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Model n}
    (hx : x ∈ U) (i l : Fin n) :
    coordinateDerivative l (fun y => coordinateDerivative i f y) x =
      coordinateDerivative i (fun y => coordinateDerivative l f y) x := by
  have hc := hf.contDiffAt (hU.mem_nhds hx)
  have hs : IsSymmSndFDerivAt ℝ f x := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : Fin n, coordinateDerivative a (fun y => coordinateDerivative b f y) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    unfold coordinateDerivative
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

private lemma cd_add {a b : Model n → ℝ} {x : Model n} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (l : Fin n) :
    coordinateDerivative l (fun y => a y + b y) x =
      coordinateDerivative l a x + coordinateDerivative l b x := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => a y + b y) x = _ := (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv
  rw [h']
  simp

private lemma cd_sum_mul {a b : Fin n → Model n → ℝ} {x : Model n}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hb : ∀ i, DifferentiableAt ℝ (b i) x) (l : Fin n) :
    coordinateDerivative l (fun y => ∑ i, a i y * b i y) x =
      ∑ i, (a i x * coordinateDerivative l (b i) x + coordinateDerivative l (a i) x * b i x) := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => ∑ i, a i y * b i y) x = _ :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (ha i).hasFDerivAt.mul (hb i).hasFDerivAt)).fderiv
  rw [h', sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

private lemma det_smooth {F : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i j, ContDiffOn ℝ ∞ (fun x => F x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (F x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun s _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hF _ _)

private lemma isUnit_of_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * A i j) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hA⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v hv
  have h2 : ∑ i, ∑ j, v i * v j * A i j = ∑ i, v i * (A.mulVec v) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, hA] at h1
  simp at h1

private lemma loc_isUnit (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) : IsUnit (G x).det :=
  isUnit_of_pos (h.2.2.2 x hx)

private lemma loc_inv_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun y => (G y)⁻¹ a b) U := by
  have hi : ContDiffOn ℝ ∞ (fun y => ((G y).det)⁻¹) U :=
    (det_smooth h.2.1).inv (fun y hy => (loc_isUnit h hy).ne_zero)
  have hadj : ContDiffOn ℝ ∞ (fun y => (G y).adjugate a b) U := by
    simp only [Matrix.adjugate_apply]
    refine det_smooth fun i j => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact h.2.1 i j
  refine (hi.mul hadj).congr (fun y _ => ?_)
  simp [Matrix.inv_def, Matrix.smul_apply]

private lemma loc_chr_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (a i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => christoffel G y a i j) U := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum (fun b _ => (loc_inv_smooth h a b).mul ?_))
  exact ((cd_smooth h.1 (h.2.1 j b) i).add (cd_smooth h.1 (h.2.1 i b) j)).sub
    (cd_smooth h.1 (h.2.1 i j) b)

private lemma loc_lower (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (k i j : Fin n) :
    ∑ a, G x a k * christoffel G x a i j = (1 / 2 : ℝ) *
      (coordinateDerivative i (fun y => G y j k) x + coordinateDerivative j (fun y => G y i k) x -
        coordinateDerivative k (fun y => G y i j) x) := by
  let w : Fin n → ℝ := fun b => coordinateDerivative i (fun y => G y j b) x +
    coordinateDerivative j (fun y => G y i b) x - coordinateDerivative b (fun y => G y i j) x
  have h1 : (G x).mulVec ((G x)⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (loc_isUnit h hx), Matrix.one_mulVec]
  have h2 := congrFun h1 k
  have h3 : ∀ a, christoffel G x a i j = (1 / 2 : ℝ) * (G x)⁻¹.mulVec w a := fun a => rfl
  simp only [h3, h.2.2.1 x _ k]
  change _ = (1 / 2 : ℝ) * w k
  rw [← h2]
  change _ = (1 / 2 : ℝ) * ∑ a, G x k a * (G x)⁻¹.mulVec w a
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

private lemma loc_chr_symm (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (a i j : Fin n) :
    christoffel G x a i j = christoffel G x a j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [cd_congr h.1 (fun y _ => h.2.2.1 y i j) hx b]
  ring

/-- Metric compatibility. -/
private lemma loc_compat (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (i j k : Fin n) :
    coordinateDerivative i (fun y => G y j k) x =
      ∑ a, G x a k * christoffel G x a i j + ∑ a, G x a j * christoffel G x a i k := by
  rw [loc_lower h hx k i j, loc_lower h hx j i k, cd_congr h.1 (fun y _ => h.2.2.1 y k j) hx i]
  ring

private lemma loc_snd (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (l i j k : Fin n) :
    coordinateDerivative l (fun y => coordinateDerivative i (fun z => G z j k) y) x =
      ∑ a, (G x a k * coordinateDerivative l (fun y => christoffel G y a i j) x +
        coordinateDerivative l (fun y => G y a k) x * christoffel G x a i j) +
      ∑ a, (G x a j * coordinateDerivative l (fun y => christoffel G y a i k) x +
        coordinateDerivative l (fun y => G y a j) x * christoffel G x a i k) := by
  rw [cd_congr h.1 (fun y hy => loc_compat h hy i j k) hx l]
  have dG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x := fun a b => cd_diff h.1 (h.2.1 a b) hx
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff h.1 (loc_chr_smooth h a b c) hx
  have e := cd_add (a := fun y => ∑ a, G y a k * christoffel G y a i j)
    (b := fun y => ∑ a, G y a j * christoffel G y a i k)
    (DifferentiableAt.fun_sum fun a _ => (dG a k).fun_mul (dC a i j))
    (DifferentiableAt.fun_sum fun a _ => (dG a j).fun_mul (dC a i k)) l
  have e1 := cd_sum_mul (a := fun a y => G y a k) (b := fun a y => christoffel G y a i j)
    (fun a => dG a k) (fun a => dC a i j) l
  have e2 := cd_sum_mul (a := fun a y => G y a j) (b := fun a y => christoffel G y a i k)
    (fun a => dG a j) (fun a => dC a i k) l
  exact e.trans (congrArg₂ (· + ·) e1 e2)

private lemma loc_cross (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (l i j k : Fin n) :
    ∑ a, coordinateDerivative l (fun y => G y a k) x * christoffel G x a i j =
      ∑ a, ∑ b, G x a k * (christoffel G x a l b * christoffel G x b i j) +
      ∑ a, ∑ b, G x a b * (christoffel G x a l k * christoffel G x b i j) := by
  simp only [loc_compat h hx, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma loc_cross_symm (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (x : Model n) (l i j k : Fin n) :
    ∑ a, ∑ b, G x a b * (christoffel G x a l k * christoffel G x b i j) =
      ∑ a, ∑ b, G x a b * (christoffel G x a i j * christoffel G x b l k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.2.2.1 x b a]
  ring

private lemma lower_curv (x : Model n) (l i j k : Fin n) :
    ∑ a, G x a k * curvature G x a l i j =
      ∑ a, G x a k * coordinateDerivative l (fun y => christoffel G y a i j) x -
      ∑ a, G x a k * coordinateDerivative i (fun y => christoffel G y a l j) x +
      (∑ a, ∑ b, G x a k * (christoffel G x a l b * christoffel G x b i j) -
       ∑ a, ∑ b, G x a k * (christoffel G x a i b * christoffel G x b l j)) := by
  simp only [curvature, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- The lowered curvature is skew in its last pair. -/
private lemma loc_skew (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (l i j k : Fin n) :
    ∑ a, G x a k * curvature G x a l i j + ∑ a, G x a j * curvature G x a l i k = 0 := by
  have e := cd_comm h.1 (h.2.1 j k) hx i l
  rw [loc_snd h hx l i j k, loc_snd h hx i l j k] at e
  simp only [Finset.sum_add_distrib] at e
  rw [loc_cross h hx l i j k, loc_cross h hx l i k j, loc_cross h hx i l j k, loc_cross h hx i l k j] at e
  have s1 := loc_cross_symm h x l i j k
  have s2 := loc_cross_symm h x l i k j
  rw [lower_curv, lower_curv]
  linarith

private lemma curv_anti (x : Model n) (a i j k : Fin n) :
    curvature G x a i j k = - curvature G x a j i k := by
  unfold curvature
  simp only [Finset.sum_sub_distrib]
  ring

private lemma loc_bianchi (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (a i j k : Fin n) :
    curvature G x a i j k + curvature G x a j k i + curvature G x a k i j = 0 := by
  unfold curvature
  simp only [Finset.sum_sub_distrib]
  rw [cd_congr h.1 (fun y hy => loc_chr_symm h hy a k i) hx j,
    cd_congr h.1 (fun y hy => loc_chr_symm h hy a j i) hx k,
    cd_congr h.1 (fun y hy => loc_chr_symm h hy a k j) hx i]
  simp only [loc_chr_symm h hx _ k i, loc_chr_symm h hx _ j i, loc_chr_symm h hx _ k j]
  ring

end Local

section Algebra

variable {n : ℕ}

/-- An orthonormal frame for a symmetric positive matrix. -/
private lemma exists_frame {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * A i j) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * A * E = 1 := by
  open scoped MatrixOrder in
  have hH : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hA j i]
  have hP : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hH (fun c hc => by
    refine lt_of_lt_of_eq (h c hc) ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  obtain ⟨X, hX, -, hXA⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hP.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hP.posSemidef.nonneg)
  have hXt : X.transpose = X := by
    have := hX.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hdet : IsUnit X.det := by
    have h1 : IsUnit A.det := isUnit_of_pos h
    have h2 : X * X = A := by simpa using hXA
    rw [← h2, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  refine ⟨X⁻¹, ?_⟩
  have h2 : X * X = A := by simpa using hXA
  rw [Matrix.transpose_nonsing_inv, hXt, ← h2, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]


end Algebra

variable {n : ℕ}

private lemma loc_chart {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (p : M) :
    (IsOpen ((chartAt (Model n) p).target) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => chartMetric g p x i j) ((chartAt (Model n) p).target)) ∧
      (∀ x i j, chartMetric g p x i j = chartMetric g p x j i) ∧
      ∀ x ∈ ((chartAt (Model n) p).target), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * chartMetric g p x i j) :=
  ⟨(chartAt (Model n) p).open_target, chartMetric_smooth g p, chartMetric_symm g p,
    fun _ hx => chartMetric_pos g p hx⟩

section Dim16

variable {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}

private lemma curv_smooth (h : (IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (a i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun y => curvature G y a i j k) U := by
  unfold curvature
  exact ((cd_smooth h.1 (loc_chr_smooth h a j k) i).sub
    (cd_smooth h.1 (loc_chr_smooth h a i k) j)).add (ContDiffOn.sum fun b _ =>
      ((loc_chr_smooth h a i b).mul (loc_chr_smooth h b j k)).sub
        ((loc_chr_smooth h a j b).mul (loc_chr_smooth h b i k)))


end Dim16

private abbrev FormR (V : Type) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ
private abbrev TripleR (V : Type) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V

section Forms

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private structure MetricR (g : FormR V) : Prop where
  sym : ∀ x y, g x y = g y x
  pos : ∀ x, x ≠ 0 → 0 < g x x

private structure SystemR (g : FormR V) (R : TripleR V) : Prop extends MetricR g where
  alt : ∀ x y, R x y = -R y x
  skew : ∀ x y z w, g (R x y z) w = -g z (R x y w)
  cyc : ∀ x y z, R x y z + R y z x + R z x y = 0
  deriv : ∀ u v x y z, R u v (R x y z) =
    R (R u v x) y z + R x (R u v y) z + R x y (R u v z)

variable {g : FormR V} {R : TripleR V}

private lemma expand_form {m : ℕ} (b : Fin m → V) (x y : Fin m → ℝ) :
    g (∑ i, x i • b i) (∑ j, y j • b j) = ∑ i, ∑ j, x i * y j * g (b i) (b j) := by
  rw [map_sum g, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_assoc]

variable [FiniteDimensional ℝ V]

private lemma orth_frame (h : MetricR g) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, g (b i) (b j) = if i = j then 1 else 0 := by
  let m := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => g (b i) (b j)
  have eb (c : Fin m → ℝ) : b.equivFun.symm c = ∑ i, c i • b i :=
    b.equivFun_symm_apply c
  have hp (c : Fin m → ℝ) (hc : c ≠ 0) : 0 < ∑ i, ∑ j, c i * c j * A i j := by
    have e := h.pos (b.equivFun.symm c) fun hz => hc (b.equivFun.symm.injective
      (hz.trans (map_zero _).symm))
    rw [eb, expand_form] at e
    exact e
  obtain ⟨E, he⟩ := exists_frame (A := A) (fun i j => h.sym _ _) hp
  let F := E.transpose * A
  have fe : F * E = 1 := he
  have ef : E * F = 1 := mul_eq_one_comm.mp fe
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { E.toLin' with
      invFun := F.mulVec
      left_inv := fun v => by
        change F.mulVec (E.mulVec v) = v
        rw [Matrix.mulVec_mulVec, fe, Matrix.one_mulVec]
      right_inv := fun v => by
        change E.mulVec (F.mulVec v) = v
        rw [Matrix.mulVec_mulVec, ef, Matrix.one_mulVec] }
  let d := (Pi.basisFun ℝ (Fin m)).map (L.trans b.equivFun.symm)
  have ed (i : Fin m) : d i = ∑ k, E k i • b k := by
    change b.equivFun.symm (E.mulVec (Pi.basisFun ℝ (Fin m) i)) = _
    rw [eb]
    have ee : E.mulVec (Pi.basisFun ℝ (Fin m) i) = fun k => E k i := by
      funext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [ee]
  refine ⟨d, fun i j => ?_⟩
  rw [ed, ed, expand_form, ← Matrix.one_apply, ← he, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp only [A, Matrix.of_apply]; ring

omit [FiniteDimensional ℝ V] in
private lemma frame_coord {m : ℕ} {b : Module.Basis (Fin m) ℝ V}
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (x : V) (i : Fin m) :
    g x (b i) = b.repr x i := by
  calc
    _ = g (∑ j, b.repr x j • b j) (b i) := by rw [b.sum_repr]
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      simp [hb]

omit [FiniteDimensional ℝ V] in
private lemma tr_matrix {m : ℕ} (b : Module.Basis (Fin m) ℝ V) (T : Module.End ℝ V) :
    LinearMap.trace ℝ V T = (LinearMap.toMatrix b b T).trace := by
  apply LinearMap.trace_eq_matrix_trace

omit [FiniteDimensional ℝ V] in
private lemma trace_frame {m : ℕ} {b : Module.Basis (Fin m) ℝ V}
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (T : Module.End ℝ V) :
    LinearMap.trace ℝ V T = ∑ i, g (T (b i)) (b i) := by
  rw [tr_matrix b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, frame_coord hb]

private lemma skew_trace (h : MetricR g) (T : Module.End ℝ V)
    (hs : ∀ u v, g (T u) v = -g u (T v)) : LinearMap.trace ℝ V T = 0 := by
  obtain ⟨b, hb⟩ := orth_frame h
  rw [trace_frame hb]
  exact Finset.sum_eq_zero fun i _ => by linarith [hs (b i) (b i), h.sym (b i) (T (b i))]

private lemma trace_sq_neg (h : MetricR g) (T : Module.End ℝ V)
    (hs : ∀ u v, g (T u) v = -g u (T v)) (ht : T ≠ 0) :
    LinearMap.trace ℝ V (T * T) < 0 := by
  obtain ⟨b, hb⟩ := orth_frame h
  have hn : ∃ i, T (b i) ≠ 0 := by
    by_contra! e
    exact ht (b.ext fun i => e i)
  obtain ⟨i, hi⟩ := hn
  rw [trace_frame hb]
  refine Finset.sum_neg' ?_ ⟨i, Finset.mem_univ _, ?_⟩
  · intro j _
    rw [Module.End.mul_apply, hs]
    by_cases hj : T (b j) = 0
    · simp [hj]
    · exact neg_nonpos.mpr (h.pos _ hj).le
  · rw [Module.End.mul_apply, hs]
    exact neg_neg_of_pos (h.pos _ hi)

-- Transfer a symmetric operator to the Euclidean frame for the spectral theorem.
private lemma sym_eigen (h : MetricR g) (T : Module.End ℝ V)
    (hs : ∀ u v, g (T u) v = g u (T v)) (ht : T ≠ 0) :
    ∃ (a : ℝ) (z : V), a ≠ 0 ∧ z ≠ 0 ∧ T z = a • z := by
  obtain ⟨b, hb⟩ := orth_frame h
  let m := Module.finrank ℝ V
  let e : Model m ≃ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).trans b.equivFun.symm
  have he (x y : Model m) : inner ℝ x y = g (e x) (e y) := by
    change _ = g (b.equivFun.symm x.ofLp) (b.equivFun.symm y.ofLp)
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, expand_form]
    simp [hb, PiLp.inner_apply, mul_comm]
    rfl
  let S := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  have es (x : Model m) : e (S x) = T (e x) := e.apply_symm_apply _
  have ss : S.IsSymmetric := by
    intro x y
    rw [he, he, es, es, hs]
  let d := ss.eigenvectorBasis (rfl : Module.finrank ℝ (Model m) = _)
  have hn : ∃ i, S (d i) ≠ 0 := by
    by_contra! hz
    have hz' : S = 0 := d.toBasis.ext fun i => hz i
    apply ht
    refine LinearMap.ext fun x => ?_
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [← es, hz', LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  obtain ⟨i, hi⟩ := hn
  have hi' : S (d i) = ss.eigenvalues rfl i • d i :=
    ss.apply_eigenvectorBasis (rfl : Module.finrank ℝ (Model m) = _) i
  refine ⟨ss.eigenvalues rfl i, e (d i), ?_, ?_, ?_⟩
  · intro ha
    rw [ha, zero_smul] at hi'
    exact hi hi'
  · exact fun hz => d.toBasis.ne_zero i (e.injective (hz.trans (map_zero e).symm))
  · rw [← es, hi', map_smul]

end Forms

section Blocks

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {g : FormR V} {R : TripleR V}

private def hol (R : TripleR V) : Submodule ℝ (Module.End ℝ V) :=
  Submodule.span ℝ (Set.range fun p : V × V => R p.1 p.2)

private def upR (R : TripleR V) (x : V) : V →ₗ[ℝ] hol R :=
  ((R.flip) x).codRestrict _ fun z => Submodule.subset_span ⟨(z, x), rfl⟩

private def downR (R : TripleR V) (x : V) : hol R →ₗ[ℝ] V where
  toFun A := A.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mixR (R : TripleR V) (x y : V) : Module.End ℝ V :=
  (downR R x).comp (upR R y)

private lemma mix_apply (x y z : V) : mixR R x y z = R z y x := rfl

private lemma mix_add (x y : V) :
    mixR R (x + y) (x + y) = mixR R x x + mixR R x y + mixR R y x + mixR R y y := by
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.add_apply, mix_apply, map_add]
  abel

private lemma mix_scale (x : V) (a : ℝ) :
    mixR R (a • x) (a • x) = (a * a) • mixR R x x := by
  refine LinearMap.ext fun z => ?_
  simp only [mix_apply, map_smul, LinearMap.smul_apply, mul_smul]

private lemma mix_diff (h : SystemR g R) (x y : V) :
    mixR R x y - mixR R y x = R x y := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.sub_apply, mix_apply, mix_apply, h.alt z y, LinearMap.neg_apply]
  apply sub_eq_zero.mp
  calc
    _ = -(R z x y + R x y z + R y z x) := by abel
    _ = 0 := by rw [h.cyc, neg_zero]

private lemma hol_rules (h : SystemR g R) (B : hol R) :
    (∀ z w, g (B.val z) w = -g z (B.val w)) ∧
    ∀ x y, R (B.val x) y + R x (B.val y) = B.val * R x y - R x y * B.val := by
  obtain ⟨B, hb⟩ := B
  change B ∈ Submodule.span ℝ (Set.range fun p : V × V => R p.1 p.2) at hb
  change (∀ z w, g (B z) w = -g z (B w)) ∧
    ∀ x y, R (B x) y + R x (B y) = B * R x y - R x y * B
  induction hb using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨⟨u, v⟩, rfl⟩ := ha
    refine ⟨h.skew u v, fun x y => LinearMap.ext fun z => ?_⟩
    change R (R u v x) y z + R x (R u v y) z = R u v (R x y z) - R x y (R u v z)
    rw [h.deriv, add_sub_cancel_right]
  | zero => simp
  | add A B _ _ ha hb =>
    constructor
    · intro z w
      simp only [LinearMap.add_apply, map_add, ha.1, hb.1, neg_add]
    · intro x y
      simp only [LinearMap.add_apply, map_add, add_mul, mul_add]
      rw [add_add_add_comm, ha.2, hb.2]
      abel
  | smul a A _ ha =>
    constructor
    · intro z w
      simp only [LinearMap.smul_apply, map_smul, ha.1, smul_neg]
    · intro x y
      simp only [LinearMap.smul_apply, map_smul, ← smul_add, ha.2, smul_sub,
        smul_mul_assoc, mul_smul_comm]

private def commR (R : TripleR V) (x y : V) : Module.End ℝ (hol R) :=
  (upR R x).comp (downR R y) - (upR R y).comp (downR R x)

private lemma comm_val (h : SystemR g R) (x y : V) (B : hol R) :
    (commR R x y B).val = R x y * B.val - B.val * R x y := by
  change R (B.val y) x - R (B.val x) y = _
  rw [h.alt (B.val y)]
  calc
    _ = -(R (B.val x) y + R x (B.val y)) := by abel
    _ = _ := by rw [(hol_rules h B).2, neg_sub]

private lemma intertwine (h : SystemR g R) (x y z : V) :
    (R x y).comp (downR R z) - (downR R z).comp (commR R x y) = downR R (R x y z) := by
  refine LinearMap.ext fun B => ?_
  change R x y (B.val z) - (commR R x y B).val z = B.val (R x y z)
  rw [comm_val h, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    sub_sub_cancel]

private def frobR (R : TripleR V) : FormR (hol R) :=
  LinearMap.mk₂ ℝ (fun A B : hol R => -LinearMap.trace ℝ V (A.val * B.val))
    (by intros; rw [Submodule.coe_add, add_mul, map_add]; abel)
    (by intros; simp)
    (by intros; rw [Submodule.coe_add, mul_add, map_add]; abel)
    (by intros; simp)

private lemma cycle_tr {W : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (f : W →ₗ[ℝ] V) (k : V →ₗ[ℝ] W) :
    LinearMap.trace ℝ V (f.comp k) = LinearMap.trace ℝ W (k.comp f) := by
  let b := Module.finBasis ℝ V
  let d := Module.finBasis ℝ W
  have p : LinearMap.toMatrix b b (f.comp k) =
      LinearMap.toMatrix d b f * LinearMap.toMatrix b d k := by apply LinearMap.toMatrix_comp
  have q : LinearMap.toMatrix d d (k.comp f) =
      LinearMap.toMatrix b d k * LinearMap.toMatrix d b f := by apply LinearMap.toMatrix_comp
  rw [tr_matrix b, tr_matrix d, p, q]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [FiniteDimensional ℝ V]

private lemma cycle_end (A B : Module.End ℝ V) :
    LinearMap.trace ℝ V (A * B) = LinearMap.trace ℝ V (B * A) := cycle_tr A B

private lemma frob_pos (h : SystemR g R) : MetricR (frobR R) where
  sym A B := congrArg Neg.neg (cycle_end A.val B.val)
  pos A ha := neg_pos.mpr (trace_sq_neg h.toMetricR A.val (hol_rules h A).1
    (fun hz => ha (Subtype.ext hz)))

private lemma comm_nonpos (h : SystemR g R) (x y : V) :
    LinearMap.trace ℝ (hol R) (commR R x y * commR R x y) ≤ 0 := by
  by_cases hc : commR R x y = 0
  · simp [hc]
  refine (trace_sq_neg (frob_pos h) _ ?_ hc).le
  intro B D
  change -LinearMap.trace ℝ V ((commR R x y B).val * D.val) =
    - -LinearMap.trace ℝ V (B.val * (commR R x y D).val)
  rw [comm_val h, comm_val h, sub_mul, mul_sub, map_sub, map_sub, mul_assoc,
    cycle_end (R x y) (B.val * D.val)]
  simp only [mul_assoc]
  abel

private lemma ric_cross (h : SystemR g R) (c : ℝ)
    (ht : ∀ z, LinearMap.trace ℝ V (mixR R z z) = c * g z z) (x y : V) :
    LinearMap.trace ℝ V (mixR R x y) = c * g x y := by
  have e := ht (x + y)
  rw [mix_add, map_add, map_add, map_add, ht, ht] at e
  simp only [map_add, LinearMap.add_apply, h.sym y x] at e
  have d := skew_trace h.toMetricR _ (h.skew x y)
  rw [← mix_diff h, map_sub] at d
  linarith

-- Trace of the two diagonal blocks of the square of ad(R(x,y)).
private lemma killing_eq (h : SystemR g R) (c : ℝ)
    (ht : ∀ z, LinearMap.trace ℝ V (mixR R z z) = c * g z z) (x y : V) :
    LinearMap.trace ℝ V (R x y * R x y) +
      LinearMap.trace ℝ (hol R) (commR R x y * commR R x y) =
      -2 * c * g (R x y y) x := by
  let A := R x y
  let C := commR R x y
  let D := downR R
  let F := upR R
  have step (u v : V) :
      LinearMap.trace ℝ V (A * mixR R u v) -
        LinearMap.trace ℝ (hol R) ((F v).comp (D u) * C) = c * g (A u) v := by
    have e : (F v).comp (D u) * C = (F v).comp ((D u).comp C) := rfl
    rw [e, cycle_tr (F v) ((D u).comp C), ← map_sub]
    have q : A * mixR R u v - ((D u).comp C).comp (F v) = mixR R (A u) v := by
      change (A.comp (D u) - (D u).comp C).comp (F v) = _
      rw [show A.comp (D u) - (D u).comp C = D (A u) from intertwine h x y u]
      rfl
    rw [q, ric_cross h c ht]
  have ea : A * A = A * mixR R x y - A * mixR R y x := by rw [← mul_sub, mix_diff h]
  let B (u v : V) : Module.End ℝ (hol R) := (F u).comp (D v)
  have ec : C * C = B x y * C - B y x * C := sub_mul (B x y) (B y x) C
  change LinearMap.trace ℝ V (A * A) + LinearMap.trace ℝ (hol R) (C * C) = -2 * c * g (A y) x
  rw [ea, ec, map_sub (LinearMap.trace ℝ V), map_sub (LinearMap.trace ℝ (hol R))]
  unfold B
  have s : g (A x) y = -g (A y) x := (h.skew x y x y).trans (congrArg Neg.neg (h.sym _ _))
  have t := step x y
  rw [s] at t
  linarith [step y x]

private lemma killing_pos (h : SystemR g R) (c : ℝ)
    (ht : ∀ z, LinearMap.trace ℝ V (mixR R z z) = c * g z z) (x y : V) (hn : R x y ≠ 0) :
    0 < c * g (R x y y) x := by
  linarith [killing_eq h c ht x y, comm_nonpos h x y,
    trace_sq_neg h.toMetricR _ (h.skew x y) hn]

end Blocks

section Spectrum

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {g : FormR V} {R : TripleR V}

private lemma jac_sym (h : SystemR g R) (x u v : V) :
    g (mixR R x x u) v = g u (mixR R x x v) := by
  have e := congrArg (g x) (h.cyc u x v)
  rw [h.alt x v, LinearMap.neg_apply, map_add, map_add, map_neg, map_zero] at e
  have s := h.skew v u x x
  rw [h.sym (R v u x)] at s
  rw [mix_apply, mix_apply, h.sym u, h.skew, h.skew]
  linarith

private lemma mix_comm (h : SystemR g R) (x y : V) (hz : R x y = 0) :
    (∀ u v, g (mixR R x y u) v = g u (mixR R x y v)) ∧
    (∀ z, mixR R x x (mixR R x y z) = mixR R x y (mixR R x x z)) ∧
    ∀ z, mixR R x x (mixR R y y z) = mixR R x y (mixR R x y z) := by
  have m : mixR R x y = mixR R y x := sub_eq_zero.mp ((mix_diff h x y).trans hz)
  have f (B : hol R) : upR R x (downR R y B) = upR R y (downR R x B) := by
    apply sub_eq_zero.mp
    change commR R x y B = 0
    apply Subtype.ext
    change (commR R x y B).val = (0 : Module.End ℝ V)
    rw [comm_val h, hz, zero_mul, mul_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    have e := jac_sym h (x + y) u v
    rw [mix_add, ← m] at e
    simp only [map_add, LinearMap.add_apply] at e
    linarith [jac_sym h x u v, jac_sym h y u v]
  · intro z
    rw [m]
    change downR R x (upR R x (downR R y (upR R x z))) =
      mixR R y x (mixR R x x z)
    rw [f, ← m]
    rfl
  · intro z
    change downR R x (upR R x (downR R y (upR R y z))) = _
    rw [f]
    rfl

variable [FiniteDimensional ℝ V]

private lemma simultaneous (h : MetricR g) (J D : Module.End ℝ V)
    (hj : ∀ u v, g (J u) v = g u (J v)) (hd : ∀ u v, g (D u) v = g u (D v))
    (he : ∀ z, J (D z) = D (J z)) (hn : J ≠ 0) :
    ∃ (b d : ℝ) (z : V), b ≠ 0 ∧ z ≠ 0 ∧ J z = b • z ∧ D z = d • z := by
  obtain ⟨b, w, hb, hw, ew⟩ := sym_eigen h J hj hn
  let S : Submodule ℝ V :=
    { carrier := {z | J z = b • z}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        exact (map_add J u v).trans ((congrArg₂ (· + ·) hu hv).trans (smul_add b u v).symm)
      smul_mem' := by
        intro a u hu
        exact (map_smul J a u).trans ((congrArg (a • ·) hu).trans (smul_comm a b u)) }
  let L : Module.End ℝ S := (D.comp S.subtype).codRestrict S fun z =>
    (he z.val).trans ((congrArg D (show J z.val = b • z.val from z.property)).trans
      (map_smul D b z.val))
  by_cases hl : L = 0
  · refine ⟨b, 0, w, hb, hw, ew, ?_⟩
    rw [zero_smul]
    change (L ⟨w, ew⟩).val = 0
    exact congrArg (fun T : Module.End ℝ S => (T ⟨w, ew⟩).val) hl
  let q : FormR S := LinearMap.mk₂ ℝ (fun u v : S => g u.val v.val)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have hq : MetricR q := ⟨fun u v => h.sym u.val v.val,
    fun u hu => h.pos _ fun e => hu (Subtype.ext e)⟩
  obtain ⟨d, z, -, hz, ez⟩ := sym_eigen hq L (fun u v => hd u.val v.val) hl
  exact ⟨b, d, z.val, hb, fun e => hz (Subtype.ext e), z.property,
    congrArg Subtype.val ez⟩

private lemma finite_constant {P : Polynomial ℝ} (hp : P ≠ 0) (f : ℝ → ℝ)
    (hf : Continuous f) (hr : ∀ t, P.IsRoot (f t)) (t : ℝ) : f t = f 0 := by
  have le (a b : ℝ) : f a ≤ f b := by
    by_contra! h
    have e : Set.Ioo (f b) (f a) ⊆ {r | P.IsRoot r} := by
      intro r er
      obtain ⟨s, hs⟩ := intermediate_value_univ b a hf (Set.Ioo_subset_Icc_self er)
      exact hs ▸ hr s
    exact (Set.Ioo_infinite h) ((Polynomial.finite_setOfPred_isRoot hp).subset e)
  exact le_antisymm (le t 0) (le 0 t)

omit [FiniteDimensional ℝ V] in
private lemma normalize_metric (h : MetricR g) (x : V) (hx : x ≠ 0) :
    ∃ a : ℝ, a * a = (g x x)⁻¹ ∧ g (a • x) (a • x) = 1 := by
  have hp := h.pos _ hx
  refine ⟨(Real.sqrt (g x x))⁻¹, ?_, ?_⟩
  · rw [← mul_inv, Real.mul_self_sqrt hp.le]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

omit [FiniteDimensional ℝ V] in
private lemma all_trace (h : MetricR g) (R : TripleR V) (c : ℝ)
    (ht : ∀ z, g z z = 1 → LinearMap.trace ℝ V (mixR R z z) = c) (z : V) :
    LinearMap.trace ℝ V (mixR R z z) = c * g z z := by
  by_cases hz : z = 0
  · have e : mixR R z z = 0 := LinearMap.ext fun w => by simp [mix_apply, hz]
    rw [e, hz]
    simp
  obtain ⟨a, ha, e⟩ := normalize_metric h z hz
  have q := ht _ e
  rw [mix_scale, map_smul, smul_eq_mul, ha] at q
  have hgz : g z z ≠ 0 := (h.pos z hz).ne'
  rw [← q, mul_comm _ (g z z), ← mul_assoc, mul_inv_cancel₀ hgz, one_mul]

private lemma no_plane (h : SystemR g R) {P : Polynomial ℝ} (hp : P ≠ 0)
    (hr : ∀ w, g w w = 1 → ∀ (r : ℝ) (z : V), z ≠ 0 →
      mixR R w w z = r • z → P.IsRoot r)
    (x y : V) (hn : mixR R x x ≠ 0) (hy : y ≠ 0) (hi : ∀ t : ℝ, x + t • y ≠ 0) :
    R x y ≠ 0 := by
  intro hz
  obtain ⟨hd, he, -⟩ := mix_comm h x y hz
  obtain ⟨b, d, z, hb, hzz, ej, ed⟩ := simultaneous h.toMetricR _ _ (jac_sym h x) hd he hn
  have ey : mixR R y y z = (d * d / b) • z := by
    have s := (mix_comm h y x (by rw [h.alt, hz, neg_zero])).2.2 z
    rw [show mixR R y x = mixR R x y from
      (sub_eq_zero.mp ((mix_diff h x y).trans hz)).symm, ej, ed, map_smul, map_smul, ed] at s
    calc
      _ = b⁻¹ • (b • mixR R y y z) := (inv_smul_smul₀ hb _).symm
      _ = _ := by rw [s, smul_smul, smul_smul, mul_assoc, div_eq_inv_mul]
  let w := fun t : ℝ => x + t • y
  let q := fun t : ℝ => g x x + t * g x y + t * g y x + t * t * g y y
  have eq (t : ℝ) : q t = g (w t) (w t) := by
    simp only [w, q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hq (t : ℝ) : q t ≠ 0 := by rw [eq]; exact (h.pos _ (hi t)).ne'
  let f := fun t : ℝ => (q t)⁻¹ * (b + t * d + t * d + t * t * (d * d / b))
  have hf : Continuous f := by
    have cq : Continuous q := by unfold q; fun_prop
    exact (cq.inv₀ hq).mul (by fun_prop)
  have root (t : ℝ) : P.IsRoot (f t) := by
    obtain ⟨a, ha, hu⟩ := normalize_metric h.toMetricR (w t) (hi t)
    refine hr _ hu _ z hzz ?_
    rw [mix_scale, LinearMap.smul_apply, ha, ← eq]
    have ed' : R z x y = d • z := by
      change mixR R y x z = _
      rw [← sub_eq_zero.mp ((mix_diff h x y).trans hz), ed]
    rw [mix_apply] at ej ed ey
    unfold f w
    simp only [mix_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      ej, ed, ed', ey, add_smul, mul_smul, smul_add, add_assoc]
  have const (t : ℝ) := finite_constant hp f hf root t
  have e0 : f 0 ≠ 0 := by simpa [f] using mul_ne_zero (inv_ne_zero (hq 0)) hb
  by_cases de : d = 0
  · have e (t : ℝ) : q t = q 0 := by
      have a := const t
      have same : (q t)⁻¹ * b = (q 0)⁻¹ * b := by simpa [f, de] using a
      exact inv_injective (mul_right_cancel₀ hb same)
    have ep := e 1
    have em := e (-1)
    unfold q at ep em
    linarith [h.pos _ hy]
  · apply e0
    rw [← const (-b / d)]
    unfold f
    refine mul_eq_zero.mpr (Or.inr ?_)
    field_simp
    ring

end Spectrum

section Action

variable {V : Type} [AddCommGroup V] [Module ℝ V]

-- The infinitesimal change of the three inputs minus the change of the output.
private def actR (A : Module.End ℝ V) (T : TripleR V) : TripleR V :=
  LinearMap.mk₂ ℝ (fun x y => T (A x) y + T x (A y) + T x y * A - A * T x y)
    (by intros; simp only [map_add, LinearMap.add_apply, add_mul, mul_add]; abel)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub])
    (by intros; simp only [map_add, add_mul, mul_add]; abel)
    (by intros; simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub])

private lemma act_apply (A : Module.End ℝ V) (T : TripleR V) (x y z : V) :
    actR A T x y z = T (A x) y z + T x (A y) z + T x y (A z) - A (T x y z) := rfl

private lemma action_identity (A B C D : Module.End ℝ V) (T : TripleR V)
    (e : actR C T + actR B (actR A T) = actR D T + actR A (actR B T)) (x y z : V) :
    let K := C - D + (A * B - B * A)
    K (T x y z) = T (K x) y z + T x (K y) z + T x y (K z) := by
  dsimp only
  exact sub_eq_zero.mp (by
    calc
      _ = -((actR C T + actR B (actR A T)) x y z -
        (actR D T + actR A (actR B T)) x y z) := by
          simp only [LinearMap.add_apply, act_apply, map_add, map_sub, LinearMap.sub_apply,
            Module.End.mul_apply]
          abel
      _ = 0 := by rw [e, sub_self, neg_zero])

end Action

section Coords

private abbrev VecR (n : ℕ) := Fin n → ℝ
private abbrev RawR (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
private abbrev MatR (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def unitR (i : Fin n) : VecR n := Pi.single i 1

private lemma split_vec (v : VecR n) : v = ∑ i, v i • unitR i := by
  funext j
  simp [unitR, Finset.sum_apply, Pi.single_apply]

private def extendR {W : Type} [AddCommGroup W] [Module ℝ W] (f : Fin n → W) :
    VecR n →ₗ[ℝ] W where
  toFun v := ∑ i, v i • f i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, mul_smul]

private lemma extend_apply {W : Type} [AddCommGroup W] [Module ℝ W] (f : Fin n → W)
    (u : VecR n) : extendR f u = ∑ i, u i • f i := rfl

private lemma extend_unit {W : Type} [AddCommGroup W] [Module ℝ W] (f : Fin n → W)
    (i : Fin n) : extendR f (unitR i) = f i := by
  simp [extendR, unitR, Pi.single_apply]

private def tensorR (C : RawR n) : TripleR (VecR n) :=
  extendR fun i => extendR fun j => extendR fun k => fun a => C a i j k

private lemma tensor_unit (C : RawR n) (i j k a : Fin n) :
    tensorR C (unitR i) (unitR j) (unitR k) a = C a i j k := by
  simp only [tensorR, extend_unit]

private lemma tensor_ext {S T : TripleR (VecR n)}
    (he : ∀ i j k a, S (unitR i) (unitR j) (unitR k) a = T (unitR i) (unitR j) (unitR k) a) :
    S = T := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => funext fun a => ?_
  rw [split_vec x, split_vec y, split_vec z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, he]

private def matR (A : MatR n) : Module.End ℝ (VecR n) := A.toLin'

private lemma mat_apply (A : MatR n) (x : VecR n) (a : Fin n) :
    matR A x a = ∑ b, A a b * x b := rfl

private lemma mat_unit (A : MatR n) (i b : Fin n) : matR A (unitR i) b = A b i := by
  simp [mat_apply, unitR, Pi.single_apply]

private lemma act_coords (A : MatR n) (C : RawR n) (i j k a : Fin n) :
    actR (matR A) (tensorR C) (unitR i) (unitR j) (unitR k) a =
      (∑ b, A b i * C a b j k) + (∑ b, A b j * C a i b k) +
      (∑ b, A b k * C a i j b) - ∑ b, A a b * C b i j k := by
  rw [act_apply, split_vec (matR A (unitR i)), split_vec (matR A (unitR j)),
    split_vec (matR A (unitR k))]
  simp only [Pi.sub_apply, Pi.add_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_unit, mat_unit]
  rw [mat_apply]
  simp only [tensor_unit]

private def connR (G : Model n → MatR n) (i : Fin n) (x : Model n) : MatR n :=
  Matrix.of fun a b => christoffel G x a i b

private def dmR (A : Model n → MatR n) (l : Fin n) (x : Model n) : MatR n :=
  Matrix.of fun a b => coordinateDerivative l (fun y => A y a b) x

private def dtR (C : Model n → RawR n) (l : Fin n) (x : Model n) : RawR n :=
  fun a i j k => coordinateDerivative l (fun y => C y a i j k) x

private abbrev RegularR (G : Model n → MatR n) (U : Set (Model n)) :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧
    (∀ x i j, G x i j = G x j i) ∧
    ∀ x ∈ U, ∀ c : VecR n, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j

private lemma cd_sub {a b : Model n → ℝ} {x : Model n} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (l : Fin n) :
    coordinateDerivative l (fun y => a y - b y) x =
      coordinateDerivative l a x - coordinateDerivative l b x := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => a y - b y) x = _ := (ha.hasFDerivAt.sub hb.hasFDerivAt).fderiv
  rw [h']
  simp

private lemma diff_act (A : Model n → MatR n) (C : Model n → RawR n) {x : Model n}
    (ha : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) x)
    (hc : ∀ a i j k, DifferentiableAt ℝ (fun y => C y a i j k) x) (l i j k a : Fin n) :
    coordinateDerivative l (fun y =>
      actR (matR (A y)) (tensorR (C y)) (unitR i) (unitR j) (unitR k) a) x =
      (actR (matR (dmR A l x)) (tensorR (C x)) +
       actR (matR (A x)) (tensorR (dtR C l x))) (unitR i) (unitR j) (unitR k) a := by
  let p := fun y : Model n => ∑ b, A y b i * C y a b j k
  let q := fun y : Model n => ∑ b, A y b j * C y a i b k
  let r := fun y : Model n => ∑ b, A y b k * C y a i j b
  let s := fun y : Model n => ∑ b, A y a b * C y b i j k
  have dp : DifferentiableAt ℝ p x :=
    DifferentiableAt.fun_sum fun b _ => (ha b i).fun_mul (hc a b j k)
  have dq : DifferentiableAt ℝ q x :=
    DifferentiableAt.fun_sum fun b _ => (ha b j).fun_mul (hc a i b k)
  have dr : DifferentiableAt ℝ r x :=
    DifferentiableAt.fun_sum fun b _ => (ha b k).fun_mul (hc a i j b)
  have ds : DifferentiableAt ℝ s x :=
    DifferentiableAt.fun_sum fun b _ => (ha a b).fun_mul (hc b i j k)
  simp only [LinearMap.add_apply, Pi.add_apply, act_coords]
  rw [cd_sub ((dp.fun_add dq).fun_add dr) ds, cd_add (dp.fun_add dq) dr, cd_add dp dq]
  unfold p q r s
  rw [cd_sum_mul (a := fun b y => A y b i) (b := fun b y => C y a b j k)
        (fun b => ha b i) (fun b => hc a b j k),
      cd_sum_mul (a := fun b y => A y b j) (b := fun b y => C y a i b k)
        (fun b => ha b j) (fun b => hc a i b k),
      cd_sum_mul (a := fun b y => A y b k) (b := fun b y => C y a i j b)
        (fun b => ha b k) (fun b => hc a i j b),
      cd_sum_mul (a := fun b y => A y a b) (b := fun b y => C y b i j k)
        (fun b => ha a b) (fun b => hc b i j k)]
  simp only [Finset.sum_add_distrib, dmR, dtR, Matrix.of_apply]
  abel

variable {G : Model n → MatR n} {U : Set (Model n)} {x : Model n}

private lemma parallel_one
    (hp : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0)
    (hx : x ∈ U) (i : Fin n) :
    tensorR (dtR (curvature G) i x) =
      actR (matR (connR G i x)) (tensorR (curvature G x)) := by
  apply tensor_ext
  intro j k l a
  have e := hp x hx a i j k l
  simp only [covariantCurvature, Finset.sum_sub_distrib] at e
  rw [tensor_unit, act_coords]
  simp only [connR, dtR, Matrix.of_apply]
  linarith

private lemma parallel_two (h : RegularR G U)
    (hp : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0)
    (hx : x ∈ U) (l i : Fin n) :
    tensorR (dtR (dtR (curvature G) i) l x) =
      actR (matR (dmR (connR G i) l x)) (tensorR (curvature G x)) +
      actR (matR (connR G i x)) (actR (matR (connR G l x)) (tensorR (curvature G x))) := by
  rw [← parallel_one hp hx l]
  apply tensor_ext
  intro j k r a
  rw [tensor_unit, ← diff_act (connR G i) (curvature G)
    (fun b c => cd_diff h.1 (loc_chr_smooth h b i c) hx)
    (fun b c d e => cd_diff h.1 (curv_smooth h b c d e) hx)]
  apply cd_congr h.1 _ hx
  intro y hy
  rw [← parallel_one hp hy, tensor_unit]

private lemma conn_curv (G : Model n → MatR n) (x : Model n) (l i : Fin n) :
    tensorR (curvature G x) (unitR l) (unitR i) =
      matR (dmR (connR G i) l x) - matR (dmR (connR G l) i x) +
      (matR (connR G l x) * matR (connR G i x) - matR (connR G i x) * matR (connR G l x)) := by
  refine LinearMap.ext fun v => ?_
  rw [split_vec v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul]
  refine congrArg (v k • ·) (funext fun a => ?_)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply,
    Module.End.mul_apply, tensor_unit, mat_unit]
  rw [mat_apply, mat_apply (connR G i x) (matR (connR G l x) (unitR k))]
  simp only [mat_unit, dmR, connR, Matrix.of_apply, curvature, Finset.sum_sub_distrib]

private lemma coordinate_deriv (h : RegularR G U)
    (hp : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0)
    (hx : x ∈ U) (l i : Fin n) :
    actR (tensorR (curvature G x) (unitR l) (unitR i)) (tensorR (curvature G x)) = 0 := by
  have e := (parallel_two h hp hx l i).symm.trans
    (Eq.trans (show tensorR (dtR (dtR (curvature G) i) l x) =
        tensorR (dtR (dtR (curvature G) l) i x) from
        congrArg tensorR (funext fun a => funext fun j => funext fun k => funext fun r =>
          cd_comm h.1 (curv_smooth h a j k r) hx i l)) (parallel_two h hp hx i l))
  rw [conn_curv]
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have t := action_identity _ _ _ _ _ e u v w
  dsimp only at t
  rw [act_apply]
  exact sub_eq_zero.mpr t.symm

end Coords

section Bridge

private def metricR (A : MatR n) : FormR (VecR n) :=
  extendR fun i => extendR fun j => A i j

private lemma metric_apply (A : MatR n) (u v : VecR n) :
    metricR A u v = ∑ i, ∑ j, u i * v j * A i j := by
  conv_lhs => rw [split_vec u, split_vec v, expand_form]
  simp only [metricR, extend_unit]

private lemma metric_last (A : MatR n) (u : VecR n) (b : Fin n) :
    metricR A u (unitR b) = ∑ a, A a b * u a := by
  rw [metric_apply]
  simp [unitR, Pi.single_apply, mul_comm]

variable {G : Model n → MatR n} {U : Set (Model n)} {x : Model n}

private lemma chart_metric (h : RegularR G U) (hx : x ∈ U) : MetricR (metricR (G x)) where
  sym u v := by
    rw [metric_apply, metric_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [h.2.2.1 x i j, mul_comm (u i)]
  pos u hu := by rw [metric_apply]; exact h.2.2.2 x hx u hu

private lemma scale_zeroR {W : Type} [AddCommGroup W] [Module ℝ W] (a : ℝ)
    {w : W} (e : w = 0) : a • w = 0 := by rw [e, smul_zero]

private lemma chart_alt (G : Model n → MatR n) (x : Model n) (u v : VecR n) :
    tensorR (curvature G x) u v = -tensorR (curvature G x) v u := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [split_vec u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun i _ => scale_zeroR _ ?_
  rw [split_vec v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun j _ => scale_zeroR _ ?_
  refine LinearMap.ext fun w => ?_
  rw [split_vec w, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul]
  apply scale_zeroR
  funext a
  rw [LinearMap.add_apply, Pi.add_apply, tensor_unit, tensor_unit, Pi.zero_apply,
    curv_anti x a i j k, neg_add_cancel]

private lemma chart_skew (h : RegularR G U) (hx : x ∈ U) (u v z w : VecR n) :
    metricR (G x) (tensorR (curvature G x) u v z) w =
      -metricR (G x) z (tensorR (curvature G x) u v w) := by
  rw [(chart_metric h hx).sym z]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [split_vec u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun i _ => scale_zeroR _ ?_
  rw [split_vec v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun j _ => scale_zeroR _ ?_
  rw [split_vec z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun k _ => scale_zeroR _ ?_
  rw [split_vec w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun l _ => scale_zeroR _ ?_
  simp only [metric_last, tensor_unit]
  exact loc_skew h hx i j k l

private lemma chart_cyc (h : RegularR G U) (hx : x ∈ U) (u v w : VecR n) :
    let T := tensorR (curvature G x)
    T u v w + T v w u + T w u v = 0 := by
  dsimp only
  rw [split_vec u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun i _ => scale_zeroR _ ?_
  rw [split_vec v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun j _ => scale_zeroR _ ?_
  rw [split_vec w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun k _ => scale_zeroR _ ?_
  funext a
  simp only [Pi.add_apply, tensor_unit, Pi.zero_apply]
  exact loc_bianchi h hx a i j k

private lemma chart_system (h : RegularR G U)
    (hp : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0)
    (hx : x ∈ U) : SystemR (metricR (G x)) (tensorR (curvature G x)) where
  toMetricR := chart_metric h hx
  alt := chart_alt G x
  skew := chart_skew h hx
  cyc := chart_cyc h hx
  deriv u v z w t := by
    rw [split_vec u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg (u i • ·) ?_
    rw [split_vec v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun j _ => congrArg (v j • ·) ?_
    have e := congrArg (fun T : TripleR (VecR n) => T z w t) (coordinate_deriv h hp hx i j)
    rw [act_apply] at e
    exact (sub_eq_zero.mp e).symm

private lemma sectional_mixed (A : MatR n) (C : RawR n) (u v w t : VecR n) :
    metricR A (tensorR C u v w) t =
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, u i * v j * w k * t b * A a b * C a i j k := by
  rw [tensorR, extend_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    extend_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, extend_apply,
    map_sum, LinearMap.sum_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, metric_apply]
  simp only [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma jac_matrix (G : Model n → MatR n) (x : Model n) (u : VecR n) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (mixR (tensorR (curvature G x)) u u) = jacobi G x (WithLp.toLp 2 u) := by
  ext a i
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change tensorR (curvature G x) (unitR i) u u a =
    ∑ j, ∑ k, u j * u k * curvature G x a i j k
  rw [tensorR, extend_unit, extend_apply, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, extend_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma unit_char {P : Polynomial ℝ}
    (ho : ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 → (jacobi G x u).charpoly = P)
    (v : VecR n) (hv : metricR (G x) v v = 1) :
    (mixR (tensorR (curvature G x)) v v).charpoly = P := by
  let b := Pi.basisFun ℝ (Fin n)
  let T := mixR (tensorR (curvature G x)) v v
  have e : (LinearMap.toMatrix b b T).charpoly = T.charpoly := by
    apply LinearMap.charpoly_toMatrix
  rw [← e, jac_matrix]
  rw [metric_apply] at hv
  exact ho (WithLp.toLp 2 v) hv

private lemma local_trace (h : RegularR G U) (hx : x ∈ U) [NeZero n] {P : Polynomial ℝ}
    (ho : ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 → (jacobi G x u).charpoly = P)
    (v : VecR n) : LinearMap.trace ℝ (VecR n) (mixR (tensorR (curvature G x)) v v) =
      -P.coeff (n - 1) * metricR (G x) v v := by
  refine all_trace (chart_metric h hx) _ _ ?_ v
  intro w hw
  rw [tr_matrix (Pi.basisFun ℝ (Fin n)), jac_matrix,
    Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, ho (WithLp.toLp 2 w) ((metric_apply (G x) w w).symm.trans hw)]

private lemma strict_local (h : RegularR G U) (hx : x ∈ U) [NeZero n] {P : Polynomial ℝ}
    (hp : P ≠ 0)
    (ho : ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 → (jacobi G x u).charpoly = P)
    (hc : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0)
    (hn : -P.coeff (n - 1) ≠ 0) (u v : Model n)
    (hi : LinearIndependent ℝ (![u, v] : Fin 2 → Model n)) :
    0 < -P.coeff (n - 1) * sectionalNumerator G x u v := by
  have s := chart_system h hc hx
  have ht := local_trace h hx ho
  have le (t : ℝ) : u.ofLp + t • v.ofLp ≠ 0 := by
    intro e
    have f : u + t • v = 0 := by
      ext i
      exact congrFun e i
    have q := Fintype.linearIndependent_iff.mp hi (![1, t] : Fin 2 → ℝ)
      (by simp [Fin.sum_univ_two, f]) 0
    exact one_ne_zero (show (1 : ℝ) = 0 from q)
  have hu : u.ofLp ≠ 0 := by simpa using le 0
  have hv : v.ofLp ≠ 0 := by
    intro e
    have f : v = 0 := by ext i; exact congrFun e i
    exact hi.ne_zero 1 f
  have hj : mixR (tensorR (curvature G x)) u.ofLp u.ofLp ≠ 0 := by
    intro e
    have a := ht u.ofLp
    rw [e, map_zero] at a
    exact mul_ne_zero hn (s.pos _ hu).ne' a.symm
  have ne := no_plane s hp (fun w hw r z hz ez => by
    rw [← unit_char ho w hw]
    have ev : Module.End.HasEigenvector (mixR (tensorR (curvature G x)) w w) r z :=
      ⟨Module.End.mem_eigenspace_iff.mpr ez, hz⟩
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (Module.End.hasEigenvalue_of_hasEigenvector ev))
      u.ofLp v.ofLp hj hv le
  have q := killing_pos s _ ht _ _ ne
  rw [sectional_mixed] at q
  exact q

end Bridge

private lemma common_sign {M : Type} [TopologicalSpace M] [ChartedSpace (Model 16) M]
    [IsManifold (𝓡 16) ∞ M] (g : SmoothMetric 16 M) (hn : ¬ IsFlat g)
    {P : Polynomial ℝ} (hp : P ≠ 0)
    (ho : ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ u : Model 16,
      (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
        (jacobi (chartMetric g p) x u).charpoly = P)
    (hc : ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ a l i j k,
      covariantCurvature (chartMetric g p) x a l i j k = 0) :
    SectionalSign g (fun s => 0 < s) ∨ SectionalSign g (fun s => s < 0) := by
  have ne : -P.coeff (16 - 1) ≠ 0 := by
    intro e
    apply hn
    intro p x hx a i j k
    have h := loc_chart g p
    have s := chart_system h (hc p) hx
    have ht := local_trace h hx (ho p x hx)
    have hz : tensorR (curvature (chartMetric g p) x) (unitR i) (unitR j) = 0 := by
      by_contra hne
      have t := killing_pos s _ ht _ _ hne
      rw [e, zero_mul] at t
      exact lt_irrefl _ t
    rw [← tensor_unit (curvature (chartMetric g p) x) i j k a, hz,
      LinearMap.zero_apply, Pi.zero_apply]
  rcases lt_or_gt_of_ne ne with hs | hs
  · right
    intro p x hx u v hi
    have e := strict_local (loc_chart g p) hx hp (ho p x hx) (hc p) ne u v hi
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hs.le h)) e
  · left
    intro p x hx u v hi
    have e := strict_local (loc_chart g p) hx hp (ho p x hx) (hc p) ne u v hi
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le h)) e

end

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro M _ _ _ _ _ _ _ g hn _ hP hc
  obtain ⟨P, hp, -, -, ho⟩ := hP
  exact common_sign g hn hp.ne_zero ho hc
