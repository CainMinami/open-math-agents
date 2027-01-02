import OMAStatements.S_mo_495435
import Mathlib

-- Reduction mo-495435.R1 of Polyhedral approximation of Fubini--Study metric
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_495435_R1

/-!
Reduce approximation to finite tests on a fixed complex for each accuracy
and the classical polyhedral curvature criterion.

For H1, X and Y are arbitrary finite samples. Only their images are tested.
The maps, angle data and face operators may change with the samples and the
positive additive tolerance. The complex and bound B must stay fixed at
this scale. The cross inequalities use the ambient norm of the realization
and a coarse constant B. Only within one simplex do we ask for a sharp
comparison, using the squared chord 1 - tr(PQ) and a Euclidean quadratic form.

For H2, p and q put the perpendicular feet of the two opposite vertices
in the plane of a triangle. The last equality identifies the internal
dihedral angle. This is the closed manifold case of the link criterion
in Panov and Petrunin, Ramification conjecture and Hirzebruch's property
of line arrangements, Prop. 3.1, https://arxiv.org/abs/1312.6856.
This geometric implication remains a hypothesis here.
-/

open Filter Geometry Set
open scoped BigOperators ENNReal Topology RealInnerProductSpace
open OMA.S_mo_495435
open scoped Classical

def H1 : Prop :=
  ∀ L : ℝ, 1 < L → ∃ (m : ℕ) (K : SimplicialComplex ℝ (E m))
    (hK : K.faces.Finite) (B : ℝ), 0 < B ∧
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 5) ∧
    ∀ (X : Finset K.space) (Y : Finset ProjectivePlane), ∀ e : ℝ, 0 < e →
      ∃ (A : Finset (E m) → Metric.closedBall (0 : E m →L[ℝ] E m) B)
        (f : K.space → ProjectivePlane) (g : ProjectivePlane → K.space),
        (∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ u ∈ s, ∀ v ∈ s, u ∈ t → v ∈ t →
          ‖(A s).val (u-v)‖ ≤ ‖(A t).val (u-v)‖ + e) ∧
        (∀ r ∈ K.faces, r.card = 3 →
          let S := hK.toFinset.filter fun t => r ⊆ t ∧ t.card = 5
          ∃ a : Finset (E m) → Set.Icc (0:ℝ) Real.pi,
            (∑ t ∈ S, (a t).val) ≤ 2 * Real.pi + e ∧
            ∀ t ∈ S, ∃ i ∈ t, ∃ j ∈ t, i ∉ r ∧ j ∉ r ∧ i ≠ j ∧
              ∃ p q : Metric.closedBall (0 : E m) B,
              p.val ∈ affineSpan ℝ (r : Set (E m)) ∧ q.val ∈ affineSpan ℝ (r : Set (E m)) ∧
              let u := (A t).val (i-p.val)
              let v := (A t).val (j-q.val)
              (∀ x ∈ r, ∀ y ∈ r, let w := (A t).val (x-y)
                |⟪u,w⟫| ≤ e ∧ |⟪v,w⟫| ≤ e) ∧
              |⟪u,v⟫ - Real.cos (a t).val * ‖u‖ * ‖v‖| ≤ e) ∧
        let c := fun p q : ProjectivePlane => 1 - (Matrix.trace (p.val * q.val)).re
        (∀ x ∈ X, ∀ y ∈ Y,
          ‖x.val - (g y).val‖^2 ≤ B * c (f x) y + e ∧ c (f x) y ≤ B * ‖x.val - (g y).val‖^2 + e) ∧
        ∀ s ∈ K.faces, ∀ x ∈ X, ∀ y ∈ X, x.val ∈ convexHull ℝ (s : Set (E m)) →
          y.val ∈ convexHull ℝ (s : Set (E m)) →
          let a := ‖(A s).val (x.val - y.val)‖^2
          a ≤ L * c (f x) (f y) + e ∧ c (f x) (f y) ≤ L * a + e

def H2 : Prop :=
  ∀ (m : ℕ) (K : SimplicialComplex ℝ (E m)) (A : Finset (E m) → E m →L[ℝ] E m)
    (hK : K.faces.Finite) (h : K.space ≃ₜ ProjectivePlane) (d : MetricSpace ProjectivePlane),
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 5) →
    (∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => A s v.val)) →
    (∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ x y : E m,
      x ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m)) →
      y ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m)) →
      ‖A s (x-y)‖ = ‖A t (x-y)‖) →
    (∀ x y : K.space, ENNReal.ofReal (d.dist (h x) (h y)) = sInf (chainLengths K A x.val y.val)) →
    (∀ r ∈ K.faces, r.card = 3 →
      let S := hK.toFinset.filter fun t => r ⊆ t ∧ t.card = 5
      ∃ a : Finset (E m) → Set.Icc (0:ℝ) Real.pi,
        (∑ t ∈ S, (a t).val) ≤ 2 * Real.pi ∧
        ∀ t ∈ S, ∃ i ∈ t, ∃ j ∈ t, i ∉ r ∧ j ∉ r ∧ i ≠ j ∧
          ∃ p q : E m,
          p ∈ affineSpan ℝ (r : Set (E m)) ∧ q ∈ affineSpan ℝ (r : Set (E m)) ∧
          let u := A t (i-p)
          let v := A t (j-q)
          (∀ x ∈ r, ∀ y ∈ r, let w := A t (x-y)
            ⟪u,w⟫ = 0 ∧ ⟪v,w⟫ = 0) ∧
          ⟪u,v⟫ = Real.cos (a t).val * ‖u‖ * ‖v‖) → HasNonnegativeCurvature d

-- Lift projectors to the unit sphere and align phases to realize a shortest angle.

open InnerProductGeometry
private lemma trace_proj (u v : CVector) :
    (Matrix.trace (projection u * projection v)).re = ‖inner ℂ u v‖ ^ 2 := by
  have h : Matrix.trace (projection u * projection v) =
      (inner ℂ v u) * (inner ℂ u v) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, projection, PiLp.inner_apply,
      RCLike.inner_apply, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, ← inner_conj_symm, Complex.normSq_eq_conj_mul_self.symm,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma fs_lift {x y : ProjectivePlane} {u v : CVector}
    (hu : x.val = projection u) (hv : y.val = projection v) :
    fubiniStudyDist x y = Real.arccos ‖inner ℂ u v‖ := by
  rw [fubiniStudyDist, hu, hv, trace_proj, Real.sqrt_sq (norm_nonneg _)]

private lemma fs_comm (x y : ProjectivePlane) :
    fubiniStudyDist x y = fubiniStudyDist y x := by
  obtain ⟨u, _, hu⟩ := x.property
  obtain ⟨v, _, hv⟩ := y.property
  rw [fs_lift hu hv, fs_lift hv hu, norm_inner_symm]

private lemma fs_self (x : ProjectivePlane) : fubiniStudyDist x x = 0 := by
  obtain ⟨u, h, hu⟩ := x.property
  rw [fs_lift hu hu, inner_self_eq_norm_sq_to_K, h]
  simp

private lemma real_ip (u v : CVector) : ⟪u,v⟫ = (inner ℂ u v).re := by
  have h := norm_add_sq (𝕜 := ℂ) u v
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (inner ℂ u v).re + ‖v‖ ^ 2 at h
  linarith [norm_add_sq_real u v]

private lemma align (u : CVector) (y : ProjectivePlane) :
    ∃ v : CVector, ‖v‖ = 1 ∧ y.val = projection v ∧ ⟪u, v⟫ = ‖inner ℂ u v‖ := by
  obtain ⟨w, hw, hy⟩ := y.property
  have phase (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · exact ⟨1, norm_one, by simp [hz]⟩
    refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
  obtain ⟨c, hc, hc'⟩ := phase (inner ℂ u w)
  refine ⟨c • w, by rw [norm_smul, hc, hw, one_mul], ?_, ?_⟩
  · rw [hy]
    ext i j : 1
    simp only [projection, PiLp.smul_apply, smul_eq_mul, star_mul, Complex.star_def]
    have he : c * (starRingEnd ℂ) c = 1 := by rw [Complex.mul_conj', hc]; norm_num
    linear_combination -(w i * (starRingEnd ℂ) (w j)) * he
  · rw [real_ip, inner_smul_right, hc']
    simp

private lemma le_angle {x y : ProjectivePlane} {u v : CVector} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x.val = projection u) (hy : y.val = projection v) :
    fubiniStudyDist x y ≤ angle u v := by
  rw [fs_lift hx hy, angle, hu, hv, one_mul, div_one, real_ip]
  exact Real.arccos_le_arccos (Complex.re_le_norm _)

private lemma eq_angle {x y : ProjectivePlane} {u v : CVector} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x.val = projection u) (hy : y.val = projection v) (h : ⟪u,v⟫ = ‖inner ℂ u v‖) :
    fubiniStudyDist x y = angle u v := by
  rw [fs_lift hx hy, angle, hu, hv, one_mul, div_one, h]

private lemma fs_triangle (x y z : ProjectivePlane) :
    fubiniStudyDist x z ≤ fubiniStudyDist x y + fubiniStudyDist y z := by
  obtain ⟨v,hv,hy⟩ := y.property
  obtain ⟨u,hu,hx,a⟩ := align v x
  obtain ⟨w,hw,hz,b⟩ := align v z
  rw [fs_comm x y, eq_angle hv hu hy hx a, angle_comm v u, eq_angle hv hw hy hz b]
  exact (le_angle hu hw hx hz).trans (angle_le_angle_add_angle _ _ _)

private lemma fs_nonneg (x y : ProjectivePlane) : 0 ≤ fubiniStudyDist x y :=
  Real.arccos_nonneg _

private lemma fs_sep {x y : ProjectivePlane} (e : fubiniStudyDist x y = 0) : x = y := by
  obtain ⟨u,hu,hx⟩ := x.property
  obtain ⟨v,hv,hy,h⟩ := align u y
  rw [eq_angle hu hv hx hy h] at e
  have hh := inner_eq_cos_angle_of_norm_eq_one hu hv
  rw [e, Real.cos_zero] at hh
  have uv : ‖u-v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hh, hu, hv]; norm_num
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp uv))
  exact Subtype.ext (hx.trans (he ▸ hy.symm))

private lemma half_angle {u v : CVector} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : 0 < ‖u+v‖) :
    angle u (u+v) = angle u v / 2 := by
  have hd := angle_nonneg u v
  have hb := angle_le_pi u v
  have ha := inner_eq_cos_angle_of_norm_eq_one hu hv
  have hn := norm_add_sq_real u v
  rw [hu, hv] at hn
  have e : (1 + Real.cos (angle u v)) / 2 = (‖u+v‖ / 2)^2 := by rw [← ha]; linarith
  have f : ⟪u,u+v⟫ / (‖u‖ * ‖u+v‖) = Real.cos (angle u v / 2) := by
    rw [Real.cos_half (by linarith [Real.pi_pos]) hb, e,
      Real.sqrt_sq (by positivity), hu, one_mul, inner_add_right, real_inner_self_eq_norm_sq, hu]
    apply (div_eq_iff hp.ne').mpr
    linarith
  rw [angle, f, Real.arccos_cos (by linarith) (by linarith)]

private lemma fs_mid (x y : ProjectivePlane) :
    ∃ z, fubiniStudyDist x z ≤ fubiniStudyDist x y / 2 ∧
         fubiniStudyDist z y ≤ fubiniStudyDist x y / 2 := by
  obtain ⟨u,hu,hx⟩ := x.property
  obtain ⟨v,hv,hy,h⟩ := align u y
  have hp : 0 < ‖u+v‖ := by
    have ha := norm_add_sq_real u v
    rw [hu,hv,h] at ha
    nlinarith [norm_nonneg (u+v), norm_nonneg (inner ℂ u v)]
  let w := ‖u+v‖⁻¹ • (u+v)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  let z : ProjectivePlane := ⟨projection w, w, hw, rfl⟩
  have hz : z.val = projection w := rfl
  rw [eq_angle hu hv hx hy h]
  refine ⟨z, (le_angle hu hw hx hz).trans ?_, ?_⟩
  · unfold w
    rw [angle_smul_right_of_pos _ _ (inv_pos.mpr hp), half_angle hu hv hp]
  · rw [fs_comm]
    apply (le_angle hv hw hy hz).trans
    unfold w
    rw [angle_smul_right_of_pos _ _ (inv_pos.mpr hp), add_comm u v, angle_comm u v,
      half_angle hv hu (by rwa [add_comm])]

private lemma fs_cont (x : ProjectivePlane) : Continuous (fubiniStudyDist x) := by
  unfold fubiniStudyDist
  apply Real.continuous_arccos.comp
  apply Real.continuous_sqrt.comp
  apply Complex.continuous_re.comp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_subtype_val.matrix_elem j i)

private lemma fs_compact : IsCompact (Set.univ : Set ProjectivePlane) := by
  have hc : Continuous projection := by
    apply continuous_matrix
    intro i j
    simp only [projection, Complex.star_def]
    fun_prop
  have eq : {P : CMatrix | ∃ v : CVector, ‖v‖ = 1 ∧ P = projection v} =
      projection '' Metric.sphere (0 : CVector) 1 := by
    ext p
    simp [eq_comm]
  have hc' := (isCompact_sphere (0 : CVector) 1).image hc
  rw [← eq] at hc'
  exact @isCompact_univ _ _ (isCompact_iff_compactSpace.mp hc')

private lemma fs_ball (x : ProjectivePlane) {s : Set ProjectivePlane} (hs : s ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, fubiniStudyDist x y < r → y ∈ s := by
  obtain ⟨t, ht, ho, hx⟩ := mem_nhds_iff.mp hs
  by_cases he : tᶜ.Nonempty
  · have hco : IsCompact tᶜ := fs_compact.of_isClosed_subset ho.isClosed_compl (subset_univ _)
    obtain ⟨y,hy,hm⟩ := hco.exists_isMinOn he (fs_cont x).continuousOn
    refine ⟨_, (fs_nonneg x y).lt_of_ne ?_, fun z hz => ht (Classical.byContradiction fun hn =>
      hz.not_ge (hm (show z ∈ tᶜ from hn)))⟩
    intro hz
    exact hy (fs_sep hz.symm ▸ hx)
  · exact ⟨1, one_pos, fun z _ => ht (Classical.byContradiction fun hn => he ⟨z, hn⟩)⟩

private lemma fs_advance (x y : ProjectivePlane) (h : x ≠ y) {s : Set ProjectivePlane}
    (hs : s ∈ 𝓝 x) :
    ∃ z ∈ s, fubiniStudyDist x z + fubiniStudyDist z y ≤ fubiniStudyDist x y ∧
      fubiniStudyDist z y < fubiniStudyDist x y := by
  obtain ⟨r,hr,hb⟩ := fs_ball x hs
  have aux (k : ℕ) : ∃ w, fubiniStudyDist x w + fubiniStudyDist w y ≤ fubiniStudyDist x y ∧
      0 < fubiniStudyDist x w ∧ 2 ^ k * fubiniStudyDist x w ≤ fubiniStudyDist x y := by
    induction k with
    | zero =>
      refine ⟨y, by simp [fs_self], (fs_nonneg x y).lt_of_ne fun e => h (fs_sep e.symm), by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, hp, he⟩ := ih
      obtain ⟨z, ha, hb'⟩ := fs_mid x w
      refine ⟨z, by linarith [fs_triangle z w y], by linarith [fs_triangle x z w], ?_⟩
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by linarith : 2 * fubiniStudyDist x z ≤ fubiniStudyDist x w)
        (by positivity)).trans he
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (fubiniStudyDist x y / r) (by norm_num : (1:ℝ) < 2)
  obtain ⟨w, hw, hp, he⟩ := aux k
  exact ⟨w, hb w (lt_of_mul_lt_mul_left (he.trans_lt ((div_lt_iff₀ hr).mp hk))
    (by positivity)), hw, by linarith⟩

-- A shortest-path argument using compactness and arbitrarily short initial pieces.
private lemma local_bound {L : ℝ} (hL : 0 ≤ L) (f : ProjectivePlane → ℝ≥0∞)
    (h : ∀ u, ∀ᶠ v in 𝓝 u,
      f v ≤ f u + ENNReal.ofReal (L * fubiniStudyDist u v) ∧
      f u ≤ f v + ENNReal.ofReal (L * fubiniStudyDist u v)) (x y : ProjectivePlane) :
    f y ≤ f x + ENNReal.ofReal (L * fubiniStudyDist x y) := by
  let S := {z | f z ≤ f x + ENNReal.ofReal (L * fubiniStudyDist x z) ∧
    fubiniStudyDist x z + fubiniStudyDist y z ≤ fubiniStudyDist x y}
  have hx : x ∈ S := by simp [S, fs_self, fs_comm y x]
  have hc : IsClosed S := by
    rw [isClosed_iff_frequently]
    intro u hu
    have ct : Continuous fun z =>
        f x + ENNReal.ofReal (L * fubiniStudyDist x z) +
          ENNReal.ofReal (L * fubiniStudyDist u z) :=
      (continuous_const.add (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (fs_cont x)))).add
        (ENNReal.continuous_ofReal.comp (continuous_const.mul (fs_cont u)))
    have b := ge_of_tendsto_of_frequently (ct.tendsto u)
      ((hu.and_eventually (h u)).mono fun v ⟨hv, _, hv'⟩ =>
        hv'.trans (add_le_add_left (show f v ≤ f x + ENNReal.ofReal (L * fubiniStudyDist x v) from hv.1) _))
    refine ⟨?_, le_of_tendsto_of_frequently (((fs_cont x).add (fs_cont y)).tendsto u)
      (hu.mono fun _ hv => hv.2)⟩
    simpa [fs_self] using b
  have co := fs_compact.of_isClosed_subset hc (subset_univ _)
  obtain ⟨u,hu,hm⟩ := co.exists_isMinOn ⟨x,hx⟩ (fs_cont y).continuousOn
  suffices u = y by subst u; exact hu.1
  by_contra hn
  obtain ⟨v,hv,he,hd⟩ := fs_advance u y hn (h u)
  rw [fs_comm u y, fs_comm v y] at he hd
  apply hd.not_ge
  apply hm
  have eq := hu.2
  constructor
  · apply hv.1.trans
    apply (add_le_add_left hu.1 _).trans
    rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hL (fs_nonneg x u))
      (mul_nonneg hL (fs_nonneg u v)), ← mul_add]
    exact add_le_add_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by linarith [fs_triangle x v y, fs_comm v y]) hL)) _
  · linarith [fs_triangle x u v]

section
variable {m : ℕ} (K : SimplicialComplex ℝ (E m)) (A : Finset (E m) → E m →L[ℝ] E m)

private lemma chain_zero (x : E m) : sInf (chainLengths K A x x) = 0 := by
  apply le_antisymm _ bot_le
  apply sInf_le
  exact ⟨0, fun _ => x, Fin.elim0, rfl, rfl, fun j => Fin.elim0 j, by simp⟩

private lemma chain_extend (x y z : E m) (s : Finset (E m)) (hs : s ∈ K.faces)
    (hy : y ∈ convexHull ℝ (s : Set (E m))) (hz : z ∈ convexHull ℝ (s : Set (E m))) :
    sInf (chainLengths K A x z) ≤
      sInf (chainLengths K A x y) + ENNReal.ofReal ‖A s (z-y)‖ := by
  rw [ENNReal.sInf_add]
  refine le_iInf fun r => le_iInf fun hr => sInf_le ?_
  obtain ⟨k,p,t,hp,hq,ht,rfl⟩ := hr
  let q : Fin (k+1+1) → E m := Fin.snoc p z
  let u : Fin (k+1) → Finset (E m) := Fin.snoc t s
  have hq0 (j : Fin (k+1)) : q j.castSucc = p j := Fin.snoc_castSucc _ _ _
  have hu0 (j : Fin k) : u j.castSucc = t j := Fin.snoc_castSucc _ _ _
  have hq1 : q (Fin.last (k+1)) = z := Fin.snoc_last _ _
  have hu1 : u (Fin.last k) = s := Fin.snoc_last _ _
  refine ⟨k+1,q,u,?_,hq1,?_,?_⟩
  · exact (hq0 0).trans hp
  · intro j
    induction j using Fin.lastCases with
    | last => rw [hu1, Fin.succ_last, hq1, hq0, hq]; exact ⟨hs,hy,hz⟩
    | cast j => rw [hu0, hq0, Fin.succ_castSucc, hq0]; exact ht j
  · rw [Fin.sum_univ_castSucc, hu1, Fin.succ_last, hq1, hq0, hq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hu0, hq0, Fin.succ_castSucc, hq0]

private lemma chain_bound (f : E m → ℝ≥0∞)
    (h : ∀ s ∈ K.faces, ∀ u v : E m, u ∈ convexHull ℝ (s : Set (E m)) →
      v ∈ convexHull ℝ (s : Set (E m)) → f v ≤ f u + ENNReal.ofReal ‖A s (v-u)‖)
    (x y : E m) : f y ≤ f x + sInf (chainLengths K A x y) := by
  rw [add_comm, ENNReal.sInf_add]
  refine le_iInf fun r => le_iInf fun hr => ?_
  obtain ⟨k,p,t,hp,hq,ht,rfl⟩ := hr
  rw [← hp, ← hq, add_comm]
  clear hp hq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    have a := h _ (ht (Fin.last k)).1 _ _ (ht (Fin.last k)).2.1 (ht (Fin.last k)).2.2
    rw [Fin.succ_last] at a
    apply a.trans
    apply add_le_add_left
    have b := ih (fun j => p j.castSucc) (fun j => t j.castSucc) (by
      intro j
      simpa only [Fin.succ_castSucc] using ht j.castSucc)
    simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using b

private lemma chain_tri (x y z : E m) :
    sInf (chainLengths K A x z) ≤ sInf (chainLengths K A x y) + sInf (chainLengths K A y z) :=
  chain_bound K A (fun t => sInf (chainLengths K A x t))
    (fun s hs u v => chain_extend K A x u v s hs) y z

private lemma chain_face (x y : E m) (s : Finset (E m)) (hs : s ∈ K.faces)
    (hx : x ∈ convexHull ℝ (s : Set (E m))) (hy : y ∈ convexHull ℝ (s : Set (E m))) :
    sInf (chainLengths K A x y) ≤ ENNReal.ofReal ‖A s (y-x)‖ := by
  simpa only [chain_zero, zero_add] using chain_extend K A x x y s hs hx hy

private lemma chain_symm_le (x y : E m) :
    sInf (chainLengths K A y x) ≤ sInf (chainLengths K A x y) := by
  rw [← zero_add (sInf (chainLengths K A x y)), ← chain_zero K A x]
  apply chain_bound K A (fun z => sInf (chainLengths K A z x)) _ x y
  intro s hs u v hu hv
  apply (chain_tri K A v u x).trans
  rw [add_comm]
  apply add_le_add_right
  have e : ‖A s (u - v)‖ = ‖A s (v - u)‖ := by
    rw [← neg_sub, map_neg, norm_neg]
  exact (chain_face K A v u s hs hv hu).trans (by rw [e])

variable (h : K.space ≃ₜ ProjectivePlane)

private lemma nearby_face (hK : K.faces.Finite) (x : ProjectivePlane) :
    ∀ᶠ y in 𝓝 x, ∃ s ∈ K.faces, (h.symm x).val ∈ convexHull ℝ (s : Set (E m)) ∧
      (h.symm y).val ∈ convexHull ℝ (s : Set (E m)) := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ s ∈ K.faces, (h.symm y).val ∈ convexHull ℝ (s : Set (E m)) →
      (h.symm x).val ∈ convexHull ℝ (s : Set (E m)) := by
    apply hK.eventually_all.mpr
    intro s _
    by_cases hx : (h.symm x).val ∈ convexHull ℝ (s : Set (E m))
    · exact Eventually.of_forall fun _ _ => hx
    have hc := ((s.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
      (continuous_subtype_val.comp h.symm.continuous)).isOpen_compl
    exact (eventually_mem_set.mpr (hc.mem_nhds hx)).mono fun _ hy e => (hy e).elim
  filter_upwards [ev] with y hy
  obtain ⟨s, hs, hsy⟩ := SimplicialComplex.mem_space_iff.mp (h.symm y).property
  exact ⟨s, hs, hy s hs hsy, hsy⟩

private lemma chain_upper {L : ℝ} (hL : 0 ≤ L) (hK : K.faces.Finite)
    (hc : ∀ s ∈ K.faces, ∀ x y : ProjectivePlane,
      (h.symm x).val ∈ convexHull ℝ (s : Set (E m)) →
      (h.symm y).val ∈ convexHull ℝ (s : Set (E m)) →
      ‖A s ((h.symm y).val - (h.symm x).val)‖ ≤ L * fubiniStudyDist x y)
    (x y : ProjectivePlane) :
    sInf (chainLengths K A (h.symm x).val (h.symm y).val) ≤
      ENNReal.ofReal (L * fubiniStudyDist x y) := by
  let f := fun z => sInf (chainLengths K A (h.symm x).val (h.symm z).val)
  suffices f y ≤ f x + ENNReal.ofReal (L * fubiniStudyDist x y) by
    simpa only [f, chain_zero, zero_add] using this
  apply local_bound hL
  intro u
  filter_upwards [nearby_face K h hK u] with v hv
  obtain ⟨s,hs,hu,hv'⟩ := hv
  constructor
  · exact (chain_extend K A _ _ _ s hs hu hv').trans
      (add_le_add_right (ENNReal.ofReal_le_ofReal (hc s hs u v hu hv')) _)
  · rw [fs_comm]
    exact (chain_extend K A _ _ _ s hs hv' hu).trans
      (add_le_add_right (ENNReal.ofReal_le_ofReal (hc s hs v u hv' hu)) _)

private lemma chain_lower {L : ℝ} (hL : 0 < L)
    (hc : ∀ s ∈ K.faces, ∀ x y : ProjectivePlane,
      (h.symm x).val ∈ convexHull ℝ (s : Set (E m)) →
      (h.symm y).val ∈ convexHull ℝ (s : Set (E m)) →
      fubiniStudyDist x y ≤ L * ‖A s ((h.symm y).val - (h.symm x).val)‖)
    (x y : ProjectivePlane) :
    ENNReal.ofReal (fubiniStudyDist x y / L) ≤
      sInf (chainLengths K A (h.symm x).val (h.symm y).val) := by
  classical
  let g : E m → ProjectivePlane := fun z => if he : z ∈ K.space then h ⟨z,he⟩ else x
  have gh (z : ProjectivePlane) : g (h.symm z).val = z := by
    simp only [g, dif_pos (h.symm z).property]
    exact h.apply_symm_apply z
  have hg (s : Finset (E m)) (hs : s ∈ K.faces) (z : E m)
      (hz : z ∈ convexHull ℝ (s : Set (E m))) : (h.symm (g z)).val = z := by
    have he := SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hz⟩
    simp only [g, dif_pos he, Homeomorph.symm_apply_apply]
  let f := fun z => ENNReal.ofReal (fubiniStudyDist x (g z) / L)
  suffices f (h.symm y).val ≤ f (h.symm x).val +
      sInf (chainLengths K A (h.symm x).val (h.symm y).val) by
    simpa [f, gh, fs_self] using this
  apply chain_bound
  intro s hs u v hu hv
  have e := hc s hs (g u) (g v) (by rwa [hg s hs u hu]) (by rwa [hg s hs v hv])
  rw [hg s hs u hu, hg s hs v hv, mul_comm L] at e
  unfold f
  rw [← ENNReal.ofReal_add (div_nonneg (fs_nonneg _ _) hL.le) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact ((div_le_div_of_nonneg_right (fs_triangle x (g u) (g v)) hL.le).trans
    (by rw [add_div]; exact add_le_add_right ((div_le_iff₀ hL).mpr e) _))

end

private lemma same_topology {D : ProjectivePlane → ProjectivePlane → ℝ}
    {L : ℝ} (hL : 0 < L) (b : ∀ x y, D x y ≤ L * fubiniStudyDist x y ∧
      fubiniStudyDist x y ≤ L * D x y) (s : Set ProjectivePlane) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, D x y < r → y ∈ s := by
  rw [isOpen_iff_mem_nhds]
  constructor
  · intro hs x hx
    obtain ⟨r,hr,he⟩ := fs_ball x (hs x hx)
    refine ⟨r/L, div_pos hr hL, fun y hy => he y ((b x y).2.trans_lt ?_)⟩
    rwa [mul_comm, ← lt_div_iff₀ hL]
  · intro hs x hx
    obtain ⟨r,hr,he⟩ := hs x hx
    have hp : L * fubiniStudyDist x x < r := by simpa [fs_self] using hr
    exact mem_of_superset ((isOpen_lt (continuous_const.mul (fs_cont x))
      (continuous_const (y := r))).mem_nhds hp) (fun y hy => he y ((b x y).1.trans_lt hy))

private lemma glued_metric {m : ℕ} (K : SimplicialComplex ℝ (E m))
    (A : Finset (E m) → E m →L[ℝ] E m) (h : K.space ≃ₜ ProjectivePlane)
    {L : ℝ} (hL : 0 < L) (hK : K.faces.Finite)
    (hc : ∀ s ∈ K.faces, ∀ x y : ProjectivePlane,
      (h.symm x).val ∈ convexHull ℝ (s : Set (E m)) →
      (h.symm y).val ∈ convexHull ℝ (s : Set (E m)) →
      ‖A s ((h.symm y).val - (h.symm x).val)‖ ≤ L * fubiniStudyDist x y ∧
      fubiniStudyDist x y ≤ L * ‖A s ((h.symm y).val - (h.symm x).val)‖) :
    ∃ d : MetricSpace ProjectivePlane,
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ProjectivePlane) ∧
      (∀ x y : K.space, ENNReal.ofReal (d.dist (h x) (h y)) = sInf (chainLengths K A x.val y.val)) ∧
      ∀ x y, d.dist x y ≤ L * fubiniStudyDist x y ∧ fubiniStudyDist x y ≤ L * d.dist x y := by
  let D (x y : ProjectivePlane) := sInf (chainLengths K A (h.symm x).val (h.symm y).val)
  have up (x y) : D x y ≤ ENNReal.ofReal (L * fubiniStudyDist x y) :=
    chain_upper K A h hL.le hK (fun s hs a b ha hb => (hc s hs a b ha hb).1) x y
  have fin (x y) : D x y ≠ ∞ := ((up x y).trans_lt ENNReal.ofReal_lt_top).ne
  let r := fun x y => (D x y).toReal
  have b (x y) : r x y ≤ L * fubiniStudyDist x y ∧ fubiniStudyDist x y ≤ L * r x y := by
    constructor
    · have hu := (ENNReal.toReal_le_toReal (fin x y) ENNReal.ofReal_ne_top).mpr (up x y)
      rwa [ENNReal.toReal_ofReal (mul_nonneg hL.le (fs_nonneg x y))] at hu
    · have hl := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (fin x y)).mpr
        (chain_lower K A h hL (fun s hs a b ha hb => (hc s hs a b ha hb).2) x y)
      rw [ENNReal.toReal_ofReal (div_nonneg (fs_nonneg _ _) hL.le), div_le_iff₀ hL, mul_comm] at hl
      exact hl
  have self (x) : r x x = 0 := by simp [r,D,chain_zero]
  have sym (x y) : r x y = r y x := by
    apply congrArg ENNReal.toReal
    exact le_antisymm (chain_symm_le K A _ _) (chain_symm_le K A _ _)
  have tri (x y z) : r x z ≤ r x y + r y z := by
    unfold r
    rw [← ENNReal.toReal_add (fin x y) (fin y z), ENNReal.toReal_le_toReal (fin x z)
      (ENNReal.add_ne_top.mpr ⟨fin x y,fin y z⟩)]
    exact chain_tri K A _ _ _
  have sep (x y) (e : r x y = 0) : x = y := by
    have he := (b x y).2
    rw [e,mul_zero] at he
    exact fs_sep (le_antisymm he (fs_nonneg x y))
  refine ⟨MetricSpace.ofDistTopology r self sym tri (same_topology hL b) sep, rfl, ?_, b⟩
  intro x y
  change ENNReal.ofReal (D (h x) (h y)).toReal = _
  rw [ENNReal.ofReal_toReal (fin _ _)]
  simp only [D, Homeomorph.symm_apply_apply]


-- Closed constraints and compact witnesses for finite simultaneous tests.

private lemma closed_all {Z : Type} [TopologicalSpace Z] {I : Sort _} {P : Z → I → Prop}
    (h : ∀ i, IsClosed {z | P z i}) : IsClosed {z | ∀ i, P z i} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

private lemma closed_and {Z : Type} [TopologicalSpace Z] {P Q : Z → Prop}
    (h : IsClosed {z | P z}) (g : IsClosed {z | Q z}) :
    IsClosed {z | P z ∧ Q z} := h.inter g

private lemma closed_select {Z I : Type} [TopologicalSpace Z] {P : Z → I → Prop}
    (s : Finset I) (h : ∀ i, IsClosed {z | P z i}) :
    IsClosed {z | ∃ i ∈ s, P z i} := by
  have e : {z | ∃ i ∈ s, P z i} = ⋃ i ∈ (s : Set I), {z | P z i} := by
    ext; simp
  exact e.symm ▸ s.finite_toSet.isClosed_biUnion fun i _ => h i

private lemma closed_fix {Z : Type} [TopologicalSpace Z] (p : Prop) :
    IsClosed {_z : Z | p} := by
  by_cases hp : p <;> simp [hp]

private lemma closed_ex {Z I : Type} [TopologicalSpace Z] [TopologicalSpace I] [CompactSpace I]
    {P : Z → I → Prop} (h : IsClosed {z : Z × I | P z.1 z.2}) :
    IsClosed {z | ∃ i : I, P z i} := by
  have hh := isClosedMap_fst_of_compactSpace _ h
  convert hh using 1
  ext z
  simp

set_option maxHeartbeats 1000000 in
private lemma closed_ridges {Z : Type} [TopologicalSpace Z] {m : ℕ}
    (K : SimplicialComplex ℝ (E m)) (hK : K.faces.Finite) {B : ℝ}
    (A : Z → Finset (E m) → Metric.closedBall (0 : E m →L[ℝ] E m) B) (e : Z → ℝ)
    (hA : Continuous A) (he : Continuous e) :
    IsClosed {z | (∀ r ∈ K.faces, r.card = 3 →
          let S := hK.toFinset.filter fun t => r ⊆ t ∧ t.card = 5
          ∃ a : Finset (E m) → Set.Icc (0:ℝ) Real.pi,
            (∑ t ∈ S, (a t).val) ≤ 2 * Real.pi + e z ∧
            ∀ t ∈ S, ∃ i ∈ t, ∃ j ∈ t, i ∉ r ∧ j ∉ r ∧ i ≠ j ∧
              ∃ p q : Metric.closedBall (0 : E m) B,
              p.val ∈ affineSpan ℝ (r : Set (E m)) ∧ q.val ∈ affineSpan ℝ (r : Set (E m)) ∧
              let u := (A z t).val (i-p.val)
              let v := (A z t).val (j-q.val)
              (∀ x ∈ r, ∀ y ∈ r, let w := (A z t).val (x-y)
                |⟪u,w⟫| ≤ e z ∧ |⟪v,w⟫| ≤ e z) ∧
              |⟪u,v⟫ - Real.cos (a t).val * ‖u‖ * ‖v‖| ≤ e z)} := by
  apply closed_all
  intro r
  apply closed_all
  intro _
  apply closed_all
  intro _
  apply closed_ex
  apply closed_and
  · apply isClosed_le
    · exact continuous_finsetSum _ (fun t _ => continuous_subtype_val.comp
        ((continuous_apply t).comp continuous_snd))
    · exact continuous_const.add (he.comp continuous_fst)
  apply closed_all
  intro t
  apply closed_all
  intro _
  apply closed_select
  intro i
  apply closed_select
  intro j
  refine closed_and (closed_fix _) (closed_and (closed_fix _) (closed_and (closed_fix _) ?_))
  apply closed_ex
  apply closed_ex
  have hf := (affineSpan ℝ (r : Set (E m))).closed_of_finiteDimensional
  apply closed_and (hf.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  apply closed_and (hf.preimage (continuous_subtype_val.comp continuous_snd))
  dsimp only
  apply closed_and
  · apply closed_all
    intro x
    apply closed_all
    intro _
    apply closed_all
    intro y
    apply closed_all
    intro _
    apply closed_and <;> apply isClosed_le <;> fun_prop
  · apply isClosed_le <;> fun_prop

-- Test an arbitrary finite collection of restrictions at arbitrarily small error.
private lemma finite_to_exact {P Q W : Type} [TopologicalSpace W] [CompactSpace W]
    (T : Finset P → Finset Q → ℝ → W → Prop)
    (hc : ∀ X Y, IsClosed {z : ℝ × W | T X Y z.1 z.2})
    (hm : ∀ X X' Y Y' e w, X ⊆ X' → Y ⊆ Y' → T X' Y' e w → T X Y e w)
    (ht : ∀ X Y e, 0 < e → ∃ w, T X Y e w) :
    ∃ w, ∀ X Y, T X Y 0 w := by
  let I := Finset P × Finset Q × {r : ℝ // 0 < r}
  let S := fun i : I => {z : Set.Icc (0:ℝ) 1 × W |
    z.1.val ≤ i.2.2.val ∧ T i.1 i.2.1 z.1.val z.2}
  have cs (i : I) : IsClosed (S i) :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      ((hc _ _).preimage (show Continuous (fun z : Set.Icc (0:ℝ) 1 × W => (z.1.val,z.2)) by fun_prop))
  have ds : Directed (· ⊇ ·) S := by
    intro i j
    refine ⟨(i.1 ∪ j.1, i.2.1 ∪ j.2.1, ⟨min i.2.2.val j.2.2.val, lt_min i.2.2.property j.2.2.property⟩),
      ?_, ?_⟩
    · exact fun z hz => ⟨hz.1.trans (min_le_left _ _),
        hm _ _ _ _ _ _ Finset.subset_union_left Finset.subset_union_left hz.2⟩
    · exact fun z hz => ⟨hz.1.trans (min_le_right _ _),
        hm _ _ _ _ _ _ Finset.subset_union_right Finset.subset_union_right hz.2⟩
  have ns (i : I) : (S i).Nonempty := by
    have hp := lt_min zero_lt_one i.2.2.property
    obtain ⟨w,hw⟩ := ht i.1 i.2.1 _ hp
    exact ⟨(⟨_,hp.le,min_le_left _ _⟩,w), min_le_right _ _,hw⟩
  let _ : Nonempty I := ⟨(∅,∅,⟨1,one_pos⟩)⟩
  obtain ⟨⟨a,w⟩,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S ds ns (fun i => (cs i).isCompact) cs
  have h := mem_iInter.mp hz
  have h0 : a.val = 0 := by
    by_contra hn
    have ha := half_pos (lt_of_le_of_ne a.property.1 (Ne.symm hn))
    have hh : a.val ≤ a.val/2 := (h (∅,∅,⟨_,ha⟩)).1
    linarith
  refine ⟨w, fun X Y => ?_⟩
  rw [← h0]
  exact (h (X,Y,⟨1,one_pos⟩)).2

private lemma cts_chord {Z : Type} [TopologicalSpace Z] {f g : Z → ProjectivePlane}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => 1 - (Matrix.trace ((f z).val * (g z).val)).re := by
  apply continuous_const.sub
  apply Complex.continuous_re.comp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_subtype_val.comp hf).matrix_elem i j).mul
      ((continuous_subtype_val.comp hg).matrix_elem j i)

private lemma k_compact {m : ℕ} (K : SimplicialComplex ℝ (E m))
    (hK : K.faces.Finite) : CompactSpace K.space := by
  apply isCompact_iff_compactSpace.mp
  have eq : K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set (E m)) := by
    ext u
    simp only [SimplicialComplex.mem_space_iff, mem_iUnion, exists_prop]
  rw [eq]
  exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

set_option maxHeartbeats 1600000 in
private lemma realize {m : ℕ} (K : SimplicialComplex ℝ (E m))
    (hK : K.faces.Finite) (L B : ℝ)
    (test : ∀ (X : Finset K.space) (Y : Finset ProjectivePlane), ∀ e : ℝ, 0 < e →
      ∃ (A : Finset (E m) → Metric.closedBall (0 : E m →L[ℝ] E m) B)
        (f : K.space → ProjectivePlane) (g : ProjectivePlane → K.space),
        (∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ u ∈ s, ∀ v ∈ s, u ∈ t → v ∈ t →
          ‖(A s).val (u-v)‖ ≤ ‖(A t).val (u-v)‖ + e) ∧
        (∀ r ∈ K.faces, r.card = 3 →
          let S := hK.toFinset.filter fun t => r ⊆ t ∧ t.card = 5
          ∃ a : Finset (E m) → Set.Icc (0:ℝ) Real.pi,
            (∑ t ∈ S, (a t).val) ≤ 2 * Real.pi + e ∧
            ∀ t ∈ S, ∃ i ∈ t, ∃ j ∈ t, i ∉ r ∧ j ∉ r ∧ i ≠ j ∧
              ∃ p q : Metric.closedBall (0 : E m) B,
              p.val ∈ affineSpan ℝ (r : Set (E m)) ∧ q.val ∈ affineSpan ℝ (r : Set (E m)) ∧
              let u := (A t).val (i-p.val)
              let v := (A t).val (j-q.val)
              (∀ x ∈ r, ∀ y ∈ r, let w := (A t).val (x-y)
                |⟪u,w⟫| ≤ e ∧ |⟪v,w⟫| ≤ e) ∧
              |⟪u,v⟫ - Real.cos (a t).val * ‖u‖ * ‖v‖| ≤ e) ∧
        let c := fun p q : ProjectivePlane => 1 - (Matrix.trace (p.val * q.val)).re
        (∀ x ∈ X, ∀ y ∈ Y,
          ‖x.val - (g y).val‖^2 ≤ B * c (f x) y + e ∧ c (f x) y ≤ B * ‖x.val - (g y).val‖^2 + e) ∧
        ∀ s ∈ K.faces, ∀ x ∈ X, ∀ y ∈ X, x.val ∈ convexHull ℝ (s : Set (E m)) →
          y.val ∈ convexHull ℝ (s : Set (E m)) →
          let a := ‖(A s).val (x.val - y.val)‖^2
          a ≤ L * c (f x) (f y) + e ∧ c (f x) (f y) ≤ L * a + e) :
    ∃ (A : Finset (E m) → Metric.closedBall (0 : E m →L[ℝ] E m) B)
        (f : K.space → ProjectivePlane) (g : ProjectivePlane → K.space),
        ∀ (X : Finset K.space) (Y : Finset ProjectivePlane),
        (∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ u ∈ s, ∀ v ∈ s, u ∈ t → v ∈ t →
          ‖(A s).val (u-v)‖ ≤ ‖(A t).val (u-v)‖ + (0:ℝ)) ∧
        (∀ r ∈ K.faces, r.card = 3 →
          let S := hK.toFinset.filter fun t => r ⊆ t ∧ t.card = 5
          ∃ a : Finset (E m) → Set.Icc (0:ℝ) Real.pi,
            (∑ t ∈ S, (a t).val) ≤ 2 * Real.pi + (0:ℝ) ∧
            ∀ t ∈ S, ∃ i ∈ t, ∃ j ∈ t, i ∉ r ∧ j ∉ r ∧ i ≠ j ∧
              ∃ p q : Metric.closedBall (0 : E m) B,
              p.val ∈ affineSpan ℝ (r : Set (E m)) ∧ q.val ∈ affineSpan ℝ (r : Set (E m)) ∧
              let u := (A t).val (i-p.val)
              let v := (A t).val (j-q.val)
              (∀ x ∈ r, ∀ y ∈ r, let w := (A t).val (x-y)
                |⟪u,w⟫| ≤ (0:ℝ) ∧ |⟪v,w⟫| ≤ (0:ℝ)) ∧
              |⟪u,v⟫ - Real.cos (a t).val * ‖u‖ * ‖v‖| ≤ (0:ℝ)) ∧
        let c := fun p q : ProjectivePlane => 1 - (Matrix.trace (p.val * q.val)).re
        (∀ x ∈ X, ∀ y ∈ Y,
          ‖x.val - (g y).val‖^2 ≤ B * c (f x) y + (0:ℝ) ∧ c (f x) y ≤ B * ‖x.val - (g y).val‖^2 + (0:ℝ)) ∧
        ∀ s ∈ K.faces, ∀ x ∈ X, ∀ y ∈ X, x.val ∈ convexHull ℝ (s : Set (E m)) →
          y.val ∈ convexHull ℝ (s : Set (E m)) →
          let a := ‖(A s).val (x.val - y.val)‖^2
          a ≤ L * c (f x) (f y) + (0:ℝ) ∧ c (f x) (f y) ≤ L * a + (0:ℝ) := by
  let _ := k_compact K hK
  let _ : CompactSpace ProjectivePlane := ⟨fs_compact⟩
  let W := (Finset (E m) → Metric.closedBall (0 : E m →L[ℝ] E m) B) ×
    (K.space → ProjectivePlane) × (ProjectivePlane → K.space)
  let T := fun (X : Finset K.space) (Y : Finset ProjectivePlane) (e : ℝ) (w : W) =>
        let A := w.1
        let f := w.2.1
        let g := w.2.2
        (∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ u ∈ s, ∀ v ∈ s, u ∈ t → v ∈ t →
          ‖(A s).val (u-v)‖ ≤ ‖(A t).val (u-v)‖ + e) ∧
        (∀ r ∈ K.faces, r.card = 3 →
          let S := hK.toFinset.filter fun t => r ⊆ t ∧ t.card = 5
          ∃ a : Finset (E m) → Set.Icc (0:ℝ) Real.pi,
            (∑ t ∈ S, (a t).val) ≤ 2 * Real.pi + e ∧
            ∀ t ∈ S, ∃ i ∈ t, ∃ j ∈ t, i ∉ r ∧ j ∉ r ∧ i ≠ j ∧
              ∃ p q : Metric.closedBall (0 : E m) B,
              p.val ∈ affineSpan ℝ (r : Set (E m)) ∧ q.val ∈ affineSpan ℝ (r : Set (E m)) ∧
              let u := (A t).val (i-p.val)
              let v := (A t).val (j-q.val)
              (∀ x ∈ r, ∀ y ∈ r, let w := (A t).val (x-y)
                |⟪u,w⟫| ≤ e ∧ |⟪v,w⟫| ≤ e) ∧
              |⟪u,v⟫ - Real.cos (a t).val * ‖u‖ * ‖v‖| ≤ e) ∧
        let c := fun p q : ProjectivePlane => 1 - (Matrix.trace (p.val * q.val)).re
        (∀ x ∈ X, ∀ y ∈ Y,
          ‖x.val - (g y).val‖^2 ≤ B * c (f x) y + e ∧ c (f x) y ≤ B * ‖x.val - (g y).val‖^2 + e) ∧
        ∀ s ∈ K.faces, ∀ x ∈ X, ∀ y ∈ X, x.val ∈ convexHull ℝ (s : Set (E m)) →
          y.val ∈ convexHull ℝ (s : Set (E m)) →
          let a := ‖(A s).val (x.val - y.val)‖^2
          a ≤ L * c (f x) (f y) + e ∧ c (f x) (f y) ≤ L * a + e
  have hc (X Y) : IsClosed {z : ℝ × W | T X Y z.1 z.2} := by
    dsimp only [T,W]
    apply closed_and
    · repeat (apply closed_all; intro _)
      apply isClosed_le <;> fun_prop
    apply closed_and
    · exact closed_ridges K hK (fun z : ℝ × W => z.2.1) Prod.fst
        (continuous_fst.comp continuous_snd) continuous_fst
    apply closed_and
    · repeat (apply closed_all; intro _)
      apply closed_and <;> apply isClosed_le
      all_goals
        first
        | exact (continuous_const.mul (cts_chord (by fun_prop) (by fun_prop))).add continuous_fst
        | apply cts_chord <;> fun_prop
        | fun_prop
    · repeat (apply closed_all; intro _)
      apply closed_and <;> apply isClosed_le
      all_goals
        first
        | exact (continuous_const.mul (cts_chord (by fun_prop) (by fun_prop))).add continuous_fst
        | apply cts_chord <;> fun_prop
        | fun_prop
  have hm : ∀ X X' Y Y' e w, X ⊆ X' → Y ⊆ Y' → T X' Y' e w → T X Y e w := by
    rintro X X' Y Y' e w hX hY ⟨hb,hr,hf,hg⟩
    exact ⟨hb,hr,fun x hx y hy => hf x (hX hx) y (hY hy),
      fun s hs x hx y hy => hg s hs x (hX hx) y (hX hy)⟩
  have ht : ∀ X Y e, 0 < e → ∃ w, T X Y e w := by
    intro X Y e he
    obtain ⟨a,f,g,h⟩ := test X Y e he
    exact ⟨(a,f,g),h⟩
  obtain ⟨⟨a,f,g⟩,h⟩ := finite_to_exact T hc hm ht
  exact ⟨a,f,g,h⟩

-- Recover the topology from coarse matching. Convert sharp chord estimates
-- by dyadic subdivision in a single simplex before taking chain infima.

private lemma chord_formula (x y : ProjectivePlane) :
    1 - (Matrix.trace (x.val * y.val)).re = Real.sin (fubiniStudyDist x y) ^ 2 := by
  obtain ⟨u,hu,hx⟩ := x.property
  obtain ⟨v,hv,hy⟩ := y.property
  have he := Real.sin_sq_add_cos_sq (Real.arccos ‖inner ℂ u v‖)
  have hb := norm_inner_le_norm u v (𝕜 := ℂ)
  rw [hu,hv,one_mul] at hb
  rw [Real.cos_arccos (by linarith [norm_nonneg (inner ℂ u v)]) hb] at he
  rw [fs_lift hx hy, hx, hy, trace_proj]
  linarith

private lemma fs_range (x y : ProjectivePlane) : fubiniStudyDist x y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)

private lemma match_homeo {m : ℕ} (K : SimplicialComplex ℝ (E m))
    (B : ℝ) (f : K.space → ProjectivePlane) (g : ProjectivePlane → K.space)
    (hm : ∀ (x : K.space) (y : ProjectivePlane), ‖x.val - (g y).val‖^2 ≤ B * (1 - (Matrix.trace ((f x).val * y.val)).re) ∧
      1 - (Matrix.trace ((f x).val * y.val)).re ≤ B * ‖x.val - (g y).val‖^2) :
    ∃ h : K.space ≃ₜ ProjectivePlane, ∀ x, h x = f x := by
  have gf (x : K.space) : g (f x) = x := by
    have a := (hm x (f x)).1
    rw [chord_formula, fs_self, Real.sin_zero] at a
    apply Subtype.ext
    symm
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
  have fg (y : ProjectivePlane) : f (g y) = y := by
    have a := (hm (g y) y).2
    rw [chord_formula, sub_self, norm_zero] at a
    have hπ : fubiniStudyDist (f (g y)) y < Real.pi :=
      (fs_range _ _).trans_lt (by linarith [Real.pi_pos])
    exact fs_sep ((Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [Real.pi_pos, fs_nonneg (f (g y)) y]) hπ).mp
        (sq_eq_zero_iff.mp (by nlinarith)))
  have gc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ct : Continuous fun z => B * Real.sin (fubiniStudyDist y z)^2 :=
      continuous_const.mul ((Real.continuous_sin.comp (fs_cont y)).pow 2)
    have low : B * Real.sin (fubiniStudyDist y y)^2 < ε^2 := by
      simpa [fs_self] using (sq_pos_of_pos hε)
    filter_upwards [(isOpen_lt ct continuous_const).mem_nhds low] with z hz
    have h := (hm (g y) z).1
    rw [fg, chord_formula] at h
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
    have hy : ‖(g y).val - (g z).val‖^2 < ε^2 := h.trans_lt hz
    nlinarith
  let _ : CompactSpace ProjectivePlane := ⟨fs_compact⟩
  let e : ProjectivePlane ≃ K.space := ⟨g,f,fg,gf⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := e) gc).symm, fun _ => rfl⟩

private lemma short_chord {L t d : ℝ} (hL : 1 < L) (ht : 0 ≤ t)
    (hb : t ≤ Real.pi / 2) (hd : 0 ≤ d) (hd' : L * d^2 < 1 - 1 / L)
    (h : Real.sin t ^ 2 ≤ L * d^2) : t ≤ L * d := by
  have l : 0 < L := by linarith
  have hc : 1 / L < Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  have hp : t < Real.pi / 2 := by
    apply hb.lt_of_ne
    intro he
    rw [he, Real.cos_pi_div_two] at hc
    linarith [one_div_pos.mpr l]
  have hx := Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos], hp⟩)
  have htan := Real.le_tan ht hp
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hx] at htan
  have hs := pow_le_pow_left₀ (mul_nonneg ht hx.le) htan 2
  rw [mul_pow] at hs
  have eq : t^2 ≤ (L*d)^2 := by
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
    rw [mul_comm (Real.cos t ^ 2), mul_comm (Real.cos t ^ 2)]
    apply (hs.trans h).trans
    have h' := (div_lt_iff₀ l).mp hc
    calc
      L * d^2 ≤ L * d^2 * (Real.cos t^2 * L) := le_mul_of_one_le_right (by positivity) h'.le
      _ = _ := by ring
  nlinarith [mul_nonneg l.le hd]

private lemma face_estimates {m : ℕ} {K : SimplicialComplex ℝ (E m)}
    (h : K.space ≃ₜ ProjectivePlane) (s : Finset (E m)) (hs : s ∈ K.faces)
    (A : E m →L[ℝ] E m) {L : ℝ} (hL : 1 < L)
    (hc : ∀ x y : K.space, x.val ∈ convexHull ℝ (s : Set (E m)) →
      y.val ∈ convexHull ℝ (s : Set (E m)) →
      ‖A (x.val-y.val)‖^2 ≤ L * (1 - (Matrix.trace ((h x).val * (h y).val)).re) ∧
      1 - (Matrix.trace ((h x).val * (h y).val)).re ≤ L * ‖A (x.val-y.val)‖^2)
    (x y : K.space) (hx : x.val ∈ convexHull ℝ (s : Set (E m)))
    (hy : y.val ∈ convexHull ℝ (s : Set (E m))) :
    ‖A (x.val-y.val)‖ ≤ L * fubiniStudyDist (h x) (h y) ∧
      fubiniStudyDist (h x) (h y) ≤ L * ‖A (x.val-y.val)‖ := by
  have l : 0 < L := by linarith
  constructor
  · have h1 := (hc x y hx hy).1
    rw [chord_formula] at h1
    have h2 := fs_nonneg (h x) (h y)
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h2
      (show fubiniStudyDist (h x) (h y) ≤ Real.pi by linarith [fs_range (h x) (h y), Real.pi_pos])
    have h4 := pow_le_pow_left₀ h3 (Real.sin_le h2) 2
    have he : ‖A (x.val-y.val)‖^2 ≤ (L * fubiniStudyDist (h x) (h y))^2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul (by nlinarith) h4 (sq_nonneg _) (sq_nonneg _))
    nlinarith [mul_nonneg l.le h2]
  let r := Real.sqrt ((1 - 1 / L) / L)
  have hp : 0 < r :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ((div_lt_iff₀ l).mpr (by linarith))) l)
  have bound (k : ℕ) (u v : K.space) (hu : u.val ∈ convexHull ℝ (s : Set (E m)))
      (hv : v.val ∈ convexHull ℝ (s : Set (E m))) (he : ‖A (u.val-v.val)‖ < 2^k * r) :
      fubiniStudyDist (h u) (h v) ≤ L * ‖A (u.val-v.val)‖ := by
    induction k generalizing u v with
    | zero =>
      rw [pow_zero, one_mul] at he
      have h1 := (hc u v hu hv).2
      rw [chord_formula] at h1
      apply short_chord hL (fs_nonneg _ _) (fs_range _ _) (norm_nonneg _) _ h1
      rw [mul_comm, ← lt_div_iff₀ l]
      exact (Real.lt_sqrt (norm_nonneg _)).mp he
    | succ k ih =>
      let w := (1/2 : ℝ) • u.val + (1/2 : ℝ) • v.val
      have hw : w ∈ convexHull ℝ (s : Set (E m)) :=
        convex_convexHull ℝ _ hu hv (by norm_num) (by norm_num) (by norm_num)
      let z : K.space := ⟨w, SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hw⟩⟩
      have hz : ‖A (u.val-z.val)‖ = 1/2 * ‖A (u.val-v.val)‖ := by
        have ee : u.val - z.val = (1/2 : ℝ) • (u.val-v.val) := by
          change u.val - w = _
          unfold w
          module
        rw [ee, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      have hz' : ‖A (z.val-v.val)‖ = 1/2 * ‖A (u.val-v.val)‖ := by
        have ee : z.val - v.val = (1/2 : ℝ) • (u.val-v.val) := by
          change w - v.val = _
          unfold w
          module
        rw [ee, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      rw [pow_succ] at he
      have h1 := ih u z hu hw (by rw [hz]; linarith)
      have h2 := ih z v hw hv (by rw [hz']; linarith)
      rw [hz] at h1
      rw [hz'] at h2
      linarith [fs_triangle (h u) (h z) (h v)]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖A (x.val-y.val)‖ / r) one_lt_two
  exact bound k x y hx hy ((div_lt_iff₀ hp).mp hk)

private lemma extend_inner {m : ℕ} {s : Set (E m)} (A D : E m →L[ℝ] E m)
    (o u v : E m) (ha : ∀ x ∈ s, ⟪A (x-o),u⟫ = ⟪D (x-o),v⟫) :
    ∀ x ∈ convexHull ℝ s, ⟪A (x-o),u⟫ = ⟪D (x-o),v⟫ := by
  apply convexHull_min (t := {x | ⟪A (x-o),u⟫ = ⟪D (x-o),v⟫}) (fun x hx => ha x hx)
  intro x hx y hy a b _ _ hab
  have he : (a • x + b • y) - o = a • (x-o) + b • (y-o) := by
    calc
      _ = (a • x + b • y) - (a • o + b • o) := by rw [Convex.combo_self hab]
      _ = _ := by module
  simp only [mem_ofPred_eq] at *
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,map_smul,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,hx,hy]

private lemma extend_edges {m : ℕ} {s : Set (E m)} (A D : E m →L[ℝ] E m)
    (ha : ∀ x ∈ s, ∀ y ∈ s, ‖A (x-y)‖ = ‖D (x-y)‖) (x y : E m)
    (hx : x ∈ convexHull ℝ s) (hy : y ∈ convexHull ℝ s) :
    ‖A (x-y)‖ = ‖D (x-y)‖ := by
  obtain ⟨o,ho⟩ : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, convexHull_empty] at hx
    exact hx
  have h (p q : E m) (hp : p ∈ convexHull ℝ s) (hq : q ∈ convexHull ℝ s) :
      ⟪A (p-o),A (q-o)⟫ = ⟪D (p-o),D (q-o)⟫ := by
    refine extend_inner A D o _ _ ?_ p hp
    intro u hu
    rw [real_inner_comm, real_inner_comm (D (q-o))]
    refine extend_inner A D o _ _ ?_ q hq
    intro v hv
    have e := ha v hv u hu
    rw [show v-u = (v-o)-(u-o) by abel, map_sub A, map_sub D] at e
    have e' := congrArg (fun t : ℝ => t^2) e
    rw [norm_sub_sq_real, norm_sub_sq_real, ha v hv o ho, ha u hu o ho] at e'
    linarith
  have e : ‖A (x-y)‖^2 = ‖D (x-y)‖^2 := by
    rw [show x-y = (x-o)-(y-o) by abel,map_sub A,map_sub D,norm_sub_sq_real,norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,h x x hx hx,h x y hx hy,h y y hy hy]
  nlinarith [norm_nonneg (A (x-y)), norm_nonneg (D (x-y))]

-- A collapsed simplex would have disjoint subfaces with intersecting images.
private lemma preserve_simplex {m : ℕ} {K : SimplicialComplex ℝ (E m)}
    (h : K.space ≃ₜ ProjectivePlane) (s : Finset (E m)) (hs : s ∈ K.faces)
    (A : E m →L[ℝ] E m) (L : ℝ)
    (hl : ∀ x y : K.space, x.val ∈ convexHull ℝ (s : Set (E m)) →
      y.val ∈ convexHull ℝ (s : Set (E m)) →
      fubiniStudyDist (h x) (h y) ≤ L * ‖A (x.val-y.val)‖) :
    AffineIndependent ℝ (fun v : s => A v.val) := by
  by_contra hn
  obtain ⟨I,p,hp,hq⟩ := Convex.radon_partition hn
  let V : s → E m := Subtype.val
  have pull (J : Set s) (hj : p ∈ convexHull ℝ ((fun v : s => A v.val) '' J)) :
      ∃ x ∈ convexHull ℝ (V '' J), A x = p := by
    change p ∈ A.toLinearMap '' convexHull ℝ (V '' J)
    rwa [LinearMap.image_convexHull, Set.image_image]
  obtain ⟨x,hx,hpx⟩ := pull I hp
  obtain ⟨y,hy,hpy⟩ := pull Iᶜ hq
  have sub (J : Set s) : V '' J ⊆ (s : Set (E m)) := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have hx' := convexHull_mono (𝕜 := ℝ) (sub I) hx
  have hy' := convexHull_mono (𝕜 := ℝ) (sub Iᶜ) hy
  let u : K.space := ⟨x,SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hx'⟩⟩
  let v : K.space := ⟨y,SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hy'⟩⟩
  have d : fubiniStudyDist (h u) (h v) ≤ L * ‖A (x-y)‖ := hl u v hx' hy'
  rw [map_sub, hpx, hpy, sub_self, norm_zero, mul_zero] at d
  have xy : x = y := congrArg Subtype.val (h.injective (fs_sep (le_antisymm d (fs_nonneg _ _))))
  have fin (J : Set s) := (Set.toFinite J).image V
  have hin := (K.indep hs).convexHull_inter
    (show (fin I).toFinset ⊆ s by rw [← Finset.coe_subset, Set.Finite.coe_toFinset]; exact sub I)
    (show (fin Iᶜ).toFinset ⊆ s by rw [← Finset.coe_subset, Set.Finite.coe_toFinset]; exact sub Iᶜ)
  rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset,
    ← Set.image_inter (show Function.Injective V from Subtype.val_injective),
    inter_compl_self, image_empty, convexHull_empty] at hin
  have e : x ∈ convexHull ℝ (V '' I) ∩ convexHull ℝ (V '' Iᶜ) := ⟨hx,xy.symm ▸ hy⟩
  rw [← hin] at e
  exact e


set_option maxHeartbeats 1400000 in
private lemma at_scale (h₁ : H1) (h₂ : H2) {L : ℝ} (hL : 1 < L) :
    ∃ d : MetricSpace ProjectivePlane,
      (d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ProjectivePlane) ∧
        IsPolyhedral d ∧ HasNonnegativeCurvature d) ∧
      ∀ x y, d.dist x y ≤ L * fubiniStudyDist x y ∧ fubiniStudyDist x y ≤ L * d.dist x y := by
  obtain ⟨m,K,hK,B,_,pureK,test⟩ := h₁ L hL
  obtain ⟨a,f,g,hg⟩ := realize K hK L B test
  let A := fun s => (a s).val
  obtain ⟨he,hr,_⟩ := hg ∅ ∅
  have compat (s) (hs : s ∈ K.faces) (t) (ht : t ∈ K.faces) (x y : E m)
      (hx : x ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m)))
      (hy : y ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m))) :
      ‖A s (x-y)‖ = ‖A t (x-y)‖ := by
    rw [SimplicialComplex.convexHull_inter_convexHull hs ht] at hx hy
    refine extend_edges _ _ ?_ _ _ hx hy
    intro u hu v hv
    have h1 := he s hs t ht u hu.1 v hv.1 hu.2 hv.2
    have h2 := he t ht s hs u hu.2 v hv.2 hu.1 hv.1
    rw [add_zero] at h1 h2
    exact le_antisymm h1 h2
  obtain ⟨h,hf⟩ := match_homeo K B f g (fun x y => by
    simpa only [add_zero] using (hg {x} {y}).2.2.1 x (by simp) y (by simp))
  have both (s) (hs : s ∈ K.faces) (x y : K.space)
      (hx : x.val ∈ convexHull ℝ (s : Set (E m))) (hy : y.val ∈ convexHull ℝ (s : Set (E m))) :
      ‖A s (x.val-y.val)‖ ≤ L * fubiniStudyDist (h x) (h y) ∧
        fubiniStudyDist (h x) (h y) ≤ L * ‖A s (x.val-y.val)‖ := by
    refine face_estimates h s hs (A s) hL ?_ x y hx hy
    intro u v hu hv
    rw [hf,hf]
    simpa only [A, add_zero] using (hg {u,v} ∅).2.2.2 s hs u (by simp) v (by simp) hu hv
  have ind (s) (hs : s ∈ K.faces) : AffineIndependent ℝ (fun v : s => A s v.val) :=
    preserve_simplex h s hs (A s) L (fun x y hx hy => (both s hs x y hx hy).2)
  have face (s) (hs : s ∈ K.faces) (x y : ProjectivePlane)
      (hx : (h.symm x).val ∈ convexHull ℝ (s : Set (E m)))
      (hy : (h.symm y).val ∈ convexHull ℝ (s : Set (E m))) :
      ‖A s ((h.symm y).val - (h.symm x).val)‖ ≤ L * fubiniStudyDist x y ∧
      fubiniStudyDist x y ≤ L * ‖A s ((h.symm y).val - (h.symm x).val)‖ := by
    have hh := both s hs (h.symm y) (h.symm x) hy hx
    rwa [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, fs_comm y x] at hh
  obtain ⟨d,top,glue,bb⟩ := glued_metric K A h (by linarith : 0 < L) hK face
  refine ⟨d,⟨top,⟨m,K,h,A,hK,ind,compat,glue⟩,?_⟩,bb⟩
  apply h₂ m K A hK h d pureK ind compat glue
  intro r hr' hc
  obtain ⟨α,hα,hw⟩ := hr r hr' hc
  refine ⟨α, by simpa only [add_zero] using hα, ?_⟩
  intro t ht
  obtain ⟨i,hi,j,hj,hi',hj',hne,p,q,hp,hq,horth,hang⟩ := hw t ht
  refine ⟨i,hi,j,hj,hi',hj',hne,p.val,q.val,hp,hq,?_,?_⟩
  · intro x hx y hy
    have hh := horth x hx y hy
    exact ⟨abs_nonpos_iff.mp hh.1, abs_nonpos_iff.mp hh.2⟩
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp hang)

theorem main : H1 → H2 → type_of% @OMA.S_mo_495435.main := by
  intro h₁ h₂
  choose d hd hb using fun n : ℕ =>
    at_scale h₁ h₂ (show (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) by
      exact lt_add_of_pos_right _ (by positivity))
  refine ⟨d,hd,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : 1 + 1 / ((n : ℝ) + 1) ≤ 1 + ε := by
    gcongr
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1 : (N:ℝ)+1 ≤ (n:ℝ)+1)).trans hN.le
  intro x y
  obtain ⟨ha,hc⟩ := hb n x y
  have hpos : 0 ≤ (d n).dist x y := by
    let _ := d n
    exact dist_nonneg
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right hle (fs_nonneg x y)),
    hc.trans (mul_le_mul_of_nonneg_right hle hpos)⟩

end OMA.R_mo_495435_R1
