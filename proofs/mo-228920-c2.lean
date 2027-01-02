import OMAStatements.S_mo_228920_c2

open CategoryTheory AlgebraicTopology Matrix
open OMA.S_mo_228920_c2

noncomputable section
namespace RealLang

variable {n : ℕ}

private lemma continuousGL {X : Type} [TopologicalSpace X] {f : X → G n}
    (h : Continuous fun x => (f x).val) : Continuous f := by
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp only [GeneralLinearGroup.coe_inv]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine (continuousAt_matrix_inv (f x).val ?_).comp (f := fun y => (f y).val) h.continuousAt
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (GeneralLinearGroup.det_ne_zero (f x))

private lemma joinMul {a b : G n} (ha : Joined 1 a) (hb : Joined 1 b) :
    Joined 1 (a * b) := by simpa only [one_mul] using ha.mul hb

open Matrix.SpecialLinearGroup in
private lemma elementary {i j : Fin n} (h : i ≠ j) (a : ℝ) :
    Joined 1 (toGL (SpecialLinearGroup.transvection h a)) := by
  have hc : Continuous fun r : ℝ => toGL (SpecialLinearGroup.transvection h r) := by
    apply continuousGL
    change Continuous fun r : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j r
    apply continuous_matrix
    intro k l
    simp only [Matrix.add_apply, Matrix.single_apply]
    split <;> fun_prop
  simpa only [transvection_coeff_zero, map_one] using
    (PathConnectedSpace.joined (0 : ℝ) a).map hc

open Matrix.SpecialLinearGroup in
private lemma factor {i j : Fin n} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    diag2n h a ha = SpecialLinearGroup.transvection h a *
      SpecialLinearGroup.transvection h.symm (-a⁻¹) * SpecialLinearGroup.transvection h a *
      SpecialLinearGroup.transvection h (-1) * SpecialLinearGroup.transvection h.symm 1 *
      SpecialLinearGroup.transvection h (-1) := by
  apply Subtype.ext
  change (diag2n h a ha).val = Matrix.transvection i j a *
    Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a *
    Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1)
  ext k l
  rw [diag2n_coe]
  by_cases hl : l = i <;> by_cases hl' : l = j
  · exact (h (hl.symm.trans hl')).elim
  · subst l
    simp only [mul_transvection_apply_same, mul_transvection_apply_of_ne _ _ _ _ h,
      mul_transvection_apply_of_ne _ _ _ _ h.symm]
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [Matrix.transvection, hi, hj, h, h.symm, Matrix.single_apply] <;>
      field_simp <;> ring_nf
    all_goals grind
  · subst l
    simp only [mul_transvection_apply_same, mul_transvection_apply_of_ne _ _ _ _ h,
      mul_transvection_apply_of_ne _ _ _ _ h.symm]
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [Matrix.transvection, hi, hj, h, h.symm, Matrix.single_apply] <;>
      field_simp <;> ring_nf
    all_goals grind
  · simp only [mul_transvection_apply_of_ne _ _ _ _ hl,
        mul_transvection_apply_of_ne _ _ _ _ hl']
    simp [Matrix.transvection, Matrix.one_apply, diagonal_apply, Ne.symm hl']
    split_ifs <;> grind

open Matrix.SpecialLinearGroup in
private lemma special [Nonempty (Fin n)] (g : SpecialLinearGroup (Fin n) ℝ) :
    Joined 1 (toGL g) := by
  rcases subsingleton_or_nontrivial (Fin n) with hs | hn
  · let _ : Unique (Fin n) := uniqueOfSubsingleton (Classical.arbitrary _)
    have e : g = 1 := by
      apply Subtype.ext
      ext i j
      rw [Subsingleton.elim i default, Subsingleton.elim j default]
      simpa [det_unique] using g.property
    rw [e, map_one]
  · refine diagonal_transvection_induction' (fun a => Joined 1 (toGL a)) g ?_
      (fun _ _ h c => elementary h c) ?_
    · intro i j h a ha
      rw [factor h a ha]
      simp only [map_mul]
      repeat' first | apply joinMul | apply elementary
    · intro a b ha hb
      rw [map_mul]
      exact joinMul ha hb

private def stretch (i : Fin n) (r : Set.Ioi (0 : ℝ)) : G n :=
  GeneralLinearGroup.mkOfDetNeZero
    (diagonal (fun j => if j = i then r.val else 1)) (by simp [(show 0 < r.val from r.property).ne'])

private lemma positive [Nonempty (Fin n)] (g : G n) (h : 0 < (g.det : ℝ)) :
    Joined 1 g := by
  let i := Classical.arbitrary (Fin n)
  let r : Set.Ioi (0 : ℝ) := ⟨g.det, h⟩
  let d := stretch i r
  have hc : Continuous (stretch i) := by
    apply continuousGL
    change Continuous fun r : Set.Ioi (0 : ℝ) =>
      diagonal (fun j => if j = i then r.val else 1)
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro j
    by_cases hj : j = i <;> simp [hj] <;> fun_prop
  have hd : Joined 1 d := by
    have h1 : stretch i ⟨1, Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)⟩ = 1 := by
      apply Units.ext
      change diagonal (fun j => if j = i then (1 : ℝ) else 1) = 1
      simp
    rw [← h1]
    have hp := (convex_Ioi (0 : ℝ)).isPathConnected Set.nonempty_Ioi
    exact (hp.joinedIn 1 (Set.mem_Ioi.mpr zero_lt_one) r.val r.property).joined_subtype.map hc
  have he : d.det = g.det := by
    apply Units.ext
    change (diagonal (fun j => if j = i then r.val else 1)).det = r.val
    simp
  have hdg : (d⁻¹ * g).val.det = 1 := by
    change (↑(GeneralLinearGroup.det (d⁻¹ * g)) : ℝ) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel, Units.val_one]
  have hj : Joined 1 (d⁻¹ * g) := by
    have e : SpecialLinearGroup.toGL ⟨_, hdg⟩ = d⁻¹ * g := Units.ext rfl
    rw [← e]
    exact special _
  simpa only [mul_inv_cancel_left] using joinMul hd hj

private lemma left_one (w : Weyl n) : left w 1 = 𝟙 (space w) := by
  ext x : 1
  apply Subtype.ext
  change inclusion (1 : G n) * _ = _
  rw [map_one, one_mul]
  rfl

private lemma left_mul (w : Weyl n) (a b : G n) :
    left w (a * b) = left w b ≫ left w a := by
  ext x : 1
  apply Subtype.ext
  change inclusion (a * b) * _ = inclusion a * (inclusion b * _)
  rw [map_mul, mul_assoc]

private def action (w : Weyl n) (k : ℕ) : Representation ℂ (G n) (Cohom w k) where
  toFun g := ((homology k).map (left w g⁻¹)).hom.dualMap
  map_one' := by
    rw [inv_one, left_one, CategoryTheory.Functor.map_id]
    rfl
  map_mul' a b := by
    rw [_root_.mul_inv_rev, left_mul, Functor.map_comp]
    rfl

private lemma contInc : Continuous (inclusion (n := n)) := by
  apply Continuous.units_map
  exact continuous_id.matrix_map Complex.continuous_ofReal

private lemma homotopy (w : Weyl n) (g : G n) (h : Joined 1 g) :
    Nonempty (TopCat.Homotopy (left w 1) (left w g)) := by
  obtain ⟨p⟩ := h
  refine ⟨⟨⟨fun z => left w (p z.1) z.2, ?_⟩, ?_, ?_⟩⟩
  · exact ((contInc.comp (p.continuous.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · intro x
    simp
  · intro x
    simp

private lemma action_pos [Nonempty (Fin n)] (w : Weyl n) (k : ℕ)
    (g : G n) (hg : 0 < (g.det : ℝ)) : action w k g = 1 := by
  obtain ⟨H⟩ := homotopy w g⁻¹ (by simpa using (positive g hg).inv)
  have e : (homology k).map (left w 1) = (homology k).map (left w g⁻¹) :=
    H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℂ ℂ) k
  rw [left_one, CategoryTheory.Functor.map_id] at e
  change ((homology k).map (left w g⁻¹)).hom.dualMap = _
  rw [← e]
  rfl

private lemma decompose [Nonempty (Fin n)] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (G n) V) (hp : ∀ g : G n, 0 < (g.det : ℝ) → ρ g = 1)
    (v : V) : ∃ p m : V, v = p + m ∧
      ∀ g : G n, ρ g p = p ∧ ρ g m = detSign g • m := by
  obtain ⟨s, hs⟩ := GeneralLinearGroup.det_surjective (n := Fin n) (-1 : ℝˣ)
  have cancel (g : G n) (h : (g.det : ℝ) < 0) : ρ g * ρ s = 1 := by
    rw [← map_mul]
    apply hp
    simpa [map_mul, hs] using h
  have sq := cancel s (by simp [hs])
  let a : ℂ := 2⁻¹
  refine ⟨a • (v + ρ s v), a • (v - ρ s v), ?_, ?_⟩
  · unfold a
    module
  intro g
  rcases lt_or_gt_of_ne (Units.ne_zero g.det) with hg | hg
  · have e : ρ g = ρ s := by
      calc
        ρ g = ρ g * (ρ s * ρ s) := by rw [sq, mul_one]
        _ = ρ s := by rw [← mul_assoc, cancel g hg, one_mul]
    have hss : ρ s (ρ s v) = v := DFunLike.congr_fun sq v
    rw [e, detSign, if_neg (not_lt.mpr hg.le), map_smul, map_smul, map_add, map_sub, hss]
    constructor <;> module
  · rw [hp g hg, detSign, if_pos hg]
    simp

private abbrev Y (n : ℕ) := fibre (1 : Weyl n)

private lemma unitriangular (x : Y n) :
    (lang x.val).val.IsUpperTriangular ∧ ∀ i, (lang x.val).val i i = 1 := by
  obtain ⟨u, hu, hd, e⟩ := x.property
  rw [e, permMatrix_one, one_mul]
  exact ⟨hu, hd⟩

private def origin (n : ℕ) : Y n :=
  ⟨1, 1, fun _ _ hij => Matrix.one_apply_ne (ne_of_gt hij),
    fun i => Matrix.one_apply_eq i, by simp [lang, permMatrix_one]⟩

private lemma right_mem (x : Y n) (t : G n) (ht : ∀ i j, i ≠ j → t.val i j = 0) :
    x.val * inclusion t ∈ fibre (1 : Weyl n) := by
  let b := inclusion t
  have hc : GeneralLinearGroup.map (starRingEnd ℂ) b = b := by
    apply GeneralLinearGroup.ext
    intro i j
    simp [b, OMA.S_mo_228920_c2.inclusion]
  have e : lang (x.val * b) = b⁻¹ * lang x.val * b := by
    simp only [lang, _root_.mul_inv_rev, map_mul, hc, mul_assoc]
  let d := fun i => b.val i i
  have hd : b.val = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      exact (diagonal_apply_eq d i).symm
    · rw [diagonal_apply_ne _ h]
      change (↑(t.val i j) : ℂ) = 0
      rw [ht i j h, Complex.ofReal_zero]
  have hi : (b⁻¹).val = diagonal (Ring.inverse d) := by
    rw [GeneralLinearGroup.coe_inv, hd, inv_diagonal]
  have he (i : Fin n) : Ring.inverse d i * d i = 1 := by
    have hh : (b⁻¹).val * b.val = 1 := b.inv_val
    rw [hi, hd, diagonal_mul_diagonal] at hh
    simpa only [diagonal_apply_eq, Pi.mul_apply, Matrix.one_apply_eq] using
      congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i i) hh
  obtain ⟨hu, hx⟩ := unitriangular x
  refine ⟨(lang (x.val * b)).val, ?_, ?_, by rw [permMatrix_one, one_mul]⟩
  · intro i j hij
    rw [e, Units.val_mul, Units.val_mul, hi, hd, mul_diagonal, diagonal_mul, hu hij,
      mul_zero, zero_mul]
  · intro i
    rw [e, Units.val_mul, Units.val_mul, hi, hd, mul_diagonal, diagonal_mul, hx,
      mul_one, he]

private lemma translate (x : Y n) (g t : G n) (ht : ∀ i j, i ≠ j → t.val i j = 0) :
    inclusion g * x.val * inclusion t ∈ fibre (1 : Weyl n) :=
  right_mem (left 1 g x) t ht

private def delta (x : Y n) : ℝ := (x.val.det : ℂ).re

private lemma real_det (x : Y n) : (delta x : ℂ) = (x.val.det : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  have h : (lang x.val).det = 1 := by
    apply Units.ext
    change (lang x.val).val.det = 1
    rw [det_of_isUpperTriangular (unitriangular x).1]
    simp [(unitriangular x).2]
  rw [lang, map_mul, map_inv, inv_mul_eq_one, GeneralLinearGroup.map_det] at h
  exact congrArg Units.val h.symm

private lemma delta_ne (x : Y n) : delta x ≠ 0 := by
  intro h
  apply Units.ne_zero x.val.det
  rw [← real_det, h, Complex.ofReal_zero]

private lemma sign_path (x y : Y n) (h : Joined x y) :
    0 < delta x ↔ 0 < delta y := by
  have hc : Continuous (delta (n := n)) :=
    Complex.continuous_re.comp (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have aux (a b : Y n) (p : Joined a b) (ha : 0 < delta a) : 0 < delta b := by
    by_contra! hb
    obtain ⟨q⟩ := p
    have hh := intermediate_value_univ 1 0 (hc.comp q.continuous)
    obtain ⟨t, ht⟩ := hh (show (0 : ℝ) ∈ Set.Icc _ _ by
      simpa only [Function.comp_apply, q.source, q.target, Set.mem_Icc] using And.intro hb ha.le)
    exact delta_ne (q t) ht
  exact ⟨aux x y h, aux y x h.symm⟩

private lemma delta_mul (g t : G n) (x y : Y n)
    (hy : y.val = inclusion g * x.val * inclusion t) :
    delta y = (g.det : ℝ) * delta x * (t.det : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, real_det, real_det, hy, map_mul, map_mul,
    OMA.S_mo_228920_c2.inclusion, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  rfl

private def sgn (a : ℝ) : ℂ := if 0 < a then 1 else -1

private lemma sign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : sgn (a * b) = sgn a * sgn b := by
  unfold sgn
  simp only [mul_pos_iff]
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp [ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le]

private lemma both (n : ℕ) :
    occursZero (fun _ : G n => 1) ∧ occursZero (detSign (n := n)) := by
  constructor
  · refine ⟨fun _ => 1, ?_, fun _ _ _ => rfl, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h (origin n))
    · intro g t ht x
      exact ⟨⟨_, translate x g t ht⟩, rfl, by simp⟩
  · refine ⟨fun x => sgn (delta x), ?_, ?_, ?_⟩
    · intro h
      have hh : sgn (delta (origin n)) = 0 := congrFun h (origin n)
      unfold sgn at hh
      split at hh <;> simp at hh
    · intro x y h
      simp only [sgn, sign_path x y h]
    · intro g t ht x
      let y : Y n := ⟨_, translate x g t ht⟩
      refine ⟨y, rfl, ?_⟩
      change sgn (delta y) = sgn g.det * sgn t.det * sgn (delta x)
      rw [delta_mul g t x y rfl, sign_mul (mul_ne_zero (Units.ne_zero _) (delta_ne x))
        (Units.ne_zero _), sign_mul (Units.ne_zero _) (delta_ne x)]
      ring

end RealLang

open RealLang in
theorem OMA.solution : type_of% @OMA.S_mo_228920_c2.main := by
  intro n hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, both n⟩
  intro w k
  exact ⟨action w k, fun _ _ _ => rfl, decompose (action w k) (action_pos w k)⟩

end
