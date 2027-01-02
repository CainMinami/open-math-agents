import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1

-- Credit: @Qwert-ly

/-!
# One normal tube from a scalar width

Solve the Gram equations on the direction space of the face. The resulting
projection is nonexpanding in Euclidean length. The ambient Lean norm is
the maximum norm, where norm comparison gives a bound of √n.

Use Euclidean length along fibres. Outside the tube continue the radial
coordinate by the reciprocal formula 2 - width / length. The two formulas
have matching first derivatives at the seam, and the exterior formula
works even at zero width. Only the axis itself needs a dummy coordinate.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Set Filter Module
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2
open Geometry.SimplicialComplex

/-- A scalar width on a simplex, small compared with a finite family of
positive affine functions and separated from all nonincident simplices.
Only its restriction to the affine span prescribes the tube. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∀ s ∈ K.faces,
    let D := {x | ∃ q ∈ K.faces, q ⊂ s ∧ x ∈ hull q}
    ∀ f : Finset (Space n) → Space n → Space n →ᵃ[ℝ] ℝ,
    (∀ q ∈ K.faces, s ⊆ q → ∀ i ∈ s, ∀ z ∈ hull s \ D, 0 < f q i z) →
    ∃ ρ : Space n → ℝ,
      DefinableGraph true univ (fun x : (univ : Set (Space n)) => fun _ : Fin 1 => ρ x.val) ∧
      ContDiff ℝ 1 ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, 0 < ρ x → ContDiffAt ℝ ∞ ρ x) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) ∧
      (∀ z ∈ affineSpan ℝ (s : Set (Space n)), 0 < ρ z ↔ z ∈ hull s \ D) ∧
      (∃ (m : ℕ) (C : ℝ), ∀ z ∈ hull s \ D, Metric.infDist z D ^ (m + 1) ≤ C * ρ z) ∧
      (∀ z ∈ hull s \ D, ∀ q ∈ K.faces, ¬s ⊆ q → ∀ y ∈ hull q, ρ z < dist y z) ∧
      ∀ z ∈ hull s \ D, ∀ q ∈ K.faces, s ⊆ q → ∀ i ∈ s, ρ z < f q i z

/-- Regularity and definability of a scaled radial profile with a scalar
width. Derivatives of the width are bounded on its positive locus. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∀ s ∈ K.faces,
    let D := {x | ∃ q ∈ K.faces, q ⊂ s ∧ x ∈ hull q}
    let A := affineSpan ℝ (s : Set (Space n))
    ∀ (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ),
    (∀ x, P x ∈ A) → EqOn P id (A : Set (Space n)) →
    DefinableGraph true univ (fun x : (univ : Set (Space n)) => fun _ : Fin 1 => ρ x.val) →
    ContDiff ℝ 1 ρ → (∀ x, 0 ≤ ρ x) → (∀ x, 0 < ρ x → ContDiffAt ℝ ∞ ρ x) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) →
    (∀ z ∈ A, 0 < ρ z ↔ z ∈ hull s \ D) →
    (∃ (m : ℕ) (C : ℝ), ∀ z ∈ hull s \ D, Metric.infDist z D ^ (m + 1) ≤ C * ρ z) →
    let φ : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0
    let d := fun x : Space n => Real.sqrt (∑ i, (x i - P x i) ^ 2)
    let r : Space n → ℝ := fun x => if d x = 0 then 1 else
      if d x < ρ (P x) then d x / ρ (P x) else 2 - ρ (P x) / d x
    let G := fun x => P x + (φ (r x) / r x) • (x - P x)
    (∀ x, P x ≠ x → DifferentiableAt ℝ r x) ∧
    (∀ x ∉ D, ContDiffAt ℝ ∞ G x) ∧
    (∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ y ∉ D, Metric.infDist y D < 1 →
      ‖iteratedFDeriv ℝ k G y‖ * Metric.infDist y D ^ (m + 1) ≤ C) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (G x) (G y) ≤ L * dist x y) ∧
    DefinableGraph true univ (fun x : K.space => G x.val)

/-- Scaled barycentric coordinates. Each vertex test is nonexpanding,
vanishes on the opposite affine span, and detects the open subfaces. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n),
    ∃ f : Finset (Space n) → Space n → Space n →ᵃ[ℝ] ℝ,
    ∀ q ∈ K.faces,
      (∀ i ∈ q, ∀ x y, dist (f q i x) (f q i y) ≤ dist x y) ∧
      (∀ x ∈ affineSpan ℝ (q : Set (Space n)),
        (x ∈ hull q ↔ ∀ i ∈ q, 0 ≤ f q i x) ∧
        (x ∈ intrinsicInterior ℝ (hull q) ↔ ∀ i ∈ q, 0 < f q i x)) ∧
      ∀ s ∈ K.faces, s ⊆ q →
        (∀ i ∈ q, i ∉ s → ∀ z ∈ affineSpan ℝ (s : Set (Space n)), f q i z = 0) ∧
        ∀ i ∈ s, ∀ z ∈ hull s \ {x | ∃ t ∈ K.faces, t ⊂ s ∧ x ∈ hull t}, 0 < f q i z

section Helpers

variable {n : ℕ} {K : OMA.S_arxiv_2611_16672_c2.Complex n}
variable {s q : Finset (Space n)} {x y : Space n}

private noncomputable def eu (v : Space n) : ℝ := Real.sqrt (∑ i, (v i) ^ 2)

private lemma eu_sq (v : Space n) : eu v ^ 2 = ∑ i, (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma eu_nn (v : Space n) : 0 ≤ eu v := Real.sqrt_nonneg _

private lemma eu_zero : eu (0 : Space n) = 0 := by simp [eu]

private lemma norm_eu (v : Space n) : ‖v‖ ≤ eu v := by
  apply (pi_norm_le_iff_of_nonneg (eu_nn v)).mpr
  intro i
  have h : (v i) ^ 2 ≤ eu v ^ 2 := by
    rw [eu_sq]
    exact Finset.single_le_sum (f := fun j => (v j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (v i), eu_nn v, abs_nonneg (v i)]

private lemma eu_norm (v : Space n) : eu v ≤ Real.sqrt n * ‖v‖ := by
  have h : eu v ^ 2 ≤ (Real.sqrt n * ‖v‖) ^ 2 := by
    rw [eu_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have b : |v i| ≤ ‖v‖ := by
          rw [← Real.norm_eq_abs]
          exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mp le_rfl i
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
      _ = _ := by simp
  nlinarith [show 0 ≤ Real.sqrt n * ‖v‖ by positivity, eu_nn v]

private lemma eu_scale (v : Space n) {t : ℝ} (ht : 0 ≤ t) :
    eu (t • v) = t * eu v := by
  have h : eu (t • v) ^ 2 = (t * eu v) ^ 2 := by
    rw [eu_sq, mul_pow, eu_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_pow t (v i) 2
  nlinarith [eu_nn (t • v), mul_nonneg ht (eu_nn v)]

private lemma inPlane (hx : x ∈ hull s) : x ∈ affineSpan ℝ (s : Set (Space n)) := by
  rw [← affineSpan_convexHull]
  exact subset_affineSpan ℝ _ hx

-- Restrict the second variable of the dot product to a subspace.
private noncomputable def gram (V : Submodule ℝ (Space n)) :
    Space n →ₗ[ℝ] (V →ₗ[ℝ] ℝ) where
  toFun x :=
    { toFun := fun v => ∑ i, v.val i * x i
      map_add' := by
        intro v w
        change ∑ i, (v.val i + w.val i) * x i = (∑ i, v.val i * x i) + ∑ i, w.val i * x i
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        change ∑ i, (r * v.val i) * x i = r * ∑ i, v.val i * x i
        simp only [mul_assoc, Finset.mul_sum] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    change ∑ i, v.val i * (x i + y i) = (∑ i, v.val i * x i) + ∑ i, v.val i * y i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro v
    change ∑ i, v.val i * (r * x i) = r * ∑ i, v.val i * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (v.val i) r (x i)

private lemma solveGram (V : Submodule ℝ (Space n)) :
    ∃ L : Space n →ₗ[ℝ] Space n, (∀ v, L v ∈ V) ∧
      (∀ v ∈ V, L v = v) ∧ (∀ v, gram V (L v) = gram V v) ∧
      ∀ v, L v = 0 ↔ gram V v = 0 := by
  let B := (gram V).comp V.subtype
  have inj : Function.Injective B := by
    intro v w h
    have sub : B (v - w) = 0 := by rw [map_sub, h, sub_self]
    have e : ∑ i, (v - w).val i * (v - w).val i = 0 := DFunLike.congr_fun sub (v - w)
    have z : eu (v - w).val = 0 := by
      unfold eu
      simp only [sq, e, Real.sqrt_zero]
    apply sub_eq_zero.mp
    exact Subtype.ext (norm_le_zero_iff.mp ((norm_eu (v - w).val).trans z.le))
  have dim : Module.finrank ℝ V = Module.finrank ℝ (V →ₗ[ℝ] ℝ) := by
    rw [finrank_linearMap, finrank_self, mul_one]
  let b := LinearEquiv.ofInjectiveOfFinrankEq B inj dim
  let L := V.subtype.comp (b.symm.toLinearMap.comp (gram V))
  have agree (v) : gram V (L v) = gram V v := b.apply_symm_apply _
  refine ⟨L, fun v => (b.symm (gram V v)).property, ?_, agree, ?_⟩
  · intro v hv
    exact congrArg Subtype.val (b.symm_apply_apply (⟨v, hv⟩ : V))
  intro v
  constructor
  · intro h
    rw [← agree v, h, map_zero]
  · intro h
    change (b.symm (gram V v)).val = 0
    exact congrArg Subtype.val ((congrArg b.symm h).trans (map_zero b.symm))

private lemma edgeTest (s : Finset (Space n)) (v : Space n) :
    gram (affineSpan ℝ (s : Set (Space n))).direction v = 0 ↔
      ∀ a ∈ s, ∀ b ∈ s, ∑ i, (a i - b i) * v i = 0 := by
  constructor
  · intro h a ha b hb
    have mem : a - b ∈ (affineSpan ℝ (s : Set (Space n))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (s : Set (Space n)) ha)
        (subset_affineSpan ℝ (s : Set (Space n)) hb)
    exact DFunLike.congr_fun h ⟨a - b, mem⟩
  intro h
  rw [direction_affineSpan]
  apply LinearMap.ext
  rintro ⟨w, hw⟩
  change ∑ i, w i * v i = 0
  unfold vectorSpan at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact h a ha b hb
  | zero => simp
  | add a b _ _ ha hb =>
    change ∑ i, (a i + b i) * v i = 0
    simp only [add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | smul c z _ hz =>
    change ∑ i, (c * z i) * v i = 0
    simp only [mul_assoc, ← Finset.mul_sum, hz, mul_zero]

private lemma project (hs : s ∈ K.faces) :
    ∃ P : Space n →ᵃ[ℝ] Space n,
      (∀ x, P x ∈ affineSpan ℝ (s : Set (Space n))) ∧
      EqOn P id (affineSpan ℝ (s : Set (Space n)) : Set (Space n)) ∧
      (∀ x y, eu (P x - P y) ≤ eu (x - y)) ∧
      ∀ x y, P x = P y ↔ ∀ a ∈ s, ∀ b ∈ s, ∑ i, (a i - b i) * (x i - y i) = 0 := by
  obtain ⟨o, ho⟩ := nonempty_of_mem_faces hs
  let A := affineSpan ℝ (s : Set (Space n))
  have base : o ∈ A := subset_affineSpan ℝ _ ho
  obtain ⟨L, mem, fixL, agree, ker⟩ := solveGram A.direction
  let P : Space n →ᵃ[ℝ] Space n :=
    { toFun := fun x => L (x - o) + o
      linear := L
      map_vadd' := by
        intros
        simp only [vadd_eq_add, add_sub_assoc, map_add, add_assoc] }
  have diff (x y) : P x - P y = L (x - y) := (P.linearMap_vsub x y).symm
  refine ⟨P, fun x => AffineSubspace.vadd_mem_of_mem_direction (mem (x - o)) base, ?_, ?_, ?_⟩
  · intro x hx
    change L (x - o) + o = x
    have dir : x - o ∈ A.direction := AffineSubspace.vsub_mem_direction hx base
    rw [fixL _ dir, sub_add_cancel]
  · intro x y
    rw [diff]
    let v := x - y
    have eq : (∑ i, L v i * L v i) = ∑ i, L v i * v i :=
      DFunLike.congr_fun (agree v) ⟨L v, mem v⟩
    have bound : eu (L v) ^ 2 ≤ eu v ^ 2 := by
      have pos : 0 ≤ ∑ i, (v i ^ 2 - 2 * (L v i * v i) + L v i ^ 2) := by
        apply Finset.sum_nonneg
        intro i _
        nlinarith [sq_nonneg (v i - L v i)]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← eq] at pos
      rw [eu_sq, eu_sq]
      simp only [sq] at pos ⊢
      linarith
    change eu (L v) ≤ eu v
    nlinarith [eu_nn v, eu_nn (L v)]
  · intro x y
    rw [← sub_eq_zero, diff, ker]
    exact edgeTest s (x - y)

variable {P : Space n →ᵃ[ℝ] Space n} {ρ : Space n → ℝ}

private lemma smoothProj (P : Space n →ᵃ[ℝ] Space n) : ContDiff ℝ ∞ P := by
  let L := LinearMap.toContinuousLinearMap P.linear
  have h : ⇑P = fun x => L x + P 0 := by
    funext x
    have e : L (x - 0) = P x - P 0 := P.linearMap_vsub x 0
    rw [sub_zero] at e
    exact (sub_eq_iff_eq_add.mp e.symm)
  rw [h]
  exact L.contDiff.add contDiff_const

private noncomputable def prof (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0

private lemma prof_out {u : ℝ} (hu : 1 ≤ u) : prof u = u := by
  rw [prof, if_neg (show ¬(0 < u ∧ u < 1) from fun h => hu.not_gt h.2),
    max_eq_left (zero_le_one.trans hu)]

private lemma prof_range {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : prof u ∈ Ioc (0 : ℝ) 1 := by
  rcases hu.2.eq_or_lt with e | lt
  · rwa [prof_out e.ge]
  rw [prof, if_pos (And.intro hu.1 lt)]
  exact ⟨mul_pos hu.1 (Real.exp_pos _), (mul_le_of_le_one_right hu.1.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le hu.1.le)))).trans hu.2⟩

private noncomputable def len (P : Space n →ᵃ[ℝ] Space n) (x : Space n) := eu (x - P x)

private noncomputable def rad (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ) (x : Space n) : ℝ :=
  if len P x = 0 then 1 else
    if len P x < ρ (P x) then len P x / ρ (P x) else 2 - ρ (P x) / len P x

private noncomputable def point (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ)
    (w : Space n × ℝ) := P w.1 + (w.2 / rad P ρ w.1) • (w.1 - P w.1)

private noncomputable def move (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ)
    (x : Space n) := point P ρ (x, prof (rad P ρ x))

private lemma len_zero : len P x = 0 ↔ P x = x := by
  constructor
  · intro h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_eu (x - P x)).trans h.le))).symm
  · intro h
    rw [len, h, sub_self, eu_zero]

private lemma rad_inside (h : 0 < len P x) (b : len P x ≤ ρ (P x)) :
    rad P ρ x = len P x / ρ (P x) ∧ rad P ρ x ∈ Ioc (0 : ℝ) 1 := by
  have w := h.trans_le b
  have e : rad P ρ x = len P x / ρ (P x) := by
    rw [rad, if_neg h.ne']
    rcases b.eq_or_lt with eq | lt
    · rw [if_neg eq.ge.not_gt, eq, div_self w.ne']
      norm_num
    · exact if_pos lt
  rw [e]
  exact ⟨rfl, div_pos h w, (div_le_one w).mpr b⟩

private lemma rad_outside (h : len P x = 0 ∨ ρ (P x) ≤ len P x) : 1 ≤ rad P ρ x := by
  by_cases e : len P x = 0
  · exact le_of_eq (show rad P ρ x = 1 by rw [rad, if_pos e]).symm
  have pos := lt_of_le_of_ne (show 0 ≤ len P x from eu_nn _) (Ne.symm e)
  have le := h.resolve_left e
  rw [rad, if_neg e, if_neg le.not_gt]
  linarith [(div_le_one pos).mpr le]

private lemma rad_pos (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ) (x : Space n) :
    0 < rad P ρ x := by
  rcases (show 0 ≤ len P x from eu_nn _).eq_or_lt with e | h
  · exact zero_lt_one.trans_le (rad_outside (.inl e.symm))
  rcases le_total (len P x) (ρ (P x)) with b | b
  · exact (rad_inside h b).2.1
  exact zero_lt_one.trans_le (rad_outside (.inr b))

private lemma point_self (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ) (x : Space n) :
    point P ρ (x, rad P ρ x) = x := by
  change P x + (rad P ρ x / rad P ρ x) • (x - P x) = x
  rw [div_self (rad_pos P ρ x).ne', one_smul, add_comm, sub_add_cancel]

private lemma stationary (h : 1 ≤ rad P ρ x) : move P ρ x = x := by
  rw [move, prof_out h, point_self]

private lemma active (h : move P ρ x ≠ x) : 0 < len P x ∧ len P x < ρ (P x) := by
  have a : ¬(len P x = 0 ∨ ρ (P x) ≤ len P x) := fun b => h (stationary (rad_outside b))
  exact ⟨lt_of_le_of_ne (eu_nn _) (fun e => a (.inl e.symm)), lt_of_not_ge (fun e => a (.inr e))⟩

private lemma on_fibre (hp : ∀ z, P (P z) = P z) (x : Space n) (t : ℝ) :
    P (P x + t • (x - P x)) = P x := by
  have e : P.linear (x - P x) = P x - P (P x) := P.linearMap_vsub _ _
  have a : P (t • (x - P x) + P x) = P.linear (t • (x - P x)) + P (P x) :=
    P.map_vadd _ _
  rw [add_comm, a, map_smul, e, hp, sub_self, smul_zero, zero_add]

private lemma point_proj (hp : ∀ z, P (P z) = P z) (ρ : Space n → ℝ) (x : Space n) (u : ℝ) :
    P (point P ρ (x, u)) = P x := on_fibre hp x (u / rad P ρ x)

private lemma point_length (hp : ∀ z, P (P z) = P z)
    (h : 0 < len P x) (b : len P x ≤ ρ (P x)) {u : ℝ} (hu : 0 < u) :
    len P (point P ρ (x, u)) = u * ρ (P x) := by
  rw [len, point_proj hp]
  change eu (P x + (u / rad P ρ x) • (x - P x) - P x) = _
  rw [add_sub_cancel_left, eu_scale _ (div_pos hu (rad_pos P ρ x)).le]
  change u / rad P ρ x * len P x = _
  rw [(rad_inside h b).1, div_eq_mul_inv, inv_div, ← mul_div_assoc, div_mul_cancel₀ _ h.ne']

private lemma point_rad (hp : ∀ z, P (P z) = P z)
    (h : 0 < len P x) (b : len P x ≤ ρ (P x)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    rad P ρ (point P ρ (x, u)) = u := by
  have w := h.trans_le b
  have e := point_length hp h b hu.1
  have le : len P (point P ρ (x, u)) ≤ ρ (P (point P ρ (x, u))) := by
    rw [point_proj hp, e]
    exact mul_le_of_le_one_left w.le hu.2
  have pos : 0 < len P (point P ρ (x, u)) := by rw [e]; exact mul_pos hu.1 w
  rw [(rad_inside pos le).1, point_proj hp, e, mul_div_cancel_right₀ _ w.ne']

private lemma point_twice (hp : ∀ z, P (P z) = P z)
    (h : 0 < len P x) (b : len P x ≤ ρ (P x)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (v : ℝ) :
    point P ρ (point P ρ (x, u), v) = point P ρ (x, v) := by
  change P (point P ρ (x, u)) + (v / rad P ρ (point P ρ (x, u))) •
    (point P ρ (x, u) - P (point P ρ (x, u))) = _
  rw [point_proj hp, point_rad hp h b hu]
  change P x + (v / u) • (P x + (u / rad P ρ x) • (x - P x) - P x) =
    P x + (v / rad P ρ x) • (x - P x)
  rw [add_sub_cancel_left, smul_smul, ← mul_div_assoc, div_mul_cancel₀ _ hu.1.ne']

private lemma coordinates (hp : ∀ z, P (P z) = P z) (ρ : Space n → ℝ) (x : Space n) :
    0 < rad P ρ x ∧ rad P ρ (move P ρ x) = prof (rad P ρ x) ∧
      point P ρ (move P ρ x, rad P ρ x) = x := by
  refine ⟨rad_pos P ρ x, ?_⟩
  by_cases a : len P x = 0 ∨ ρ (P x) ≤ len P x
  · have le := rad_outside a
    rw [stationary le, prof_out le, point_self]
    exact ⟨rfl, rfl⟩
  have h : 0 < len P x := lt_of_le_of_ne (eu_nn _) (fun e => a (.inl e.symm))
  have b : len P x ≤ ρ (P x) := (lt_of_not_ge (fun e => a (.inr e))).le
  have hu := prof_range (rad_inside h b).2
  exact ⟨point_rad hp h b hu, (point_twice hp h b hu _).trans (point_self P ρ x)⟩

private lemma off_axis (hp : ∀ z, P (P z) = P z) (ρ : Space n → ℝ)
    (ne : P x ≠ x) : P (move P ρ x) ≠ move P ρ x := by
  intro e
  have recov := (coordinates hp ρ x).2.2
  let y := move P ρ x
  have base : P y = P x := point_proj hp ρ x (prof (rad P ρ x))
  change P y + (rad P ρ x / rad P ρ y) • (y - P y) = x at recov
  change P y = y at e
  rw [e, sub_self, smul_zero, add_zero] at recov
  exact ne (base.symm.trans (e.trans recov))

private lemma diff_point (hp : ∀ z, P (P z) = P z)
    (dr : ∀ z, P z ≠ z → DifferentiableAt ℝ (rad P ρ) z) (ne : P x ≠ x) :
    DifferentiableAt ℝ (point P ρ) (move P ρ x, rad P ρ x) := by
  let w := (move P ρ x, rad P ρ x)
  have df : DifferentiableAt ℝ (fun z : Space n × ℝ => z.1) w := differentiableAt_fst
  have dp : DifferentiableAt ℝ (fun z : Space n × ℝ => P z.1) w :=
    ((smoothProj P).differentiable (by simp) w.1).comp w df
  have du : DifferentiableAt ℝ (fun z : Space n × ℝ => rad P ρ z.1) w :=
    (dr w.1 (off_axis hp ρ ne)).comp w df
  have ds : DifferentiableAt ℝ (fun z : Space n × ℝ => z.2) w := differentiableAt_snd
  have hinv : DifferentiableAt ℝ (fun z : Space n × ℝ => (rad P ρ z.1)⁻¹) w :=
    (differentiableAt_inv (rad_pos P ρ w.1).ne').comp w du
  have hdiv : DifferentiableAt ℝ (fun z : Space n × ℝ => z.2 / rad P ρ z.1) w := by
    simpa only [div_eq_mul_inv] using ds.fun_mul hinv
  exact dp.fun_add (hdiv.fun_smul (df.fun_sub dp))

private def rim (K : OMA.S_arxiv_2611_16672_c2.Complex n) (s : Finset (Space n)) :=
  {x | ∃ q ∈ K.faces, q ⊂ s ∧ x ∈ hull q}

private lemma continuous_len (dp : Continuous P) : Continuous (len P) := by
  have ce : Continuous (eu (n := n)) := by
    unfold eu
    fun_prop
  exact ce.comp (continuous_id.sub dp)

private lemma fixed_away (dp : Continuous P) (dc : Continuous ρ)
    (image : ∀ z, P z ∈ affineSpan ℝ (s : Set (Space n)))
    (base : ∀ z ∈ affineSpan ℝ (s : Set (Space n)), 0 < ρ z ↔ z ∈ hull s \ rim K s)
    (clearance : ∀ z ∈ hull s \ rim K s, ∀ y ∈ hull q, ρ z < dist y z)
    (hx : x ∈ hull q) : move P ρ x = x ∧ (x ∉ hull s → move P ρ =ᶠ[𝓝 x] id) := by
  have gap (e : P x ≠ x) : ρ (P x) < len P x := by
    rcases lt_or_ge 0 (ρ (P x)) with h | h
    · have b := clearance _ ((base _ (image x)).mp h) x hx
      rw [dist_eq_norm] at b
      exact b.trans_le (norm_eu _)
    exact h.trans_lt (lt_of_le_of_ne (eu_nn _) (fun z => e (len_zero.mp z.symm)))
  constructor
  · by_cases e : P x = x
    · exact stationary (rad_outside (.inl (len_zero.mpr e)))
    exact stationary (rad_outside (.inr (gap e).le))
  intro out
  by_cases axis : P x = x
  · have closed : IsClosed (hull s) := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
    have outside : P x ∈ (hull s)ᶜ := by rw [axis]; exact out
    have near : ∀ᶠ y in 𝓝 x, P y ∈ (hull s)ᶜ :=
      (dp.tendsto x).eventually (closed.isOpen_compl.mem_nhds outside)
    filter_upwards [near] with y hy
    have le : ρ (P y) ≤ 0 := le_of_not_gt fun pos => hy ((base _ (image y)).mp pos).1
    exact stationary (rad_outside (.inr (le.trans (eu_nn _))))
  have near : ∀ᶠ y in 𝓝 x, ρ (P y) < len P y :=
    (isOpen_lt (dc.comp dp) (continuous_len dp)).mem_nhds (gap axis)
  filter_upwards [near] with y hy
  exact stationary (rad_outside (.inr hy.le))

private lemma enlarged (sub : s ⊆ q) (hx : x ∈ hull s) : x ∈ hull q :=
  convexHull_mono (show (s : Set (Space n)) ⊆ (q : Set (Space n)) from fun _ h => sub h) hx

private lemma along (a : Space n →ᵃ[ℝ] ℝ) (t : ℝ) (h : a y = 0) :
    a (y + t • (x - y)) = t * a x := by
  have e : a.linear (x - y) = a x - a y := a.linearMap_vsub _ _
  have b : a (t • (x - y) + y) = a.linear (t • (x - y)) + a y := a.map_vadd _ _
  rw [add_comm, b, map_smul, smul_eq_mul, e, h, sub_zero, add_zero]

private def Tests (q : Finset (Space n)) (f : Space n → Space n →ᵃ[ℝ] ℝ) : Prop :=
  ∀ z ∈ affineSpan ℝ (q : Set (Space n)),
    (z ∈ hull q ↔ ∀ i ∈ q, 0 ≤ f i z) ∧
    (z ∈ intrinsicInterior ℝ (hull q) ↔ ∀ i ∈ q, 0 < f i z)

private lemma preserve {f : Space n → Space n →ᵃ[ℝ] ℝ} (sub : s ⊆ q)
    (tests : Tests q f) (lip : ∀ i ∈ q, ∀ z w, dist (f i z) (f i w) ≤ dist z w)
    (hx : x ∈ hull q) (hy : y ∈ hull s)
    (van : ∀ i ∈ q, i ∉ s → f i y = 0) {t : ℝ} (ht : 0 < t)
    (small : ∀ i ∈ s, dist (y + t • (x - y)) y < f i y) :
    y + t • (x - y) ∈ hull q ∧ (x ∈ intrinsicInterior ℝ (hull q) →
      y + t • (x - y) ∈ intrinsicInterior ℝ (hull q)) := by
  let z := y + t • (x - y)
  have b := inPlane (enlarged sub hy)
  have hz : z ∈ affineSpan ℝ (q : Set (Space n)) := by
    unfold z
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ (q : Set (Space n))).direction.smul_mem t
        (AffineSubspace.vsub_mem_direction (inPlane hx) b)) b
  have pos (i) (hi : i ∈ s) : 0 < f i z := by
    have lt : dist (f i z) (f i y) < f i y := (lip _ (sub hi) z y).trans_lt (small i hi)
    rw [Real.dist_eq] at lt
    linarith [(abs_lt.mp lt).1]
  refine ⟨(tests z hz).1.mpr ?_, fun h => (tests z hz).2.mpr ?_⟩
  · intro i hi
    by_cases a : i ∈ s
    · exact (pos i a).le
    change 0 ≤ f i (y + t • (x - y))
    rw [along (f i) t (van i hi a)]
    exact mul_nonneg ht.le ((tests x (inPlane hx)).1.mp hx i hi)
  · intro i hi
    by_cases a : i ∈ s
    · exact pos i a
    change 0 < f i (y + t • (x - y))
    rw [along (f i) t (van i hi a)]
    exact mul_pos ht ((tests x (inPlane hx)).2.mp h i hi)

private lemma interior_off {f : Space n → Space n →ᵃ[ℝ] ℝ}
    (proper : ¬q ⊆ s) (tests : Tests q f)
    (van : ∀ i ∈ q, i ∉ s → ∀ z ∈ affineSpan ℝ (s : Set (Space n)), f i z = 0)
    (image : ∀ z, P z ∈ affineSpan ℝ (s : Set (Space n)))
    (hx : x ∈ intrinsicInterior ℝ (hull q)) : P x ≠ x ∧ x ∉ rim K s := by
  have pos := (tests x (inPlane (intrinsicInterior_subset hx))).2.mp hx
  have no : x ∉ affineSpan ℝ (s : Set (Space n)) := by
    intro h
    apply proper
    intro i hi
    by_contra neg
    exact (pos i hi).ne' (van i hi neg _ h)
  refine ⟨fun e => no (e ▸ image x), ?_⟩
  rintro ⟨a, _, inc, ha⟩
  exact no (inPlane (enlarged inc.1 ha))

private lemma bounded_ray (hx : x ∈ hull s \ rim K s)
    (fixP : P x = x) (dp : Continuous P) (dc : Continuous ρ)
    (image : ∀ z, P z ∈ affineSpan ℝ (s : Set (Space n)))
    (base : ∀ z ∈ affineSpan ℝ (s : Set (Space n)), 0 < ρ z ↔ z ∈ hull s \ rim K s)
    {L : ℝ} (hl : 0 ≤ L) (lip : ∀ y z, dist (P y) (P z) ≤ L * dist y z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, P y ∈ hull s ∧ ∃ u ∈ Icc 0 (C * dist y x),
      ∃ v : Space n, ‖v‖ ≤ C ∧ move P ρ y = P y + prof u • v := by
  let a := ρ x / 2
  have pos := (base x (inPlane hx.1)).mpr hx
  have ha : 0 < a := half_pos pos
  let B := Real.sqrt n * (1 + L)
  have hb : 0 ≤ B := by unfold B; positivity
  let C := max (B / a) (ρ x + 1)
  have hc : 0 ≤ C := (div_nonneg hb ha.le).trans (le_max_left _ _)
  have around : ∀ᶠ y in 𝓝 x, ρ (P y) ∈ Ioo a (ρ x + 1) := by
    have atx : ρ (P x) ∈ Ioo a (ρ x + 1) := by
      rw [fixP]
      exact ⟨half_lt_self pos, lt_add_one _⟩
    exact ((dc.comp dp).tendsto x).eventually (isOpen_Ioo.mem_nhds atx)
  have near : ∀ᶠ y in 𝓝 x, len P y < a :=
    ((continuous_len dp).tendsto x).eventually (gt_mem_nhds ((len_zero.mpr fixP).le.trans_lt ha))
  refine ⟨C, hc, ?_⟩
  filter_upwards [around, near] with y hy small
  have w := ha.trans hy.1
  refine ⟨((base _ (image y)).mp w).1, ?_⟩
  rcases (show 0 ≤ len P y from eu_nn _).eq_or_lt with e | h
  · refine ⟨0, ⟨le_rfl, mul_nonneg hc dist_nonneg⟩, 0, by rwa [norm_zero], ?_⟩
    rw [stationary (rad_outside (.inl e.symm)), len_zero.mp e.symm, smul_zero, add_zero]
  have er := (rad_inside h (small.trans hy.1).le).1
  have bound : len P y ≤ B * dist y x := by
    have step := lip y x
    rw [fixP, dist_comm (P y)] at step
    have b : dist y (P y) ≤ (1 + L) * dist y x := by
      rw [add_mul, one_mul]
      exact (dist_triangle y x (P y)).trans (add_le_add le_rfl step)
    refine (eu_norm (y - P y)).trans ?_
    unfold B
    rw [← dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)
  have r := rad_pos P ρ y
  refine ⟨rad P ρ y, ⟨r.le, ?_⟩, (rad P ρ y)⁻¹ • (y - P y), ?_, ?_⟩
  · rw [er]
    calc
      _ ≤ len P y / a := div_le_div_of_nonneg_left h.le ha hy.1.le
      _ ≤ B * dist y x / a := div_le_div_of_nonneg_right bound ha.le
      _ = B / a * dist y x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr r)]
    calc
      _ ≤ (rad P ρ y)⁻¹ * len P y :=
        mul_le_mul_of_nonneg_left (norm_eu _) (inv_pos.mpr r).le
      _ = ρ (P y) := by rw [er, inv_div, div_mul_cancel₀ _ h.ne']
      _ ≤ _ := hy.2.le.trans (le_max_right _ _)
  · change P y + (prof (rad P ρ y) / rad P ρ y) • (y - P y) = _
    rw [div_eq_mul_inv, mul_smul]

private lemma ray_in_face {f : Space n → Space n →ᵃ[ℝ] ℝ}
    (hp : ∀ z, P (P z) = P z) (sub : s ⊆ q)
    (tests : Tests q f) (lip : ∀ i ∈ q, ∀ z w, dist (f i z) (f i w) ≤ dist z w)
    (hx : x ∈ hull q) (h : 0 < len P x) (b : len P x ≤ ρ (P x))
    (hy : P x ∈ hull s) (van : ∀ i ∈ q, i ∉ s → f i (P x) = 0)
    (thin : ∀ i ∈ s, ρ (P x) < f i (P x)) (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    point P ρ (x, u) ∈ hull q ∧
      (x ∈ intrinsicInterior ℝ (hull q) → point P ρ (x, u) ∈ intrinsicInterior ℝ (hull q)) ∧
      move P ρ (point P ρ (x, u)) = point P ρ (x, prof u) := by
  have small : dist (point P ρ (x, u)) (P x) ≤ ρ (P x) := by
    rw [dist_eq_norm]
    refine (norm_eu _).trans ?_
    have eq := point_length hp h b hu.1
    rw [len, point_proj hp] at eq
    exact eq.le.trans (mul_le_of_le_one_left (h.trans_le b).le hu.2)
  have keep := preserve sub tests lip hx hy van (div_pos hu.1 (rad_pos P ρ x))
    (fun i hi => small.trans_lt (thin i hi))
  refine ⟨keep.1, keep.2, ?_⟩
  rw [move, point_rad hp h b hu, point_twice hp h b hu]

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro width regular bary n K fin s hs
  obtain ⟨P, image, fixP, contract, ker⟩ := project hs
  have hp (x) : P (P x) = P x := fixP (image x)
  have fixHull : EqOn P id (hull s) := fun _ h => fixP (inPlane h)
  have dp := smoothProj P
  have lp (x y) : dist (P x) (P y) ≤ Real.sqrt n * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_eu _).trans ((contract x y).trans (eu_norm _))
  obtain ⟨f, tests⟩ := bary n K
  obtain ⟨ρ, graph, dc, nn, smooth, bounds, base, lower, clear, thin⟩ :=
    width n K fin s hs f (fun q hq sub => ((tests q hq).2.2 s hs sub).2)
  obtain ⟨dr, dg, growth, lg, gg⟩ :=
    regular n K fin s hs P ρ image fixP graph dc nn smooth bounds base lower
  have away (q) (hq : q ∈ K.faces) (no : ¬s ⊆ q) (x) (hx : x ∈ hull q) :=
    fixed_away (K := K) dp.continuous dc.continuous image base
      (fun z hz => clear z hz q hq no) hx
  refine ⟨P, move P ρ, fixHull, dp, ⟨Real.sqrt n, Real.sqrt_nonneg _, lp⟩, ker, ?_,
    away, dg, growth, ?_, lg, gg, rad P ρ, point P ρ, coordinates hp ρ, ?_⟩
  · intro x
    exact ⟨point_proj hp ρ x (prof (rad P ρ x)), hp x,
      stationary (rad_outside (.inl (len_zero.mpr (hp x))))⟩
  · intro x hx
    exact bounded_ray (K := K) hx (fixHull hx.1) dp.continuous dc.continuous image base
      (Real.sqrt_nonneg _) lp
  intro q hq
  obtain ⟨lip, test, vanish⟩ := tests q hq
  by_cases sub : s ⊆ q
  · have van := (vanish s hs sub).1
    constructor
    · by_cases rev : q ⊆ s
      · left
        intro x hx
        have axis : P x = x := fixHull (enlarged rev hx)
        exact stationary (rad_outside (.inl (len_zero.mpr axis)))
      right
      intro x hx
      obtain ⟨ne, out⟩ := interior_off (K := K) (f := f q) rev test van image hx
      have cg : ContDiffAt ℝ ∞ (move P ρ) x := dg x out
      exact ⟨cg.differentiableAt (by simp), dr x ne, diff_point (ρ := ρ) hp dr ne⟩
    intro x hx
    by_cases e : move P ρ x = x
    · exact Or.inl e
    obtain ⟨h, b⟩ := active e
    have inBase := (base _ (image x)).mp (h.trans b)
    exact Or.inr ⟨(rad_inside h b.le).2.2, point_self P ρ x,
      ray_in_face (f := f q) hp sub test lip hx h b.le inBase.1
        (fun i hi hi' => van i hi hi' _ (image x)) (thin _ inBase q hq sub)⟩
  · exact ⟨Or.inl (fun x hx => (away q hq sub x hx).1),
      fun x hx => Or.inl (away q hq sub x hx).1⟩

end OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1
