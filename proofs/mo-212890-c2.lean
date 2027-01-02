import OMAStatements.S_mo_212890_c2

open Set
open OMA.S_mo_212890_c2

namespace SimplexCover
noncomputable section
variable {d n : ℕ}

private def asMap (p : Coeff d) : V d →ᵃ[ℝ] V d where
  toFun := evalA p
  linear := {
    toFun := fun x => ∑ j, x j • p (some j)
    map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [Finset.smul_sum, mul_smul] }
  map_vadd' := by
    intro x y
    simp [vadd_eq_add, evalA, add_smul, Finset.sum_add_distrib, add_assoc]

private def encode (f : V d →ᵃ[ℝ] V d) : Coeff d
  | none => f 0
  | some j => f.linear (Pi.single j 1)

private lemma expand (f : V d →ᵃ[ℝ] V d) (x : V d) : evalA (encode f) x = f x := by
  have h : f.linear x = ∑ j, x j • f.linear (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp
  simpa [evalA, encode, vadd_eq_add, h] using (f.map_vadd 0 x).symm

private lemma frame_ext (f : V d →ᵃ[ℝ] V d) (h : ∀ v, f (vertex v) = vertex v)
    (x : V d) : f x = x := by
  have h0 : f 0 = 0 := h none
  have hj (j : Fin d) : f.linear (Pi.single j 1) = Pi.single j 1 := by
    have h1 : f (Pi.single j 1) = Pi.single j 1 := h (some j)
    simpa [vadd_eq_add, h0, h1] using (f.map_vadd 0 (Pi.single j 1)).symm
  rw [← expand f x]
  simpa [evalA, encode, hj, h0] using (pi_eq_sum_univ' x).symm

private lemma vertex_in (v : Col d) : vertex v ∈ simplex d := by
  cases v with
  | none => simp [vertex, simplex]
  | some j =>
    exact ⟨(single_mem_stdSimplex ℝ j).1, (single_mem_stdSimplex ℝ j).2.le⟩

private lemma convex_simplex (d : ℕ) : Convex ℝ (simplex d) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

private lemma from_corners (f : V d →ᵃ[ℝ] V d)
    (h : ∀ b, f (corner b) ∈ simplex d) : MapsTo f (cube d) (simplex d) := by
  let S := (univ : Set (Fin d)).pi fun _ => ({0, 1} : Set ℝ)
  have sub : S ⊆ f ⁻¹' simplex d := by
    intro x hx
    let b : Fin d → Bool := fun i => decide (x i = 1)
    have he : corner b = x := by
      funext i
      rcases mem_univ_pi.mp hx i with h0 | h1
      · simp [b, corner, h0]
      · have h1' : x i = 1 := h1
        simp [b, corner, h1']
    exact he ▸ h b
  intro x hx
  apply convexHull_min sub ((convex_simplex d).affine_preimage f)
  unfold S
  rw [convexHull_pi]
  apply mem_univ_pi.mpr
  intro i
  rw [convexHull_pair, segment_eq_Icc zero_le_one]
  exact ⟨hx.1 i, hx.2 i⟩

private def sideMap (s : Face d) (p : Coeff d) : V d →ᵃ[ℝ] ℝ :=
  let a := (AffineMap.proj s.1 : V d →ᵃ[ℝ] ℝ).comp (asMap p)
  if s.2 then AffineMap.const ℝ (V d) 1 - a else a

private lemma side_eq (s : Face d) (p : Coeff d) (x : V d) :
    sideMap s p x = slack s (evalA p x) := by
  unfold sideMap slack
  split <;> rfl

private lemma in_cube (y : V d) : y ∈ cube d ↔ ∀ s : Face d, 0 ≤ slack s y := by
  constructor
  · intro hy s
    unfold slack
    split
    · exact sub_nonneg.mpr (hy.2 _)
    · exact hy.1 _
  · intro h
    exact ⟨fun j => h (j, false), fun j => sub_nonneg.mp (h (j, true))⟩

/- 若一组仿射松弛量不能同时为负，将它们的联合像与开负正交象限分离。 -/
private lemma separate (g : V d →ᵃ[ℝ] V n)
    (h : ∀ x ∈ simplex d, ∃ i, 0 ≤ g x i) :
    ∃ w ∈ stdSimplex ℝ (Fin n), ∀ v, 0 ≤ ∑ i, w i * g (vertex v) i := by
  let U : Set (V n) := {y | ∀ i, y i < 0}
  have co : Convex ℝ U := by
    change Convex ℝ {y : V n | ∀ i, y i < 0}
    rw [ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_lt (LinearMap.proj i).isLinear 0
  have op : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have dj : Disjoint U (g '' simplex d) := by
    rw [Set.disjoint_left]
    rintro _ hu ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := h x hx
    exact (hu i).not_ge hi
  obtain ⟨f, r, hf, hg⟩ := geometric_hahn_banach_open co op
    ((convex_simplex d).affine_image g) dj
  let u : V n := fun _ => -1
  have hu : f u < r := hf u (fun _ => neg_one_lt_zero)
  have hr : 0 ≤ r := by
    by_contra! hr
    have hn := hu.trans hr
    have H := hf ((r / f u) • u) (fun _ => mul_neg_of_pos_of_neg
      (div_pos_of_neg_of_neg hr hn) neg_one_lt_zero)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at H
    exact lt_irrefl _ H
  let w : V n := fun i => f (Pi.single i 1)
  have hw (i : Fin n) : 0 ≤ w i := by
    by_contra! hi
    let t := (f u - r) / w i
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr hu) hi
    have H := hf (u - t • Pi.single i 1) (by
      intro j
      have e : 0 ≤ (Pi.single i (1 : ℝ) : V n) j := (single_mem_stdSimplex ℝ i).1 j
      exact (sub_le_self _ (mul_nonneg ht.le e)).trans_lt neg_one_lt_zero)
    rw [map_sub, map_smul, smul_eq_mul] at H
    change f u - t * w i < r at H
    rw [show t * w i = f u - r from div_mul_cancel₀ _ hi.ne] at H
    linarith
  have rep (y : V n) : f y = ∑ i, w i * y i := by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
    simp [w, mul_comm]
  have pos : 0 < ∑ i, w i := by
    by_contra! hn
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp
      (le_antisymm hn (Finset.sum_nonneg fun i _ => hw i))
    have z (i : Fin n) := hz i (Finset.mem_univ i)
    have hv := hu.trans_le (hg _ ⟨_, vertex_in (d := d) none, rfl⟩)
    rw [rep, rep] at hv
    simp [z] at hv
  refine ⟨fun i => (∑ j, w j)⁻¹ * w i, ⟨fun i => mul_nonneg (by positivity) (hw i),
    by rw [← Finset.mul_sum, inv_mul_cancel₀ pos.ne']⟩, ?_⟩
  intro v
  simp only [mul_assoc, ← Finset.mul_sum, ← rep]
  exact mul_nonneg (by positivity) (hr.trans (hg _ ⟨_, vertex_in v, rfl⟩))

private lemma propagate (f : V d →ᵃ[ℝ] ℝ) (h : ∀ v, 0 ≤ f (vertex v))
    (x : V d) (hx : x ∈ simplex d) : 0 ≤ f x := by
  have hv (j : Fin d) : 0 ≤ f.linear (Pi.single j 1) + f 0 := by
    have he := f.map_vadd 0 (Pi.single j 1)
    rw [vadd_eq_add, add_zero, vadd_eq_add] at he
    rw [← he]
    exact h (some j)
  have H := Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (hx.1 j) (hv j)
  have he : f.linear x = ∑ j, x j * f.linear (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← he] at H
  have hh := f.map_vadd 0 x
  rw [vadd_eq_add, add_zero, vadd_eq_add] at hh
  have h0 : 0 ≤ f 0 := h none
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) h0]

private def joint (p : Fin n → Coeff d) (s : Fin n → Face d) : V d →ᵃ[ℝ] V n :=
  AffineMap.pi fun i => sideMap (s i) (p i)

private lemma joint_eq (p : Fin n → Coeff d) (s : Fin n → Face d) (x : V d) (i : Fin n) :
    joint p s x i = slack (s i) (evalA (p i) x) := side_eq _ _ _

private lemma weighted (g : V d →ᵃ[ℝ] V n) (w : V n) (hw : w ∈ stdSimplex ℝ (Fin n))
    (h : ∀ v, 0 ≤ ∑ i, w i * g (vertex v) i) (x : V d) (hx : x ∈ simplex d) :
    ∃ i, 0 ≤ g x i := by
  let L : V n →ₗ[ℝ] ℝ := {
    toFun := fun y => ∑ i, w i * y i
    map_add' := by intro y z; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intro c y; simp [Finset.mul_sum, mul_left_comm] }
  have ha : 0 ≤ ∑ i, w i * g x i := propagate (L.toAffineMap.comp g) h x hx
  by_contra! hneg
  have hwpos : ∃ i, 0 < w i := by
    by_contra! hz
    have he := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hz i)
    rw [hw.2] at he
    exact one_pos.not_ge he
  obtain ⟨i, hi⟩ := hwpos
  exact ha.not_gt (Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (hw.1 j) (hneg j).le) ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hneg i)⟩)

private lemma certify {P : Fin n → Set (V d)} (h : Covers d n P) :
    (system d n).Nonempty := by
  choose e he using h.1
  let p i := encode (e i).toAffineMap
  let q i := encode (e i).symm.toAffineMap
  have hp (i) (x) : evalA (p i) x = e i x := expand _ _
  have hq (i) (x) : evalA (q i) x = (e i).symm x := expand _ _
  have sep (s : Fin n → Face d) (x : V d) (hx : x ∈ simplex d) :
      ∃ i, 0 ≤ joint q s x i := by
    rw [← h.2] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [he] at hi
    obtain ⟨y, hy, rfl⟩ := hi
    refine ⟨i, ?_⟩
    rw [joint_eq, hq, AffineEquiv.symm_apply_apply]
    exact (in_cube y).mp hy (s i)
  choose w hw ht using fun s => separate (joint q s) (sep s)
  refine ⟨(p, q, w), ?_, ?_, ?_, hw, ?_⟩
  · intro i v
    change evalA (q i) (evalA (p i) _) = _
    rw [hp, hq, AffineEquiv.symm_apply_apply]
  · intro i v
    change evalA (p i) (evalA (q i) _) = _
    rw [hq, hp, AffineEquiv.apply_symm_apply]
  · intro i b
    change evalA (p i) _ ∈ _
    rw [hp, ← h.2]
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [he]
    refine ⟨corner b, ?_, rfl⟩
    constructor <;> intro j <;> simp [corner] <;> split <;> norm_num
  · intro s v
    simpa only [joint_eq] using ht s v

private lemma realize (z : DataVec d n) (hz : z ∈ system d n) :
    Covers d n (fun i => evalA (z.1 i) '' cube d) := by
  obtain ⟨hf, hg, hc, hw, ht⟩ := hz
  have fg (i) : Function.LeftInverse (evalA (z.2.1 i)) (evalA (z.1 i)) :=
    frame_ext ((asMap (z.2.1 i)).comp (asMap (z.1 i))) (hf i)
  have gf (i) : Function.RightInverse (evalA (z.2.1 i)) (evalA (z.1 i)) :=
    frame_ext ((asMap (z.1 i)).comp (asMap (z.2.1 i))) (hg i)
  constructor
  · intro i
    exact ⟨AffineEquiv.ofBijective (φ := asMap (z.1 i))
      ⟨(fg i).injective, (gf i).surjective⟩, rfl⟩
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    rintro _ ⟨x, hx, rfl⟩
    exact from_corners (asMap (z.1 i)) (hc i) hx
  · intro x hx
    by_contra hn
    have bad (i : Fin n) : ∃ s, slack s (evalA (z.2.1 i) x) < 0 := by
      by_contra! hi
      exact hn (mem_iUnion.mpr ⟨i, _, (in_cube _).mpr hi, gf i x⟩)
    choose s hs using bad
    have cert : ∀ v, 0 ≤ ∑ i, z.2.2 s i * joint z.2.1 s (vertex v) i := by
      simpa only [joint_eq] using ht s
    obtain ⟨i, hi⟩ := weighted _ _ (hw s) cert x hx
    rw [joint_eq] at hi
    exact (hs i).not_ge hi

/- 有限方程组的闭性与确定性选点。 -/
private lemma closed_simplex (d : ℕ) : IsClosed (simplex d) := by
  unfold simplex
  rw [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

private lemma continuous_eval {X : Type} [TopologicalSpace X] {p : X → Coeff d} {x : X → V d}
    (hp : Continuous p) (hx : Continuous x) :
    Continuous fun t => evalA (p t) (x t) := by
  unfold evalA
  fun_prop

private lemma continuous_slack (s : Face d) : Continuous (slack s) := by
  unfold slack
  split <;> fun_prop

private lemma closed_system (d n : ℕ) : IsClosed (system d n) := by
  unfold system
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · refine isClosed_iInter fun i => isClosed_iInter fun v => isClosed_eq ?_ continuous_const
    exact continuous_eval (by fun_prop) (continuous_eval (by fun_prop) continuous_const)
  · refine isClosed_iInter fun i => isClosed_iInter fun v => isClosed_eq ?_ continuous_const
    exact continuous_eval (by fun_prop) (continuous_eval (by fun_prop) continuous_const)
  · refine isClosed_iInter fun i => isClosed_iInter fun b => ?_
    exact (closed_simplex d).preimage
      (continuous_eval (p := fun z : DataVec d n => z.1 i) (x := fun _ => corner b)
        (by fun_prop) continuous_const)
  · refine isClosed_iInter fun s => ?_
    exact (isClosed_stdSimplex ℝ (Fin n)).preimage
      (show Continuous fun z : DataVec d n => z.2.2 s by fun_prop)
  · refine isClosed_iInter fun s => isClosed_iInter fun v => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun i _ => Continuous.mul (by fun_prop)
      ((continuous_slack (s i)).comp (continuous_eval
        (p := fun z : DataVec d n => z.2.1 i) (x := fun _ => vertex v)
        (by fun_prop) continuous_const))

private lemma restrict_ok (l : List (Axis d n)) (S : Set (DataVec d n))
    (hc : IsCompact S) (hne : S.Nonempty) :
    (restrictAxes l S).Nonempty ∧ restrictAxes l S ⊆ S ∧
    ∀ a ∈ l, ∀ x ∈ restrictAxes l S, ∀ y ∈ restrictAxes l S, entry a x = entry a y := by
  induction l generalizing S with
  | nil => exact ⟨hne, Subset.rfl, by simp⟩
  | cons a l ih =>
    have he : Continuous (entry a) := by unfold entry; fun_prop
    obtain ⟨z, hz, hmin⟩ := (hc.image he).sInf_mem (hne.image (entry a))
    let T := {z ∈ S | entry a z = sInf (entry a '' S)}
    have ht : IsCompact T := hc.inter_right (isClosed_eq he continuous_const)
    obtain ⟨hne', hs, hconst⟩ := ih T ht ⟨z, hz, hmin⟩
    rw [restrictAxes]
    refine ⟨hne', fun _ hx => (hs hx).1, ?_⟩
    intro b hb x hx y hy
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hs hx).2.trans (hs hy).2.symm
    · exact hconst b hb x hx y hy

private lemma chosen (h : (system d n).Nonempty) :
    ∃ z ∈ system d n, coeffs d n = z.1 := by
  let S := system d n
  let r := sInf (norm '' S) + 1
  let T := {z ∈ S | ‖z‖ ≤ r}
  have hc : IsCompact T := by
    have he : T = Metric.closedBall 0 r ∩ S := by
      ext x
      simp [T, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (closed_system d n)
  have ht : T.Nonempty := by
    by_contra hn
    have hr : r ≤ sInf (norm '' S) := by
      apply le_csInf (h.image norm)
      rintro _ ⟨x, hx, rfl⟩
      exact le_of_not_ge fun hh => hn ⟨x, hx, hh⟩
    unfold r at hr
    linarith
  obtain ⟨⟨z, hz⟩, hs, hconst⟩ := restrict_ok (axes d n) T hc ht
  refine ⟨z, (hs hz).1, ?_⟩
  funext i v j
  let a : Axis d n := (i, v, j)
  have ha : a ∈ axes d n := by
    cases v <;> simp [a, axes, List.mem_finRange]
  have he : entry a '' selected d n = {entry a z} := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hconst a ha x hx z hz
    · rintro rfl
      exact ⟨z, hz, rfl⟩
  change sInf (entry a '' selected d n) = entry a z
  rw [he, csInf_singleton]

/- 先给出有限搜索所需的上界。把最大的重心坐标换到余量位置，
   其余坐标向上舍入，所需总余量至多为 d / (d + 1)^2。 -/
private def total (d : ℕ) : V d →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.mul_sum]

private def swapMap : Col d → V d →ᵃ[ℝ] V d
  | none => AffineMap.id ℝ (V d)
  | some j => AffineMap.pi fun i =>
      if i = j then AffineMap.const ℝ (V d) 1 - (total d).toAffineMap
      else (AffineMap.proj i : V d →ᵃ[ℝ] ℝ)

private lemma swap_some (j : Fin d) (x : V d) :
    swapMap (some j) x = Function.update x j (1 - ∑ i, x i) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [swapMap, total]
  · simp [swapMap, h]

private lemma swap_sum (j : Fin d) (x : V d) :
    ∑ i, swapMap (some j) x i = 1 - x j := by
  rw [swap_some, Finset.sum_update_of_mem (Finset.mem_univ j)]
  have h := Finset.sum_update_of_mem (Finset.mem_univ j) x (x j)
  rw [Function.update_eq_self] at h
  linarith

private lemma swap_twice (k : Col d) : Function.Involutive (swapMap k) := by
  intro x
  cases k with
  | none => rfl
  | some j =>
    rw [swap_some, swap_sum, swap_some]
    simp

private lemma swap_in (k : Col d) (x : V d) (hx : x ∈ simplex d) :
    swapMap k x ∈ simplex d := by
  cases k with
  | none => exact hx
  | some j =>
    constructor
    · intro i
      rw [swap_some]
      by_cases hi : i = j
      · subst i
        rw [Function.update_self]
        exact sub_nonneg.mpr hx.2
      · rw [Function.update_of_ne hi]
        exact hx.1 i
    · rw [swap_sum]
      exact sub_le_self _ (hx.1 j)

private lemma pivot (x : V d) :
    ∃ k : Col d, (d : ℝ) ≤ mesh d * (1 - ∑ i, swapMap k x i) := by
  by_contra! h
  have h0 : (mesh d : ℝ) * (1 - ∑ i, x i) < d := h none
  have hi (j : Fin d) : (mesh d : ℝ) * x j ≤ d := by
    have hj := h (some j)
    rw [swap_sum, sub_sub_cancel] at hj
    exact hj.le
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hi j
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold mesh at h0 hs
  push_cast at h0 hs
  linarith

private abbrev Grid (d : ℕ) := Fin d → Fin (mesh d + 2)

private def widths (q : Grid d) : V d := fun j => ((q j).val : ℝ) / mesh d

private def fits (q : Grid d) : Prop :=
  (∀ i, 0 < widths q i) ∧ ∑ i, widths q i ≤ 1

private lemma round_up (y : V d) (hy : y ∈ simplex d)
    (hm : (d : ℝ) ≤ mesh d * (1 - ∑ j, y j)) :
    ∃ q : Grid d, fits q ∧ y ≤ widths q := by
  have hM : 0 < (mesh d : ℝ) := by unfold mesh; positivity
  let a (j : Fin d) := ⌊(mesh d : ℝ) * y j⌋₊ + 1
  have ha (j : Fin d) : a j < mesh d + 2 := by
    have hj : y j ≤ 1 :=
      (Finset.single_le_sum (fun i _ => hy.1 i) (Finset.mem_univ j)).trans hy.2
    have hl : ⌊(mesh d : ℝ) * y j⌋₊ ≤ mesh d :=
      Nat.floor_le_of_le (mul_le_of_le_one_right hM.le hj)
    unfold a
    omega
  let q : Grid d := fun j => ⟨a j, ha j⟩
  have eq (i : Fin d) : widths q i = (↑⌊(mesh d : ℝ) * y i⌋₊ + 1) / (mesh d : ℝ) := by
    simp [widths, q, a]
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [eq]
    positivity
  · have hu (i : Fin d) : (mesh d : ℝ) * widths q i ≤ mesh d * y i + 1 := by
      rw [eq, mul_div_cancel₀ _ hM.ne']
      exact add_le_add_left (Nat.floor_le (mul_nonneg hM.le (hy.1 i))) _
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    apply le_of_mul_le_mul_left _ hM
    linarith
  · intro i
    rw [eq, le_div_iff₀ hM, mul_comm]
    exact (Nat.lt_floor_add_one _).le

private def scale (w : V d) : V d →ₗ[ℝ] V d where
  toFun x i := w i * x i
  map_add' := by intro x y; ext i; simp [mul_add]
  map_smul' := by intro c x; ext i; simp [mul_left_comm]

private lemma box (w : V d) (hw : ∀ i, 0 < w i) :
    ∃ e : V d ≃ᵃ[ℝ] V d, Icc 0 w = e '' cube d := by
  have inv (x : V d) : scale w (fun i => x i / w i) = x := by
    funext i
    exact mul_div_cancel₀ _ (hw i).ne'
  have bij : Function.Bijective (scale w) := by
    constructor
    · intro x y h
      funext i
      exact mul_left_cancel₀ (hw i).ne' (congrFun h i)
    · exact fun x => ⟨_, inv x⟩
  refine ⟨AffineEquiv.ofBijective (φ := (scale w).toAffineMap) bij, ?_⟩
  change Icc 0 w = scale w '' cube d
  ext x
  constructor
  · intro hx
    refine ⟨_, ⟨fun i => div_nonneg (hx.1 i) (hw i).le,
      fun i => (div_le_one (hw i)).mpr (hx.2 i)⟩, inv x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => mul_nonneg (hw i).le (hy.1 i),
      fun i => mul_le_of_le_one_right (hw i).le (hy.2 i)⟩

private lemma finite_cover (d : ℕ) :
    ∃ n ≤ bound d, ∃ P, Covers d n P := by
  classical
  let I := Col d × {q : Grid d // fits q}
  let P : I → Set (V d) := fun a => swapMap a.1 '' Icc 0 (widths a.2.1)
  have card : Fintype.card I ≤ bound d := by
    have h := Fintype.card_le_of_injective
      (fun a : I => (a.1, a.2.val)) (by
        rintro ⟨k, q⟩ ⟨k', q'⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Subtype.ext h.2))
    simpa [Col, Grid, bound, Fintype.card_fun] using h
  let E := (Fintype.equivFin I).symm
  refine ⟨_, card, P ∘ E, ?_, ?_⟩
  · intro i
    let a := E i
    obtain ⟨e, he⟩ := box _ a.2.2.1
    let f := AffineEquiv.ofBijective (φ := swapMap a.1) (swap_twice a.1).bijective
    refine ⟨e.trans f, ?_⟩
    change swapMap a.1 '' Icc 0 (widths a.2.1) = _
    rw [he, image_image]
    rfl
  · apply Subset.antisymm
    · apply iUnion_subset
      intro i
      rintro _ ⟨x, hx, rfl⟩
      exact swap_in _ _ ⟨hx.1, (Finset.sum_le_sum (fun j _ => hx.2 j)).trans (E i).2.2.2⟩
    · intro x hx
      obtain ⟨k, hk⟩ := pivot x
      have hy := swap_in k x hx
      obtain ⟨q, hq, hle⟩ := round_up _ hy hk
      refine mem_iUnion.mpr ⟨E.symm (k, ⟨q, hq⟩), ?_⟩
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact ⟨_, ⟨hy.1, hle⟩, swap_twice k x⟩

private lemma feasible (d n : ℕ) : n ∈ table d ↔ n ≤ bound d ∧ (system d n).Nonempty := by
  classical
  simp [table]

theorem optimal (d : ℕ) :
    number d ≤ bound d ∧ Covers d (number d) (construction d) ∧
    (∀ n (P : Fin n → Set (V d)), Covers d n P → number d ≤ n) ∧
    (∀ n, (system d n).Nonempty ↔ ∃ P, Covers d n P) := by
  obtain ⟨m, hm, P, hp⟩ := finite_cover d
  have hn : (↑(table d) : Set ℕ).Nonempty := ⟨m, (feasible d m).mpr ⟨hm, certify hp⟩⟩
  have hmin : number d ∈ table d := Nat.sInf_mem hn
  obtain ⟨hb, hsys⟩ := (feasible d _).mp hmin
  refine ⟨hb, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, he⟩ := chosen hsys
    unfold construction
    rw [he]
    exact realize z hz
  · intro n Q hQ
    by_cases h : n ≤ bound d
    · exact Nat.sInf_le (s := (↑(table d) : Set ℕ)) ((feasible d n).mpr ⟨h, certify hQ⟩)
    · exact hb.trans (le_of_not_ge h)
  · intro n
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨_, realize z hz⟩
    · rintro ⟨Q, hQ⟩
      exact certify hQ

end
end SimplexCover

theorem OMA.solution : type_of% @OMA.S_mo_212890_c2.main := SimplexCover.optimal
