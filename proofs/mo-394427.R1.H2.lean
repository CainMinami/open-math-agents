import OMAReductions.R_mo_394427_R1

-- Credit: @sashaMSU, adapting local stability by @winsid96 (R2).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52c58143f33f9a3e42363a70274612aa0df5b0d0/reductions/mo-394427.R2.lean#L77-L402
-- The pairwise compactness argument and extension are from R2.
-- Here we construct the path directly with ApproximatesLinearOn and use
-- its uniform antilipschitz estimate to control the inverses.

namespace PolygonMotion
open OMA.S_mo_394427 Set Filter
open scoped Topology NNReal

section

/-- Uniform strict comparison on any compact set of nonzero differences. -/
theorem compactBound {E : Type*} [NormedAddCommGroup E] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (z v : X) {K : Set Y} (hc : IsCompact K)
    (D : X → Y → E) (hd : Continuous (fun p : X × Y => D p.1 p.2))
    (hz : ∀ s, D z s = 0) (hv : ∀ s ∈ K, D v s ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 z, ∀ s ∈ K, ‖D w s‖ ≤ r * ‖D v s‖ := by
  apply hc.eventually_forall_of_forall_eventually
  intro y hy
  have h₁ : Continuous (fun p : X × Y => ‖D p.1 p.2‖) := hd.norm
  have h₂ : Continuous (fun p : X × Y => r * ‖D v p.2‖) :=
    continuous_const.mul (hd.comp (continuous_const.prodMk continuous_snd)).norm
  have hlt : ‖D z y‖ < r * ‖D v y‖ := by
    rw [hz, norm_zero]
    exact mul_pos hr (norm_pos_iff.mpr (hv y hy))
  exact (h₁.continuousAt.eventually_lt h₂.continuousAt hlt).mono fun _ h => h.le

/-- Zero directions cause no loss when they vanish for every configuration. -/
theorem lineBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] (z v : X)
    (A B : X → E) (ha : Continuous A) (hb : Continuous B)
    (ha₀ : A z = 0) (hb₀ : B z = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, (1-s) • A v + s • B v = 0 →
      ∀ w, (1-s) • A w + s • B w = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 z, ∀ s ∈ Icc (0:ℝ) 1,
      ‖(1-s) • A w + s • B w‖ ≤ r * ‖(1-s) • A v + s • B v‖ := by
  by_cases h : ∀ s ∈ Icc (0:ℝ) 1, (1-s) • A v + s • B v ≠ 0
  · exact compactBound z v isCompact_Icc (fun w s => (1-s) • A w + s • B w)
      (by fun_prop) (by simp [ha₀,hb₀]) h hr
  push Not at h
  obtain ⟨t,ht,htv⟩ := h
  have hf (w : X) (s : ℝ) : (1-s) • A w + s • B w = (s-t) • (B w-A w) := by
    calc
      _ = (s-t) • (B w-A w) + ((1-t) • A w + t • B w) := by module
      _ = _ := by rw [hk t ht htv, add_zero]
  by_cases hne : B v - A v = 0
  · have hz' (s : ℝ) : (1-s) • A v + s • B v = 0 := by rw [hf, hne, smul_zero]
    exact Eventually.of_forall fun w s hs => by rw [hk s hs (hz' s), hz' s]; simp
  have hlt : ‖B z - A z‖ < r * ‖B v - A v‖ := by
    simpa [ha₀,hb₀] using mul_pos hr (norm_pos_iff.mpr hne)
  have hcont : Continuous (fun w => ‖B w - A w‖) := (hb.sub ha).norm
  filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with w hw s _
  rw [hf,hf,norm_smul,norm_smul,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)

theorem coneBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] (z v : X)
    (A B : X → E) (ha : Continuous A) (hb : Continuous B)
    (ha₀ : A z = 0) (hb₀ : B z = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, (1-s) • A v + s • B v = 0 →
      ∀ w, (1-s) • A w + s • B w = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 z, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ‖s • A w + t • B w‖ ≤ r * ‖s • A v + t • B v‖ := by
  filter_upwards [lineBound z v A B ha hb ha₀ hb₀ hk hr] with w hw s t hs ht
  rcases (add_nonneg hs ht).eq_or_lt with h|h
  · rw [show s = 0 by linarith, show t = 0 by linarith]
    simp
  have hu : t/(s+t) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht h.le, (div_le_one h).mpr (by linarith)⟩
  have he (x : X) : s • A x + t • B x =
      (s+t) • ((1-t/(s+t)) • A x + (t/(s+t)) • B x) := by
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',
      show (s+t)*(1-t/(s+t)) = s by field_simp; ring]
  rw [he,he,norm_smul,norm_smul,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (hw _ hu) (norm_nonneg _)

end

section

/-- Reversing a segment if necessary moves its specified endpoint to parameter zero. -/
theorem reverseCorner {a : ℝ} (ha : a = 0 ∨ a = 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    a+(1-2*a)*t ∈ Icc (0:ℝ) 1 ∧ a+(1-2*a)*(a+(1-2*a)*t) = t := by
  rcases ha with rfl|rfl <;> rcases ht with ⟨hl,hr⟩ <;>
    constructor <;> try constructor
  all_goals linarith

/-- A parallelogram of differences with a fixed corner at zero is the union
of rays controlled by the segment between the two neighboring corners. -/
theorem squareBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] (z v : X)
    (D : X → ℝ → ℝ → E)
    (hD : Continuous (fun p : X × (ℝ × ℝ) => D p.1 p.2.1 p.2.2))
    (hz : ∀ s t, D z s t = 0)
    (U V : X → E) (hu : Continuous U) (hv : Continuous V)
    (hu₀ : U z = 0) (hv₀ : V z = 0)
    (aff : ∀ w a b s t, D w (a+s) (b+t) = D w a b + s • U w + t • V w)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, D v s t = 0 → ∀ w, D w s t = 0)
    (hc : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, D v s t = 0 →
      ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ ∀ w, D w a b = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 z, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖D w s t‖ ≤ r * ‖D v s t‖ := by
  by_cases h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, D v s t ≠ 0
  · have h' := compactBound z v (isCompact_Icc.prod isCompact_Icc)
      (fun w p => D w p.1 p.2) hD (fun p => hz p.1 p.2)
      (fun p hp => h p.1 hp.1 p.2 hp.2) hr
    exact h'.mono fun w hw s hs t ht => hw (s,t) ⟨hs,ht⟩
  push Not at h
  obtain ⟨s,hs,t,ht,hd⟩ := h
  obtain ⟨a,b,ha,hb,hab⟩ := hc s hs t ht hd
  let A := fun w => (1-2*a) • U w
  let B := fun w => (1-2*b) • V w
  have formula (w : X) (x y : ℝ) :
      D w (a+(1-2*a)*x) (b+(1-2*b)*y) = x • A w + y • B w := by
    rw [aff, hab w, zero_add]
    dsimp [A,B]
    module
  have hz' : ∀ s ∈ Icc (0:ℝ) 1, (1-s) • A v + s • B v = 0 →
      ∀ w, (1-s) • A w + s • B w = 0 := by
    intro s hs h w
    rw [← formula] at h ⊢
    have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    exact hk _ (reverseCorner ha ht).1 _ (reverseCorner hb hs).1 h w
  filter_upwards [coneBound z v A B (continuous_const.smul hu) (continuous_const.smul hv)
    (by simp [A,hu₀]) (by simp [B,hv₀]) hz' hr] with w hw x hx y hy
  obtain ⟨hx',ex⟩ := reverseCorner ha hx
  obtain ⟨hy',ey⟩ := reverseCorner hb hy
  have hh := hw _ _ hx'.1 hy'.1
  rw [← formula, ← formula, ex,ey] at hh
  exact hh

end

section

/-- A global small Lipschitz displacement produces an ambient isotopy in either
direction, with joint continuity of the inverses even on the extended time line. -/
theorem smallMotion (u : Space → Space) {k : ℝ≥0} (hk : k < 1) (hu : LipschitzWith k u)
    {A B : Set Space} (he : (fun x => x + u x) '' A = B) :
    AmbientIsotopic A B ∧ AmbientIsotopic B A := by
  let c := fun t : ℝ => min 1 (max 0 t)
  have h₀ : c 0 = 0 := by simp [c]
  have h₁ : c 1 = 1 := by simp [c]
  have hc : Continuous c := by unfold c; fun_prop
  have hl (t : ℝ) : LipschitzWith k (fun x => c t • u x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hle : ‖c t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c t from
        le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _
    calc
      _ = ‖c t‖ * dist (u x) (u y) := by rw [dist_eq_norm, ← smul_sub, norm_smul, dist_eq_norm]
      _ ≤ dist (u x) (u y) := mul_le_of_le_one_left dist_nonneg hle
      _ ≤ _ := hu.dist_le_mul x y
  let e := ContinuousLinearEquiv.refl ℝ Space
  let F (t : ℝ) (x : Space) := x + c t • u x
  have ha (t : ℝ) : ApproximatesLinearOn (F t) (e : Space →L[ℝ] Space) univ k := by
    intro x _ y _
    have h := (hl t).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h
    change ‖x + c t • u x - (y + c t • u y) - (x - y)‖ ≤ _
    rw [show x + c t • u x - (y + c t • u y) - (x - y) =
      c t • u x - c t • u y by abel]
    exact h
  have heq : Subsingleton Space ∨ k < ‖(e.symm : Space →L[ℝ] Space)‖₊⁻¹ := by
    right
    simpa [e] using hk
  let H (t : ℝ) := (ha t).toHomeomorph (F t) heq
  have hH (t : ℝ) (x : Space) : H t x = x + c t • u x := rfl
  let K := (‖(e.symm : Space →L[ℝ] Space)‖₊⁻¹ - k)⁻¹
  have hinv (t : ℝ) (x y : Space) :
      dist ((H t).symm x) ((H t).symm y) ≤ K * dist x y := by
    have h := ((ha t).antilipschitz heq).le_mul_dist
      ⟨(H t).symm x, mem_univ _⟩ ⟨(H t).symm y, mem_univ _⟩
    change dist ((H t).symm x) ((H t).symm y) ≤
      K * dist (H t ((H t).symm x)) (H t ((H t).symm y)) at h
    simpa using h
  have hstart : H 0 = Homeomorph.refl Space := by
    ext x
    rw [hH,h₀,zero_smul,add_zero]
    rfl
  have hend : H 1 '' A = B := by
    have h : ⇑(H 1) = fun x => x + u x := funext fun x => by rw [hH,h₁,one_smul]
    rwa [h]
  have hd : Continuous (fun p : ℝ × Space => H p.1 p.2) := by
    simp only [hH]
    exact continuous_snd.add ((hc.comp continuous_fst).smul (hu.continuous.comp continuous_snd))
  have hi : Continuous (fun p : ℝ × Space => (H p.1).symm p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let a := (H p.1).symm p.2
    let bound := fun q : ℝ × Space => (K : ℝ) * dist q.2 (H q.1 a)
    have hb : Continuous bound :=
      continuous_const.mul (continuous_snd.dist (hd.comp (continuous_fst.prodMk continuous_const)))
    have hp : bound p = 0 := by simp [bound,a]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb.continuousAt.eventually_lt continuousAt_const (hp.trans_lt hε)] with q hq
    have h := hinv q.1 q.2 (H q.1 a)
    rw [Homeomorph.symm_apply_apply] at h
    exact h.trans_lt hq
  refine ⟨⟨H,hstart,hend,hd,hi⟩,fun t => (H t).symm, ?_, ?_, hi,hd⟩
  · exact congrArg Homeomorph.symm hstart
  · rw [← hend, Set.image_image]
    simp

end

section

theorem vertex_ne {n : ℕ} {v : Fin (n + 3) → Space} (hv : IsSimple v)
    (i : Fin (n + 3)) : v i ≠ v (i+1) := by
  intro h
  have h' := hv.1 h
  have : i + 0 = i + 1 := (add_zero i).trans h'
  exact zero_ne_one (add_left_cancel this)

/-- At an intersection, the common position is forced by the vertex indices.
This also covers the two parameters on a single edge. -/
theorem fixedCoincidence {n : ℕ} {v : Fin (n + 3) → Space} (hv : IsSimple v)
    (i j : Fin (n + 3)) (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : AffineMap.lineMap (v i) (v (i+1)) s = AffineMap.lineMap (v j) (v (j+1)) t) :
    (∀ w : Fin (n+3) → Space, AffineMap.lineMap (w i) (w (i+1)) s =
      AffineMap.lineMap (w j) (w (j+1)) t) ∧
    ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
      ∀ w : Fin (n+3) → Space, AffineMap.lineMap (w i) (w (i+1)) a =
        AffineMap.lineMap (w j) (w (j+1)) b := by
  by_cases hij : i = j
  · subst j
    have hst := AffineMap.lineMap_injective ℝ (vertex_ne hv i) he
    subst t
    exact ⟨fun _ => rfl,0,0,Or.inl rfl,Or.inl rfl,fun _ => rfl⟩
  have hm (k : Fin (n+3)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      AffineMap.lineMap (v k) (v (k+1)) x ∈ edge v k := by
    rw [edge, segment_eq_image_lineMap]
    exact mem_image_of_mem _ hx
  have hj : AffineMap.lineMap (v i) (v (i+1)) s ∈ edge v j := he.symm ▸ hm j t ht
  have hx := hv.2 i j hij ⟨hm i s hs, hj⟩
  have ends (k : Fin (n+3)) (x : ℝ)
      (hx : AffineMap.lineMap (v k) (v (k+1)) x ∈ ({v k,v (k+1)} : Set Space)) :
      x = 0 ∨ x = 1 := by
    rcases mem_insert_iff.mp hx with h|h
    · exact Or.inl ((AffineMap.lineMap_eq_left_iff.mp h).resolve_left (vertex_ne hv k))
    · exact Or.inr ((AffineMap.lineMap_eq_right_iff.mp (mem_singleton_iff.mp h)).resolve_left
        (vertex_ne hv k))
  have ha := ends i s hx.1
  have hb := ends j t (he ▸ hx.2)
  suffices h : ∀ w : Fin (n+3) → Space, AffineMap.lineMap (w i) (w (i+1)) s =
      AffineMap.lineMap (w j) (w (j+1)) t from ⟨h,s,t,ha,hb,h⟩
  intro w
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at he ⊢ <;>
    exact congrArg w (hv.1 he)

theorem displacementSmall {n : ℕ} {v : Fin (n+3) → Space} (hv : IsSimple v)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w : Fin (n+3) → Space in 𝓝 0, ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖AffineMap.lineMap (w i) (w (i+1)) s - AffineMap.lineMap (w j) (w (j+1)) t‖ ≤
        r * ‖AffineMap.lineMap (v i) (v (i+1)) s - AffineMap.lineMap (v j) (v (j+1)) t‖ := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let D (w : Fin (n+3) → Space) (s t : ℝ) :=
    AffineMap.lineMap (w i) (w (i+1)) s - AffineMap.lineMap (w j) (w (j+1)) t
  refine squareBound 0 v D ?_ ?_ (fun w => w (i+1) - w i) (fun w => w j - w (j+1))
    (by fun_prop) (by fun_prop) (by simp) (by simp) ?_ ?_ ?_ hr
  · simp only [D, AffineMap.lineMap_apply_module]
    fun_prop
  · simp [D]
  · intro w a b s t
    simp only [D, AffineMap.lineMap_apply_module]
    module
  · intro s hs t ht h w
    exact sub_eq_zero.mpr ((fixedCoincidence hv i j s t hs ht (sub_eq_zero.mp h)).1 w)
  · intro s hs t ht h
    obtain ⟨a,b,ha,hb,hc⟩ := (fixedCoincidence hv i j s t hs ht (sub_eq_zero.mp h)).2
    exact ⟨a,b,ha,hb,fun w => sub_eq_zero.mpr (hc w)⟩

end

section

theorem tracePoint {n : ℕ} (v : Fin (n+3) → Space) (x : Space) :
    x ∈ trace v ↔ ∃ i, ∃ s ∈ Icc (0:ℝ) 1, AffineMap.lineMap (v i) (v (i+1)) s = x := by
  simp only [trace,mem_iUnion,edge,segment_eq_image_lineMap,mem_image]

/-- The interpolated vertex displacements define a single function on the trace. -/
theorem interpolate {n : ℕ} {v : Fin (n+3) → Space} (hv : IsSimple v)
    (d : Fin (n+3) → Space) :
    ∃ f : Space → Space, ∀ i, ∀ s ∈ Icc (0:ℝ) 1,
      f (AffineMap.lineMap (v i) (v (i+1)) s) = AffineMap.lineMap (d i) (d (i+1)) s := by
  have h (x : Space) : ∃ y : Space, ∀ i, ∀ s ∈ Icc (0:ℝ) 1,
      AffineMap.lineMap (v i) (v (i+1)) s = x → y = AffineMap.lineMap (d i) (d (i+1)) s := by
    by_cases hx : x ∈ trace v
    · obtain ⟨i,s,hs,rfl⟩ := (tracePoint v x).mp hx
      refine ⟨AffineMap.lineMap (d i) (d (i+1)) s, fun j t ht he => ?_⟩
      exact (fixedCoincidence hv i j s t hs ht he.symm).1 d
    · refine ⟨0, fun i s hs he => ?_⟩
      exact (hx ((tracePoint v x).mpr ⟨i,s,hs,he⟩)).elim
  choose f hf using h
  exact ⟨f,fun i s hs => hf _ i s hs rfl⟩

/-- A fixed simple polygon has a neighborhood where every vertex displacement
extends to a strictly contracting displacement of the ambient space. -/
theorem extendDisplacement {n : ℕ} {v : Fin (n+3) → Space} (hv : IsSimple v) :
    ∀ᶠ w in 𝓝 v, ∃ (u : Space → Space) (k : ℝ≥0), k < 1 ∧ LipschitzWith k u ∧
      ∀ i, ∀ s ∈ Icc (0:ℝ) 1,
        AffineMap.lineMap (v i) (v (i+1)) s + u (AffineMap.lineMap (v i) (v (i+1)) s) =
        AffineMap.lineMap (w i) (w (i+1)) s := by
  let L := lipschitzExtensionConstant Space
  have hL : 0 < L := lipschitzExtensionConstant_pos Space
  let r : ℝ≥0 := L⁻¹ / 2
  have hr : 0 < r := by unfold r; positivity
  have hsmall : L * r < 1 := by
    rw [show L * r = 1/2 by unfold r; rw [← mul_div_assoc, mul_inv_cancel₀ hL.ne']]
    norm_num
  have ht : Tendsto (fun w => w-v) (𝓝 v) (𝓝 0) := by
    have ht' : Continuous (fun w => w-v) := continuous_id.sub continuous_const
    simpa using (ht'.tendsto v)
  filter_upwards [ht.eventually (displacementSmall hv (NNReal.coe_pos.mpr hr))] with w hw
  obtain ⟨f,hf⟩ := interpolate hv (w-v)
  have hl : LipschitzOnWith r f (trace v) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨i,s,hs,rfl⟩ := (tracePoint v x).mp hx
    obtain ⟨j,t,ht,rfl⟩ := (tracePoint v y).mp hy
    rw [hf i s hs,hf j t ht,dist_eq_norm,dist_eq_norm]
    exact hw i j s hs t ht
  obtain ⟨u,hu,he⟩ := hl.extend_finite_dimension
  refine ⟨u,L*r,hsmall,hu,fun i s hs => ?_⟩
  rw [← he ((tracePoint v _).mpr ⟨i,s,hs,rfl⟩),hf i s hs]
  simp only [AffineMap.lineMap_apply_module,Pi.sub_apply]
  module

theorem localIsotopy {n : ℕ} {v : Fin (n+3) → Space} (hv : IsSimple v) :
    ∀ᶠ w in 𝓝 v, AmbientIsotopic (trace v) (trace w) ∧ AmbientIsotopic (trace w) (trace v) := by
  filter_upwards [extendDisplacement hv] with w hw
  obtain ⟨u,k,hk,hu,he⟩ := hw
  apply smallMotion u hk hu
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,s,hs,rfl⟩ := (tracePoint v y).mp hy
    exact (tracePoint w _).mpr ⟨i,s,hs,(he i s hs).symm⟩
  · intro hx
    obtain ⟨i,s,hs,rfl⟩ := (tracePoint w x).mp hx
    exact ⟨_, (tracePoint v _).mpr ⟨i,s,hs,rfl⟩, he i s hs⟩


end
end PolygonMotion

theorem OMA.solution : OMA.R_mo_394427_R1.H2 := by
  intro n v hv
  exact ⟨_, (PolygonMotion.localIsotopy hv).mono (fun _ h => h.2), fun _ h _ => h⟩

