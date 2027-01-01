import OMAStatements.S_mo_394427

/-!
# Unit sticks via single-vertex variations

Source: https://mathoverflow.net/questions/394427
Credit: @winsid96

The energy is the sum over edges of the squared errors in squared length.
We reduce the problem to finding a simple representative stable against
moving one vertex at a time and excluding a common nonzero edge direction.

The main topological input proved here is local ambient isotopy for every
simple polygon. This also gives the local stability statement proposed by
@para1lel in PR #249220. We control the displacement on each pair of edges,
extend the resulting Lipschitz map off the trace, then apply a contraction
argument from @damred's proof in PR #407790, with the source below.
-/

namespace OMA.R_mo_394427_R2
open OMA.S_mo_394427 Set Filter
open scoped Topology NNReal

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a1280c52ddf39ed26900bc66be3084d8eeb462/proofs/mo-395834.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1939-L1985 (via LTS Wiki)
theorem whole_ambient_homeomorphism_of_every_strictly_contracting_additive_perturbation
 {E:Type*}[NormedAddCommGroup E][CompleteSpace E](w:E→E)(k:ℝ≥0)
 (hk:k<1)(lw:LipschitzWith k w):
 ∃H:E≃ₜE,(∀x:E,H x=x+w x)∧
   ∀x y:E,dist (H.symm x) (H.symm y)≤dist x y/(1-(k:ℝ)):=by
 let B(y:E)(x:E):=y-w x
 have bcon(y:E):ContractingWith k (B y):=by
   refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
   intro x z
   have e:dist (B y x) (B y z)=dist (w x) (w z):=by
     rw [dist_eq_norm,dist_eq_norm]
     change ‖(y-w x)-(y-w z)‖=‖w x-w z‖
     rw [show (y-w x)-(y-w z)=-(w x-w z) by abel,norm_neg]
   rw [e];exact lw.dist_le_mul x z
 let I(y:E):=ContractingWith.fixedPoint (B y) (bcon y)
 have fixed(y:E):B y (I y)=I y:=ContractingWith.fixedPoint_isFixedPt (bcon y)
 have ri(y:E):I y+w (I y)=y:=by
   have h: y-w (I y)=I y:=fixed y
   calc
     I y+w (I y)=(y-w (I y))+w (I y):=congrArg (fun z=>z+w (I y)) h.symm
     _=y:=sub_add_cancel _ _
 have li(x:E):I (x+w x)=x:=by
   symm
   apply ContractingWith.fixedPoint_unique (bcon (x+w x))
   change (x+w x)-w x=x
   exact add_sub_cancel_right _ _
 have ib(x y:E):dist (I x) (I y)≤dist x y/(1-(k:ℝ)):=by
   apply (bcon x).fixedPoint_lipschitz_in_map (bcon y)
   intro z
   have e:dist (B x z) (B y z)=dist x y:=by
     rw [dist_eq_norm,dist_eq_norm]
     change ‖(x-w z)-(y-w z)‖=‖x-y‖
     congr 1;abel
   exact e.le
 have ilip:LipschitzWith ((1-k)⁻¹) I:=by
   apply LipschitzWith.of_dist_le_mul
   intro x y
   have k' : (k:ℝ)<1:=by exact_mod_cast hk
   simpa [NNReal.coe_inv,NNReal.coe_sub hk.le,div_eq_mul_inv,mul_comm] using ib x y
 let H:E≃ₜE:={
   toFun:=fun x=>x+w x
   invFun:=I
   left_inv:=li
   right_inv:=ri
   continuous_toFun:=continuous_id.add lw.continuous
   continuous_invFun:=ilip.continuous}
 exact ⟨H,fun _=>rfl,ib⟩

end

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
  choose H hH hinv using fun t =>
    whole_ambient_homeomorphism_of_every_strictly_contracting_additive_perturbation _ _ hk (hl t)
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
    let bound := fun q : ℝ × Space => dist q.2 (H q.1 a) / (1-(k:ℝ))
    have hb : Continuous bound :=
      (continuous_snd.dist (hd.comp (continuous_fst.prodMk continuous_const))).div_const _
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

theorem localStability :
    ∀ (n : ℕ) (v : Fin (n+3) → Space), IsSimple v →
      ∃ U : Set (Fin (n+3) → Space), U ∈ 𝓝 v ∧
        ∀ w ∈ U, IsSimple w → AmbientIsotopic (trace w) (trace v) := by
  intro n v hv
  exact ⟨{w | AmbientIsotopic (trace w) (trace v)},(localIsotopy hv).mono (fun _ h => h.2),
    fun _ h _ => h⟩

end

section

/-- If an ambient homeomorphism maps each parameter to its counterpart,
the new polygon is also simple. -/
theorem simpleImage {n : ℕ} {v w : Fin (n+3) → Space} (hv : IsSimple v)
    (g : Space → Space) (hg : Function.Injective g)
    (he : ∀ i, ∀ s ∈ Icc (0:ℝ) 1,
      g (AffineMap.lineMap (v i) (v (i+1)) s) = AffineMap.lineMap (w i) (w (i+1)) s) :
    IsSimple w := by
  have hvw (i) : g (v i) = w i := by simpa using he i 0 (by simp)
  have hi (i) (x) (hx : x ∈ edge w i) : ∃ y ∈ edge v i, g y = x := by
    rw [edge,segment_eq_image_lineMap] at hx ⊢
    obtain ⟨s,hs,rfl⟩ := hx
    exact ⟨_,mem_image_of_mem _ hs,he i s hs⟩
  have hj (i) (y) (hy : y ∈ ({v i,v (i+1)} : Set Space)) :
      g y ∈ ({w i,w (i+1)} : Set Space) := by
    simp at hy
    rcases hy with rfl|rfl <;> simp [hvw]
  constructor
  · intro i j hij
    exact hv.1 (hg (by simpa only [hvw] using hij))
  · intro i j hij x hx
    obtain ⟨y,hy,rfl⟩ := hi i x hx.1
    obtain ⟨z,hz,heq⟩ := hi j _ hx.2
    have hh := hv.2 i j hij ⟨hy,hg heq ▸ hz⟩
    exact ⟨hj i y hh.1,hj j y hh.2⟩

theorem simpleOpen {n : ℕ} {v : Fin (n+3) → Space} (hv : IsSimple v) :
    ∀ᶠ w in 𝓝 v, IsSimple w := by
  filter_upwards [extendDisplacement hv] with w hw
  obtain ⟨u,k,hk,hu,he⟩ := hw
  obtain ⟨g,hg,_⟩ :=
    whole_ambient_homeomorphism_of_every_strictly_contracting_additive_perturbation u k hk hu
  exact simpleImage hv g g.injective (fun i s hs => (hg _).trans (he i s hs))

theorem chainMotion {A B C : Set Space} (hab : AmbientIsotopic A B)
    (hbc : AmbientIsotopic B C) : AmbientIsotopic A C := by
  obtain ⟨f,hf,ef,cf,df⟩ := hab
  obtain ⟨g,hg,eg,cg,dg⟩ := hbc
  refine ⟨fun t => (f t).trans (g t), ?_, ?_,
    cg.comp (continuous_fst.prodMk cf), df.comp (continuous_fst.prodMk dg)⟩
  · simp only [hf,hg]; rfl
  · rw [← eg, ← ef, Set.image_image]
    rfl

end

section

open scoped RealInnerProductSpace

/-- First variation of a single spring, keeping the polynomial smooth even at zero. -/
theorem spring {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y a b : E) :
    HasDerivAt (fun t : ℝ => (dist (x + t • a) (y + t • b) ^ 2 - 1) ^ 2)
      (4 * ⟪(dist x y ^ 2 - 1) • (x-y), a-b⟫) 0 := by
  have hx := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const a)
  have hy := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id' (0:ℝ)).smul_const b)
  simp only [dist_eq_norm,real_inner_smul_left]
  convert (((hx.sub hy).norm_sq.sub_const 1).pow 2) using 1
  all_goals first | rfl | (simp; ring)

theorem firstVariation {n : ℕ} (v : Fin (n+3) → Space)
    (d : Fin (n+3) → Space)
    (h : IsLocalMin (fun t : ℝ => ∑ i,
      (dist (v i + t • d i) (v (i+1) + t • d (i+1)) ^ 2 - 1) ^ 2) 0) :
    (∑ i, 4 * ⟪(dist (v i) (v (i+1)) ^ 2 - 1) • (v i-v (i+1)), d i-d (i+1)⟫) = 0 := by
  apply h.hasDerivAt_eq_zero
  exact HasDerivAt.fun_sum (fun i _ => spring (v i) (v (i+1)) (d i) (d (i+1)))

/-- Testing against displacements of a single vertex equates consecutive forces. -/
theorem balance {n : ℕ} (F : Fin (n+3) → Space)
    (h : ∀ d : Fin (n+3) → Space, (∃ k, ∀ j, j ≠ k → d j = 0) →
      (∑ i, 4 * ⟪F i,d i-d (i+1)⟫) = 0)
    (i : Fin (n+3)) : F i = F (i+1) := by
  let x := F (i+1) - F i
  let d := fun j : Fin (n+3) => if j = i+1 then x else 0
  have hh := h d ⟨i+1, fun j hj => if_neg hj⟩
  have hsum (j : Fin (n+3)) :
      4 * ⟪F j, d j-d (j+1)⟫ =
        (if j = i+1 then 4 * ⟪F j,x⟫ else 0) - (if j = i then 4 * ⟪F j,x⟫ else 0) := by
    rw [inner_sub_right,mul_sub]
    simp only [d,add_left_inj]
    split_ifs <;> simp
  simp_rw [hsum] at hh
  rw [Finset.sum_sub_distrib] at hh
  simp at hh
  have hz : ⟪x,x⟫ = 0 := by
    change ⟪F (i+1) - F i,x⟫ = 0
    rw [inner_sub_left]
    linarith
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hz : x = 0)).symm

end

section

theorem springEquilibrium {n : ℕ} {v w : Fin (n+3) → Space}
    (hw : IsSimple w) (ha : AmbientIsotopic (trace v) (trace w))
    (hm : ∀ᶠ z in 𝓝 w, IsSimple z → AmbientIsotopic (trace v) (trace z) →
      (∃ k, ∀ j, j ≠ k → z j = w j) →
      (∑ i, (dist (w i) (w (i+1)) ^ 2 - 1) ^ 2) ≤
      (∑ i, (dist (z i) (z (i+1)) ^ 2 - 1) ^ 2)) :
    ∀ i, (dist (w i) (w (i+1)) ^ 2 - 1) • (w i - w (i+1)) =
      (dist (w (i+1)) (w (i+1+1)) ^ 2 - 1) • (w (i+1) - w (i+1+1)) := by
  apply balance (fun i => (dist (w i) (w (i+1)) ^ 2 - 1) • (w i - w (i+1)))
  rintro d ⟨k,hk⟩
  apply firstVariation w d
  let f (t : ℝ) (j) := w j + t • d j
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = w := by funext i; simp [f]
  have ht : Tendsto f (𝓝 0) (𝓝 w) := hf₀ ▸ hf.tendsto 0
  filter_upwards [ht.eventually hm, ht.eventually (simpleOpen hw),
    ht.eventually (localIsotopy hw)] with t h hs hi
  have h' := h hs (chainMotion ha hi.1) ⟨k, fun j hj => by simp [f,hk j hj]⟩
  simpa only [zero_smul,add_zero] using h'

theorem cycleConstant {n : ℕ} (F : Fin (n+3) → Space) (h : ∀ i, F i = F (i+1)) :
    ∀ i, F i = F 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_castSucc,Fin.val_one,Fin.val_succ]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)
    exact (congrArg F he.symm).trans ((h j.castSucc).symm.trans ih)

end

/-- Find a representative stable against moving just one vertex at a time.
Only nearby simple polygons in the original knot type are competitors. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v : Fin (n+3) → Space), IsSimple v →
    (∀ m < n, ∀ z : Fin (m+3) → Space, IsSimple z →
      ¬ AmbientIsotopic (trace v) (trace z)) →
    ∃ w : Fin (n+3) → Space, IsSimple w ∧ AmbientIsotopic (trace v) (trace w) ∧
      ∀ᶠ z in 𝓝 w, IsSimple z → AmbientIsotopic (trace v) (trace z) →
        (∃ k, ∀ j, j ≠ k → z j = w j) →
        (∑ i, (dist (w i) (w (i+1)) ^ 2 - 1) ^ 2) ≤
        (∑ i, (dist (z i) (z (i+1)) ^ 2 - 1) ^ 2)

/-- No nonzero vector is parallel to every edge of a simple closed polygon. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : Fin (n+3) → Space), IsSimple v →
    ∀ x : Space, (∀ i, ∃ t : ℝ, t • (v i - v (i+1)) = x) → x = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_394427.main := by
  intro h₁ h₂ n v hv hmin
  obtain ⟨w,hw,ha,hm⟩ := h₁ n v hv hmin
  let F := fun i => (dist (w i) (w (i+1)) ^ 2 - 1) • (w i - w (i+1))
  have hc := cycleConstant F (springEquilibrium hw ha hm)
  have hz : F 0 = 0 := h₂ n w hw _ (fun i => ⟨_,hc i⟩)
  refine ⟨w,hw,ha,fun i => ?_⟩
  have h := (hc i).trans hz
  unfold F at h
  have he := (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (vertex_ne hw i))
  nlinarith [dist_nonneg (x := w i) (y := w (i+1))]


end OMA.R_mo_394427_R2
