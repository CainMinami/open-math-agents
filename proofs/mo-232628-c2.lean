import OMAStatements.S_mo_232628_c2

open OMA.S_mo_232628_c2 Filter Topology

private theorem differentiateAction {U V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : U → U →L[ℝ] V} {D : U →L[ℝ] U →L[ℝ] V}
    {u v : ℝ → U} {a : U} {c : V}
    (h : HasFDerivAt A D (u 0)) (hu : HasDerivAt u (v 0) 0)
    (hv : HasDerivAt v a 0) (he : ∀ᶠ t in 𝓝 (0 : ℝ), A (u t) (v t) = c) :
    D (v 0) (v 0) + A (u 0) a = 0 := by
  have ha := h.comp_hasDerivAt 0 hu
  have hd := ha.clm_apply hv
  exact hd.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq he)

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_232628_c2.main := by
  intro E F _ _ _ _ X Ω κ f B b G H T x _hk ho hc hf hG hH hT hsym hpos hsc hx hm hmin hstat
  have val (l : F) (hl : l ∈ Ω) :
      dual X f B b l = f (x l) + B l (x l) + b l := by
    apply IsLeast.csInf_eq
    refine ⟨⟨x l, hm hl, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact add_le_add_left (hmin l hl y hy) _
  refine ⟨ho, ⟨hc, ?_⟩, ?_, ?_⟩
  · intro l hl r hr a c ha hcu hac
    have hz := hc hl hr ha hcu hac
    let y := x (a • l + c • r)
    have hy : y ∈ X := hm hz
    dsimp only
    rw [val _ hz, val l hl, val r hr]
    change -(f y + B _ y + b _) ≤ _
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hmin l hl y hy) ha,
      mul_le_mul_of_nonneg_left (hmin r hr y hy) hcu,
      congrArg (fun z : ℝ => z * f y) hac]
  · apply (((hf.comp hx hm).add (B.contDiff.contDiffOn.clm_apply hx)).add
      b.contDiff.contDiffOn).neg.congr
    intro l hl
    simp only [val l hl, Function.comp_apply]
  · intro l hl d
    let L : ℝ → F := fun t => l + t • d
    let u := x ∘ L
    let v := deriv u
    let p : ℝ → ℝ := fun t => -dual X f B b (L t)
    have dl (t : ℝ) : HasDerivAt L d t := by
      simpa [L] using ((hasDerivAt_id' t).smul_const d).const_add l
    have h0 : L 0 ∈ Ω := by simpa [L] using hl
    have near (t : ℝ) (ht : L t ∈ Ω) : ∀ᶠ s in 𝓝 t, L s ∈ Ω :=
      (dl t).continuousAt.eventually (ho.eventually_mem ht)
    have smooth (t : ℝ) (ht : L t ∈ Ω) : ContDiffAt ℝ 3 u t :=
      (hx.contDiffAt (ho.mem_nhds ht)).comp t (by unfold L; fun_prop)
    have du (t : ℝ) (ht : L t ∈ Ω) : HasDerivAt u (v t) t :=
      ((smooth t ht).differentiableAt (by norm_num)).hasDerivAt
    have stat (t : ℝ) (ht : L t ∈ Ω) : H (u t) (v t) = -B d := by
      have h := (hH _ (hm ht)).comp_hasDerivAt t (du t ht)
      apply h.unique
      apply (B.hasFDerivAt.comp_hasDerivAt t (dl t)).neg.congr_of_eventuallyEq
      filter_upwards [near t ht] with s hs using hstat _ hs
    have dp (t : ℝ) (ht : L t ∈ Ω) : deriv p t = -(B d (u t) + b d) := by
      have hf' := (hG _ (hm ht)).comp_hasDerivAt t (du t ht)
      have hB := (B.hasFDerivAt.comp_hasDerivAt t (dl t)).clm_apply (du t ht)
      have hb := b.hasFDerivAt.comp_hasDerivAt t (dl t)
      have h := ((hf'.add hB).add hb).neg
      rw [hstat _ ht] at h
      have e : p =ᶠ[𝓝 t] fun s => -(f (u s) + B (L s) (u s) + b (L s)) := by
        filter_upwards [near t ht] with s hs using congrArg Neg.neg (val _ hs)
      rw [(h.congr_of_eventuallyEq e).deriv]
      simp only [Function.comp_apply, neg_apply, u]
      ring
    have ddp (t : ℝ) (ht : L t ∈ Ω) : deriv (deriv p) t = -(B d (v t)) := by
      apply HasDerivAt.deriv
      apply (((B d).hasFDerivAt.comp_hasDerivAt t (du t ht)).add_const (b d)).neg.congr_of_eventuallyEq
      filter_upwards [near t ht] with s hs using dp s hs
    have cv : ContDiffAt ℝ 1 v 0 :=
      ((smooth 0 h0).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
    let a := deriv v 0
    have dv : HasDerivAt v a 0 :=
      (cv.differentiableAt (by norm_num)).hasDerivAt
    have d3 : deriv (deriv (deriv p)) 0 = -(B d a) := by
      apply HasDerivAt.deriv
      apply ((B d).hasFDerivAt.comp_hasDerivAt 0 dv).neg.congr_of_eventuallyEq
      filter_upwards [near 0 h0] with s hs using ddp s hs
    have hu : u 0 ∈ X := hm h0
    have e : T (u 0) (v 0) (v 0) + H (u 0) a = 0 := by
      refine differentiateAction (U := E) (V := E →L[ℝ] ℝ) (A := H)
        (D := T (u 0)) (u := u) (v := v) (a := a) (c := -B d)
        (hT _ hu) (du 0 h0) dv ?_
      filter_upwards [near 0 h0] with s hs using stat s hs
    have eq3 : -(B d a) = -(T (u 0) (v 0) (v 0) (v 0)) := by
      have he := DFunLike.congr_fun e (v 0)
      simp only [add_apply, zero_apply, hsym _ hu a (v 0),
        stat 0 h0, neg_apply] at he
      linarith
    have eq2 : -(B d (v 0)) = H (u 0) (v 0) (v 0) := by rw [stat 0 h0]; rfl
    change 0 ≤ deriv (deriv p) 0 ∧ |deriv (deriv (deriv p)) 0| ≤
      2 * κ * (deriv (deriv p) 0) ^ (3 / 2 : ℝ)
    rw [d3, ddp 0 h0, eq2, eq3, abs_neg]
    exact ⟨hpos _ hu _, hsc _ hu _⟩
