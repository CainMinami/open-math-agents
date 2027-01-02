import OMAStatements.S_mo_380878_c2
import Mathlib
-- ID: mo-380878-c2
-- UTC: 2027-01-02T08:08:51Z
-- SHA: 2fe8ff922f408056576c02871fdeaf4998d62da3
-- Model: GPT-6
open OMA.S_mo_380878_c2 Set Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section

set_option maxHeartbeats 12000000 in
theorem OMA.solution : type_of% @OMA.S_mo_380878_c2.main := by
  obtain ⟨h,hs,flat,pos,pd⟩ := height
  obtain ⟨g,f,e,im,closed,df,ev,ee,rig,global⟩ := frame h hs flat pos pd
  exact ⟨g,f,im,closed,fun k hk => ⟨flex h hs flat f e df ev ee k,rig k hk⟩,global⟩
where
  gaussLemma (h : (E 3) → ℝ) (G : (E 3) → (E 4)) (hs : ContDiff ℝ 3 h)
      (gs : ContDiff ℝ 3 G)
      (met : ∀ x u v, ⟪fderiv ℝ G x u,fderiv ℝ G x v⟫ = ⟪u,v⟫ + fderiv ℝ h x u * fderiv ℝ h x v) :
      (∀ x u v w, ⟪fderiv ℝ (fderiv ℝ G) x u v,fderiv ℝ G x w⟫ = fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ h x w) ∧
      ∀ x u v w z, ⟪fderiv ℝ (fderiv ℝ G) x u v,fderiv ℝ (fderiv ℝ G) x w z⟫ - ⟪fderiv ℝ (fderiv ℝ G) x w v,fderiv ℝ (fderiv ℝ G) x u z⟫ =
        fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ (fderiv ℝ h) x w z - fderiv ℝ (fderiv ℝ h) x w v * fderiv ℝ (fderiv ℝ h) x u z := by
    have g2 : ContDiff ℝ 2 (fderiv ℝ G) := gs.fderiv_right (by decide)
    have h2 : ContDiff ℝ 2 (fderiv ℝ h) := hs.fderiv_right (by decide)
    have g1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := g2.fderiv_right (by decide)
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ h)) := h2.fderiv_right (by decide)
    have ev {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup H] [NormedSpace ℝ H] {f : (E 3) → F →L[ℝ] H}
        (df : Differentiable ℝ f) (x : (E 3)) (v : F) :=
      (df x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
    have first (x u v w : (E 3)) :
        ⟪fderiv ℝ (fderiv ℝ G) x u v,fderiv ℝ G x w⟫ + ⟪fderiv ℝ (fderiv ℝ G) x u w,fderiv ℝ G x v⟫ =
        fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ h x w + fderiv ℝ (fderiv ℝ h) x u w * fderiv ℝ h x v := by
      have a := ev (g2.differentiable (by decide)) x
      have b := ev (h2.differentiable (by decide)) x
      have e := ((a v).inner ℝ (a w)).fderiv
      erw [show (fun t => ⟪fderiv ℝ G t v,fderiv ℝ G t w⟫) = _ from funext (fun t => met t v w),
        (((b v).mul (b w)).const_add ⟪v,w⟫).fderiv] at e
      have ee := DFunLike.congr_fun e u
      simp [fderivInnerCLM_apply] at ee
      rw [real_inner_comm _ (fderiv ℝ G x v)] at ee
      linarith
    have ii (x u v w : (E 3)) : ⟪fderiv ℝ (fderiv ℝ G) x u v,fderiv ℝ G x w⟫ = fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ h x w := by
      have a := first x u v w
      have b := first x v u w
      have c := first x w u v
      have g := (gs.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness] <;> decide)
      have l := (hs.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness] <;> decide)
      rw [g v u,l v u] at b
      rw [g w u,g w v,l w u,l w v] at c
      linarith
    refine ⟨ii,?_⟩
    intro x u v w z
    have second (a b : (E 3)) :
        ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x a b v,fderiv ℝ G x z⟫ + ⟪fderiv ℝ (fderiv ℝ G) x b v,fderiv ℝ (fderiv ℝ G) x a z⟫ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x a b v * fderiv ℝ h x z + fderiv ℝ (fderiv ℝ h) x b v * fderiv ℝ (fderiv ℝ h) x a z := by
      have ga := (ev (g1.differentiable one_ne_zero) x b).clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
      have ha := (ev (h1.differentiable one_ne_zero) x b).clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
      have e := (ga.inner ℝ (ev (g2.differentiable (by decide)) x z)).fderiv
      erw [show (fun t => ⟪fderiv ℝ (fderiv ℝ G) t b v,fderiv ℝ G t z⟫) = _ from funext (fun t => ii t b v z),
        (ha.mul (ev (h2.differentiable (by decide)) x z)).fderiv] at e
      have ee := DFunLike.congr_fun e a
      simp [fderivInnerCLM_apply] at ee
      linarith
    have a := second u w
    have b := second w u
    rw [(g2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness] <;> decide) w u,
        (h2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness] <;> decide) w u] at b
    linarith
  shapeLemma (T : (E 3) →L[ℝ] (E 4)) (p : (E 3) →L[ℝ] ℝ)
      (B : (E 3) →L[ℝ] (E 3) →L[ℝ] (E 4)) (H : (E 3) →L[ℝ] (E 3) →L[ℝ] ℝ)
      (met : ∀ u v, ⟪T u,T v⟫ = ⟪u,v⟫ + p u * p v)
      (sym : ∀ u v, B u v = B v u) (sy : ∀ u v, H u v = H v u)
      (pos : ∀ u, u ≠ 0 → 0 < H u u)
      (tan : ∀ u v w, ⟪B u v,T w⟫ = H u v * p w)
      (gauss : ∀ u v w z, ⟪B u v,B w z⟫ - ⟪B w v,B u z⟫ =
        H u v * H w z - H w v * H u z) :
      ∃ N : (E 4), ⟪N,N⟫ = 1 ∧ (∀ w, ⟪N,T w⟫ = p w) ∧ (∀ u v, B u v = H u v • N) ∧ ∀ a, (∀ w, ⟪a,T w⟫ = 0) → ⟪a,N⟫ = 0 → a = 0 := by
    have ker (x : (E 3)) (r : (E 3) →ₗ[ℝ] ℝ) : ∃ y : (E 3), y ≠ 0 ∧ H x y = 0 ∧ r y = 0 := by
      let L := (H x).toLinearMap.prod r
      by_contra! h
      have hi : Function.Injective L := by
        intro a b e
        by_contra n
        have hh : L (a-b) = 0 := by rw [map_sub,e,sub_self]
        exact h (a-b) (sub_ne_zero.mpr n) (congrArg Prod.fst hh) (congrArg Prod.snd hh)
      have := LinearMap.finrank_le_finrank_of_injective (f := L) hi
      simp [E,Module.finrank_prod] at this
    have span (x : (E 3)) (hx : x ≠ 0) (a : (E 4)) (ht : ∀ w, ⟪a,T w⟫ = 0)
        (hb : ⟪a,B x x⟫ = 0) : a = 0 := by
      have nt (v) : T v ≠ B x x := by
        intro e
        obtain ⟨y,hy,hxy,_⟩ := ker x 0
        have h := gauss x x y y
        rw [sym y x,sy y x,hxy,← e,real_inner_comm (B y y),tan] at h
        have h1 := tan x x v
        rw [← e,met] at h1
        have lt : p v < H x x := by
          by_contra! hn
          have h0 := pos x hx
          have hv : v ≠ 0 := by intro ev; simp [ev] at hn; linarith
          nlinarith [real_inner_self_pos.mpr hv]
        nlinarith [mul_lt_mul_of_pos_right lt (pos y hy),real_inner_self_nonneg (x := B x y)]
      let L := T.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ (E 4) (B x x))
      have hi : Function.Injective L := by
        suffices hh : ∀ z, L z = 0 → z = 0 by
          intro u v e
          exact sub_eq_zero.mp (hh _ (by rw [map_sub,e,sub_self]))
        rintro ⟨v,t⟩ h
        change T v + t • B x x = 0 at h
        by_cases he : t = 0
        · subst t
          simp at h
          have hh := met v v
          rw [h,inner_zero_left] at hh
          have : v = 0 := by
            by_contra nv
            nlinarith [real_inner_self_pos.mpr nv]
          subst v; rfl
        exfalso
        apply nt ((-t⁻¹) • v)
        rw [map_smul,eq_neg_of_add_eq_zero_left h,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ he]
      have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := L) (by simp [E,Module.finrank_prod])).mp hi
      obtain ⟨⟨v,t⟩,he⟩ := sur a
      change T v + t • B x x = a at he
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      nth_rw 2 [← he]
      simp [inner_add_right,real_inner_smul_right,ht,hb]
    have orth (x : (E 3)) (hx : x ≠ 0) : ∃ y, y ≠ 0 ∧ H x y = 0 ∧ B x y = 0 := by
      obtain ⟨y,hy,hxy,he⟩ := ker x (((innerSL ℝ (B x x)).comp (B x)).toLinearMap)
      refine ⟨y,hy,hxy,span x hx _ (fun w => by rw [tan,hxy,zero_mul]) ?_⟩
      rw [real_inner_comm]; exact he
    let N (x : (E 3)) := (H x x)⁻¹ • B x x
    have factor (x : (E 3)) (hx : x ≠ 0) (z : (E 3)) : B x z = H x z • N x := by
      obtain ⟨y,hy,hxy,e⟩ := orth x hx
      have h0 := (pos x hx).ne'
      apply sub_eq_zero.mp
      apply span y hy
      · intro w
        simp only [N,inner_sub_left,real_inner_smul_left,tan]
        field_simp
        <;> ring
      · have h (u) := gauss x u y y
        simp only [e,hxy,inner_zero_right,mul_zero,sub_zero] at h
        simp only [N,inner_sub_left,real_inner_smul_left,h]
        field_simp
        <;> ring
    obtain ⟨a,ha⟩ := exists_ne (0 : (E 3))
    have heq (x : (E 3)) (hx : x ≠ 0) : N x = N a := by
      have aux (u v : (E 3)) (hu : u ≠ 0) (hv : v ≠ 0) (hne : H u v ≠ 0) : N u = N v := by
        have e := sym u v
        rw [factor u hu,factor v hv,sy v u] at e
        exact smul_right_injective _ hne e
      by_cases h : H x a = 0
      · have h1 := pos x hx
        have h2 := pos a ha
        have e1 : H x (x+a) ≠ 0 := by rw [map_add,h]; linarith
        have e2 : H a (x+a) ≠ 0 := by rw [map_add,sy a x,h]; linarith
        have ne : x+a ≠ 0 := by intro e; exact e1 (by rw [e,map_zero])
        exact (aux _ _ hx ne e1).trans (aux _ _ ha ne e2).symm
      exact aux _ _ hx ha h
    have fac (u v) : B u v = H u v • N a := by
      by_cases hu : u = 0
      · simp [hu]
      rw [factor u hu,heq u hu]
    refine ⟨N a,?_,?_,fac,?_⟩
    · obtain ⟨y,hy,hxy,e⟩ := orth a ha
      have h := gauss a a y y
      rw [e,hxy,inner_zero_right,fac,fac,real_inner_smul_left,real_inner_smul_right] at h
      apply mul_left_cancel₀ (mul_ne_zero (pos a ha).ne' (pos y hy).ne')
      linarith
    · intro w
      have h := tan a a w
      rw [fac,real_inner_smul_left] at h
      exact mul_left_cancel₀ (pos a ha).ne' h
    · intro y hy he
      apply span a ha y hy
      rw [fac,real_inner_smul_right,he,mul_zero]
  localRig (h : (E 3) → ℝ) (G : (E 3) → (E 4)) (hs : ContDiff ℝ 3 h)
      (gs : ContDiff ℝ 3 G)
      (met : ∀ x u v, ⟪fderiv ℝ G x u,fderiv ℝ G x v⟫ = ⟪u,v⟫ + fderiv ℝ h x u * fderiv ℝ h x v)
      (s : Set (E 3)) (op : IsOpen s) (conn : IsPreconnected s) (ne : s.Nonempty)
      (pd : ∀ x ∈ s, ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u) :
      ∃ (L : (E 3) →L[ℝ] (E 4)) (N b : (E 4)), ⟪N,N⟫ = 1 ∧ (∀ w, ⟪N,L w⟫ = 0) ∧
        (∀ u v, ⟪L u,L v⟫ = ⟪u,v⟫) ∧ ∀ x ∈ s, G x = L x + h x • N + b := by
    obtain ⟨ta,ga⟩ := gaussLemma h G hs gs met
    obtain ⟨a,ha⟩ := exists_ne (0 : (E 3))
    let N (x : (E 3)) := (fderiv ℝ (fderiv ℝ h) x a a)⁻¹ • fderiv ℝ (fderiv ℝ G) x a a
    have data (x) (hx : x ∈ s) :
        ⟪N x,N x⟫ = 1 ∧ (∀ w, ⟪N x,fderiv ℝ G x w⟫ = fderiv ℝ h x w) ∧
        (∀ u v, fderiv ℝ (fderiv ℝ G) x u v = fderiv ℝ (fderiv ℝ h) x u v • N x) ∧
        ∀ y, (∀ w, ⟪y,fderiv ℝ G x w⟫ = 0) → ⟪y,N x⟫ = 0 → y = 0 := by
      obtain ⟨n,hn⟩ := shapeLemma _ _ _ _ (met x)
        ((gs.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness] <;> decide))
        ((hs.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness] <;> decide))
        (pd x hx) (ta x) (ga x)
      have he : N x = n := by unfold N; rw [hn.2.2.1,inv_smul_smul₀ (pd x hx a ha).ne']
      rw [he]; exact hn
    have g2 : ContDiff ℝ 2 (fderiv ℝ G) := gs.fderiv_right (by decide)
    have h2 : ContDiff ℝ 2 (fderiv ℝ h) := hs.fderiv_right (by decide)
    have g1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := g2.fderiv_right (by decide)
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ h)) := h2.fderiv_right (by decide)
    have dn (x) (hx : x ∈ s) : DifferentiableAt ℝ N x := by
      exact ((((h1.differentiable one_ne_zero x).clm_apply (differentiableAt_const a)).clm_apply
        (differentiableAt_const a)).inv (pd x hx a ha).ne').smul
        (((g1.differentiable one_ne_zero x).clm_apply (differentiableAt_const a)).clm_apply
        (differentiableAt_const a))
    have zero : s.EqOn (fderiv ℝ N) 0 := by
      intro x hx
      apply ContinuousLinearMap.ext
      intro u
      change fderiv ℝ N x u = 0
      obtain ⟨nm,ng,fact,span⟩ := data x hx
      have d := (dn x hx).hasFDerivAt
      apply span
      · intro w
        have dg := (g2.differentiable (by decide) x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
        have dh := (h2.differentiable (by decide) x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
        have he : (fun y => ⟪N y,fderiv ℝ G y w⟫) =ᶠ[𝓝 x] fun y => fderiv ℝ h y w :=
          Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from op.mem_nhds hx) fun y hy => (data y hy).2.1 w
        have e := DFunLike.congr_fun ((d.inner ℝ dg).unique (dh.congr_of_eventuallyEq he)) u
        rw [real_inner_self_eq_norm_sq] at nm
        simp [fderivInnerCLM_apply,fact,real_inner_smul_right,nm] at e
        linarith
      · have he : (fun y => ⟪N y,N y⟫) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from op.mem_nhds hx) fun y hy => (data y hy).1
        have e := DFunLike.congr_fun ((d.inner ℝ d).unique
          ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq he)) u
        simp [fderivInnerCLM_apply] at e
        rw [real_inner_comm _ (N x)] at e
        linarith
    obtain ⟨o,ho⟩ := ne
    have nc (x) (hx : x ∈ s) : N x = N o := op.is_const_of_fderiv_eq_zero conn
      (fun y hy => (dn y hy).differentiableWithinAt) zero hx ho
    let L : (E 3) →L[ℝ] (E 4) := fderiv ℝ G o - (fderiv ℝ h o).smulRight (N o)
    have eq (w x : (E 3)) (hx : x ∈ s) : fderiv ℝ G x w - fderiv ℝ h x w • N o = L w := by
      let F (z : (E 3)) := fderiv ℝ G z w - fderiv ℝ h z w • N o
      have df (z) := ((g2.differentiable (by decide) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const (𝕜 := ℝ) w z)).sub (((h2.differentiable (by decide) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const (𝕜 := ℝ) w z)).smul_const (N o))
      change F x = F o
      refine op.is_const_of_fderiv_eq_zero conn (𝕜 := ℝ)
        (fun z _ => (df z).differentiableAt.differentiableWithinAt) ?_ hx ho
      intro z hz
  
      rw [(df z).fderiv]
      ext u : 1
      simp [(data z hz).2.2.1,nc z hz]
    obtain ⟨nm,ng,_⟩ := data o ho
    let F (x : (E 3)) := G x - (L x + h x • N o)
    refine ⟨L,N o,F o,nm,?_,?_,?_⟩
    · intro w
      rw [real_inner_self_eq_norm_sq] at nm
      simp [L,inner_sub_right,real_inner_smul_right,nm,ng]
    · intro u v
      simp only [L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,
        inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,nm,ng,met]
      rw [real_inner_comm (N o),ng]
      ring
    · intro x hx
      have df (z) := (gs.differentiable (by decide) z).hasFDerivAt.sub
        (L.hasFDerivAt.add ((hs.differentiable (by decide) z).hasFDerivAt.smul_const (N o)))
      suffices F x = F o by unfold F at this ⊢; rw [← this]; abel
      refine op.is_const_of_fderiv_eq_zero conn (𝕜 := ℝ)
        (fun z _ => (df z).differentiableAt.differentiableWithinAt) ?_ hx ho
      intro z hz
  
      rw [(df z).fderiv]
      ext u : 1
      simp [← eq u z hz]
  height : ∃ h : (E 3) → ℝ, ContDiff ℝ ∞ h ∧
      (∀ x, ‖x‖ ≤ 1 → h x = 0) ∧ (∀ x, 1 < ‖x‖ → 0 < h x) ∧
      (∀ x, 1 < ‖x‖ → ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u) := by
    let t (x : (E 3)) := ⟪x,x⟫ - 1
    let f (z : ℝ) := z * expNegInvGlue z
    let h (x : (E 3)) := f (t x)
    have st : ContDiff ℝ ∞ t := (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
    have sh : ContDiff ℝ ∞ h := contDiff_id.mul expNegInvGlue.contDiff |>.comp st
    have pos (x : (E 3)) (hx : 1 < ‖x‖) : 0 < t x := by
      unfold t; rw [real_inner_self_eq_norm_sq]; nlinarith
    refine ⟨h,sh,?_,fun x hx => mul_pos (pos x hx) (expNegInvGlue.pos_of_pos (pos x hx)),?_⟩
    · intro x hx
      have ht : t x ≤ 0 := by unfold t; rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg x]
      simp [h,f,expNegInvGlue.zero_of_nonpos ht]
    intro x hx u hu
    let g (z : ℝ) := (1+z⁻¹) * Real.exp (-z⁻¹)
    have fd (z : ℝ) (hz : 0 < z) : HasDerivAt f (g z) z := by
      have e : f =ᶠ[𝓝 z] fun y => y * Real.exp (-y⁻¹) := by
        filter_upwards [lt_mem_nhds hz] with y hy
        simp [f,expNegInvGlue,not_le.mpr hy]
      have a := (hasDerivAt_id' z).mul ((hasDerivAt_inv hz.ne').neg.exp)
      convert! a.congr_of_eventuallyEq e using 1
      unfold g
      simp only [Pi.neg_apply]
      field_simp
      <;> ring
    have gd (z : ℝ) (hz : 0 < z) : HasDerivAt g (Real.exp (-z⁻¹) / z^3) z := by
      have a := ((hasDerivAt_inv hz.ne').const_add 1).mul (hasDerivAt_inv hz.ne').neg.exp
      convert! a using 1
      simp only [Pi.neg_apply]
      <;> field_simp
      <;> ring
    have dt (y : (E 3)) := ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ
      (hasFDerivAt_id (𝕜 := ℝ) y)).sub_const (1 : ℝ)
    have eq : (fun y => fderiv ℝ h y u) =ᶠ[𝓝 x] fun y => g (t y) * (2 * ⟪y,u⟫) := by
      filter_upwards [st.continuous.continuousAt.eventually (lt_mem_nhds (pos x hx))] with y hy
      have hh := (fd _ hy).comp_hasFDerivAt y (dt y)
      change HasFDerivAt h _ y at hh
      rw [hh.fderiv]
      simp [fderivInnerCLM_apply,real_inner_comm u y]
      <;> ring <;> simp
    have dh : ContDiff ℝ 1 (fderiv ℝ h) := (show ContDiff ℝ 2 h from sh.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).fderiv_right (by decide)
    have left := (dh.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)
    have right := ((gd _ (pos x hx)).comp_hasFDerivAt x (dt x)).mul
      (((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_const (𝕜 := ℝ) u x)).const_mul 2)
    have e := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eq)) u
    have pt := pos x hx
    have gt : 0 < g (t x) := by unfold g; positivity
    simp [fderivInnerCLM_apply,real_inner_comm u x] at e
    have eu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have e1 : 0 ≤ Real.exp (-(t x)⁻¹) / (t x)^3 * (2 * ⟪u,x⟫)^2 := by positivity
    nlinarith [mul_pos gt (sq_pos_of_pos eu)]
  globalRig (h : (E 3) → ℝ) (G : (E 3) → (E 4)) (hs : ContDiff ℝ 3 h)
      (gs : ContDiff ℝ 3 G)
      (met : ∀ x u v, ⟪fderiv ℝ G x u,fderiv ℝ G x v⟫ = ⟪u,v⟫ + fderiv ℝ h x u * fderiv ℝ h x v)
      (flat : ∀ x, ‖x‖ ≤ 1 → h x = 0)
      (pd : ∀ x, 1 < ‖x‖ → ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u) :
      ∃ (L : (E 3) →L[ℝ] (E 4)) (N b : (E 4)), ⟪N,N⟫ = 1 ∧ (∀ w, ⟪N,L w⟫ = 0) ∧
        (∀ u v, ⟪L u,L v⟫ = ⟪u,v⟫) ∧ ∀ x, G x = L x + h x • N + b := by
    let s := {x : (E 3) | 1 < ‖x‖}
    have rank : 1 < Module.rank ℝ (E 3) := by
      rw [← Module.finrank_eq_rank]; simp [E]
    let R (x : (E 3)) := (1 + ‖x‖⁻¹) • x
    have sc : IsConnected s := by
      have e : s = R '' ({0}ᶜ : Set (E 3)) := by
        ext y
        constructor
        · intro hy
          change 1 < ‖y‖ at hy
          let r := (‖y‖-1)/‖y‖
          have h0 : 0 < ‖y‖ := by linarith
          have pr : 0 < r := div_pos (by linarith) h0
          refine ⟨r • y,by simpa using smul_ne_zero pr.ne' (norm_pos_iff.mp h0),?_⟩
          unfold R
          rw [norm_smul,Real.norm_of_nonneg pr.le,smul_smul]
          suffices (1 + (r * ‖y‖)⁻¹) * r = 1 by rw [this,one_smul]
          unfold r
          have : 0 < ‖y‖ - 1 := by linarith
          field_simp
          <;> ring
        · rintro ⟨x,hx,rfl⟩
          have hn := norm_pos_iff.mpr (show x ≠ 0 from hx)
          change 1 < ‖(1+‖x‖⁻¹) • x‖
          rw [norm_smul,Real.norm_of_nonneg (by positivity),add_mul,inv_mul_cancel₀ hn.ne']
          linarith
      rw [e]
      apply (isConnected_compl_singleton_of_one_lt_rank rank 0).image
      exact (continuousOn_const.add (continuous_norm.continuousOn.inv₀
        (fun x hx => norm_ne_zero_iff.mpr hx))).smul continuousOn_id
    obtain ⟨L,N,b,nn,nl,ll,ext⟩ := localRig h G hs gs met s
      (isOpen_lt continuous_const continuous_norm) sc.isPreconnected sc.nonempty pd
    refine ⟨L,N,b,nn,nl,ll,?_⟩
    have border : ∀ y, 1 ≤ ‖y‖ → G y = L y + h y • N + b := by
      have eq := Set.EqOn.closure (show s.EqOn G (fun y => L y + h y • N + b) from ext)
        gs.continuous (by have := hs.continuous; fun_prop)
      have es : s = (Metric.closedBall (0 : (E 3)) 1)ᶜ := by ext; simp [s,Metric.mem_closedBall]
      rw [es,closure_compl,interior_closedBall _ one_ne_zero] at eq
      exact fun y hy => eq (by simp [Metric.mem_ball,hy])
    intro x
    by_cases hx : 1 ≤ ‖x‖
    · exact border x hx
    have hlt : ‖x‖ < 1 := lt_of_not_ge hx
    let U := Metric.ball (0 : (E 3)) 1
    have lip (u v : (E 3)) (hu : u ∈ U) (hv : v ∈ U) : ‖G v-G u‖ ≤ ‖v-u‖ := by
      rw [← one_mul ‖v-u‖]
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun y _ => gs.differentiable (by decide) y) ?_ (convex_ball _ _) hu hv
      intro y hy
      have he : h =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact flat z (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hz).le)
      have dh := he.fderiv_eq (𝕜 := ℝ)
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro a
      have hm := met y a a
      simp [dh] at hm
      nlinarith [norm_nonneg (fderiv ℝ G y a), norm_nonneg a]
    obtain ⟨v,hv,ex⟩ : ∃ v : (E 3), ‖v‖ = 1 ∧ x = ‖x‖ • v := by
      by_cases hz : x = 0
      · exact ⟨EuclideanSpace.single 0 1,by simp,by simp [hz]⟩
      exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm hz, (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) x).symm⟩
    have bound (y : (E 3)) (hy : ‖y‖ = 1) : ‖G x - (L y + b)‖ ^2 ≤ ‖x-y‖ ^2 := by
      have hs' : IsClosed {z | ‖G x - G z‖ ≤ ‖x-z‖} :=
        isClosed_le (continuous_const.sub gs.continuous).norm (continuous_const.sub continuous_id).norm
      have hsub := closure_minimal (show U ⊆ {z | ‖G x - G z‖ ≤ ‖x-z‖} from
        fun z hz => lip z x hz (by simpa [U,Metric.mem_ball] using hlt)) hs'
      unfold U at hsub
      rw [closure_ball _ one_ne_zero] at hsub
      have hh : ‖G x - G y‖ ≤ ‖x-y‖ := hsub (by simp [Metric.mem_closedBall,hy])
      rw [border y hy.ge,flat y hy.le,zero_smul,add_zero] at hh
      exact pow_le_pow_left₀ (norm_nonneg _) hh _
    let a := G x - b
    have aux (y : (E 3)) (hy : ‖y‖ = 1) : ‖a‖^2 - 2*⟪a,L y⟫ ≤ ‖x‖^2 - 2*⟪x,y⟫ := by
      have h := bound y hy
      rw [show G x - (L y + b) = a - L y by unfold a; abel,norm_sub_sq_real a (L y),norm_sub_sq_real x y] at h
      have ee := ll y y
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ee
      linarith
    have h1 := aux v hv
    have h2 := aux (-v) (by simp [hv])
    rw [map_neg,inner_neg_right,inner_neg_right] at h2
    have eq : a = L x := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have ee := ll x x
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ee
      have ha : ⟪a,L x⟫ = ‖x‖ * ⟪a,L v⟫ := by nth_rw 1 [ex]; rw [map_smul,real_inner_smul_right]
      have hb : ‖x‖^2 = ‖x‖ * ⟪x,v⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 2 [ex]
        rw [real_inner_smul_right]
      have ec := norm_sub_sq_real a (L x)
      nlinarith [mul_nonneg (show 0 ≤ 1+‖x‖ by positivity) (sub_nonneg.mpr h1),
        mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr h2)]
    rw [flat x hlt.le,zero_smul,add_zero,← eq]
    unfold a; abel
  frame (h : (E 3) → ℝ) (hs : ContDiff ℝ ∞ h)
      (flat : ∀ x, ‖x‖ ≤ 1 → h x = 0)
      (pos : ∀ x, 1 < ‖x‖ → 0 < h x)
      (pd : ∀ x, 1 < ‖x‖ → ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u) :
      ∃ (g : OMA.S_mo_380878_c2.Metric 3) (f : (E 3) → (E 4)) (e : (E 4)),
        IsIsometricImmersion ⊤ g f ∧ IsClosedEmbedding f ∧
        (∀ x u, ⟪fderiv ℝ f x u,e⟫ = fderiv ℝ h x u) ∧
        (∀ x, f x + f (-x) = (h x + h (-x)) • e) ∧ ⟪e,e⟫ = 1 ∧
        (∀ k : ℕ∞, 3 ≤ k → ¬ LocallyFlexible k g f) ∧
        (∀ G : (E 3) → (E 4), IsIsometricImmersion 3 g G →
          ∃ A : (E 4) ≃ᵢ (E 4), ∀ x, G x = A (f x)) := by
    let j : (E 3) →L[ℝ] (E 4) := LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun i => x i))
        map_add' := by intro x y; ext i; cases i using Fin.cases <;> simp
        map_smul' := by intro a y; ext i; cases i using Fin.cases <;> simp }
    let e : (E 4) := EuclideanSpace.single 0 1
    let tail : (E 4) →L[ℝ] (E 3) := LinearMap.toContinuousLinearMap
      { toFun := fun y => WithLp.toLp 2 (fun i : Fin 3 => y i.succ)
        map_add' := by intro x y; ext i; simp
        map_smul' := by intro a y; ext i; simp }
    let head : (E 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have ji (x : (E 3)) (i : Fin 3) : j x i.succ = x i := by
      change Fin.cons (α := fun _ : Fin 4 => ℝ) 0 (fun i => x i) i.succ = _
      simp
    have j0 (x) : j x 0 = 0 := rfl
    have tj (x) : tail (j x) = x := by ext i; exact ji x i
    have te : tail e = 0 := by
      ext i
      change e i.succ = 0
      simp [e,EuclideanSpace.single_apply]
    have en : ⟪e,e⟫ = 1 := by simp [e]
    have ej (u) : ⟪e,j u⟫ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [j0]
    have jj (u v) : ⟪j u,j v⟫ = ⟪u,v⟫ := by
      rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
      simp [ji,j0]
    let f (x : (E 3)) := j x + h x • e
    have fs : ContDiff ℝ ∞ f := j.contDiff.add (hs.smul contDiff_const)
    have tailf (x) : tail (f x) = x := by simp [f,tj,te]
    have headf (x) : head (f x) = h x := by
      change (j x + h x • e) 0 = _
      simp [j0,e,EuclideanSpace.single_apply]
    have df (x u) : fderiv ℝ f x u = j u + fderiv ℝ h x u • e := by
      have d := j.hasFDerivAt.add ((hs.differentiable (by simp) x).hasFDerivAt.smul_const e)
      change HasFDerivAt f _ x at d
      rw [d.fderiv]; rfl
    have dh : ContDiff ℝ ∞ (fderiv ℝ h) := hs.fderiv_right (by simp)
    let g : OMA.S_mo_380878_c2.Metric 3 :=
      { form := fun x => (show (E 3) →L[ℝ] (E 3) →L[ℝ] ℝ from innerSL ℝ) + (fderiv ℝ h x).smulRight (fderiv ℝ h x)
        smooth := contDiff_const.add (dh.smulRight dh)
        symm := by
          intro x u v
          change ⟪u,v⟫ + fderiv ℝ h x u * fderiv ℝ h x v = ⟪v,u⟫ + fderiv ℝ h x v * fderiv ℝ h x u
          rw [real_inner_comm,mul_comm]
        pos := by
          intro x u hu
          change 0 < ⟪u,u⟫ + fderiv ℝ h x u * fderiv ℝ h x u
          exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu) (mul_self_nonneg _) }
    refine ⟨g,f,e,⟨fs,?_⟩,Function.LeftInverse.isClosedEmbedding tailf tail.continuous fs.continuous,
      ?_,?_,en,?_⟩
    · intro x u v
      change _ = ⟪u,v⟫ + fderiv ℝ h x u * fderiv ℝ h x v
      rw [df,df,inner_add_left,inner_add_right,real_inner_smul_right,real_inner_comm e,
        real_inner_smul_left,inner_add_right,real_inner_smul_right,ej,ej,jj,en]
      ring
    · intro x u
      rw [df,inner_add_left,real_inner_comm e,ej,real_inner_smul_left,en]; ring
    · intro x
      unfold f
      rw [map_neg,add_smul]; abel
    have form (G : (E 3) → (E 4)) (hg : IsIsometricImmersion 3 g G) :
        ∃ (L : (E 3) →L[ℝ] (E 4)) (N b : (E 4)), ⟪N,N⟫ = 1 ∧ (∀ w, ⟪N,L w⟫ = 0) ∧
        (∀ u v, ⟪L u,L v⟫ = ⟪u,v⟫) ∧ ∀ x, G x = L x + h x • N + b :=
      globalRig h G (hs.of_le (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top)))
        hg.1 hg.2 flat pd
    have lift (L : (E 3) →L[ℝ] (E 4)) (N b : (E 4)) (nn : ⟪N,N⟫ = 1) (nl : ∀ w, ⟪N,L w⟫ = 0)
        (ll : ∀ u v, ⟪L u,L v⟫ = ⟪u,v⟫) :
        ∃ A : (E 4) ≃ᵢ (E 4), ∀ y, A y = L (tail y) + head y • N + b := by
      let T := L.comp tail + head.smulRight N
      have norm (y : (E 4)) : ‖T y‖ = ‖y‖ := by
        have he : ⟪T y,T y⟫ = ⟪y,y⟫ := by
          change ⟪L (tail y) + head y • N,L (tail y) + head y • N⟫ = _
          rw [inner_add_left,inner_add_right,real_inner_smul_right,real_inner_comm N,
            real_inner_smul_left,inner_add_right,real_inner_smul_right,nl,ll,nn,
            PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ (n := 3)]
          change (∑ i : Fin 3, ⟪y i.succ,y i.succ⟫) + y 0 * 0 + y 0 * (0 + y 0 * 1) = _
          simp [real_inner_comm,Real.inner_apply]; ring
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
        nlinarith [norm_nonneg y,norm_nonneg (T y)]
      let I : (E 4) →ₗᵢ[ℝ] (E 4) := ⟨T.toLinearMap,norm⟩
      have sur : Function.Surjective I :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := I.toLinearMap) rfl).mp I.injective
      exact ⟨(LinearIsometryEquiv.ofSurjective I sur).toIsometryEquiv.trans
        (IsometryEquiv.vaddConst b),fun _ => rfl⟩
    constructor
    · intro k hk
      rintro ⟨c,_,ic,ct,nontriv⟩
      have im (t) : IsIsometricImmersion 3 g (c t) :=
        ⟨(ic t).1.of_le (WithTop.coe_le_coe.mpr hk),(ic t).2⟩
      choose L N b nn nl ll eq using fun t => form (c t) (im t)
      choose A ha using fun t => lift _ _ (b t) (nn t) (nl t) (ll t)
      have cb : Continuous b := by
        have he : b = fun t => c t 0 := by funext t; simp [eq,flat 0 (by simp)]
        rw [he]; exact ct _
      let a : (E 3) := EuclideanSpace.single 0 2
      have an : 1 < ‖a‖ := by norm_num [a]
      have hn : h a + h (-a) ≠ 0 := (add_pos (pos a an) (pos _ (by simpa using an))).ne'
      have cn : Continuous N := by
        have he : N = fun t => (h a + h (-a))⁻¹ • (c t a + c t (-a) - (b t + b t)) := by
          funext t
          rw [eq,eq,map_neg,show L t a + h a • N t + b t + (-L t a + h (-a) • N t + b t) -
            (b t + b t) = (h a+h (-a)) • N t by rw [add_smul]; abel,inv_smul_smul₀ hn]
        rw [he]; exact (continuous_const (y := (h a + h (-a))⁻¹)).smul (((ct a).add (ct (-a))).sub (cb.add cb))
      apply nontriv
      refine ⟨A,?_,fun t x => by rw [ha,tailf,headf,eq]⟩
      intro y
      have he : (fun t => A t y) = fun t => c t (tail y) + (head y - h (tail y)) • N t := by
        funext t; rw [ha,eq,sub_smul]; abel
      rw [he]; exact (ct _).add ((continuous_const (y := head y - h (tail y))).smul cn)
    · intro G hg
      obtain ⟨L,N,b,nn,nl,ll,eq⟩ := form G hg
      obtain ⟨A,ha⟩ := lift L N b nn nl ll
      exact ⟨A,fun x => by rw [ha,tailf,headf,eq]⟩
  flex (h : (E 3) → ℝ) (hs : ContDiff ℝ ∞ h)
      (flat : ∀ x, ‖x‖ ≤ 1 → h x = 0)
      (f : (E 3) → (E 4)) (e : (E 4)) (df : ∀ x u, ⟪fderiv ℝ f x u,e⟫ = fderiv ℝ h x u)
      (even : ∀ x, f x + f (-x) = (h x + h (-x)) • e) (ee : ⟪e,e⟫ = 1)
      (k : ℕ∞) : InfinitesimallyFlexible k f := by
    let r (x : (E 3)) := (1:ℝ)/2 - ⟪x,x⟫
    let q (x : (E 3)) := expNegInvGlue (r x)
    have sr : ContDiff ℝ ∞ r := contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
    have sq : ContDiff ℝ ∞ q := expNegInvGlue.contDiff.comp sr
    let v (x : (E 3)) := q x • e
    have dv (x u) : fderiv ℝ v x u = fderiv ℝ q x u • e := by
      have d := (sq.differentiable (by simp) x).hasFDerivAt.smul_const e
      change HasFDerivAt v _ x at d
      rw [d.fderiv]; rfl
    refine ⟨v,(sq.smul contDiff_const).of_le (WithTop.coe_le_coe.mpr (show k ≤ ⊤ from le_top)),?_,?_⟩
    · intro x u w
      rw [dv,dv,real_inner_smul_right,real_inner_smul_left,real_inner_comm _ e,df,df]
      by_cases hx : ‖x‖ < 1
      · have he : h =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
          exact flat y (le_of_lt hy)
        simp [he.fderiv_eq (𝕜 := ℝ)]
      · have hr : r x < 0 := by unfold r; rw [real_inner_self_eq_norm_sq]; nlinarith
        have he : q =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [sr.continuous.continuousAt.eventually (gt_mem_nhds hr)] with y hy
          exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
        simp [he.fderiv_eq (𝕜 := ℝ)]
    · rintro ⟨S,b,_,he⟩
      have sm (x : (E 3)) (hx : ‖x‖ ≤ 1) : v x + v (-x) = b+b := by
        rw [he,he,add_add_add_comm,← map_add,even,flat x hx,flat (-x) (by simpa using hx)]
        simp
      let a : (E 3) := EuclideanSpace.single 0 1
      have an : ‖a‖ = 1 := by simp [a]
      have za : v a = 0 := by
        have : r a ≤ 0 := by unfold r; rw [real_inner_self_eq_norm_sq,an]; norm_num
        simp [v,q,expNegInvGlue.zero_of_nonpos this]
      have zn : v (-a) = 0 := by
        have : r (-a) ≤ 0 := by unfold r; rw [real_inner_self_eq_norm_sq,norm_neg,an]; norm_num
        simp [v,q,expNegInvGlue.zero_of_nonpos this]
      have ez := (sm 0 (by simp)).trans (sm a an.le).symm
      rw [za,zn,neg_zero,add_zero] at ez
      have ev := congrArg (fun y => ⟪y,e⟫) ez
      change ⟪q 0 • e + q 0 • e,e⟫ = ⟪(0:(E 4)),e⟫ at ev
      rw [inner_add_left,real_inner_smul_left,ee,inner_zero_left] at ev
      have hp : 0 < q 0 := expNegInvGlue.pos_of_pos (by norm_num [r])
      linarith
end
