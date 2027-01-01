import OMAStatements.S_mo_126214_c2

/-!
纤维积方程为 xu + yv + zw = 0。沿每条过原点的直线取极限可知，
连续相容截面在原点取零，故候选丛映射 F 在原点为零。
由乘积求导法则，提升在原点的值决定相容截面的一阶导数。
三个旋转截面的一阶导数线性无关，因此它们的提升在原点线性无关。
在同一平凡化中把这三个向量送到任一附近的正则纤维，就与该纤维只有二维矛盾。
-/

open OMA.S_mo_126214_c2 ContDiff Filter Topology

private def leftMap (p : B) : ℝ →ₗ[ℝ] ℝ where
  toFun u := p.1 * u
  map_add' := by intros; ring
  map_smul' := by intros; simp; ring

private def rightMap (p : B) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := -(p.2.1 * v.1 + p.2.2 * v.2)
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

private theorem regular (p : B) (hp : p ≠ 0) :
    Function.Surjective (fun v : B => leftMap p v.1 - rightMap p v.2) := by
  intro r
  change ∃ v : B, p.1 * v.1 - -(p.2.1 * v.2.1 + p.2.2 * v.2.2) = r
  by_cases h : p.1 = 0
  · by_cases k : p.2.1 = 0
    · have l : p.2.2 ≠ 0 := fun e => hp (Prod.ext h (Prod.ext k e))
      exact ⟨(0,0,r / p.2.2), by simp [mul_div_cancel₀ _ l]⟩
    exact ⟨(0,r / p.2.1,0), by simp [mul_div_cancel₀ _ k]⟩
  exact ⟨(r / p.1,0,0), by simp [mul_div_cancel₀ _ h]⟩

private theorem atZero {s : B → B} (hs : ContinuousAt s 0)
    (h : ∀ᶠ p in 𝓝 (0 : B), s p ∈ fiber leftMap rightMap p) : s 0 = 0 := by
  have aux (v : B) :
      v.1 * (s 0).1 = -(v.2.1 * (s 0).2.1 + v.2.2 * (s 0).2.2) := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
      have hline : Continuous (fun t : ℝ => t • v) := by fun_prop
      simpa using (hline.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    have hc := hs.tendsto.comp ht
    have h1 := (continuous_fst.tendsto _).comp hc
    have h2 := (continuous_snd.tendsto _).comp hc
    have h3 := (continuous_fst.tendsto _).comp h2
    have h4 := (continuous_snd.tendsto _).comp h2
    apply tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds (x := v.1)).mul h1)
      (((tendsto_const_nhds (x := v.2.1)).mul h3).add
        ((tendsto_const_nhds (x := v.2.2)).mul h4)).neg
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t he hn
    apply mul_left_cancel₀ (show t ≠ 0 from hn)
    change (t * v.1) * (s (t • v)).1 =
      -((t * v.2.1) * (s (t • v)).2.1 + (t * v.2.2) * (s (t • v)).2.2) at he
    simpa [Function.comp_def, mul_add, mul_assoc] using he
  exact Prod.ext (by simpa using aux (1,0,0))
    (Prod.ext (by simpa using aux (0,1,0)) (by simpa using aux (0,0,1)))

private theorem jet {n : ℕ} {F : B → (Fin n → ℝ) →L[ℝ] B}
    (dF : DifferentiableAt ℝ F 0) (hF : F 0 = 0)
    {a : B → Fin n → ℝ} (da : DifferentiableAt ℝ a 0) (ha : a 0 = 0)
    (v w : B) (h : ∀ᶠ t in 𝓝 (0 : ℝ), F (t • v) (a (t • v)) = t • w) :
    w = 0 := by
  have dl : DifferentiableAt ℝ (fun t : ℝ => t • v) 0 := by fun_prop
  have df := (DifferentiableAt.comp 0 (show DifferentiableAt ℝ F ((0 : ℝ) • v) by
    simpa using dF) dl).hasDerivAt
  have du := (DifferentiableAt.comp 0 (show DifferentiableAt ℝ a ((0 : ℝ) • v) by
    simpa using da) dl).hasDerivAt
  have dw := ((hasDerivAt_id' (0 : ℝ)).smul_const w).congr_of_eventuallyEq h
  simpa [Function.comp_def, ha, hF] using dw.unique (df.clm_apply du)

private def rot₁ (p : B) : B := (p.2.1, -p.1, 0)
private def rot₂ (p : B) : B := (p.2.2, 0, -p.1)
private def rot₃ (p : B) : B := (0, p.2.2, -p.2.1)

private def combine {n : ℕ} (a b c : Fin n → ℝ) : B →ₗ[ℝ] (Fin n → ℝ) where
  toFun q := q.1 • a + q.2.1 • b + q.2.2 • c
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add, mul_smul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126214_c2.main) := by
  intro hall
  obtain ⟨n,U,F,ho,h0,hs,hr,hi,hl⟩ := hall leftMap rightMap
    (by change ContDiff ℝ ∞ (fun z : B × ℝ => z.1.1 * z.2); fun_prop)
    (by change ContDiff ℝ ∞ (fun z : B × (ℝ × ℝ) =>
          -(z.1.2.1 * z.2.1 + z.1.2.2 * z.2.2)); fun_prop)
    (by ext; simp [leftMap]) (by ext <;> simp [rightMap]) regular
  have dF := (hs.differentiableOn (by simp) 0 h0).differentiableAt (ho.mem_nhds h0)
  have hz : F 0 = 0 := by
    ext1 u
    apply atZero (s := fun p => F p u) (dF.clm_apply (differentiableAt_const u)).continuousAt
    filter_upwards [ho.mem_nhds h0] with p hp
    exact hr p hp ⟨u,rfl⟩
  have lift (s : B → B) (ds : ContDiff ℝ ∞ s) (h : ∀ p, s p ∈ fiber leftMap rightMap p) :
      ∃ a : B → Fin n → ℝ, DifferentiableAt ℝ a 0 ∧ ∀ᶠ p in 𝓝 (0 : B), F p (a p) = s p := by
    obtain ⟨a,W,o,z,d,e⟩ := hl s Set.univ isOpen_univ (Set.mem_univ _) ds.contDiffOn (fun p _ => h p)
    exact ⟨a,(d.differentiableOn (by simp) 0 z).differentiableAt (o.mem_nhds z),e⟩
  obtain ⟨a,da,ea⟩ := lift rot₁ (by unfold rot₁; fun_prop)
    (by intro p; simp [fiber,leftMap,rightMap,rot₁,mul_comm])
  obtain ⟨b,db,eb⟩ := lift rot₂ (by unfold rot₂; fun_prop)
    (by intro p; simp [fiber,leftMap,rightMap,rot₂,mul_comm])
  obtain ⟨c,dc,ec⟩ := lift rot₃ (by unfold rot₃; fun_prop)
    (by intro p; simp [fiber,leftMap,rightMap,rot₃,mul_comm])
  let L := combine (a 0) (b 0) (c 0)
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have vanish (v : B) : q.1 • rot₁ v + q.2.1 • rot₂ v + q.2.2 • rot₃ v = 0 := by
      apply jet dF hz (a := fun p => q.1 • a p + q.2.1 • b p + q.2.2 • c p)
        (by fun_prop) hq v
      have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        have hline : Continuous (fun t : ℝ => t • v) := by fun_prop
        simpa using hline.tendsto 0
      filter_upwards [ht.eventually ea,ht.eventually eb,ht.eventually ec] with t e₁ e₂ e₃
      rw [map_add,map_add,map_smul,map_smul,map_smul,e₁,e₂,e₃]
      ext <;> simp [rot₁,rot₂,rot₃] <;> ring
    have h1 := vanish (1,0,0)
    have h2 := vanish (0,1,0)
    simp [rot₁,rot₂,rot₃] at h1 h2
    exact Prod.ext h2.1 (Prod.ext h1.2 h2.2)
  obtain ⟨p,hp,hne⟩ := ((eventually_mem_set.mpr (ho.mem_nhds h0)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
  let M := (F p).toLinearMap.comp L
  have sur : Function.Surjective M := LinearMap.injective_iff_surjective.mp
    ((hi p hp hne).1.comp inj)
  obtain ⟨v,hv⟩ := regular p hne 1
  obtain ⟨q,rfl⟩ := sur v
  have eq : leftMap p (M q).1 = rightMap p (M q).2 := hr p hp ⟨L q,rfl⟩
  exact zero_ne_one ((sub_eq_zero.mpr eq).symm.trans hv)
