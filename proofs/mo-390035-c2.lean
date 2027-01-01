import OMAStatements.S_mo_390035_c2
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace LocalHaar

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

def D (x : X) : ℝ≥0∞ := modularCharacter x

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma Dmul (x y : X) : D (x * y) = D x * D y := by simp [D]

omit [T2Space X] in
lemma rightMap (μ : Measure X) [μ.IsHaarMeasure] (x : X) :
    μ.map (· * x) = D x • μ := by
  rw [isMulLeftInvariant_eq_smul (μ.map (· * x)) μ]
  unfold D
  change _ = (modularCharacterFun x : ℝ≥0∞) • μ
  rw [modularCharacterFun_eq_haarScalarFactor μ]
  rfl

lemma Dmeas : Measurable (D (X := X)) := by
  let m : Measure X := haar
  obtain ⟨B,hB,h1,-⟩ := exists_compact_subset isOpen_univ (mem_univ (1 : X))
  have nz : m B ≠ 0 := (measure_pos_of_mem_nhds m (mem_interior_iff_mem_nhds.mp h1)).ne'
  have eq : D = fun x : X => m ((· * x) ⁻¹' B) / m B := by
    funext x
    rw [← map_apply (measurable_id'.mul_const x) hB.measurableSet, rightMap,
      Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right nz hB.measure_lt_top.ne]
  rw [eq]
  exact (measurable_measure_prodMk_left (ν := m)
    (hB.measurableSet.preimage (measurable_snd.mul measurable_fst))).div_const _

/-- 只比较同时落在坐标域中的点及其平移。 -/
def LocalLaw (μ : Measure X) (U : Set X) (d : X → ℝ≥0∞) :=
  ∀ (s : X) (A B : Set X), A ⊆ U → B ⊆ U → MeasurableSet A → MeasurableSet B →
    μ (A ∩ (s⁻¹ * ·) ⁻¹' B) = d s * μ (B ∩ (s * ·) ⁻¹' A)

omit [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma swapSets (μ ρ : Measure X) [SFinite μ] [SFinite ρ]
    (A B : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (f : X → X → X) (hf : Measurable (Function.uncurry f))
    (w : X → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ s, w s * μ (A ∩ f s ⁻¹' B) ∂ρ) =
      ∫⁻ x, A.indicator (fun x => ∫⁻ s, w s * B.indicator 1 (f s x) ∂ρ) x ∂μ := by
  let F := fun s x => w s * (A ∩ f s ⁻¹' B).indicator (1 : X → ℝ≥0∞) x
  have hF : Measurable (Function.uncurry F) :=
    (hw.comp measurable_fst).mul (measurable_const.indicator
      ((ha.preimage measurable_snd).inter (hb.preimage hf)))
  calc
    _ = ∫⁻ s, ∫⁻ x, F s x ∂μ ∂ρ := by
      apply lintegral_congr
      intro s
      have hs : MeasurableSet (A ∩ f s ⁻¹' B) := ha.inter (hb.preimage (hf.comp (measurable_const (a := s) |>.prodMk measurable_id')))
      unfold F
      rw [lintegral_const_mul _ (measurable_one.indicator hs), lintegral_indicator_one hs]
    _ = _ := by
      rw [lintegral_lintegral_swap hF.aemeasurable]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        apply lintegral_congr
        intro s
        by_cases h : f s x ∈ B
        · simp [F, indicator_of_mem (show x ∈ A ∩ f s ⁻¹' B from ⟨hx,h⟩), h]
        · have hn : x ∉ A ∩ f s ⁻¹' B := fun hh => h hh.2
          simp [F, hn, h]
      · simp [F, indicator, hx, mem_inter_iff, mem_preimage]

def J (ρ : Measure X) (d : X → ℝ≥0∞) (A : Set X) :=
  ∫⁻ s, d s * A.indicator 1 s ∂ρ

/-- 对平移参数积分并交换积分次序，把依赖 A 和 B 的因子分开。 -/
lemma identityLocal (μ ρ : Measure X) [SFinite μ] [ρ.IsHaarMeasure]
     {d : X → ℝ≥0∞} (hd : Measurable d)
    (hm : ∀ x y, d (x * y) = d x * d y)
    (A B : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (law : ∀ s : X, μ (A ∩ (s⁻¹ * ·) ⁻¹' B) = d s * μ (B ∩ (s * ·) ⁻¹' A)) :
    μ A * ρ.inv B = (∫⁻ y, B.indicator (fun y => d y⁻¹ * D y) y ∂μ) * J ρ d A := by
  have L := swapSets μ ρ A B ha hb (fun s x => s⁻¹ * x)
    (measurable_fst.inv.mul measurable_snd) (fun _ => 1) measurable_const
  have left (x : X) : (∫⁻ s, B.indicator (1 : X → ℝ≥0∞) (s⁻¹ * x) ∂ρ) = ρ.inv B := by
    have h := lintegral_mul_left_eq_self (μ := ρ)
      (fun z => B.indicator (1 : X → ℝ≥0∞) z⁻¹) x⁻¹
    simp only [mul_inv_rev, inv_inv] at h
    rw [h, ← lintegral_map (measurable_one.indicator hb) measurable_inv]
    exact lintegral_indicator_one hb
  simp only [one_mul, left, law] at L
  rw [lintegral_indicator ha, setLIntegral_const, mul_comm, swapSets μ ρ B A hb ha
    (fun s x => s * x) (measurable_fst.mul measurable_snd) d hd] at L
  rw [← L, ← lintegral_mul_const _ (show Measurable (B.indicator (fun y => d y⁻¹ * D y)) from ((hd.comp measurable_inv |>.mul Dmeas).indicator hb))]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    let g := fun z => d z * A.indicator (1 : X → ℝ≥0∞) z
    have hg : Measurable g := hd.mul (measurable_one.indicator ha)
    calc
      _ = ∫⁻ s, d y⁻¹ * g (s * y) ∂ρ := by
        apply lintegral_congr
        intro s
        dsimp [g]
        rw [← mul_assoc, mul_comm (d y⁻¹), ← hm, mul_inv_cancel_right]
      _ = _ := by
        rw [lintegral_const_mul _ (show Measurable (fun s => g (s * y)) from hg.comp (measurable_id'.mul_const y)),
          ← lintegral_map hg (measurable_id'.mul_const y)]
        change d y⁻¹ * (∫⁻ z, g z ∂ρ.map (· * y)) = _
        rw [rightMap, lintegral_smul_measure, smul_eq_mul, mul_assoc]
        rfl
  · simp [hy]

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma pullChart (e : OpenPartialHomeomorph X Y) (γ : Measure Y) [SFinite γ] :
    ∃ μ : Measure X, SFinite μ ∧ ∀ A ⊆ e.source, MeasurableSet A →
      μ A = γ (e '' A) ∧ MeasurableSet (e '' A) := by
  classical
  let g := e.target.piecewise (⇑e.symm) (fun _ => 1)
  have ht := e.open_target.measurableSet
  have hg : Measurable g := e.symm.continuousOn.measurable_piecewise
    continuousOn_const ht
  refine ⟨(γ.restrict e.target).map g, inferInstance, ?_⟩
  intro A hA ha
  have eq : e '' A = g ⁻¹' A ∩ e.target := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h := e.map_source (hA hx)
      exact ⟨by simpa [g, h, e.left_inv (hA hx)] using hx, h⟩
    · rintro ⟨hx,hy⟩
      exact ⟨e.symm y, by simpa [g,hy] using hx, e.right_inv hy⟩
  rw [eq,map_apply hg ha,restrict_apply (ha.preimage hg)]
  exact ⟨rfl, (ha.preimage hg).inter ht⟩

omit [T2Space X] [LocallyCompactSpace X] [BorelSpace Y] in
lemma chartLaw (e : OpenPartialHomeomorph X Y) (γ : Measure Y)
    (μ : Measure X) (U : Set X) (hu : U ⊆ e.source)
    (hp : ∀ A ⊆ e.source, MeasurableSet A →
      μ A = γ (e '' A) ∧ MeasurableSet (e '' A))
    (d : X → ℝ≥0∞) (T : X → Y → Y)
    (ht : ∀ s, Measurable (T s)) (hi : ∀ s, Function.Injective (T s))
    (hm : ∀ s, γ.map (T s) = d s • γ)
    (he : ∀ s x, x ∈ U → s * x ∈ U → T s (e (s * x)) = e x) :
    LocalLaw μ U d := by
  intro s A B hA hB ha hb
  obtain ⟨ea,-⟩ := hp (A ∩ (s⁻¹ * ·) ⁻¹' B) (Subset.trans inter_subset_left (hA.trans hu))
    (ha.inter (hb.preimage (measurable_const.mul measurable_id' : Measurable (s⁻¹ * ·))))
  obtain ⟨eb,mb⟩ := hp (B ∩ (s * ·) ⁻¹' A) (Subset.trans inter_subset_left (hB.trans hu))
    (hb.inter (ha.preimage (measurable_const.mul measurable_id' : Measurable (s * ·))))
  rw [ea,eb, ← smul_eq_mul, ← Measure.smul_apply, ← hm, map_apply (ht s) mb]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨hx,hxx⟩,rfl⟩
    have eq := he s (s⁻¹ * x) (hB hxx) (by simpa using hA hx)
    exact ⟨s⁻¹ * x, ⟨hxx, by simpa using hx⟩, by simpa using eq.symm⟩
  · rintro ⟨x,⟨hx,hxx⟩,eq⟩
    exact ⟨s * x, ⟨hxx, by simpa using hx⟩, hi s ((he s x (hB hx) (hA hxx)).trans eq)⟩

omit [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace Y] in
lemma regularChart (e : OpenPartialHomeomorph X Y) (γ : Measure Y)
    [γ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts γ] (μ : Measure X)
    (hp : ∀ A ⊆ e.source, MeasurableSet A →
      μ A = γ (e '' A) ∧ MeasurableSet (e '' A))
    (B : Set X) (hB : IsCompact B) (h1 : 1 ∈ interior B) (hs : B ⊆ e.source) :
    μ B ≠ 0 ∧ μ B ≠ ∞ := by
  rw [(hp B hs hB.measurableSet).1]
  have ho := e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs)
  exact ⟨(lt_of_lt_of_le (ho.measure_pos γ ⟨e 1,1,h1,rfl⟩)
    (measure_mono (image_mono interior_subset))).ne',
    (hB.image_of_continuousOn (e.continuousOn.mono hs)).measure_lt_top.ne⟩

def Good (μ : Measure X) (U : Set X) :=
  ∀ B : Set X, IsCompact B → 1 ∈ interior B → B ⊆ U → μ B ≠ 0 ∧ μ B ≠ ∞

def Proportional (μ ν : Measure X) (U : Set X) :=
  ∃ V : Set X, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ A ⊆ V, MeasurableSet A → μ A = c * ν A

lemma necessity {μ ν : Measure X} {U : Set X} {d f : X → ℝ≥0∞}
    (hm : LocalLaw μ U d) (hn : LocalLaw ν U f) (p : Good μ U)
    (h : Proportional μ ν U) : ∀ᶠ s in 𝓝 (1 : X), d s = f s := by
  obtain ⟨V,ho,h1,hv,c,-,-,eq⟩ := h
  filter_upwards [ho.mem_nhds h1] with s hs
  obtain ⟨B,hc,hb,sub⟩ := exists_compact_subset
    (ho.inter (ho.preimage (continuous_const.mul continuous_id : Continuous (s * ·))))
    (show (1 : X) ∈ _ from ⟨h1,by simpa using hs⟩)
  have bv := sub.trans inter_subset_left
  have bi : B ∩ (s * ·) ⁻¹' V = B := inter_eq_left.mpr (sub.trans inter_subset_right)
  have m := hm s V B hv (bv.trans hv) ho.measurableSet hc.measurableSet
  have n := hn s V B hv (bv.trans hv) ho.measurableSet hc.measurableSet
  rw [bi] at m n
  obtain ⟨nz,nt⟩ := p B hc hb (bv.trans hv)
  apply (ENNReal.mul_left_inj nz nt).mp
  rw [← m,eq (V ∩ (s⁻¹ * ·) ⁻¹' B) inter_subset_left (ho.measurableSet.inter
    (hc.measurableSet.preimage (measurable_const.mul measurable_id'))),n,
    eq B bv hc.measurableSet,mul_left_comm]

lemma sufficiency {μ ν : Measure X} [SFinite μ] [SFinite ν]
    {U : Set X} {d f : X → ℝ≥0∞} (hu : IsOpen U) (h1 : 1 ∈ U)
    (hm : LocalLaw μ U d) (hn : LocalLaw ν U f) (p : Good μ U) (q : Good ν U)
    (hd : Measurable d) (hdm : ∀ x y, d (x * y) = d x * d y)
    (h : ∀ᶠ s in 𝓝 (1 : X), d s = f s) : Proportional μ ν U := by
  have he : ∀ᶠ z : X × X in 𝓝 (1,1), d (z.1 * z.2⁻¹) = f (z.1 * z.2⁻¹) := by
    have t : Tendsto (fun z : X × X => z.1 * z.2⁻¹) (𝓝 (1,1)) (𝓝 1) := by
      have c : Continuous (fun z : X × X => z.1 * z.2⁻¹) := by fun_prop
      simpa using c.tendsto (1,1)
    exact t.eventually h
  obtain ⟨S,hs,T,ht,st⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨W,hw,wo,w1⟩ := mem_nhds_iff.mp (inter_mem (hu.mem_nhds h1) (inter_mem hs ht))
  obtain ⟨B,hc,hb,bw⟩ := exists_compact_subset wo w1
  have bu : B ⊆ U := (bw.trans hw).trans inter_subset_left
  obtain ⟨m0,mt⟩ := p B hc hb bu
  obtain ⟨n0,nt⟩ := q B hc hb bu
  let ρ : Measure X := haar
  have r0 : ρ.inv B ≠ 0 := by
    rw [inv_apply]
    exact (measure_pos_of_mem_nhds ρ (show B⁻¹ ∈ 𝓝 (1 : X) from
      continuous_inv.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hb))).ne'
  have rt : ρ.inv B ≠ ∞ := by rw [inv_apply]; exact hc.inv.measure_lt_top.ne
  -- 对 A ⊆ B，只有属于 B B⁻¹ 的平移参数会产生非空交集。
  have form (A : Set X) (a : A ⊆ B) (ha : MeasurableSet A) :=
    identityLocal μ ρ hd hdm A B ha hc.measurableSet
      (fun s => hm s A B (a.trans bu) bu ha hc.measurableSet)
  have form' (A : Set X) (a : A ⊆ B) (ha : MeasurableSet A) :=
    identityLocal ν ρ hd hdm A B ha hc.measurableSet (by
      intro s
      rw [hn s A B (a.trans bu) bu ha hc.measurableSet]
      by_cases hne : (B ∩ (s * ·) ⁻¹' A).Nonempty
      · obtain ⟨x,hx,hax⟩ := hne
        have hst : (s * x,x) ∈ S ×ˢ T :=
          ⟨(hw (bw (a hax))).2.1,(hw (bw hx)).2.2⟩
        have : d (s * x * x⁻¹) = f (s * x * x⁻¹) := st hst
        rw [mul_inv_cancel_right] at this
        rw [this]
      · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty, mul_zero, mul_zero])
  refine ⟨interior B,isOpen_interior,hb,interior_subset.trans bu,μ B / ν B,
    ENNReal.div_ne_zero.mpr ⟨m0,nt⟩, ENNReal.div_ne_top mt n0, ?_⟩
  intro A ha ma
  have a := ha.trans interior_subset
  apply (ENNReal.mul_left_inj n0 nt).mp
  rw [mul_right_comm (_ / _) _ _, ENNReal.div_mul_cancel n0 nt]
  apply (ENNReal.mul_left_inj r0 rt).mp
  apply (ENNReal.mul_left_inj r0 rt).mp
  calc
    _ = (μ A * ρ.inv B) * (ν B * ρ.inv B) := by ac_rfl
    _ = (μ B * ρ.inv B) * (ν A * ρ.inv B) := by
      rw [form A a ma,form' B Subset.rfl hc.measurableSet,form B Subset.rfl hc.measurableSet,
        form' A a ma]
      ac_rfl
    _ = _ := by ac_rfl

end LocalHaar
open LocalHaar

theorem OMA.solution : type_of% @OMA.S_mo_390035_c2.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ν η γ _ _ _ i j hi hj e h1 he
  -- 将第二坐标取逆，使参数群的左平移对应于环境群上的左右乘法。
  let r : H × K ≃ₜ H × K := (Homeomorph.refl H).prodCongr (Homeomorph.inv K)
  have r1 : r 1 = 1 := by change ((1 : H), (1 : K)⁻¹) = (1,1); simp
  let a := r.transOpenPartialHomeomorph e
  let b := r.toOpenPartialHomeomorph
  let U := a.source
  have u1 : 1 ∈ U := show r 1 ∈ e.source by rwa [r1]
  have ub : U ⊆ b.source := subset_univ _
  obtain ⟨μ,im,pm⟩ := pullChart a γ
  obtain ⟨σ,il,pl⟩ := pullChart b (ν.prod η)
  have gm : Good μ U := regularChart a γ μ pm
  have gl : Good σ U := fun B hc hb hs =>
    regularChart b (ν.prod η) σ pl B hc hb (hs.trans ub)
  let d := fun s : H × K => D (j s.2)
  let f := fun s : H × K => D s.2
  have ma (x : H × K) (hx : x ∈ U) : a x = i x.1 * j (x.2⁻¹) := he (r x) hx
  have lm : LocalLaw μ U d := by
    apply chartLaw a γ μ U Subset.rfl pm d (fun s y => (i s.1)⁻¹ * y * j s.2)
    · intro s; fun_prop
    · intro s x y h
      exact mul_left_cancel (mul_right_cancel h)
    · intro s
      change γ.map ((· * j s.2) ∘ ((i s.1)⁻¹ * ·)) = _
      rw [← map_map (measurable_id'.mul_const _) (show Measurable ((i s.1)⁻¹ * ·) by fun_prop),
        map_mul_left_eq_self,rightMap]
    · intro s x hx hs
      rw [ma _ hs, ma _ hx]
      simp [mul_assoc]
  have ll : LocalLaw σ U f := by
    apply chartLaw b (ν.prod η) σ U ub pl f
      (fun s => Prod.map (s.1⁻¹ * ·) (· * s.2))
    · intro s; fun_prop
    · intro s x y h
      exact Prod.ext (mul_left_cancel (congrArg Prod.fst h))
        (mul_right_cancel (congrArg Prod.snd h))
    · intro s
      rw [← map_prod_map ν η (show Measurable (s.1⁻¹ * ·) by fun_prop)
        (show Measurable (· * s.2) by fun_prop),map_mul_left_eq_self,rightMap,prod_smul_right]
    · intro s x _ _
      change (s.1⁻¹ * (s.1 * x.1), (s.2 * x.2)⁻¹ * s.2) = (x.1,x.2⁻¹)
      simp [mul_assoc]
  have transfer (A : Set (H × K)) (ha : A ⊆ U) (ma' : MeasurableSet A) (c : ℝ≥0∞) :
      μ A = c * σ A ↔ γ (e '' (r '' A)) = c * (ν.prod η) (r '' A) := by
    rw [(pm A ha ma').1, (pl A (ha.trans ub) ma').1, image_image]
    rfl
  constructor
  · rintro ⟨V,ho,hv,hs,c,c0,ct,hc⟩
    have prop : Proportional μ σ U := by
      refine ⟨r ⁻¹' V,ho.preimage r.continuous,show r 1 ∈ V by rwa [r1],
        preimage_mono hs,c,c0,ct,?_⟩
      intro A hA mA
      apply (transfer A (hA.trans (preimage_mono hs)) mA c).mpr
      exact hc _ (image_subset_iff.mpr hA) (pl A ((hA.trans (preimage_mono hs)).trans ub) mA).2
    have t : Tendsto (fun k : K => ((1 : H),k)) (𝓝 1) (𝓝 1) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [t.eventually (necessity lm ll gm prop)] with k hk
    exact ENNReal.coe_injective hk
  · intro h
    have eq : ∀ᶠ s in 𝓝 (1 : H × K), d s = f s := by
      filter_upwards [(continuous_snd.tendsto (1 : H × K)).eventually h] with s hs
      exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hs
    have hd : Measurable d := Dmeas.comp (hj.measurable.comp measurable_snd)
    have hd' (x y : H × K) : d (x * y) = d x * d y := by simp [d,Dmul]
    obtain ⟨V,ho,hv,hs,c,c0,ct,hc⟩ := sufficiency a.open_source u1 lm ll gm gl hd hd' eq
    refine ⟨r '' V,r.isOpenMap V ho,⟨1,hv,r1⟩,image_subset_iff.mpr hs,c,c0,ct,?_⟩
    intro A ha mA
    have sub : r ⁻¹' A ⊆ V := (preimage_mono ha).trans (r.injective.preimage_image V).subset
    have m := mA.preimage r.continuous.measurable
    have result := (transfer _ (sub.trans hs) m c).mp (hc _ sub m)
    rwa [r.surjective.image_preimage] at result
