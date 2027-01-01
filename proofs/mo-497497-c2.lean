import OMAStatements.S_mo_497497_c2
open OMA.S_mo_497497_c2 MeasureTheory Topology
noncomputable section
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup W] [Module ℂ W] {H : Subgroup G} {σ : Representation ℂ H W}

private theorem level {f : G → ℂ} (hf : IsLocallyConstant f) (hc : HasCompactSupport f)
    (basis : ∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : Subgroup G, Good K ∧ (K : Set G) ⊆ U) :
    ∃ K : Subgroup G, Good K ∧ ∀ g k, k ∈ K → f (g * k) = f g := by
  let S := {p : G × G | f (p.1 * p.2) = f p.1}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    change f (p.1 * p.2) = f p.1 at hp
    have a := (continuous_fst.mul continuous_snd).continuousAt (x := p)
    have b := continuous_fst.continuousAt (x := p)
    filter_upwards [a.preimage_mem_nhds ((hf.isOpen_fiber _).mem_nhds hp),
      b.preimage_mem_nhds ((hf.isOpen_fiber (f p.1)).mem_nhds rfl)] with q hq hr
    exact Eq.trans hq (Eq.symm hr)
  obtain ⟨U,V,_,oV,hU,hV,hUV⟩ := generalized_tube_lemma
    (show IsCompact (tsupport f) from hc) (isCompact_singleton (x := (1 : G))) ho
    (by rintro ⟨x,y⟩ ⟨_, hy⟩; change y = 1 at hy; subst y; simp [S])
  obtain ⟨K,hK,sub⟩ := basis V oV (hV rfl)
  have eq : ∀ g k, f g ≠ 0 → k ∈ K → f (g*k) = f g :=
    fun _ _ hg hk => hUV (Set.mk_mem_prod (hU (subset_tsupport f hg)) (sub hk))
  refine ⟨K,hK,fun g k hk => ?_⟩
  by_cases hg : f g = 0
  · rw [hg]
    by_contra hn
    exact hn ((eq _ _ hn (K.inv_mem hk)).symm.trans (by simpa using hg))
  exact eq _ _ hg hk


private def test (K : Subgroup G) (L : Module.Dual ℂ (G → W)) (g : G) :
    Module.Dual ℂ W where
  toFun w := L (box K g w)
  map_add' w z := by
    rw [← map_add]
    congr 1
    funext x
    by_cases hx : g⁻¹ * x ∈ K <;> simp [box, Set.indicator, hx]
  map_smul' c w := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    funext x
    by_cases hx : g⁻¹ * x ∈ K <;> simp [box, Set.indicator, hx]

private lemma coset_eq {K : Subgroup G} {k : G} (hk : k ∈ K) (g x : G) :
    (g*k)⁻¹ * x ∈ K ↔ g⁻¹ * x ∈ K := by
  rw [mul_inv_rev, mul_assoc]
  exact ⟨fun h => by simpa using K.mul_mem hk h, K.mul_mem (K.inv_mem hk)⟩

private lemma induced_test {K : Subgroup G} (hK : Good K)
    (L : Module.Dual ℂ (G → W)) (hL : Submodule.span ℂ (relations H σ) ≤ L.ker) :
    Induced H σ (test K L) := by
  refine ⟨⟨K,hK,fun g k hk => ?_⟩,fun h g w => ?_⟩
  · ext w
    change L (box K (g*k) w) = L (box K g w)
    simp only [box, coset_eq hk]
  · have e : L (box K (h.val*g) (σ h w) - box K g w) = 0 :=
      hL (Submodule.subset_span ⟨K,hK,g,h,w,rfl⟩)
    rw [map_sub, sub_eq_zero] at e
    exact e


private lemma generate {K : Subgroup G} (hK : Good K)
    (P : (G → W) → Prop) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (atom : ∀ g w, P (box K g w))
    (u : G → W) (hu : ∀ g k, k ∈ K → u (g*k) = u g)
    (s : Set G) (hs : IsCompact s) (sub : Function.support u ⊆ s) : P u := by
  classical
  let C := fun g : G => {x | g⁻¹ * x ∈ K}
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover C
    (fun g => hK.1.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, by simp [C]⟩)
  have cover : ∀ x, u x ≠ 0 → ∃ g ∈ t, g⁻¹ * x ∈ K :=
    by
      intro x hx
      obtain ⟨g,hg,h⟩ := Set.mem_iUnion₂.mp (ht (sub hx))
      exact ⟨g,hg,h⟩
  clear ht sub
  induction t using Finset.induction_on generalizing u with
  | empty =>
    have e : u = 0 := by
      ext x
      by_contra hn
      obtain ⟨g,hg,_⟩ := cover x hn
      simp at hg
    exact e.symm ▸ zero
  | @insert a t _ ih =>
    let r := u - box K a (u a)
    have hr : ∀ g k, k ∈ K → r (g*k) = r g := by
      intro g k hk
      have e : a⁻¹ * (g*k) ∈ K ↔ a⁻¹ * g ∈ K := by
        rw [← mul_assoc]
        exact ⟨fun h => by simpa using K.mul_mem h (K.inv_mem hk), fun h => K.mul_mem h hk⟩
      simp [r, box, Set.indicator, hu g k hk, e]
    have pr : P r := by
      apply ih r hr
      intro x hx
      have out : a⁻¹ * x ∉ K := by
        intro h
        have e : u x = u a := by simpa using hu a _ h
        exact hx (by simp [r, box, Set.indicator, h, e])
      obtain ⟨g,hg,h⟩ := cover x (by simpa [r, box, Set.indicator, out] using hx)
      exact ⟨g,(Finset.mem_insert.mp hg).resolve_left (by rintro rfl; contradiction),h⟩
    simpa [r] using add _ _ pr (atom a (u a))

variable (μ : Measure G) [μ.IsHaarMeasure]

private lemma int_box {K : Subgroup G} (hK : Good K)
    {F : G → Module.Dual ℂ W} (hr : ∃ J : Subgroup G, Good J ∧ ∀ g k, k ∈ J → F (g*k) = F g)
    (g : G) (w : W) : Integrable (fun x => F x (box K g w x)) μ := by
  obtain ⟨J,hJ,h⟩ := hr
  have cont : Continuous (fun x => F x w) := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(hJ.1.preimage (continuous_const.mul continuous_id :
      Continuous (fun y : G => x⁻¹ * y))).mem_nhds (by simp)] with y hy
    have e : F y = F x := by simpa using h x (x⁻¹*y) hy
    rw [e]
  have eq : (fun x => F x (box K g w x)) =
      {x | g⁻¹ * x ∈ K}.indicator (fun x => F x w) := by
    funext x
    by_cases hx : g⁻¹ * x ∈ K <;> simp [box, Set.indicator, hx]
  rw [eq]
  have compact : IsCompact {x | g⁻¹ * x ∈ K} := by
    have e : {x | g⁻¹ * x ∈ K} = (fun k => g*k) '' (K : Set G) := by
      ext x
      exact ⟨fun h => ⟨g⁻¹*x,h,by simp⟩,by rintro ⟨k,hk,rfl⟩; simpa using hk⟩
    rw [e]
    exact hK.2.image (continuous_const.mul continuous_id)
  exact (cont.continuousOn.integrableOn_compact compact).integrable_indicator
    compact.measurableSet


private lemma necessary {K : Subgroup G} (hK : Good K)
    (L : Module.Dual ℂ (G → W)) (hL : Submodule.span ℂ (relations H σ) ≤ L.ker)
    (u : G → W) (hu : ∀ g k, k ∈ K → u (g*k) = u g)
    (s : Set G) (hs : IsCompact s) (sub : Function.support u ⊆ s) :
    Integrable (fun x => test K L x (u x)) μ ∧
    (∫ x, test K L x (u x) ∂μ) = μ.real K • L u := by
  have hi := induced_test hK L hL
  refine generate hK (fun a => Integrable (fun x => test K L x (a x)) μ ∧
    (∫ x, test K L x (a x) ∂μ) = μ.real K • L a) ?_ ?_ ?_ u hu s hs sub
  · simp
  · rintro a b ⟨ia,ea⟩ ⟨ib,eb⟩
    simp only [Pi.add_apply, map_add, integral_add ia ib, ea, eb, smul_add]
    exact ⟨ia.add ib,True.intro⟩
  intro g w
  refine ⟨int_box μ hK hi.1 g w, ?_⟩
  rw [← integral_mul_left_eq_self (fun x => test K L x (box K g w x)) g]
  have e : (fun x => test K L (g*x) (box K g w (g*x))) =
      (K : Set G).indicator (fun _ => L (box K g w)) := by
    funext x
    by_cases hx : x ∈ K
    · have eq : test K L (g*x) w = L (box K g w) := by
        change L (box K (g*x) w) = _
        simp only [box, coset_eq hx]
      simp [box, Set.indicator, hx] at eq ⊢
      exact eq
    · simp [box, Set.indicator, hx]
  rw [e, integral_indicator_const _ hK.1.measurableSet]


private lemma sufficient {F : G → Module.Dual ℂ W} (hi : Induced H σ F)
    {u : G → W} (hu : u ∈ Submodule.span ℂ (relations H σ)) :
    Integrable (fun x => F x (u x)) μ ∧ (∫ x, F x (u x) ∂μ) = 0 := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Pi.add_apply, map_add, integral_add ha.1 hb.1, ha.2, hb.2, add_zero]
    exact ⟨ha.1.add hb.1,True.intro⟩
  | smul c a _ ha =>
    simp only [Pi.smul_apply, map_smul, integral_smul, ha.2, smul_zero]
    exact ⟨ha.1.smul c,True.intro⟩
  | mem a ha =>
    obtain ⟨K,hK,g,h,w,rfl⟩ := ha
    have i := int_box μ hK hi.1
    simp only [Pi.sub_apply, map_sub, integral_sub (i _ _) (i _ _)]
    refine ⟨(i _ _).sub (i _ _),sub_eq_zero.mpr ?_⟩
    rw [← integral_mul_left_eq_self
      (fun x => F x (box K (h.val*g) (σ h w) x)) h.val]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : g⁻¹*x ∈ K <;> simp [box, Set.indicator, hx, hi.2]

theorem OMA.solution : type_of% @OMA.S_mo_497497_c2.main := by
  intro G _ _ _ _ _ _ _ basis μ _ _ H _ ν _ _ W _ _ σ _ f v hf hc _
  constructor
  · intro vanish
    by_contra hn
    obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨K,hK,hfK⟩ := level hf hc basis
    have eq := (necessary μ hK L hL (fun x => f x • v)
      (by intro g k hk; rw [hfK g k hk]) (tsupport f) hc
      (by
        intro x hx
        apply subset_tsupport
        intro hz
        exact hx (by simp [hz]))).2
    simp only [map_smul, smul_eq_mul, vanish _ (induced_test hK L hL)] at eq
    have pos : 0 < μ.real K := ENNReal.toReal_pos
      (hK.1.measure_pos μ ⟨1,K.one_mem⟩).ne' hK.2.measure_lt_top.ne
    exact (smul_ne_zero pos.ne' ne) eq.symm
  · intro hu F hi
    simpa only [map_smul, smul_eq_mul] using (sufficient μ hi hu).2

