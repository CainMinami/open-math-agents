import OMAStatements.S_mo_489023_c2

open scoped Manifold Topology
open Filter

namespace OMA.S_mo_489023_c2

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {D : X →₀ ℤ} {f h : X → ℂ}

private lemma center (u : X → ℂ) (x : X) :
    localRep u x (chartAt ℂ x x) = u x := by
  simp only [localRep, Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

private lemma regular (hf : HasDivisor D f) (x : X) : D x = 0 ↔ f x ≠ 0 := by
  rw [← center f x, ← (hf x).1.meromorphicOrderAt_eq_zero_iff, (hf x).2]
  simp

private lemma nearby (hf : HasDivisor D f) (x : X) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ x x), localRep f x z ≠ 0 := by
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf x).1.meromorphicAt).mp
  rw [(hf x).2]
  simp

private lemma bounded (hf : HasDivisor D f) : PoleBound D f := by
  intro x
  refine ⟨(hf x).1.meromorphicAt, ?_, ?_, ?_⟩
  · rw [(hf x).2]
    exact WithTop.coe_le_coe.mpr (min_le_left _ _)
  · intro hx
    exact not_ne_iff.mp (mt (regular hf x).mpr hx.ne)
  · intro hx
    apply (hf x).1.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [(hf x).2]
    exact WithTop.coe_le_coe.mpr hx

private lemma bound_zero (D : X →₀ ℤ) : PoleBound D 0 := by
  intro x
  change MeromorphicAt (fun _ : ℂ => (0 : ℂ)) _ ∧
    _ ≤ meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) _ ∧ _ ∧ _
  exact ⟨MeromorphicAt.const 0 _, by simp [meromorphicOrderAt_const], fun _ => rfl,
    fun _ => analyticAt_const⟩

private lemma space_bound (u : poleSpace D) : PoleBound D u.val := by
  refine Submodule.span_induction (p := fun v _ => PoleBound D v) (fun _ hv => hv)
    (bound_zero D) ?_ ?_ u.property
  · intro v w _ _ hv hw x
    obtain ⟨m, o, z, a⟩ := hv x
    obtain ⟨n, p, t, b⟩ := hw x
    exact ⟨m.add n, (le_min o p).trans (meromorphicOrderAt_add m n),
      fun hx => by simp [z hx, t hx], fun hx => (a hx).add (b hx)⟩
  · intro c v _ hv
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact bound_zero D
    intro x
    obtain ⟨m, o, z, a⟩ := hv x
    have ac : AnalyticAt ℂ (fun _ => c) (chartAt ℂ x x) := analyticAt_const
    refine ⟨ac.meromorphicAt.mul m, ?_, fun hx => by simp [z hx], fun hx => ac.mul (a hx)⟩
    exact o.trans_eq (meromorphicOrderAt_mul_of_ne_zero (f := localRep v x) ac hc).symm

private lemma jet_analytic (u : poleSpace D) (i : JetIndex D) :
    AnalyticAt ℂ (localRep u.val i.1.val) (chartAt ℂ i.1.val i.1.val) := by
  apply (space_bound u i.1.val).2.2.2
  have := i.2.isLt
  omega

private def sample (D : X →₀ ℤ) (a : X) :
    poleSpace D →ₗ[ℂ] ℂ × (JetIndex D → ℂ) where
  toFun u := (u.val a, jet D u.val)
  map_add' u v := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact iteratedDeriv_add (n := i.2.val) (jet_analytic u i).contDiffAt
      (jet_analytic v i).contDiffAt
  map_smul' c u := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact iteratedDeriv_const_smul (n := i.2.val) (jet_analytic u i).contDiffAt c

private lemma order_iff {v : ℂ → ℂ} {z : ℂ} (hv : AnalyticAt ℂ v z)
    (d : ℤ) (hd : 0 ≤ d) :
    (d : WithTop ℤ) ≤ meromorphicOrderAt v z ↔
      ∀ i < d.toNat, iteratedDeriv i v z = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hv, hv.meromorphicOrderAt_eq]
  cases analyticOrderAt v z with
  | top => simp
  | coe n =>
    change (d : WithTop ℤ) ≤ (↑(n : ℤ) : WithTop ℤ) ↔ (↑d.toNat : ℕ∞) ≤ ↑n
    norm_cast
    omega

private lemma jet_zero (hf : HasDivisor D f) : jet D f = 0 := by
  funext i
  have hi := i.2.isLt
  have hd : 0 ≤ D i.1.val := by omega
  exact (order_iff ((bounded hf i.1.val).2.2.2 hd) _ hd).mp
    (hf i.1.val).2.ge i.2.val hi

private lemma order_bound (hh : PoleBound D h) (hj : jet D h = 0) (x : X) :
    (D x : WithTop ℤ) ≤ meromorphicOrderAt (localRep h x) (chartAt ℂ x x) := by
  rcases le_or_gt (D x) 0 with hx | hx
  · simpa only [min_eq_left hx] using (hh x).2.1
  apply (order_iff ((hh x).2.2.2 hx.le) _ hx.le).mpr
  intro i hi
  exact congrFun hj ⟨⟨x, Finsupp.mem_support_iff.mpr hx.ne'⟩, i, hi⟩

/- 在每一点取商的解析延拓。非零、非极点处延拓与逐点相除一致。 -/
private def ratio (h f : X → ℂ) (x : X) : ℂ :=
  toMeromorphicNFAt (localRep h x / localRep f x) (chartAt ℂ x x) (chartAt ℂ x x)

private lemma ratio_eq (hf : HasDivisor D f) (hh : PoleBound D h) (x : X)
    (hx : f x ≠ 0) : ratio h f x = h x / f x := by
  have hd := ((regular hf x).mpr hx).ge
  have ha := ((hh x).2.2.2 hd).div ((bounded hf x).2.2.2 hd) (by rwa [center])
  rw [ratio, toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt, Pi.div_apply, center, center]

private lemma ratio_analytic (hf : HasDivisor D f) (hh : PoleBound D h)
    (hj : jet D h = 0) (x : X) :
    AnalyticAt ℂ (localRep (ratio h f) x) (chartAt ℂ x x) := by
  have m := (hh x).1.div (hf x).1.meromorphicAt
  have ha := m.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (by
    rw [meromorphicOrderAt_div (hh x).1 (hf x).1.meromorphicAt, (hf x).2]
    have ho := order_bound hh hj x
    cases he : meromorphicOrderAt (localRep h x) (chartAt ℂ x x) with
    | top => simp
    | coe n =>
      rw [he, WithTop.coe_le_coe] at ho
      exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr ho))
  apply ha.congr
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
  · refine m.eq_nhdsNE_toMeromorphicNFAt.symm.trans ?_
    filter_upwards [nearby hf x] with z hz
    exact (ratio_eq hf hh ((chartAt ℂ x).symm z) hz).symm
  · rw [center]
    rfl

variable [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X]

private lemma proportional (hf : HasDivisor D f) (hh : PoleBound D h) (hj : jet D h = 0) :
    ∃ c : ℂ, ∀ x, h x = c * f x := by
  have hm : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (ratio h f) := by
    intro x
    rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source ℂ x),
      modelWithCornersSelf_coe, Set.range_id, mdifferentiableWithinAt_univ,
      mdifferentiableAt_iff_differentiableAt]
    exact (ratio_analytic hf hh hj x).differentiableAt
  obtain ⟨c, hc⟩ := hm.exists_eq_const_of_compactSpace
  refine ⟨c, fun x => ?_⟩
  by_cases hx : f x ≠ 0
  · exact (div_eq_iff hx).mp ((ratio_eq hf hh x hx).symm.trans (congrFun hc x))
  have hd : D x ≠ 0 := mt (regular hf x).mp hx
  rw [not_ne_iff.mp hx, mul_zero]
  rcases hd.lt_or_gt with hn | hp
  · exact (hh x).2.2.1 hn
  have hz := (order_iff ((hh x).2.2.2 hp.le) _ hp.le).mp (order_bound hh hj x) 0 (by omega)
  simpa only [iteratedDeriv_zero, center] using hz

private lemma sample_ker (hf : HasDivisor D f) {a : X} (ha : D a = 0) :
    LinearMap.ker (sample D a) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have h₀ : u.val a = 0 := congrArg Prod.fst hu
  have h₁ : jet D u.val = 0 := congrArg Prod.snd hu
  obtain ⟨c, hc⟩ := proportional hf (space_bound u) h₁
  have hz := (mul_eq_zero.mp ((hc a).symm.trans h₀)).resolve_right ((regular hf a).mp ha)
  exact Subtype.ext (funext fun x => (hc x).trans (by rw [hz, zero_mul]; rfl))

variable {G : Type} [Group G] [MulAction G X]

/- 对取样映射取线性左逆，任意点的取值都可分解为 a 处的取值和各阶导数的线性组合。 -/
private lemma row_exists (hf : HasDivisor D f) {a : X} (ha : D a = 0) (g : G) :
    ∃ c, RowSystem D a g c := by
  obtain ⟨r, hr⟩ := (sample D a).exists_leftInverse_of_injective (sample_ker hf ha)
  let ev : poleSpace D →ₗ[ℂ] ℂ :=
    (LinearMap.proj (g⁻¹ • a)).comp (poleSpace D).subtype
  let L := ev.comp r
  refine ⟨L (1, 0), L.comp (LinearMap.inr ℂ ℂ _), fun u => ?_⟩
  have he : r (sample D a u) = u := LinearMap.congr_fun hr u
  calc
    u.val (g⁻¹ • a) = L (sample D a u) := by
      change ev u = ev (r (sample D a u))
      rw [he]
    _ = L (u.val a • ((1, 0) : ℂ × (JetIndex D → ℂ)) + (0, jet D u.val)) := by
      simp [sample]
    _ = _ := by rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
private lemma row_value (hf : HasDivisor D f) {a : X} {g : G} {c : ℂ}
    (hc : RowSystem D a g c) : f (g⁻¹ • a) = c * f a := by
  obtain ⟨ℓ, hℓ⟩ := hc
  have hu : f ∈ poleSpace D := Submodule.subset_span (bounded hf)
  simpa only [jet_zero hf, map_zero, add_zero] using hℓ ⟨f, hu⟩

variable [ContinuousConstSMul G X]

omit [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
private lemma pullback (hf : HasDivisor D f) (hG : HolomorphicAction (X := X) G)
    (hD : ∀ (g : G) (x : X), D (g • x) = D x) (g : G) :
    HasDivisor D (fun x => f (g • x)) := by
  intro x
  let φ := localRep (fun y => chartAt ℂ (g • x) (g • y)) x
  have hφ : φ (chartAt ℂ x x) = chartAt ℂ (g • x) (g • x) := center _ x
  have hc : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
    (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  have ht : Tendsto (fun z => g • (chartAt ℂ x).symm z) (𝓝 (chartAt ℂ x x)) (𝓝 (g • x)) := by
    simpa only [Pi.smul_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using!
      (hc.const_smul g).tendsto
  have he : localRep (fun y => f (g • y)) x =ᶠ[𝓝 (chartAt ℂ x x)]
      localRep f (g • x) ∘ φ := by
    filter_upwards [ht (chart_source_mem_nhds ℂ (g • x))] with z hz
    exact congrArg f ((chartAt ℂ (g • x)).left_inv hz).symm
  have hm : MeromorphicNFAt (localRep f (g • x)) (φ (chartAt ℂ x x)) := by
    rw [hφ]
    exact (hf _).1
  constructor
  · exact (meromorphicNFAt_congr he).mpr (hm.comp_analyticAt (hG g x).1)
  · rw [meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_comp_of_deriv_ne_zero (g := φ) (hG g x).1 (hG g x).2,
      hφ, (hf _).2, hD]

end
end OMA.S_mo_489023_c2

open OMA.S_mo_489023_c2

theorem OMA.solution : type_of% @OMA.S_mo_489023_c2.main := by
  intro X _ _ _ _ _ _ G _ _ _ _ _ hG D hD hpr
  obtain ⟨f, hf⟩ := hpr
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨z, hz⟩ := (nearby hf x₀).exists
  let a := (chartAt ℂ x₀).symm z
  have ha : D a = 0 := (regular hf a).mpr hz
  have hn : f a ≠ 0 := hz
  refine ⟨FiniteDimensional.of_injective (sample D a)
    (LinearMap.ker_eq_bot.mp (sample_ker hf ha)), ⟨a, ha⟩, ?_⟩
  have hex (g : G) : ∃ c : ℂ, ∀ x : X, f (g⁻¹ • x) = c * f x := by
    have hp := pullback hf hG hD g⁻¹
    exact proportional hf (bounded hp) (jet_zero hp)
  choose χ hχ using hex
  let ρ : G →* ℂ :=
    { toFun := χ
      map_one' := by
        apply mul_right_cancel₀ hn
        rw [← hχ, inv_one, one_smul, one_mul]
      map_mul' := by
        intro g k
        apply mul_right_cancel₀ hn
        rw [← hχ, mul_inv_rev, mul_smul, hχ, hχ]
        ring }
  let δ := ρ.toHomUnits
  have action (g : G) (x : X) : f (g⁻¹ • x) = (δ g : ℂ) * f x := hχ g x
  refine ⟨δ, ?_, ?_⟩
  · intro b hb g c
    have unique (t : ℂ) (ht : RowSystem D b g t) : t = (δ g : ℂ) :=
      mul_right_cancel₀ ((regular hf b).mp hb) ((row_value hf ht).symm.trans (action g b))
    refine ⟨unique c, fun hc => ?_⟩
    obtain ⟨t, ht⟩ := row_exists hf hb g
    rwa [hc, ← unique t ht]
  · intro u hu
    obtain ⟨r, hr⟩ := proportional hf (bounded hu) (jet_zero hu)
    have action' (g : G) (x : X) : u (g⁻¹ • x) = (δ g : ℂ) * u x := by
      rw [hr, action, hr, mul_left_comm]
    refine ⟨action', ?_, ?_⟩
    · intro fixed
      apply MonoidHom.ext
      intro g
      apply Units.ext
      change (δ g : ℂ) = 1
      apply mul_right_cancel₀ ((regular hu a).mp ha)
      rw [← action', fixed, one_mul]
    · intro trivial g x
      simpa [trivial] using action' g⁻¹ x
