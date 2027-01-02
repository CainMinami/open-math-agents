import OMAStatements.S_mo_218590

-- Reduction mo-218590.R1 of A problem of Keisler and Tarski
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_218590_R1

open Filter Topology MeasureTheory Set Function
open scoped ENNReal Cardinal

universe u

-- Background for the stabilization, intersection number and matching arguments
-- G. Plebanek, Remarks on measurable Boolean algebras and sequential cardinals,
-- Fund. Math. 143 (1993), 11-22, esp. Sections 2, 3, 5 and 6.
-- https://matwbn.icm.edu.pl/ksiazki/fm/fm143/fm14312.pdf

-- In the remaining case the positive sets meet four at a time in full size,
-- but their indicators have sparse convex combinations. There are arbitrarily long disjoint
-- rows of bad deletions, every sequence of which has full-sized limsup.
-- Find a family R with four-wise infinite intersection, bounded packing of
-- bad deletions, and a finite subunion in R for every countable cover.
def H1 : Prop :=
  ∀ X : Type, ℵ₀ < #X → #X ≤ 𝔠 →
      (∀ Y : Type, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y}) →
      (∀ c : Cardinal.{0}, ℵ₀ ≤ c → c < #X → ∃ b : Cardinal.{0}, c < b ∧ b < #X) →
      ∀ q : Set X → ℝ, 0 < q univ →
      (∀ s d : Set X, #d < #X → q (s \ d) = q s) →
      (∀ (s : ℕ → Set X) (u : Set X), (∀ x, ∀ᶠ n in atTop, x ∈ s n ↔ x ∈ u) →
        Tendsto (fun n => q (s n)) atTop (𝓝 (q u))) →
      (∀ (Y : Type), #Y < #X → ∀ A : Y → Set X,
        (∀ i s, q (s \ A i) = q s) → ∀ s, q (s \ ⋃ i, A i) = q s) →
      (∀ A : Fin 4 → Set X, (∀ i, 0 < q (A i)) → #X ≤ #(⋂ i, A i)) →
      (∀ s : ℕ → Set X, Pairwise (fun i j => Disjoint (s i) (s j)) →
        ∀ᶠ n in atTop, 0 < q (s n)ᶜ) →
      (∀ δ : ℝ, 0 < δ → ∃ v ∈ convexHull ℝ
        ((fun s : Set X => s.indicator (fun _ => (1 : ℝ))) '' {s | 0 < q s}),
        ∃ d : Finset X, ∀ x ∉ d, v x < δ) →
      ∀ B : (n : ℕ) → Fin (n+1) → Set X,
      (∀ n, Pairwise (fun i j => Disjoint (B n i) (B n j))) →
      (∀ n i, q (B n i)ᶜ ≤ 0) →
      (∀ s : ℕ → Set X, (∀ k, ∃ n i, s k = B n i) →
        #X ≤ #{x | ∃ᶠ k in atTop, x ∈ s k}) →
      ∃ (R : Set (Set X)) (m : ℕ), 0 < m ∧
        (∀ A : Fin 4 → Set X, (∀ i, A i ∈ R) → (⋂ i, A i).Infinite) ∧
        (∀ A : Fin m → Set X, Pairwise (fun i j => Disjoint (A i) (A j)) →
          ∃ i, (A i)ᶜ ∈ R) ∧
        (∀ s : ℕ → Set X, univ ⊆ ⋃ n, s n → ∃ d : Finset ℕ, (⋃ i ∈ d, s i) ∈ R)

-- Each input has three output choices. Every sufficiently small group of
-- inputs should have distinct representatives among their choices.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ K : ℕ, 0 < K ∧
      ∀ (I : Type) [Fintype I], K ≤ Fintype.card I →
        ∃ (p : ℕ) (e : I → Fin 3 → Fin p), n*p < Fintype.card I ∧
          ∀ S : Finset I, S.card * K ≤ Fintype.card I →
            ∃ a : I → Fin 3, Set.InjOn (fun i => e i (a i)) (S : Set I)

variable {X : Type u}

lemma countable_cube [Countable X] {f : (X → Bool) → unitInterval}
    (hf : SeqContinuous f) : Continuous f := by
  exact hf.continuous

-- If finite changes outside every finite guard gave a fixed jump, we could
-- choose the changes with disjoint supports. They would converge back to x.
lemma control_finite {f : (X → Bool) → unitInterval} (hf : SeqContinuous f)
    (x : X → Bool) {r : ℝ} (hr : 0 < r) :
    ∃ d : Finset X, ∀ y : X → Bool, {i | y i ≠ x i}.Finite →
      (∀ i ∈ d, y i = x i) → dist (f y) (f x) < r := by
  classical
  by_contra! h
  choose y hy ha hb using h
  let d : ℕ → Finset X := Nat.rec (motive := fun _ => Finset X) ∅ (fun _ s => s ∪ (hy s).toFinset)
  have hd (n : ℕ) : d (n+1) = d n ∪ (hy (d n)).toFinset := rfl
  have hm : Monotone d := monotone_nat_of_le_succ fun n => by
    rw [hd]
    exact Finset.subset_union_left
  have ht : Tendsto (fun n => y (d n)) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_nhds_of_eventually_eq
    rcases Classical.em (∃ m : ℕ, i ∈ d m) with hi | hi
    · obtain ⟨m, hi⟩ := hi
      exact (eventually_ge_atTop m).mono fun n hn => ha (d n) i (hm hn hi)
    · exact Eventually.of_forall fun n => by
        by_contra hni
        apply hi
        exact ⟨n+1, by rw [hd]; exact Finset.mem_union_right _ ((hy (d n)).mem_toFinset.mpr hni)⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hf ht) r hr).exists
  exact (hb (d n)).not_gt hn

-- Force finitely many switches near each endpoint of a discontinuity.
-- This gives a gap between finite and cofinite sets, uniform in their sizes.
lemma extract_gap {f : (X → Bool) → unitInterval} (hf : SeqContinuous f)
    (hn : ¬ Continuous f)
    (hmin : ∀ (Y : Type u), #Y < #X → ∀ F : (Y → Bool) → unitInterval,
      SeqContinuous F → Continuous F) :
    ∃ (g : Set X → ℝ) (r : ℝ), 0 < r ∧ 2*r ≤ g univ ∧
      (∀ s : Set X, s.Finite → g s < r) ∧
      (∀ s : Set X, s.Finite → 2*r < g sᶜ) ∧
      (∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
        Continuous (fun v : Y → Bool => g {i | v (π i) = true})) ∧
      ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t)) := by
  classical
  rw [continuous_iff_continuousAt] at hn
  obtain ⟨x, hx⟩ := not_forall.mp hn
  rw [ContinuousAt, Metric.tendsto_nhds] at hx
  push Not at hx
  obtain ⟨ε, hε, hbad⟩ := hx
  have hr : 0 < ε/4 := by positivity
  obtain ⟨d, hd⟩ := control_finite hf x hr
  have ha : ∀ᶠ y in 𝓝 x, ∀ i ∈ d, y i = x i := by
    apply (eventually_all_finset d).mpr
    intro i _
    have hi : ∀ᶠ b in 𝓝 (x i), b = x i := by simp [nhds_discrete]
    exact ((continuous_apply i).tendsto x).eventually hi
  obtain ⟨y, hy, hy'⟩ := (ha.and_frequently hbad).exists
  obtain ⟨b, hb⟩ := control_finite hf y hr
  let v (s : Set X) := (s ∪ (b : Set X)).piecewise y x
  refine ⟨fun s => dist (f (v s)) (f x), ε/4, hr, ?_, ?_, ?_, ?_, ?_⟩
  · have : ε ≤ dist (f y) (f x) := hy'
    have hv : v univ = y := by funext i; simp [v]
    simp only [hv]
    linarith
  · intro s hs
    apply hd
    · exact (hs.union b.finite_toSet).subset fun i hi => by
        by_contra him
        exact hi (by simp [v, him])
    · intro i hi
      simp [v, Set.piecewise, hy i hi]
  · intro s hs
    have ha' : dist (f (v sᶜ)) (f y) < ε/4 := by
      apply hb
      · apply hs.subset
        intro i hi
        by_contra hm
        exact hi (by simp [v, hm])
      · intro i hi
        simp [v, hi]
    have : ε ≤ dist (f y) (f x) := hy'
    linarith [dist_triangle_left (f y) (f x) (f (v sᶜ))]
  · intro Y hY π
    let w (a : Y → Bool) := v {i | a (π i) = true}
    have hw : Continuous w := by
      apply continuous_pi
      intro i
      have hc : Continuous (fun c : Bool => if c = true ∨ i ∈ (b : Set X) then y i else x i) :=
        continuous_of_discreteTopology
      have hz : Continuous (fun a : Y → Bool => a (π i)) := continuous_apply _
      convert hc.comp hz using 1
      funext z
      by_cases he : z (π i) = true <;> by_cases he' : i ∈ b <;> simp [w, v, he, he']
    have hfw : Continuous (f ∘ w) := hmin Y hY _ (fun _ _ h => hf (hw.seqContinuous h))
    exact hfw.dist continuous_const
  · intro s t ht
    have hv : Tendsto (fun n => v (s n)) atTop (𝓝 (v t)) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [ht i] with n hn
      simp [v, Set.piecewise, hn]
    exact (hf hv).dist tendsto_const_nhds

-- Countable covers have a positive lower cost. Splitting each covering
-- set into two pieces gives Caratheodory measurability of every subset.
lemma extend_content (m : Set X → ℝ≥0∞) (h0 : m ∅ = 0)
    (h1 : ∀ i : X, m {i} = 0) (h2 : m univ ≠ ∞)
    (hsplit : ∀ t s, m (t ∩ s) + m (t \ s) ≤ m t)
    (hc : ∃ b : ℝ≥0∞, 0 < b ∧ ∀ t : ℕ → Set X, univ ⊆ ⋃ n, t n → b ≤ ∑' n, m (t n)) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  let _ : MeasurableSpace X := ⊤
  let p := OuterMeasure.ofFunction m h0
  have hp : (⊤ : MeasurableSpace X) ≤ p.caratheodory := by
    intro s _
    exact OuterMeasure.ofFunction_caratheodory fun t => hsplit t s
  let μ := p.toMeasure hp
  have hμ (s : Set X) : μ s = p s := toMeasure_apply p hp (show MeasurableSet s from trivial)
  have hfin : μ univ ≠ ∞ := by
    rw [hμ]
    exact ne_top_of_le_ne_top h2 (OuterMeasure.ofFunction_le _)
  have hpos : μ univ ≠ 0 := by
    obtain ⟨b, hb, ht⟩ := hc
    rw [hμ, show p = OuterMeasure.ofFunction m h0 from rfl, OuterMeasure.ofFunction_apply]
    exact (hb.trans_le (le_iInf fun t => le_iInf (ht t))).ne'
  refine ⟨(μ univ)⁻¹ • μ, ?_, fun i => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]
  · have hz : μ {i} = 0 := by
      rw [hμ]
      exact le_antisymm ((OuterMeasure.ofFunction_le _).trans_eq (h1 i)) bot_le
    rw [Measure.smul_apply, hz, smul_zero]

lemma cover_of_content (P : Set (Set X)) (m : Set X → ℝ) {b : ℝ}
    (hb : 0 < b) (hP : ∀ s ∈ P, b ≤ m s)
    (hp : ∀ s, 0 ≤ m s) (h1 : ∀ i, m {i} = 0)
    (ha : ∀ s t, Disjoint s t → m (s ∪ t) = m s + m t)
    (hc : ∀ t : ℕ → Set X, univ ⊆ ⋃ n, t n →
      ∃ d : Finset ℕ, (⋃ i ∈ d, t i) ∈ P) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  have h0 : m ∅ = 0 := by
    have a := ha ∅ ∅ (by simp)
    rw [union_self] at a
    linarith
  have hsplit (s t : Set X) : m (s ∩ t) + m (s \ t) = m s := by
    rw [← ha _ _ (by exact Set.disjoint_left.mpr fun i h hi => hi.2 h.2),
      inter_union_sdiff]
  have hle (s t : Set X) : m (s ∪ t) ≤ m s + m t := by
    have h := ha (s \ t) t (by exact Set.disjoint_left.mpr fun i hi ht => hi.2 ht)
    rw [sdiff_union_self] at h
    linarith [hsplit s t, hp (s ∩ t)]
  refine extend_content (fun s => ENNReal.ofReal (m s)) (by simp [h0])
    (fun i => by simp [h1]) ENNReal.ofReal_ne_top (fun t s => ?_)
    ⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr hb, ?_⟩
  · rw [← ENNReal.ofReal_add (hp _) (hp _), hsplit]
  · intro t ht
    obtain ⟨d, hd⟩ := hc t ht
    have h (e : Finset ℕ) : ENNReal.ofReal (m (⋃ i ∈ e, t i)) ≤
        ∑ i ∈ e, ENNReal.ofReal (m (t i)) := by
      induction e using Finset.induction_on with
      | empty => simp [h0]
      | @insert a e he ih =>
        rw [Finset.sum_insert he, Finset.set_biUnion_insert]
        refine (ENNReal.ofReal_le_ofReal (hle _ _)).trans ?_
        rw [ENNReal.ofReal_add (hp _) (hp _)]
        exact add_le_add le_rfl ih
    exact (ENNReal.ofReal_le_ofReal (hP _ hd)).trans ((h d).trans (ENNReal.sum_le_tsum d))

-- A version of the Kelley intersection argument. Separate the hull from
-- functions bounded strictly below δ outside a finite set. The freedom on
-- finite sets makes the separating functional vanish on singletons.
lemma separate_large [TopologicalSpace X] [DiscreteTopology X]
    (P : Set (Set X)) (δ : ℝ) (hδ : 0 < δ)
    (hl : ∀ v ∈ convexHull ℝ ((fun s : Set X => s.indicator (fun _ => (1 : ℝ))) '' P),
      ∀ d : Finset X, ∃ x ∉ d, δ ≤ v x) :
    ∃ (m : Set X → ℝ) (b : ℝ), 0 < b ∧ (∀ s ∈ P, b ≤ m s) ∧ (∀ s, 0 ≤ m s) ∧
      (∀ i, m {i} = 0) ∧ (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) := by
  classical
  let L : BoundedContinuousFunction X ℝ →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f => ⇑f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let ind (s : Set X) : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨s.indicator (fun _ => (1 : ℝ)), continuous_of_discreteTopology⟩ 1 (by
        intro x y
        change dist (s.indicator (fun _ => (1 : ℝ)) x)
          (s.indicator (fun _ => (1 : ℝ)) y) ≤ 1
        rw [Real.dist_eq]
        simp only [Set.indicator]
        split_ifs <;> norm_num)
  have he (s : Set X) : L (ind s) = s.indicator (fun _ => (1 : ℝ)) := rfl
  let U : Set (BoundedContinuousFunction X ℝ) :=
    {v | ∃ c : ℝ, c < δ ∧ ∀ᶠ x in cofinite, v x ≤ c}
  have hopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro v ⟨c, hc, hv⟩
    refine ⟨(δ-c)/2, by linarith, ?_⟩
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    refine ⟨c+(δ-c)/2, by linarith, ?_⟩
    filter_upwards [hv] with x hx
    have hk := ((w-v).norm_coe_le_norm x).trans hw.le
    change ‖w x - v x‖ ≤ _ at hk
    rw [Real.norm_eq_abs] at hk
    linarith [le_abs_self (w x - v x)]
  have hconv : Convex ℝ U := by
    rintro v ⟨c, hc, hv⟩ w ⟨e, he', hw⟩ a b ha hb hab
    refine ⟨max c e, max_lt hc he', ?_⟩
    filter_upwards [hv, hw] with i hi hj
    change a * v i + b * w i ≤ max c e
    calc
      _ ≤ a * max c e + b * max c e :=
        add_le_add (mul_le_mul_of_nonneg_left (hi.trans (le_max_left _ _)) ha)
          (mul_le_mul_of_nonneg_left (hj.trans (le_max_right _ _)) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  let T := convexHull ℝ ((fun s : Set X => s.indicator (fun _ => (1 : ℝ))) '' P)
  have hd : Disjoint U (L ⁻¹' T) := by
    rw [Set.disjoint_left]
    rintro v ⟨c, hc, hv⟩ ht
    have hfin := eventually_cofinite.mp hv
    obtain ⟨x, hx, hvx⟩ := hl (L v) ht hfin.toFinset
    have heq : v x ≤ c := by
      by_contra hn
      exact hx (hfin.mem_toFinset.mpr hn)
    exact (not_lt.mpr hvx) (heq.trans_lt hc)
  obtain ⟨φ, b, hφ, hb⟩ := geometric_hahn_banach_open hconv hopen
    ((convex_convexHull ℝ _).linear_preimage L) hd
  have hpos : 0 < b := by
    have hh := hφ 0 ⟨0, hδ, Eventually.of_forall fun _ => le_rfl⟩
    rwa [map_zero] at hh
  have hneg (v : BoundedContinuousFunction X ℝ) (hv : ∀ᶠ i in cofinite, v i ≤ 0) :
      φ v ≤ 0 := by
    by_contra! h
    have hmul := hφ ((b / φ v) • v) (by
      refine ⟨0, hδ, ?_⟩
      filter_upwards [hv] with i hi
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpos.le h.le) hi)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ b h.ne'] at hmul
    exact lt_irrefl _ hmul
  have hm (s : Set X) : 0 ≤ φ (ind s) := by
    have h := hneg (-ind s) (Eventually.of_forall fun i => by
      change -s.indicator (fun _ => (1 : ℝ)) i ≤ 0
      exact neg_nonpos.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) i))
    rwa [map_neg, neg_nonpos] at h
  refine ⟨fun s => φ (ind s), b, hpos, ?_, hm, ?_, ?_⟩
  · intro s hs
    apply hb
    show L (ind s) ∈ T
    rw [he]
    exact subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  · intro i
    apply le_antisymm _ (hm _)
    apply hneg
    apply eventually_cofinite.mpr
    apply (Set.finite_singleton i).subset
    intro j hj
    by_contra hj'
    apply hj
    change ({i} : Set X).indicator (fun _ => (1 : ℝ)) j ≤ 0
    rw [Set.indicator_of_notMem hj']
  · intro s t hst
    have eq : ind (s ∪ t) = ind s + ind t := by
      ext i
      exact congrFun (Set.indicator_union_of_disjoint hst (fun _ => (1 : ℝ))) i
    exact (congrArg φ eq).trans (map_add φ _ _)

lemma measure_of_overlap (P : Set (Set X)) (δ : ℝ) (hδ : 0 < δ)
    (hl : ∀ v ∈ convexHull ℝ ((fun s : Set X => s.indicator (fun _ => (1 : ℝ))) '' P),
      ∀ d : Finset X, ∃ x ∉ d, δ ≤ v x)
    (hc : ∀ t : ℕ → Set X, univ ⊆ ⋃ n, t n →
      ∃ d : Finset ℕ, (⋃ i ∈ d, t i) ∈ P) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨m, b, hb, hP, hp, h1, ha⟩ := separate_large P δ hδ hl
  exact cover_of_content P m hb hP hp h1 ha hc

lemma covers_of_gap (g : Set X → ℝ) (r : ℝ) (hr : 0 < r)
    (hu : 2*r ≤ g univ)
    (hg : ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t))) :
    ∀ t : ℕ → Set X, univ ⊆ ⋃ n, t n →
      ∃ d : Finset ℕ, (⋃ i ∈ d, t i) ∈ {s | 3*r/2 < g s} := by
  intro t ht
  have h := hg (fun n => ⋃ i ∈ Finset.range n, t i) univ (by
    intro i
    obtain ⟨m, hm⟩ := mem_iUnion.mp (ht (mem_univ i))
    filter_upwards [eventually_gt_atTop m] with n hn
    exact iff_of_true (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hn, hm⟩) (mem_univ _))
  obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds (show 3*r/2 < g univ by linarith))).exists
  exact ⟨Finset.range n, hn⟩

lemma finite_test {Y : Type u} (G : (Y → Bool) → ℝ) (hG : Continuous G)
    {r : ℝ} (hr : 0 < r) :
    ∃ d : Finset Y, ∀ v w : Y → Bool, 3*r/2 < G v → G w ≤ r →
      ∃ i ∈ d, v i ≠ w i := by
  let T := {p : (Y → Bool) × (Y → Bool) | 3*r/2 ≤ G p.1 ∧ G p.2 ≤ r}
  have hc : IsCompact T := IsClosed.isCompact
    ((isClosed_le continuous_const (hG.comp continuous_fst)).inter
      (isClosed_le (hG.comp continuous_snd) continuous_const))
  let U (i : Y) := {p : (Y → Bool) × (Y → Bool) | p.1 i ≠ p.2 i}
  have ho (i) : IsOpen (U i) :=
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  have ht : T ⊆ ⋃ i, U i := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    apply mem_iUnion.mpr
    show ∃ i, v i ≠ w i
    by_contra! he
    have : v = w := funext he
    change 3*r/2 ≤ G v at hv
    change G w ≤ r at hw
    rw [this] at hv
    linarith
  obtain ⟨d, hd⟩ := hc.elim_finite_subcover U ho ht
  refine ⟨d, fun v w hv hw => ?_⟩
  obtain ⟨i, hi, hh⟩ := mem_iUnion₂.mp (hd (show (v, w) ∈ T from ⟨hv.le, hw⟩))
  exact ⟨i, hi, hh⟩

-- Record membership in the countable family and isolate all exceptional
-- points by singletons. There are at most continuum many membership types.
-- Compactness on this smaller cube now gives a finite set of types to test.
lemma hit_countable {g : Set X → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ s : Set X, s.Finite → g s < r)
    (hG : ∀ (Y : Type u), #Y ≤ 𝔠 → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    (K : Set (Set X)) (hk : K.Countable) (h : ∀ s ∈ K, 3*r/2 < g s)
    (E : Set X) (hE : E.Countable) :
    ∃ d : Finset X, (∀ i ∈ d, i ∉ E) ∧ ∀ s ∈ K, ∃ i ∈ d, i ∈ s := by
  classical
  let A := K ∪ (fun i : X => ({i} : Set X)) '' E
  have hA : A.Countable := hk.union (hE.image _)
  let π (i : X) : Set A := {s | i ∈ s.val}
  have hc : #(Set A) ≤ 𝔠 := by
    have : Countable A := hA.to_subtype
    rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0 (α := A))
  obtain ⟨b, hb⟩ := finite_test _ (hG (Set A) hc π) hr
  let J := b.filter (fun a => ∃ i, i ∉ E ∧ π i = a)
  have hJ : ∀ a : ↥J, ∃ i, i ∉ E ∧ π i = a.val :=
    fun a => (Finset.mem_filter.mp a.property).2
  choose z hz hπ using hJ
  let d := Finset.univ.image z
  refine ⟨d, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact hz a
  · intro s hsk
    let S : A := ⟨s, Or.inl hsk⟩
    let v (a : Set A) : Bool := decide (S ∈ a)
    have hv (i : X) : v (π i) = true ↔ i ∈ s := by simp [v, π, S]
    let w (a : Set A) : Bool := if a ∈ b ∧ a ∉ J then v a else false
    have hw : {i | w (π i) = true}.Finite := by
      let T := {i | w (π i) = true}
      have he (i : X) (h : i ∈ T) : π i ∈ b ∧ i ∈ E := by
        have hbi : π i ∈ b ∧ π i ∉ J := by
          by_contra hn
          have : w (π i) = true := h
          simp [w, hn] at this
        refine ⟨hbi.1, ?_⟩
        by_contra hne
        exact hbi.2 (Finset.mem_filter.mpr ⟨hbi.1, i, hne, rfl⟩)
      apply Set.Finite.of_injOn (f := π) (t := (b : Set (Set A)))
        (fun i hi => (he i hi).1) _ b.finite_toSet
      intro i hi j _ hij
      let q : A := ⟨{i}, Or.inr ⟨i, (he i hi).2, rfl⟩⟩
      have hqi : q ∈ π i := Set.mem_singleton i
      rw [hij] at hqi
      exact (show j = i from hqi).symm
    have hv' : 3*r/2 < g {i | v (π i) = true} := by
      rw [show {i | v (π i) = true} = s from Set.ext hv]
      exact h _ hsk
    obtain ⟨a, ha, haw⟩ := hb v w hv' (hs _ hw).le
    have haj : a ∈ J := by
      by_contra hn
      exact haw (by simp [w, ha, hn])
    let a' : ↥J := ⟨a, haj⟩
    refine ⟨z a', Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩, (hv _).mp ?_⟩
    rw [hπ a']
    change v a = true
    simpa [w, haj] using haw

-- A sequence of mixtures with vanishing upper bounds would only use
-- countably many sets. Sum over a common finite transversal to contradict it.
lemma overlap_of_hit (P : Set (Set X))
    (hh : ∀ K : Set (Set X), K.Countable → K ⊆ P → ∀ E : Set X, E.Countable →
      ∃ d : Finset X, (∀ i ∈ d, i ∉ E) ∧ ∀ s ∈ K, ∃ i ∈ d, i ∈ s) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ v ∈ convexHull ℝ ((fun s : Set X => s.indicator (fun _ => (1 : ℝ))) '' P),
      ∀ d : Finset X, ∃ x ∉ d, δ ≤ v x := by
  classical
  let f := fun s : Set X => s.indicator (fun _ => (1 : ℝ))
  by_contra! hn
  have he (n : ℕ) := hn (1/((n:ℝ)+1)) (by positivity)
  choose v hv e he' using he
  have hf (n : ℕ) : ∃ k : Set (Set X), k.Countable ∧ k ⊆ P ∧
      v n ∈ convexHull ℝ (f '' k) := by
    obtain ⟨ι, inst, w, z, hw, hw', hz, hz'⟩ :=
      mem_convexHull_iff_exists_fintype.mp (hv n)
    change ∀ i, z i ∈ f '' P at hz
    choose s hs heq using hz
    refine ⟨range s, countable_range _, range_subset_iff.mpr hs, ?_⟩
    exact mem_convexHull_iff_exists_fintype.mpr
      ⟨ι, inst, w, z, hw, hw', fun i => ⟨s i, mem_range_self i, heq i⟩, hz'⟩
  choose k hkc hkp hkv using hf
  obtain ⟨d, hd, hdk⟩ := hh (⋃ n, k n) (countable_iUnion hkc) (iUnion_subset hkp)
    (⋃ n, (e n : Set X)) (countable_iUnion fun n => (e n).countable_toSet)
  let B := {u : X → ℝ | 1 ≤ ∑ i ∈ d, u i}
  have hc : Convex ℝ B := by
    intro u hu w hw a b ha hb hab
    change 1 ≤ ∑ i ∈ d, (a * u i + b * w i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hx := add_le_add (mul_le_mul_of_nonneg_left (show 1 ≤ ∑ i ∈ d, u i from hu) ha)
      (mul_le_mul_of_nonneg_left (show 1 ≤ ∑ i ∈ d, w i from hw) hb)
    simpa [hab] using hx
  have hvb (n) : v n ∈ B := by
    apply convexHull_min _ hc (hkv n)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨i, hi, his⟩ := hdk s (mem_iUnion.mpr ⟨n, hs⟩)
    show 1 ≤ ∑ i ∈ d, f s i
    have hle : f s i ≤ ∑ j ∈ d, f s j :=
      Finset.single_le_sum (f := f s) (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) j) hi
    simpa [f, his] using hle
  let n := d.card
  have hlt : ∑ i ∈ d, v n i ≤ ∑ _i ∈ d, (1 / ((n:ℝ)+1)) := by
    apply Finset.sum_le_sum
    exact fun i hi => (he' n i (fun h => hd i hi (mem_iUnion.mpr ⟨n, h⟩))).le
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hlt
  have ht : (d.card : ℝ) / ((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by
    dsimp [n]; linarith)
  exact (not_lt.mpr (show 1 ≤ ∑ i ∈ d, v n i from hvb n)) (hlt.trans_lt ht)

-- This branch uses neither additional hypothesis.
lemma above_continuum {g : Set X → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : 2*r ≤ g univ) (hs : ∀ s : Set X, s.Finite → g s < r)
    (hc : ∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    (hg : ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t)))
    (hx : 𝔠 < #X) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  obtain ⟨δ, hδ, hl⟩ := overlap_of_hit {s | 3*r/2 < g s}
    (fun K hK hK' => hit_countable hr hs
      (fun Y hY => hc Y (hY.trans_lt hx)) K hK (fun _ hi => hK' hi))
  exact measure_of_overlap _ δ hδ hl (covers_of_gap g r hr hu hg)

lemma minimality {κ : Cardinal.{u}}
    (hk : ∀ c : Cardinal.{u}, (∃ f : (c.out → Bool) → unitInterval,
      SeqContinuous f ∧ ¬ Continuous f) → κ ≤ c)
    (Y : Type u) (hY : #Y < #κ.out) (F : (Y → Bool) → unitInterval)
    (hf : SeqContinuous F) : Continuous F := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_out (#Y))
  let a (z : (#Y).out → Bool) := z ∘ e.symm
  let b (w : Y → Bool) := w ∘ e
  have ha : Continuous a := continuous_pi fun i => continuous_apply (e.symm i)
  have hb : Continuous b := continuous_pi fun i => continuous_apply (e i)
  have hF : Continuous (F ∘ a) := by
    by_contra hn
    rw [Cardinal.mk_out] at hY
    exact hY.not_ge (hk (#Y) ⟨F ∘ a, fun _ _ h => hf (ha.seqContinuous h), hn⟩)
  have he : (F ∘ a) ∘ b = F := by
    ext z
    simp [a, b, Function.comp_def]
  exact he ▸ hF.comp hb

lemma approx_cells {g : Set X → ℝ}
    (hc : ∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    {Y : Type u} (hY : #Y < #X) (π : X → Y) (s : Set Y) :
    Tendsto (fun d : Finset Y => g {i | π i ∈ s ∧ π i ∈ d}) atTop (𝓝 (g (π ⁻¹' s))) := by
  classical
  let v (d : Finset Y) (j : Y) := decide (j ∈ s ∧ j ∈ d)
  let w (j : Y) := decide (j ∈ s)
  have ht : Tendsto v atTop (𝓝 w) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop ({j} : Finset Y)] with d hd
    have hj : j ∈ d := hd (Finset.mem_singleton_self _)
    simp [v, hj, w]
  simpa [v, w, Function.comp_def, Set.preimage] using ((hc Y hY π).tendsto w).comp ht

lemma all_small {g : Set X → ℝ} {r : ℝ} (hX : ℵ₀ < #X)
    (hs : ∀ s : Set X, s.Finite → g s < r)
    (hc : ∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    (s : Set X) (hsx : #s < #X) : g s ≤ r := by
  classical
  let π (i : X) : Option s := if h : i ∈ s then some ⟨i, h⟩ else none
  have hy : #(Option s) < #X := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt hX.le hsx (lt_trans (by simp) hX)
  let t := {a : Option s | a ≠ none}
  have he : π ⁻¹' t = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [π, t, hi]
  have hf := approx_cells hc hy π t
  rw [he] at hf
  apply le_of_tendsto hf
  apply Eventually.of_forall
  intro d
  apply le_of_lt
  apply hs
  apply Set.Finite.of_injOn (f := π) (t := (d : Set (Option s)))
    (fun i hi => hi.2) _ d.finite_toSet
  intro i hi j hj hij
  have hi' : i ∈ s := he ▸ (show i ∈ π ⁻¹' t from hi.1)
  have hj' : j ∈ s := he ▸ (show j ∈ π ⁻¹' t from hj.1)
  simpa [π, hi', hj'] using hij

-- Small sets cannot cover X in fewer than its cardinality many pieces.
lemma large_fiber {g : Set X → ℝ} {r : ℝ} (hX : ℵ₀ < #X)
    (hr : 0 < r) (hu : 2*r ≤ g univ) (hs : ∀ s : Set X, #s < #X → g s ≤ r)
    (hc : ∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    (Y : Type u) (hY : #Y < #X) (π : X → Y) :
    ∃ y, #X ≤ #{i | π i = y} := by
  classical
  by_contra! hn
  have hlim := approx_cells hc hY π univ
  simp only [mem_univ, true_and, preimage_univ] at hlim
  obtain ⟨d, hd⟩ := (hlim.eventually (lt_mem_nhds (show r < g univ by linarith))).exists
  apply (not_le.mpr hd)
  apply hs
  clear hd
  induction d using Finset.induction_on with
  | empty => simp; exact Cardinal.aleph0_pos.trans hX
  | insert a d _ ih =>
    have eq : {i | π i ∈ insert a d} = {i | π i = a} ∪ {i | π i ∈ d} := by ext; simp
    rw [eq]
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hX.le (hn _) ih)

lemma unions_small
    (hp : ∀ Y : Type u, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (Y : Type u) (hY : #Y < #X) (s : Y → Set X) (h : ∀ i, #(s i) < #X) :
    #(⋃ i, s i) < #X := by
  classical
  by_contra! hn
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hn
  have he (i : X) : ∃ j, (e i).val ∈ s j := mem_iUnion.mp (e i).property
  choose π hπ using he
  obtain ⟨y, hy⟩ := hp Y hY π
  let f : {i | π i = y} → s y := fun i =>
    ⟨(e i).val, by
      have hx := hπ i.val
      rw [show π i.val = y from i.property] at hx
      exact hx⟩
  have hf : Injective f := fun i j hij =>
    Subtype.ext (e.injective (Subtype.ext (congrArg (fun a : s y => a.val) hij)))
  exact (h y).not_ge (hy.trans (Cardinal.mk_le_of_injective hf))

-- Ulam matrix argument. Code the predecessors of each point injectively.
-- Many columns must use the same finite list of codes. On an increasing
-- sequence of those columns only a small initial segment can persist.
lemma no_predecessor {g : Set X → ℝ} {r : ℝ} (hX : ℵ₀ < #X)
    (hr : 0 < r) (hu : 2*r ≤ g univ) (hs : ∀ s : Set X, #s < #X → g s ≤ r)
    (hc : ∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    (hg : ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t)))
    (hp : ∀ Y : Type u, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (c : Cardinal.{u}) (hcω : ℵ₀ ≤ c) (hcx : c < #X) :
    ∃ b : Cardinal.{u}, c < b ∧ b < #X := by
  classical
  by_contra! hn
  obtain ⟨lo, wf, ht⟩ := Cardinal.exists_ord_eq_type_lt X
  have he (x : X) : Nonempty (↥(Iio x) ↪ c.out) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    exact le_of_not_gt fun h => (Cardinal.mk_Iio_lt x ht).not_ge (hn _ h)
  let e (x : X) := Classical.choice (he x)
  let Y := Option c.out
  have hy : #Y = c := by
    dsimp [Y]
    rw [Cardinal.mk_option, Cardinal.mk_out, Cardinal.add_one_eq hcω]
  have : Infinite Y := Cardinal.aleph0_le_mk_iff.mp (hy.symm ▸ hcω)
  let π (i x : X) : Y := if h : i < x then some (e x ⟨i, h⟩) else none
  have ha (i : X) : ∃ d : Finset Y, 3*r/2 < g {x | π i x ∈ d} := by
    have hm := approx_cells hc (hy.trans_lt hcx) (π i) univ
    simp only [mem_univ, true_and, preimage_univ] at hm
    exact (hm.eventually (lt_mem_nhds (show 3*r/2 < g univ by linarith))).exists
  choose d hd using ha
  obtain ⟨D, hD⟩ := hp (Finset Y) (by rw [Cardinal.mk_finset_of_infinite, hy]; exact hcx) d
  have ha' (i : X) : ∃ j, d j = D ∧ i < j := by
    by_contra! hh
    have hm : {i | d i = D} ⊆ Iic i := fun j hj => hh j hj
    exact (Cardinal.mk_Iic_lt i ht hX.le).not_ge (hD.trans (Cardinal.mk_le_mk_of_subset hm))
  choose f hf hf' using ha'
  have : Nonempty X := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans hX).ne'
  let a : ℕ → X := Nat.rec (motive := fun _ => X) (f (Classical.choice this)) (fun _ x => f x)
  have ham : StrictMono a := strictMono_nat_of_lt_succ fun n => hf' (a n)
  have had (n : ℕ) : d (a n) = D := by cases n <;> apply hf
  let t := ⋃ n, Iic (a n)
  have hts : #t < #X := by
    let s (n : ULift.{u} ℕ) := Iic (a n.down)
    have heq : t = ⋃ n, s n := by
      ext i
      simp [s, t]
    rw [heq]
    exact unions_small hp _ (by simpa using hX) s fun n => Cardinal.mk_Iic_lt _ ht hX.le
  let z (n : ℕ) := {x | π (a n) x ∈ D}
  have hz := hg z {x | x ∈ t ∧ (none : Y) ∈ D} (by
    intro x
    by_cases hx : x ∈ t
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      filter_upwards [eventually_ge_atTop m] with n hn
      have hle : x ≤ a n := le_trans hm (ham.monotone hn)
      simp [z, π, not_lt_of_ge hle, hx]
    · have hall (n : ℕ) : a n < x := lt_of_not_ge fun hle =>
        hx (mem_iUnion.mpr ⟨n, hle⟩)
      have hinj : Injective (fun n => π (a n) x) := by
        intro m n h
        change (π (a m) x : Option c.out) = π (a n) x at h
        simp only [π, dif_pos (hall _)] at h
        have hh : (⟨a m, hall m⟩ : ↥(Iio x)) = ⟨a n, hall n⟩ :=
          (e x).injective (Option.some.inj h)
        exact ham.injective (congrArg (fun j : ↥(Iio x) => j.val) hh)
      have hfin := D.finite_toSet.preimage hinj.injOn
      obtain ⟨N, hN⟩ := hfin.bddAbove
      filter_upwards [eventually_gt_atTop N] with n hn
      exact iff_of_false (fun h => hn.not_ge (hN h)) (fun h => hx h.1))
  have hl : 3*r/2 ≤ g {x | x ∈ t ∧ (none : Y) ∈ D} :=
    ge_of_tendsto hz (Eventually.of_forall fun n => by
      have hh := hd (a n)
      rw [had] at hh
      exact hh.le)
  have hh := hs {x | x ∈ t ∧ (none : Y) ∈ D}
    ((Cardinal.mk_le_mk_of_subset (fun _ hx => hx.1)).trans_lt hts)
  linarith

lemma union_nat_small
    (hX : ℵ₀ < #X)
    (hp : ∀ Y : Type u, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (s : ℕ → Set X) (h : ∀ i, #(s i) < #X) : #(⋃ i, s i) < #X := by
  let t (n : ULift.{u} ℕ) := s n.down
  have heq : (⋃ i, s i) = ⋃ n, t n := by ext i; simp [t]
  rw [heq]
  exact unions_small hp _ (by simpa using hX) t fun n => h n.down

lemma increases {s : ℕ → Set X} (hm : Monotone s) (i : X) :
    ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ ⋃ n, s n := by
  by_cases h : i ∈ ⋃ n, s n
  · obtain ⟨m, hi⟩ := mem_iUnion.mp h
    exact (eventually_ge_atTop m).mono fun n hn => iff_of_true (hm hn hi) h
  · exact Eventually.of_forall fun n => iff_of_false (fun hi => h (mem_iUnion.mpr ⟨n, hi⟩)) h

-- Compare Plebanek, Lemma 5.3. A failure of stabilization at a fixed
-- scale produces a decreasing sequence with jumps at least that large.
lemma stable_removals {g : Set X → ℝ}
    (hX : ℵ₀ < #X)
    (hp : ∀ Y : Type u, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (hg : ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t)))
    (a : Set X) :
    ∃ d : Set X, #d < #X ∧ ∀ e : Set X, #e < #X → d ⊆ e → g (a \ e) = g (a \ d) := by
  classical
  let S := {d : Set X // #d < #X}
  have ho (r : ℝ) (hr : 0 < r) : ∃ d : S, ∀ e : S, d.val ⊆ e.val →
      dist (g (a \ e.val)) (g (a \ d.val)) < r := by
    by_contra! hn
    choose f hf hf' using hn
    let z : S := ⟨∅, by simp; exact Cardinal.aleph0_pos.trans hX⟩
    let u : ℕ → S := Nat.rec (motive := fun _ => S) z (fun _ x => f x)
    have hm : Monotone (fun n => (u n).val) := monotone_nat_of_le_succ fun n => hf (u n)
    have hlim := hg (fun n => a \ (u n).val) (a \ ⋃ n, (u n).val) (by
      intro i
      filter_upwards [increases hm i] with n hi
      simp only [Set.mem_sdiff, hi])
    have ht := (hlim.comp (tendsto_add_atTop_nat 1)).dist hlim
    rw [dist_self] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact (hf' (u n)).not_gt hn
  have hn (n : ℕ) := ho (1 / ((n:ℝ)+1)) (by positivity)
  choose d hd using hn
  let D := ⋃ n, (d n).val
  have hD := union_nat_small hX hp (fun n => (d n).val) (fun n => (d n).property)
  refine ⟨D, hD, fun e he hde => ?_⟩
  by_contra hne
  have hpos := dist_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / dist (g (a \ e)) (g (a \ D)))
  have hj : 2 / ((n:ℝ)+1) < dist (g (a \ e)) (g (a \ D)) := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  have hsub : (d n).val ⊆ D := subset_iUnion (fun n => (d n).val) n
  have he' : dist (g (a \ e)) (g (a \ (d n).val)) < _ := hd n ⟨e, he⟩ (hsub.trans hde)
  have hD' : dist (g (a \ D)) (g (a \ (d n).val)) < _ := hd n ⟨D, hD⟩ hsub
  rw [show (2 : ℝ) = 1+1 by norm_num, add_div] at hj
  linarith [dist_triangle_right (g (a \ e)) (g (a \ D)) (g (a \ (d n).val))]

-- A single small deletion works simultaneously for a sequence and its limit.
lemma canonical {g : Set X → ℝ}
    (hX : ℵ₀ < #X)
    (hp : ∀ Y : Type u, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (hg : ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t))) :
    ∃ q : Set X → ℝ, (∀ s : Set X, ∃ d : Set X, #d < #X ∧ q s = g (s \ d)) ∧
      (∀ s d : Set X, #d < #X → q (s \ d) = q s) ∧
      ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q t)) := by
  classical
  choose d hd he using stable_removals hX hp hg
  let q (s : Set X) := g (s \ d s)
  have add {s t : Set X} (hs : #s < #X) (ht : #t < #X) : #(↥(s ∪ t)) < #X :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hX.le hs ht)
  refine ⟨q, fun s => ⟨d s, hd s, rfl⟩, ?_, ?_⟩
  · intro s a ha
    let D := d (s \ a) ∪ d s ∪ a
    have hD : #D < #X := add (add (hd _) (hd _)) ha
    have h1 := he (s \ a) D hD (fun i hi => Or.inl (Or.inl hi))
    have h2 := he s D hD (fun i hi => Or.inl (Or.inr hi))
    rw [show (s \ a) \ D = s \ D by
      ext i
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hi => h.2 (Or.inr hi)⟩, h.2⟩⟩] at h1
    exact h1.symm.trans h2
  · intro s t h
    let D := (⋃ n, d (s n)) ∪ d t
    have hD : #D < #X := add (union_nat_small hX hp _ (fun n => hd (s n))) (hd t)
    have eq (n : ℕ) : q (s n) = g (s n \ D) :=
      (he _ D hD ((subset_iUnion (fun n => d (s n)) n).trans subset_union_left)).symm
    have eq' : q t = g (t \ D) := (he _ D hD subset_union_right).symm
    simp only [eq, eq']
    apply hg
    intro i
    filter_upwards [h i] with n hn
    simp only [Set.mem_sdiff, hn]

lemma canonical_gap {g : Set X → ℝ} {r : ℝ}
    (hX : ℵ₀ < #X)
    (hp : ∀ Y : Type u, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (hr : 0 < r)
    (hs : ∀ s : Set X, s.Finite → g s < r)
    (ht : ∀ s : Set X, s.Finite → 2*r < g sᶜ)
    (hc : ∀ (Y : Type u), #Y < #X → ∀ π : X → Y,
      Continuous (fun v : Y → Bool => g {i | v (π i) = true}))
    (hg : ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => g (s n)) atTop (𝓝 (g t))) :
    ∃ q : Set X → ℝ, q ∅ < q univ ∧
      (∀ s d : Set X, #d < #X → q (s \ d) = q s) ∧
      ∀ (s : ℕ → Set X) (t : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ t) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q t)) := by
  obtain ⟨q, hq, he, hh⟩ := canonical hX hp hg
  refine ⟨q, ?_, he, hh⟩
  obtain ⟨d, _, hd⟩ := hq ∅
  obtain ⟨e, hei, heq⟩ := hq univ
  have hcc (Y : Type u) (hy : #Y < #X) (π : X → Y) :
      Continuous (fun v : Y → Bool => -g {i | v (π i) = true}ᶜ) := by
    have hneg : Continuous (fun v : Y → Bool => fun i => !(v i)) := by
      apply continuous_pi
      intro i
      have hn : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
      have ha : Continuous (fun v : Y → Bool => v i) := continuous_apply _
      exact hn.comp ha
    convert ((hc Y hy π).comp hneg).neg using 1
    ext v
    simp [Function.comp_def, compl_ofPred]
  have hv := all_small (g := fun s => -g sᶜ) (r := -(2*r)) hX
    (fun s h => neg_lt_neg (ht s h)) hcc e hei
  rw [hd, heq, empty_sdiff, show (univ : Set X) \ e = eᶜ by ext i; simp]
  linarith [hs ∅ finite_empty]

lemma separating_codes :
    ∃ σ : ℕ → ℕ → Fin 4, ∀ j : Fin 4 → ℕ, Injective j →
      ∃ n, ∀ i, σ (j i) n = i := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Fin 4 → ℕ)
  refine ⟨fun k n => invFun (f n) k, ?_⟩
  intro j hj
  obtain ⟨n, rfl⟩ := hf j
  exact ⟨n, fun i => leftInverse_invFun hj i⟩

-- Keep the values of all finite intersections along a four-branching
-- tree above the same threshold. Four separating paths cannot share a
-- point. Countably many such paths then tend pointwise to the empty set.
lemma four_test {q : Set X → ℝ} {t : ℝ} (h0 : q ∅ < t) (h1 : t < q univ)
    (he : ∀ s d : Set X, #d < #X → q (s \ d) = q s)
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u))) :
    ∃ F : Finset (Set X), (∀ a ∈ F, t < q a) ∧
      ∀ A : Fin 4 → Set X, (∀ i, ∀ a ∈ F, t < q (a ∩ A i)) →
        #X ≤ #(⋂ i, A i) := by
  classical
  by_contra! hf
  let S := {F : Finset (Set X) // ∀ a ∈ F, t < q a}
  have hA (F : S) : ∃ A : Fin 4 → Set X,
      (∀ i, ∀ a ∈ F.val, t < q (a ∩ A i)) ∧ ∀ x, ¬ ∀ i, x ∈ A i := by
    obtain ⟨A, ha, hb⟩ := hf F.val F.property
    let e := ⋂ i, A i
    refine ⟨fun i => A i \ e, ?_, ?_⟩
    · intro i a ha'
      rw [← Set.inter_sdiff_assoc, he _ e hb]
      exact ha i a ha'
    · intro x hx
      exact (hx 0).2 (mem_iInter.mpr fun i => (hx i).1)
  choose A ha hb using hA
  let next (F : S) : S :=
    ⟨(F.val ×ˢ Finset.univ).image (fun p : Set X × Fin 4 => p.1 ∩ A F p.2), by
      intro a h
      obtain ⟨⟨b,i⟩, hi, rfl⟩ := Finset.mem_image.mp h
      exact ha F i b (Finset.mem_product.mp hi).1⟩
  let U : S := ⟨{univ}, by simpa using h1⟩
  let V : ℕ → S := Nat.rec (motive := fun _ => S) U (fun _ F => next F)
  let W (z : ℕ → Fin 4) (n : ℕ) := ⋂ m ∈ Finset.range n, A (V m) (z m)
  have hw (z : ℕ → Fin 4) (n : ℕ) : W z n ∈ (V n).val := by
    induction n with
    | zero =>
      have hw0 : W z 0 = univ := by simp [W]
      rw [hw0]
      exact Finset.mem_singleton_self univ
    | succ n ih =>
      have hw1 : W z (n+1) = W z n ∩ A (V n) (z n) := by
        simp only [W, Finset.range_add_one, Finset.mem_insert]
        ext i
        simp only [mem_iInter₂, Set.mem_inter_iff]
        exact ⟨fun h => ⟨fun m hm => h m (Or.inr hm), h _ (Or.inl rfl)⟩,
          fun h m hm => hm.elim (fun e => e.symm ▸ h.2) (h.1 m)⟩
      rw [hw1]
      apply Finset.mem_image.mpr
      exact ⟨(W z n, z n), Finset.mem_product.mpr ⟨ih, Finset.mem_univ _⟩, rfl⟩
  let D (z : ℕ → Fin 4) := ⋂ m, A (V m) (z m)
  have hD (z : ℕ → Fin 4) : t ≤ q (D z) := by
    have hlim := hq (W z) (D z) (by
      intro i
      by_cases hi : i ∈ D z
      · exact Eventually.of_forall fun n => iff_of_true
          (mem_iInter₂.mpr fun m _ => mem_iInter.mp hi m) hi
      · obtain ⟨m, hm⟩ := not_forall.mp (mt mem_iInter.mpr hi)
        filter_upwards [eventually_gt_atTop m] with n hn
        exact iff_of_false (fun h => hm (mem_iInter₂.mp h m (Finset.mem_range.mpr hn))) hi)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      ((V n).property _ (hw z n)).le)
  obtain ⟨σ, hσ⟩ := separating_codes
  have hlim := hq (fun k => D (σ k)) ∅ (by
    intro x
    have hs : {k | x ∈ D (σ k)}.Finite := by
      by_contra hi
      let e := Set.Infinite.natEmbedding _ hi
      let j (i : Fin 4) := (e i.val).val
      have hj : Injective j := fun i k h =>
        Fin.val_injective (e.injective (Subtype.ext h))
      obtain ⟨n, hn⟩ := hσ j hj
      apply hb (V n) x
      intro i
      have hx : x ∈ D (σ (j i)) := (e i.val).property
      simpa only [hn i] using mem_iInter.mp hx n
    obtain ⟨N, hN⟩ := hs.bddAbove
    filter_upwards [eventually_gt_atTop N] with k hk
    exact iff_of_false (fun hx => hk.not_ge (hN hx)) (notMem_empty _))
  exact (not_le.mpr h0) (ge_of_tendsto hlim (Eventually.of_forall fun k => hD (σ k)))

lemma tests_cover {q : Set X → ℝ} {t : ℝ}
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u)))
    (F : Finset (Set X)) (hF : ∀ a ∈ F, t < q a)
    (s : ℕ → Set X) (hs : univ ⊆ ⋃ n, s n) :
    ∃ d : Finset ℕ, ∀ a ∈ F, t < q (a ∩ ⋃ i ∈ d, s i) := by
  have ht : ∀ᶠ n in atTop, ∀ a ∈ F, t < q (a ∩ ⋃ i ∈ Finset.range n, s i) := by
    apply (eventually_all_finset F).mpr
    intro a ha
    have hl := hq (fun n => a ∩ ⋃ i ∈ Finset.range n, s i) a (by
      intro x
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hs (mem_univ x))
      filter_upwards [eventually_gt_atTop m] with n hn
      exact ⟨fun h => h.1, fun h =>
        ⟨h, mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hn, hm⟩⟩⟩)
    exact hl.eventually (lt_mem_nhds (hF a ha))
  obtain ⟨n, hn⟩ := ht.exists
  exact ⟨Finset.range n, hn⟩

lemma tests_exhaust {q : Set X → ℝ} {t : ℝ}
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u)))
    (F : Finset (Set X)) (hF : ∀ a ∈ F, t < q a)
    (s : ℕ → Set X) (hs : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ∀ᶠ n in atTop, ∀ a ∈ F, t < q (a ∩ (s n)ᶜ) := by
  apply (eventually_all_finset F).mpr
  intro a ha
  have hl := hq (fun n => a ∩ (s n)ᶜ) a (by
    intro x
    have hx : ∀ᶠ n in atTop, x ∉ s n := by
      by_cases h : ∃ n, x ∈ s n
      · obtain ⟨m, hm⟩ := h
        exact (eventually_gt_atTop m).mono fun n hn => Set.disjoint_left.mp (hs hn.ne) hm
      · exact Eventually.of_forall (not_exists.mp h)
    filter_upwards [hx] with n hn
    exact ⟨fun h => h.1, fun h => ⟨h, hn⟩⟩)
  exact hl.eventually (lt_mem_nhds (hF a ha))

-- Turn a convex combination into a list by rounding down scaled weights.
-- The list retains at least half of the total scaled weight.
lemma few_hits {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (K : ℕ) (hK : 0 < K) :
    ∃ (I : Type) (_ : Fintype I) (j : I → ι), K ≤ Fintype.card I ∧
      ∀ s : Set ι, (∑ i, s.indicator w i) < 1 / (2 * (K : ℝ)) →
        Nat.card {i : I // j i ∈ s} * K ≤ Fintype.card I := by
  classical
  let D : ℕ := 2 * (Fintype.card ι + K)
  let b (i : ι) := ⌊(D : ℝ) * w i⌋₊
  let I := Σ i, Fin (b i)
  have hD : 0 < D := by dsimp [D]; omega
  have hc : Fintype.card I = ∑ i, b i := by simp [I, Fintype.card_sigma]
  have hlo : (D : ℝ) ≤ 2 * Fintype.card I := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (Nat.lt_floor_add_one ((D : ℝ) * w i)).le)
    rw [← Finset.mul_sum, hw', mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [hc, Nat.cast_sum]
    dsimp [b, D] at *
    push_cast at *
    linarith
  have hnat : D ≤ 2 * Fintype.card I := by exact_mod_cast hlo
  have hk : K ≤ Fintype.card I := by dsimp [D] at hnat; omega
  refine ⟨I, inferInstance, Sigma.fst, hk, fun s hs => ?_⟩
  have hu : (Fintype.card {i : I // i.fst ∈ s} : ℝ) ≤ (D : ℝ) * ∑ i, s.indicator w i := by
    rw [Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ s
    · simpa [hi, b] using Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hw i))
    · simp [hi]
  have hlt := mul_lt_mul_of_pos_left hs (show (0:ℝ) < D by exact_mod_cast hD)
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)] at hlt
  have hh : (Fintype.card {i : I // i.fst ∈ s} : ℝ) * K ≤ Fintype.card I := by
    have hh' := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ) * K by positivity)
    nlinarith
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh

-- The three-piece argument follows the matching method in Plebanek,
-- Lemmas 3.1 and 3.2. In each row a piece must have bad complement.
-- Pieces assigned to the same output are disjoint by local injectivity.
lemma three_parts {I : Type} [Fintype I] {n p K : ℕ}
    {P : Set (Set X)}
    (h4 : ∀ A : Fin 4 → Set X, (∀ i, A i ∈ P) → (⋂ i, A i).Infinite)
    (hb : ∀ B : Fin n → Set X, Pairwise (fun i j => Disjoint (B i) (B j)) →
      ∃ i, (B i)ᶜ ∈ P)
    (A : I → Set X) (hA : ∀ i, A i ∈ P) (d : Finset X)
    (ht : ∀ x ∉ d, Nat.card {i // x ∈ A i} * K ≤ Fintype.card I)
    (e : I → Fin 3 → Fin p) (hp : n*p < Fintype.card I)
    (he : ∀ S : Finset I, S.card * K ≤ Fintype.card I →
      ∃ a : I → Fin 3, Set.InjOn (fun i => e i (a i)) (S : Set I)) :
    False := by
  classical
  let S (x : X) := Finset.univ.filter fun i => x ∈ A i
  have hs (x : X) (hx : x ∉ d) : (S x).card * K ≤ Fintype.card I := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using ht x hx
  have hr (x : X) : ∃ a : I → Fin 3, x ∉ d →
      Set.InjOn (fun i => e i (a i)) (S x : Set I) := by
    by_cases hx : x ∈ d
    · exact ⟨fun _ => 0, fun h => (h hx).elim⟩
    · obtain ⟨a, ha⟩ := he (S x) (hs x hx)
      exact ⟨a, fun _ => ha⟩
  choose r hr' using hr
  let B (i : I) (k : Fin 3) := {x | x ∉ d ∧ x ∈ A i ∧ r x i = k}
  have hf (i : I) : ∃ k, (B i k)ᶜ ∉ P := by
    by_contra! hh
    let U : Fin 4 → Set X := Fin.cases (A i) (fun k => (B i k)ᶜ)
    have hu (k) : U k ∈ P := by
      refine Fin.cases ?_ (fun a => ?_) k
      · exact hA i
      · exact hh a
    obtain ⟨x, hx, hxd⟩ := (h4 U hu).exists_notMem_finset d
    have hx' : x ∈ A i := mem_iInter.mp hx 0
    have hk : x ∈ (B i (r x i))ᶜ := mem_iInter.mp hx (r x i).succ
    exact hk ⟨hxd, hx', rfl⟩
  choose b hb' using hf
  let f (i : I) := e i (b i)
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := n)
    (by rw [Fintype.card_fin, mul_comm]; exact hp)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card {i // f i = y} by
      rw [Fintype.card_fin, Fintype.card_subtype]; exact hy.le)
  let j (i : Fin n) := (u i).val
  have hd : Pairwise (fun i k => Disjoint (B (j i) (b (j i))) (B (j k) (b (j k)))) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    rintro x ⟨hxd, hxi, hi⟩ ⟨_, hxk, hk⟩
    have hij : j i = j k := by
      apply hr' x hxd (show j i ∈ S x by simp [S, hxi]) (show j k ∈ S x by simp [S, hxk])
      simp only [hi, hk]
      exact (u i).property.trans (u k).property.symm
    exact hik (u.injective (Subtype.ext hij))
  obtain ⟨i, hi⟩ := hb _ hd
  exact hb' _ hi

lemma from_packing
    (expand : H2)
    (P : Set (Set X)) (n : ℕ) (hn : 0 < n)
    (h4 : ∀ A : Fin 4 → Set X, (∀ i, A i ∈ P) → (⋂ i, A i).Infinite)
    (hb : ∀ B : Fin n → Set X, Pairwise (fun i j => Disjoint (B i) (B j)) →
      ∃ i, (B i)ᶜ ∈ P)
    (hc : ∀ t : ℕ → Set X, univ ⊆ ⋃ n, t n →
      ∃ d : Finset ℕ, (⋃ i ∈ d, t i) ∈ P) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  classical
  obtain ⟨K, hK, hf⟩ := expand n hn
  apply measure_of_overlap P (1/(2*(K:ℝ))) (by positivity) _ hc
  intro v hv d
  by_contra! hlow
  obtain ⟨ι, inst, w, z, hw, hw', hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hv
  choose A hA he using hz
  obtain ⟨I, fint, j, hj, hl⟩ := few_hits w hw hw' K hK
  obtain ⟨p, e, hp, h⟩ := hf I hj
  refine three_parts h4 hb (fun i => A (j i)) (fun i => hA _) d ?_ e hp h
  intro x hx
  apply hl {i | x ∈ A i}
  have heq : ∑ i, {i | x ∈ A i}.indicator w i = v x := by
    rw [← hsum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, ← he i]
    by_cases hxi : x ∈ A i <;> simp [hxi]
  exact heq.trans_lt (hlow x hx)

-- If the limsup were small we could delete it from every term,
-- making all these changes converge pointwise to the empty change.
lemma frequent_drops {q : Set X → ℝ} {t : ℝ}
    (he : ∀ s d : Set X, #d < #X → q (s \ d) = q s)
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u)))
    (F : Finset (Set X)) (hF : ∀ a ∈ F, t < q a)
    (s : ℕ → Set X) (hs : ∀ k, ∃ a ∈ F, q (a ∩ (s k)ᶜ) ≤ t) :
    #X ≤ #{x | ∃ᶠ k in atTop, x ∈ s k} := by
  let D := {x | ∃ᶠ k in atTop, x ∈ s k}
  by_contra! hd
  have ht : ∀ᶠ k in atTop, ∀ a ∈ F, t < q (a ∩ (s k)ᶜ) := by
    apply (eventually_all_finset F).mpr
    intro a ha
    have hl := hq (fun k => (a ∩ (s k)ᶜ) \ D) (a \ D) (by
      intro x
      by_cases hx : x ∈ D
      · exact Eventually.of_forall fun k => by simp [hx]
      · have hx' : ∀ᶠ k in atTop, x ∉ s k := not_frequently.mp hx
        filter_upwards [hx'] with k hk
        simp [hk])
    simp only [he _ D hd] at hl
    exact hl.eventually (lt_mem_nhds (hF a ha))
  obtain ⟨k, hk⟩ := ht.exists
  obtain ⟨a, ha, h⟩ := hs k
  exact h.not_gt (hk a ha)

lemma merge_tests {q : Set X → ℝ} (t : ℝ)
    (he : ∀ s d : Set X, #d < #X → q (s \ d) = q s)
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u)))
    (F : Finset (Set X)) :
    ∃ p : Set X → ℝ, (∀ s, 0 < p s ↔ ∀ a ∈ F, t < q (a ∩ s)) ∧
      (∀ s d : Set X, #d < #X → p (s \ d) = p s) ∧
      ∀ (s : ℕ → Set X) (u : Set X), (∀ x, ∀ᶠ n in atTop, x ∈ s n ↔ x ∈ u) →
        Tendsto (fun n => p (s n)) atTop (𝓝 (p u)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp, fun _ _ _ => tendsto_const_nhds⟩
  | insert a F _ ih =>
    obtain ⟨p, hp, he', hq'⟩ := ih
    refine ⟨fun s => min (q (a ∩ s)-t) (p s), ?_, ?_, ?_⟩
    · intro s
      simp only [lt_min_iff, sub_pos, hp, Finset.forall_mem_insert]
    · intro s d hd
      simp only [← Set.inter_sdiff_assoc, he _ d hd, he' _ d hd]
    · intro s u h
      have ht := hq (fun n => a ∩ s n) (a ∩ u) (by
        intro i
        filter_upwards [h i] with n hn
        simp [hn])
      exact (ht.sub tendsto_const_nhds).min (hq' s u h)

-- The sets whose removal never changes a value form a null ideal.
-- To pass to small unions, assign points to a chosen covering
-- member and use continuity on the cube of these choices.
lemma null_union {q : Set X → ℝ}
    (hmin : ∀ (Y : Type u), #Y < #X → ∀ F : (Y → Bool) → unitInterval,
      SeqContinuous F → Continuous F)
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u)))
    (Y : Type u) (hy : #Y < #X) (A : Y → Set X)
    (ha : ∀ i s, q (s \ A i) = q s) (s : Set X) :
    q (s \ ⋃ i, A i) = q s := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl h => simp
  | inr h =>
    let U := ⋃ i, A i
    have hex (x : X) : ∃ i, x ∈ U → x ∈ A i := by
      by_cases hx : x ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨i, fun _ => hi⟩
      · exact ⟨Classical.choice h, fun he => (hx he).elim⟩
    choose π hπ using hex
    let V (v : Y → Bool) := s \ {x | x ∈ U ∧ v (π x) = true}
    let G (v : Y → Bool) : unitInterval :=
      ⟨min 1 (dist (q (V v)) (q s)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩
    have hc : Continuous G := by
      apply hmin Y hy
      intro v w hm
      have ht := hq (fun n => V (v n)) (V w) (by
        intro i
        have hi := tendsto_pi_nhds.mp hm (π i)
        have he : ∀ᶠ n in atTop, v n (π i) = w (π i) :=
          hi.eventually (show ∀ᶠ b in 𝓝 (w (π i)), b = w (π i) by simp [nhds_discrete])
        filter_upwards [he] with n hn
        simp [V, hn])
      apply tendsto_subtype_rng.mpr
      exact tendsto_const_nhds.min (ht.dist tendsto_const_nhds)
    have hfin (d : Finset Y) (b : Set X) : q (b \ ⋃ i ∈ d, A i) = q b := by
      induction d using Finset.induction_on with
      | empty => simp
      | insert i d _ ih =>
        rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff, ha, ih]
    let v (d : Finset Y) (i : Y) := decide (i ∈ d)
    have hz (d : Finset Y) : q (V (v d)) = q s := by
      have he : V (v d) \ ⋃ i ∈ d, A i = s \ ⋃ i ∈ d, A i := by
        ext x
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
        rintro ⟨hx, hd⟩
        exact h.2 (mem_iUnion₂.mpr ⟨π x, of_decide_eq_true hd, hπ x hx⟩)
      exact (hfin d _).symm.trans ((congrArg q he).trans (hfin d _))
    have hv : Tendsto v atTop (𝓝 (fun _ => true)) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop ({i} : Finset Y)] with d hd
      exact decide_eq_true (hd (Finset.mem_singleton_self i))
    have hzero : Tendsto (fun d => G (v d)) atTop (𝓝 0) :=
      tendsto_nhds_of_eventually_eq (Eventually.of_forall fun d => by
        apply Subtype.ext
        show min 1 (dist (q (V (v d))) (q s)) = 0
        simp [hz])
    have he := tendsto_nhds_unique ((hc.tendsto _).comp hv) hzero
    have hl : min 1 (dist (q (V (fun _ => true))) (q s)) = 0 :=
      congrArg Subtype.val he
    have heq : V (fun _ => true) = s \ ⋃ i, A i := by ext; simp [V, U]
    rw [heq] at hl
    by_contra hh
    exact (lt_min zero_lt_one (dist_pos.mpr hh)).ne hl.symm

lemma finish_small {X : Type}
    (selectBound : H1)
    (expand : H2)
    (hmin : ∀ (Y : Type), #Y < #X → ∀ F : (Y → Bool) → unitInterval,
      SeqContinuous F → Continuous F)
    (hX : ℵ₀ < #X) (hxc : #X ≤ 𝔠)
    (hp : ∀ Y : Type, #Y < #X → ∀ π : X → Y, ∃ y, #X ≤ #{i | π i = y})
    (hn : ∀ c : Cardinal.{0}, ℵ₀ ≤ c → c < #X → ∃ b : Cardinal.{0}, c < b ∧ b < #X)
    (q : Set X → ℝ) (hgap : q ∅ < q univ)
    (he : ∀ s d : Set X, #d < #X → q (s \ d) = q s)
    (hq : ∀ (s : ℕ → Set X) (u : Set X),
        (∀ i, ∀ᶠ n in atTop, i ∈ s n ↔ i ∈ u) →
          Tendsto (fun n => q (s n)) atTop (𝓝 (q u))) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  classical
  obtain ⟨t, h0, h1⟩ := exists_between hgap
  obtain ⟨F, hF, h4⟩ := four_test h0 h1 he hq
  let P := {s : Set X | ∀ a ∈ F, t < q (a ∩ s)}
  by_cases hb : ∃ n : ℕ, 0 < n ∧ ∀ B : Fin n → Set X,
      Pairwise (fun i j => Disjoint (B i) (B j)) → ∃ i, (B i)ᶜ ∈ P
  · obtain ⟨n, hn', hb'⟩ := hb
    refine from_packing expand P n hn' ?_ hb' (tests_cover hq F hF)
    intro A hA
    exact Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp (hX.le.trans (h4 A hA)))
  · have hbad (n : ℕ) : ∃ B : Fin (n+1) → Set X,
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, ∃ a ∈ F, q (a ∩ (B i)ᶜ) ≤ t := by
      push Not at hb
      obtain ⟨B, hB, hB'⟩ := hb (n+1) (Nat.succ_pos _)
      refine ⟨B, hB, fun i => ?_⟩
      by_contra! hi
      exact hB' i hi
    choose B hB hB' using hbad
    have hf (s : ℕ → Set X) (hs : ∀ k, ∃ n i, s k = B n i) :
        #X ≤ #{x | ∃ᶠ k in atTop, x ∈ s k} := by
      apply frequent_drops he hq F hF
      intro k
      obtain ⟨n, i, hi⟩ := hs k
      rw [hi]
      exact hB' n i
    obtain ⟨p, hpe, hpi, hpc⟩ := merge_tests t he hq F
    have hP : {s | 0 < p s} = P := Set.ext hpe
    have hup : 0 < p univ := (hpe _).mpr (by simpa using hF)
    have hfour (A : Fin 4 → Set X) (hA : ∀ i, 0 < p (A i)) : #X ≤ #(⋂ i, A i) :=
      h4 A (fun i => (hpe _).mp (hA i))
    have hdis (s : ℕ → Set X) (hs : Pairwise (fun i j => Disjoint (s i) (s j))) :
        ∀ᶠ n in atTop, 0 < p (s n)ᶜ :=
      (tests_exhaust hq F hF s hs).mono fun _ h => (hpe _).mpr h
    have hfail (n) (i) : p (B n i)ᶜ ≤ 0 := by
      obtain ⟨a, ha, h⟩ := hB' n i
      exact le_of_not_gt fun h' => h.not_gt ((hpe _).mp h' a ha)
    by_cases hyes : ∃ δ : ℝ, 0 < δ ∧
        ∀ v ∈ convexHull ℝ ((fun s : Set X => s.indicator (fun _ => (1 : ℝ))) '' P),
        ∀ d : Finset X, ∃ x ∉ d, δ ≤ v x
    · obtain ⟨δ, hδ, hl⟩ := hyes
      exact measure_of_overlap P δ hδ hl (tests_cover hq F hF)
    push Not at hyes
    rw [← hP] at hyes
    obtain ⟨R, m, hm, hR, hm', hc⟩ := selectBound X hX hxc hp hn p hup hpi hpc
      (null_union hmin hpc) hfour hdis hyes B hB hfail hf
    exact from_packing expand R m hm hR hm' hc

-- The small case can be stated in Type 0. Reindex its coordinates by
-- a subset of the reals, lift the smaller cubes when using minimality,
-- then push the probability back through the inverse bijection.
lemma change_size {X : Type u} (h : #X ≤ 𝔠)
    (f : (X → Bool) → unitInterval) (hf : SeqContinuous f) (hn : ¬ Continuous f)
    (hmin : ∀ (Y : Type u), #Y < #X → ∀ F : (Y → Bool) → unitInterval,
      SeqContinuous F → Continuous F)
    (aux : ∀ Y : Type, #Y ≤ 𝔠 →
      (∀ (Z : Type), #Z < #Y → ∀ F : (Z → Bool) → unitInterval, SeqContinuous F → Continuous F) →
      ∀ F : (Y → Bool) → unitInterval, SeqContinuous F → ¬ Continuous F →
      ∃ μ : @Measure Y ⊤, μ univ = 1 ∧ ∀ i : Y, μ {i} = 0) :
    ∃ μ : @Measure X ⊤, μ univ = 1 ∧ ∀ i : X, μ {i} = 0 := by
  classical
  have he : Nonempty (X ↪ ℝ) := Cardinal.lift_mk_le'.mp (by simpa [Cardinal.mk_real] using h)
  obtain ⟨j⟩ := he
  let Y := ↥(range j)
  let e : X ≃ Y := Equiv.ofInjective j j.injective
  have hy : #Y ≤ 𝔠 := (Cardinal.mk_le_of_injective
    (show Injective (fun y : Y => y.val) from Subtype.val_injective)).trans_eq Cardinal.mk_real
  have hsize : #X = Cardinal.lift.{u} #Y := by
    simpa using (Cardinal.lift_mk_eq'.mpr (show Nonempty (X ≃ Y) from ⟨e⟩))
  have hmn (Z : Type) (hz : #Z < #Y) (F : (Z → Bool) → unitInterval)
      (hF : SeqContinuous F) : Continuous F := by
    have hl : #(ULift.{u} Z) < #X := by
      rw [Cardinal.mk_uLift, hsize, Cardinal.lift_lt]
      exact hz
    let a (z : ULift.{u} Z → Bool) := z ∘ ULift.up
    let b (w : Z → Bool) : ULift.{u} Z → Bool := w ∘ ULift.down
    have ha : Continuous a := continuous_pi fun i => continuous_apply (ULift.up i)
    have hb : Continuous b := continuous_pi fun i => continuous_apply (ULift.down i)
    have ht := hmin _ hl (F ∘ a) (fun _ _ h' => hF (ha.seqContinuous h'))
    exact ht.comp hb
  let a (z : Y → Bool) := z ∘ e
  let b (w : X → Bool) := w ∘ e.symm
  have ha : Continuous a := continuous_pi fun i => continuous_apply (e i)
  have hb : Continuous b := continuous_pi fun i => continuous_apply (e.symm i)
  have hnf : ¬ Continuous (f ∘ a) := by
    intro hc
    apply hn
    have heq : (f ∘ a) ∘ b = f := by ext i; simp [a, b, Function.comp_def]
    exact heq ▸ hc.comp hb
  obtain ⟨μ, hμ, hi⟩ := aux Y hy hmn (f ∘ a) (fun _ _ h' => hf (ha.seqContinuous h')) hnf
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have hm : Measurable e.symm := measurable_from_top
  refine ⟨μ.map e.symm, ?_, ?_⟩
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, hμ]
  · intro i
    have hsi : MeasurableSet ({i} : Set X) := trivial
    rw [Measure.map_apply hm hsi, show e.symm ⁻¹' {i} = {e i} by
      ext y; exact e.symm_apply_eq, hi]


theorem main : H1 → H2 → type_of% @OMA.S_mo_218590.main := by
  intro selectBound expand κ hk
  have hmin := minimality (κ := κ) (fun _ h => hk.2 h)
  obtain ⟨f, hf, hn⟩ := hk.1
  rcases lt_or_ge 𝔠 (#κ.out) with h | h
  · obtain ⟨g, r, hr, hu, hs, _, hc, hg⟩ := extract_gap hf hn hmin
    exact above_continuum hr hu hs hc hg h
  · apply change_size h f hf hn hmin
    intro Y hy hmn F hF hnot
    have hY : ℵ₀ < #Y := by
      by_contra! hcard
      have : Countable Y := Cardinal.mk_le_aleph0_iff.mp hcard
      exact hnot (countable_cube hF)
    obtain ⟨g, r, hr, hu, hs, ht, hc, hg⟩ := extract_gap hF hnot hmn
    have hsmall := all_small hY hs hc
    have hp := large_fiber hY hr hu hsmall hc
    have hpred := no_predecessor hY hr hu hsmall hc hg hp
    obtain ⟨q, hq, he, hseq⟩ := canonical_gap hY hp hr hs ht hc hg
    exact finish_small selectBound expand hmn hY hy hp hpred q hq he hseq

end OMA.R_mo_218590_R1
