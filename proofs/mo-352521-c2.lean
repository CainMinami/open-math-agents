import OMAStatements.S_mo_352521_c2

namespace OMA.S_mo_352521_c2

open Finset SimpleGraph Polynomial Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/- 在每个标号的变量上，单项式的次数正是该点的度数。 -/
private lemma prod_monomials (s : Finset (Sym2 V)) :
    (∏ e ∈ s, MvPolynomial.monomial (exponent e) (1 : ℕ)) =
      MvPolynomial.monomial (∑ e ∈ s, exponent e) (1 : ℕ) := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert e s h ih =>
    rw [prod_insert h, sum_insert h, ih, MvPolynomial.monomial_mul, one_mul]

open Classical in
private lemma degrees_iff (G : SimpleGraph V) (d : V → ℕ) :
    (∑ e ∈ G.edgeFinset, exponent e) = Finsupp.equivFunOnFinite.symm d ↔
      G ∈ realizations d := by
  rw [realizations, mem_filter, and_iff_right (mem_univ _), Finsupp.ext_iff]
  apply forall_congr'
  intro v
  rw [Finsupp.finsetSum_apply, ← G.card_incidenceFinset_eq_degree v,
    G.incidenceFinset_eq_filter, card_filter]
  rfl

private def monochrome (G : SimpleGraph V) (c : V → Fin q) : Prop :=
  ∀ u v, G.Adj u v → c u = c v

open Classical in
private lemma mono_iff (G : SimpleGraph V) (c : V → Fin q) :
    monochrome G c ↔ G.edgeFinset ⊆ pairs c := by
  constructor
  · intro h e he
    refine mem_filter.mpr ⟨mem_univ _, G.not_isDiag_of_mem_edgeFinset he, ?_⟩
    induction e using Sym2.ind with
    | _ u v => exact Sym2.mk_isDiag_iff.mpr (h u v ((G.mem_edgeSet).mp (mem_edgeFinset.mp he)))
  · intro h u v huv
    have he : s(u,v) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)
    exact Sym2.mk_isDiag_iff.mp (mem_filter.mp (h he)).2.2

open Classical in
private lemma exists_graph (c : V → Fin q) (s : Finset (Sym2 V)) (hs : s ⊆ pairs c) :
    ∃ G : SimpleGraph V, G.edgeFinset = s := by
  refine ⟨fromEdgeSet ↑s, ?_⟩
  apply Finset.coe_injective
  rw [coe_edgeFinset, edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1, fun he => ⟨he, (mem_filter.mp (hs he)).2.1⟩⟩

open Classical in
private lemma coefficient_count (d : V → ℕ) (c : V → Fin q) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d)
      (∏ e ∈ pairs c, (1 + MvPolynomial.monomial (exponent e) (1 : ℕ))) =
      ((realizations d).filter (fun G => monochrome G c)).card := by
  rw [prod_one_add, MvPolynomial.coeff_sum]
  simp_rw [prod_monomials, MvPolynomial.coeff_monomial]
  rw [← card_filter]
  symm
  refine card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G h
    obtain ⟨hd, hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mono_iff G c).mp hc), (degrees_iff G d).mpr hd⟩
  · intro G _ H _ e
    exact edgeFinset_inj.mp e
  · intro s h
    obtain ⟨hs, hd⟩ := mem_filter.mp h
    have hsub := mem_powerset.mp hs
    obtain ⟨G, rfl⟩ := exists_graph c s hsub
    exact ⟨G, mem_filter.mpr ⟨(degrees_iff G d).mp hd, (mono_iff G c).mpr hsub⟩, rfl⟩

/- 可以对每个连通分量独立选色。 -/
omit [Fintype V] [DecidableEq V] in
private lemma walk_eq {G : SimpleGraph V} {c : V → Fin q} (h : monochrome G c)
    {u v : V} (p : G.Walk u v) : c u = c v := by
  induction p with
  | nil => rfl
  | cons huv _ ih => exact (h _ _ huv).trans ih

open Classical in
private lemma color_count (G : SimpleGraph V) (q : ℕ) :
    (Finset.univ.filter (monochrome (q := q) G)).card = q ^ Nat.card G.ConnectedComponent := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hcard : (univ : Finset (G.ConnectedComponent → Fin q)).card =
      q ^ Nat.card G.ConnectedComponent := by
    simp [Nat.card_eq_fintype_card]
  rw [← hcard]
  symm
  refine card_bij (fun f _ => f ∘ G.connectedComponentMk) ?_ ?_ ?_
  · intro f _
    refine mem_filter.mpr ⟨mem_univ _, fun u v h => ?_⟩
    exact congrArg f (ConnectedComponent.sound h.reachable)
  · intro f _ g _ h
    funext x
    exact ConnectedComponent.ind (fun v => congrFun h v) x
  · intro c hc
    have h := (mem_filter.mp hc).2
    exact ⟨ConnectedComponent.lift c (fun _ _ p _ => walk_eq h p), mem_univ _, rfl⟩

private lemma color_sum_eq (d : V → ℕ) (q : ℕ) :
    colorSum d q = ∑ G ∈ realizations d, q ^ Nat.card G.ConnectedComponent := by
  classical
  unfold colorSum
  simp_rw [coefficient_count, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← card_filter, color_count]

/- 每个分量至少贡献一个单位的倒数和，因而插值所需的点数只依赖度数。 -/
open Classical in
private lemma component_mass (G : SimpleGraph V) (C : G.ConnectedComponent)
    (d : V → ℕ) (hg : G ∈ realizations d) :
    1 ≤ ∑ v with G.connectedComponentMk v = C, (1 : ℚ) / (d v + 1) := by
  let s := univ.filter fun v => G.connectedComponentMk v = C
  obtain ⟨u, hu⟩ := C.nonempty_supp
  have hs : 0 < (s.card : ℚ) := by
    have h : s.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
    exact_mod_cast card_pos.mpr h
  calc
    (1 : ℚ) = ∑ _ ∈ s, (1 : ℚ) / s.card := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hs.ne']
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      have hsub : insert v (G.neighborFinset v) ⊆ s := by
        intro w hw
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hv' := (mem_filter.mp hv).2
        rcases mem_insert.mp hw with rfl | hw
        · exact hv'
        · exact (ConnectedComponent.sound ((G.mem_neighborFinset v w).mp hw).symm.reachable).trans hv'
      have hsize := card_le_card hsub
      have hdeg : G.degree v = d v := (mem_filter.mp hg).2 v
      rw [card_insert_of_notMem (G.notMem_neighborFinset_self v),
        G.card_neighborFinset_eq_degree, hdeg] at hsize
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsize)

private lemma component_bound (G : SimpleGraph V) (d : V → ℕ) (hg : G ∈ realizations d)
    (hd : ∀ v, 0 < d v) : Nat.card G.ConnectedComponent ≤ componentCap d := by
  classical
  apply Nat.le_floor
  rw [filter_true_of_mem (fun v _ => hd v), ← sum_fiberwise univ G.connectedComponentMk]
  calc
    (Nat.card G.ConnectedComponent : ℚ) = ∑ _ : G.ConnectedComponent, (1 : ℚ) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := sum_le_sum fun C _ => component_mass G C d hg

private lemma polynomial_eq (d : V → ℕ) (hd : ∀ v, 0 < d v) :
    Z d = ∑ G ∈ realizations d, (X : ℝ[X]) ^ Nat.card G.ConnectedComponent := by
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact (Nat.cast_injective (R := ℝ)).injOn
  · apply lt_of_le_of_lt degree_le_natDegree
    rw [card_range, Nat.cast_lt]
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro G hg
    rw [natDegree_X_pow]
    exact component_bound G d hg hd
  · intro i _
    simp [eval_finsetSum, color_sum_eq]

omit [Fintype V] [DecidableEq V] in
private lemma component_one_iff (G : SimpleGraph V) [Nonempty V] :
    Nat.card G.ConnectedComponent = 1 ↔ G.Connected := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    exact ⟨fun _ _ => ConnectedComponent.exact (h.1.elim _ _)⟩
  · exact fun h => ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩

/- 归一化后，连通图的权重为 1，其余图的权重在 0 和 t 之间。 -/
open Classical in
private lemma weight_bounds [Nonempty V] (G : SimpleGraph V) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) :
    let b : ℝ := if G.Connected then 1 else 0
    b ≤ t ^ Nat.card G.ConnectedComponent / t ∧
      t ^ Nat.card G.ConnectedComponent / t ≤ b + t * (1 - b) := by
  dsimp only
  by_cases h : G.Connected
  · rw [(component_one_iff G).mpr h, if_pos h, pow_one, div_self ht.ne']
    simp
  · have hp : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
    have hn := mt (component_one_iff G).mp h
    have hpow : t ^ Nat.card G.ConnectedComponent / t =
        t ^ (Nat.card G.ConnectedComponent - 1) := by
      apply (div_eq_iff ht.ne').mpr
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [if_neg h, hpow, sub_zero, mul_one, zero_add]
    exact ⟨by positivity, pow_le_of_le_one ht.le ht' (by omega)⟩

private lemma bounds [Nonempty V] (d : V → ℕ) (hpos : ∀ v, 0 < d v)
    (hd : (realizations d).Nonempty)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    0 ≤ probability d ∧ probability d ≤ 1 ∧ probability d ≤ ratio d t ∧
      ratio d t ≤ probability d + t * (1 - probability d) := by
  classical
  let s := realizations d
  let b (G : SimpleGraph V) : ℝ := if G.Connected then 1 else 0
  let w (G : SimpleGraph V) : ℝ := t ^ Nat.card G.ConnectedComponent / t
  have hs : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hd
  have hp : probability d = (∑ G ∈ s, b G) / (s.card : ℝ) := by
    simp only [probability, b, sum_boole, s]
  have hr : ratio d t = (∑ G ∈ s, w G) / (s.card : ℝ) := by
    simp [ratio, polynomial_eq d hpos, eval_finsetSum, sum_div, w, s]
  have hupper : (∑ G ∈ s, w G) ≤ (∑ G ∈ s, b G) + t * (s.card - ∑ G ∈ s, b G) := by
    calc
      _ ≤ ∑ G ∈ s, (b G + t * (1 - b G)) :=
        sum_le_sum fun G _ => (weight_bounds G ht ht').2
      _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold probability
    positivity
  · unfold probability
    apply (div_le_one hs).mpr
    exact_mod_cast card_filter_le _ _
  · rw [hp, hr]
    exact div_le_div_of_nonneg_right (sum_le_sum fun G _ => (weight_bounds G ht ht').1) hs.le
  · rw [hp, hr]
    refine (div_le_div_of_nonneg_right hupper hs.le).trans_eq ?_
    rw [add_div, mul_div_assoc, sub_div, div_self hs.ne']

private lemma fixed_limit (p r : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, p n ≤ 1 ∧ p n ≤ r n ∧ r n ≤ p n + 1/2 * (1 - p n)) :
    Tendsto p atTop (𝓝 1) ↔ Tendsto r atTop (𝓝 1) := by
  constructor
  · intro hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp tendsto_const_nhds
      (h.mono fun _ hn => hn.2.1) ?_
    filter_upwards [h] with n hn
    linarith [hn.1, hn.2.2]
  · intro hr
    have hl : Tendsto (fun n => 2 * r n - 1) atTop (𝓝 1) := by
      have hlim := (hr.const_mul 2).sub_const 1
      norm_num at hlim
      exact hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      ?_ (h.mono fun _ hn => hn.1)
    filter_upwards [h] with n hn
    linarith [hn.2.2]

private lemma moving_limit (p r : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, p n ≤ r n ∧ r n ≤ p n + 1 / ((n : ℝ) + 1)) (L : ℝ) :
    Tendsto p atTop (𝓝 L) ↔ Tendsto r atTop (𝓝 L) := by
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · intro hp
    have hu := hp.add hz
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hp hu
      (h.mono fun _ hn => hn.1) (h.mono fun _ hn => hn.2)
  · intro hr
    have hl := hr.sub hz
    rw [sub_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
      (h.mono fun _ hn => sub_le_iff_le_add.mpr hn.2) (h.mono fun _ hn => hn.1)

end OMA.S_mo_352521_c2

open OMA.S_mo_352521_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_352521_c2.main := by
  intro a ha
  have hv : ∀ᶠ n in atTop, Nonempty (Labels (a n)) ∧
      (∀ v, 0 < prescribed (a n) v) ∧ (realizations (prescribed (a n))).Nonempty := by
    filter_upwards [ha, eventually_gt_atTop 0] with n hn hnpos
    refine ⟨Fintype.card_pos_iff.mp ?_, ?_, hn.2.2⟩
    · simpa [Labels, Fintype.card_sigma, hn.1] using hnpos
    · intro v
      apply Nat.pos_of_ne_zero
      intro hz
      exact (Nat.ne_of_gt (Nat.zero_lt_of_lt v.2.isLt)) (hn.2.1 v.1 hz)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hv] with n hn
    intro t ht ht'
    have := hn.1
    exact (bounds _ hn.2.1 hn.2.2 ht ht').2.2
  · apply fixed_limit
    filter_upwards [hv] with n hn
    have := hn.1
    exact (bounds _ hn.2.1 hn.2.2 (t := 1/2) (by norm_num) (by norm_num)).2
  · intro L
    apply moving_limit
    filter_upwards [hv] with n hn
    have := hn.1
    have ht : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have ht' : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    obtain ⟨hp, _, hl, hu⟩ := bounds _ hn.2.1 hn.2.2 ht ht'
    refine ⟨hl, hu.trans (add_le_add le_rfl ?_)⟩
    exact mul_le_of_le_one_right ht.le (sub_le_self _ hp)
