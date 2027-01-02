import OMAStatements.S_mo_310647
import Mathlib.Analysis.SpecificLimits.Basic

namespace BlockExample

open Set Filter Topology TopologicalSpace

noncomputable section

/-- Finite rows whose sizes increase without bound. -/
abbrev Cell := (n : ℕ) × Fin (n + 1)

/-- The average of `min 1 |a|` over row `n`. -/
def rowNorm (a : Cell → ℝ) (n : ℕ) : ℝ := Finset.univ.expect fun i : Fin (n+1) => min 1 |a ⟨n, i⟩|

lemma rowNorm_nonneg (a : Cell → ℝ) (n : ℕ) : 0 ≤ rowNorm a n :=
  Finset.expect_nonneg fun _ _ => le_min zero_le_one (abs_nonneg _)

lemma rowNorm_le {a b : Cell → ℝ} {t : ℝ} (h : ∀ x, min 1 |a x| ≤ t + min 1 |b x|) (n : ℕ) :
    rowNorm a n ≤ t + rowNorm b n :=
  (Finset.expect_le_expect fun _ _ => h _).trans_eq <| by
    rw [Finset.expect_add_distrib, Fintype.expect_const]; rfl

lemma rowNorm_le_add {a b c : Cell → ℝ} (h : ∀ x, |a x| ≤ |b x| + |c x|) (n : ℕ) :
    rowNorm a n ≤ rowNorm b n + rowNorm c n :=
  (Finset.expect_le_expect fun i _ => by
    have := h ⟨n, i⟩
    have := abs_nonneg (b ⟨n, i⟩)
    have := abs_nonneg (c ⟨n, i⟩)
    grind).trans (Finset.expect_add_distrib ..).le

lemma null_of_le {a b c : Cell → ℝ} (h : ∀ x, |a x| ≤ |b x| + |c x|)
    (hb : Tendsto (rowNorm b) atTop (𝓝 0)) (hc : Tendsto (rowNorm c) atTop (𝓝 0)) :
    Tendsto (rowNorm a) atTop (𝓝 0) :=
  squeeze_zero (rowNorm_nonneg a) (rowNorm_le_add h) (by simpa using hb.add hc)

/-- Neighborhoods of the extra point contain almost all of every sufficiently large row,
in the sense of limiting relative frequency. -/
def rowFilter : Filter Cell :=
  comk (fun s => Tendsto (rowNorm (s.indicator 1)) atTop (𝓝 0))
    (tendsto_const_nhds.congr fun n => by simp [rowNorm])
    (fun _ ht _ hst => null_of_le (fun x =>
      le_add_of_le_of_nonneg (norm_indicator_le_of_subset hst (1 : Cell → ℝ) x) (abs_nonneg _)) ht ht)
    (fun s hs t ht => null_of_le (fun x => by
      by_cases x ∈ s <;> by_cases x ∈ t <;> simp [*]) hs ht)

lemma mem_rowFilter {s : Set Cell} :
    s ∈ rowFilter ↔ Tendsto (rowNorm (sᶜ.indicator 1)) atTop (𝓝 0) := Iff.rfl

lemma selector_mem (j : (n : ℕ) → Fin (n + 1)) : ∀ᶠ x in rowFilter, x.2 ≠ j x.1 := by
  refine mem_rowFilter.mpr (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_)
  simp [rowNorm, indicator, apply_ite]

lemma meets {p : Cell → Prop} (h : ∀ᶠ c in rowFilter, p c) : ∀ᶠ n in atTop, ∃ i, p ⟨n, i⟩ := by
  filter_upwards [(mem_rowFilter.mp h).eventually_lt_const one_pos] with n hn
  by_contra! hp
  exact hn.ne (by simp [rowNorm, indicator, hp])

universe u

inductive Point : Type u where
  | infinity
  | cell (i : Cell)

instance : TopologicalSpace Point := nhdsAdjoint .infinity (map .cell rowFilter)

lemma open_of {s : Set Point} (h : Point.infinity ∉ s) : IsOpen s := fun h' => absurd h' h

instance : T1Space Point := ⟨fun x => ⟨fun h => by
  cases x with
  | infinity => exact (h rfl).elim
  | cell i =>
    refine mem_map.mpr (mem_of_superset (selector_mem (Function.update (fun _ => 0) i.1 i.2))
      fun c hc he => ?_)
    cases he
    simp at hc⟩⟩

instance : CompletelyRegularSpace Point := by
  refine .of_isTopologicalBasis_clopens (isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
    fun x u hx hu => ?_)
  by_cases h : Point.infinity ∈ u
  · exact ⟨u, ⟨⟨open_of (· h)⟩, hu⟩, hx, Subset.rfl⟩
  · exact ⟨{x}, ⟨isClosed_singleton, open_of fun e => h (mem_singleton_iff.mp e ▸ hx)⟩, rfl,
      singleton_subset_iff.mpr hx⟩

instance : T35Space Point where

lemma continuous_point_iff {β : Type*} [TopologicalSpace β] (f : Point → β) :
    Continuous f ↔ Tendsto (fun i => f (.cell i)) rowFilter (𝓝 (f .infinity)) :=
  continuous_nhdsAdjoint_dom.trans tendsto_map'_iff

def rowSet (n : ℕ) : Set Point := range fun i : Fin (n+1) => .cell ⟨n, i⟩

lemma inf_notMem (n : ℕ) : Point.infinity ∉ rowSet n := fun ⟨_, h⟩ => nomatch h

lemma finite_compact {K : Set Point} (hK : IsCompact K) : K.Finite := by
  let j n := Classical.epsilon fun i : Fin (n+1) => Point.cell ⟨n, i⟩ ∈ K
  let t : Point → ℕ := fun
    | .infinity => 0
    | .cell c => if c.2 = j c.1 then c.1 + 1 else 0
  have ht : Continuous t := (continuous_point_iff _).mpr <|
    tendsto_const_nhds.congr' <| (selector_mem j).mono fun _ h => (if_neg h).symm
  have hR : {n | ∃ i, Point.cell ⟨n, i⟩ ∈ K}.Finite :=
    ((hK.image ht).finite_of_discrete.preimage Nat.succ_injective.injOn).subset
      fun n hn => ⟨_, Classical.epsilon_spec hn, if_pos rfl⟩
  refine ((hR.biUnion (t := rowSet) fun _ _ => finite_range _).insert .infinity).subset ?_
  rintro (_ | c) hx
  exacts [.inl rfl, .inr <| mem_biUnion (x := c.1) ⟨c.2, hx⟩ ⟨c.2, rfl⟩]

lemma pointwise {ι : Type*} {l : Filter ι} {g : ι → C(Point, ℝ)} {f : C(Point, ℝ)}
    (h : ∀ x, Tendsto (fun i => g i x) l (𝓝 (f x))) : Tendsto g l (𝓝 f) :=
  ContinuousMap.tendsto_nhds_compactOpen.mpr fun _ hK _ hU hf =>
    (finite_compact hK).eventually_all.mpr fun x hx => h x (hU.mem_nhds (hf hx))

open scoped Classical in
def bump (f : C(Point, ℝ)) (n : ℕ) : C(Point, ℝ) :=
  ⟨(rowSet n).piecewise (fun _ => f .infinity + 2) f, Continuous.piecewise
    (by simp [(show IsClopen (rowSet n) from
      ⟨(finite_range _).isClosed, open_of (inf_notMem n)⟩).frontier_eq])
    continuous_const f.continuous⟩

lemma bump_tendsto (f : C(Point, ℝ)) : Tendsto (bump f) atTop (𝓝 f) :=
  pointwise fun x => tendsto_const_nhds.congr' <| by
    have h : {n | x ∈ rowSet n}.Subsingleton := by
      rintro n ⟨i, rfl⟩ m ⟨j, h⟩
      cases h; rfl
    rw [← Nat.cofinite_eq_atTop]
    exact h.finite.eventually_cofinite_notMem.mono fun n (hn : x ∉ rowSet n) =>
      (if_neg hn).symm

lemma notPolish : ¬ PolishSpace C(Point.{u}, ℝ) := by
  intro hp
  obtain ⟨N, f, hf⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun N => {f : C(Point.{u}, ℝ) | ∀ n ≥ N, ∃ i : Fin (n+1), |f (.cell ⟨n, i⟩) - f .infinity| ≤ 1})
    (fun N => by
      simp only [ofPred_forall, ofPred_exists]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ =>
        isClosed_le (by fun_prop) continuous_const)
    (eq_univ_of_forall fun f => mem_iUnion.mpr <| eventually_atTop.mp <|
      meets ((continuous_point_iff _).mp f.continuous (Metric.closedBall_mem_nhds _ one_pos)))
  obtain ⟨m, hm, hN⟩ := (((bump_tendsto f).eventually (mem_interior_iff_mem_nhds.mp hf)).and
    (eventually_ge_atTop N)).exists
  obtain ⟨i, hi⟩ := hm m hN
  norm_num [bump, piecewise, inf_notMem, show Point.cell ⟨m, i⟩ ∈ rowSet.{u} m from ⟨i, rfl⟩] at hi

def Rows := Cell → ℝ

instance : AddCommGroup Rows := inferInstanceAs (AddCommGroup (Cell → ℝ))

lemma le_delta (a : Rows) (n : ℕ) : rowNorm a n ≤ ⨆ n, rowNorm a n :=
  le_ciSup (f := rowNorm a) ⟨1, forall_mem_range.mpr fun _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => min_le_left _ _⟩ n

lemma clip_le (a : Cell → ℝ) (c : Cell) : min 1 |a c| ≤ (c.1 + 1) * rowNorm a c.1 := by
  have := Finset.single_le_sum (f := fun i : Fin (c.1+1) => min 1 |a ⟨c.1, i⟩|)
    (fun _ _ => le_min zero_le_one (abs_nonneg _)) (Finset.mem_univ c.2)
  rwa [← Finset.card_smul_expect, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_add_one] at this

instance : NormedAddCommGroup Rows := AddGroupNorm.toNormedAddCommGroup
  { toFun := fun a => ⨆ n, rowNorm a n
    map_zero' := by
      show (⨆ n, rowNorm (fun _ => 0) n) = 0
      simp [rowNorm]
    add_le' := fun a b => ciSup_le fun n =>
      (rowNorm_le_add (fun x => abs_add_le (a x) (b x)) n).trans (add_le_add (le_delta a n) (le_delta b n))
    neg' := fun a => by
      show (⨆ n, rowNorm (fun x => -a x) n) = ⨆ n, rowNorm a n
      simp [rowNorm]
    eq_zero_of_map_eq_zero' := fun a h => funext fun c => by
      have := (clip_le a c).trans (mul_le_mul_of_nonneg_left ((le_delta a c.1).trans h.le) (by positivity))
      norm_num [min_le_iff] at this
      exact this }

lemma le_dist (a b : Rows) (n : ℕ) : rowNorm (fun x => a x - b x) n ≤ dist a b :=
  (le_delta (a - b) n).trans_eq (dist_eq_norm a b).symm

lemma dist_le {a b : Rows} {d : ℝ} (h : ∀ n, rowNorm (fun x => a x - b x) n ≤ d) : dist a b ≤ d :=
  (dist_eq_norm a b).trans_le (ciSup_le h)

lemma eval_uc (c : Cell) : UniformContinuous fun a : Rows => a c := by
  refine Metric.uniformContinuous_iff.mpr fun ε he =>
    ⟨min 1 ε / (c.1 + 1), by positivity, fun {a b} h => ?_⟩
  have := (clip_le (fun x => a x - b x) c).trans_lt
    ((lt_div_iff₀' (by positivity)).mp ((le_dist a b c.1).trans_lt h))
  exact lt_of_not_ge fun h => this.not_ge (min_le_min_left 1 h)

instance : CompleteSpace Rows := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose a ha using fun c => cauchySeq_tendsto_of_complete ((eval_uc c).comp_cauchySeq hu)
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos he)
  refine ⟨N, fun m hm => (dist_le fun n => ?_).trans_lt (half_lt_self he)⟩
  have : Continuous fun b : Cell → ℝ => rowNorm (fun x => u m x - b x) n := by
    simp only [rowNorm, Fintype.expect_eq_sum_div_card]; fun_prop
  exact le_of_tendsto ((this.tendsto a).comp (tendsto_pi_nhds.mpr ha))
    ((eventually_ge_atTop N).mono fun k hk => (le_dist (u m) (u k) n).trans (hN m hm k hk).le)

lemma vanishes_iff (a : Cell → ℝ) : Tendsto a rowFilter (𝓝 0) ↔ Tendsto (rowNorm a) atTop (𝓝 0) := by
  simp only [Metric.tendsto_nhds (u := a), Real.dist_0_eq_abs]
  refine ⟨fun h => Metric.tendsto_nhds.mpr fun ε he => ?_, fun h ε he => ?_⟩
  · filter_upwards [(mem_rowFilter.mp (h _ (half_pos he))).eventually_lt_const (half_pos he)] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg (rowNorm_nonneg _ _)]
    refine (rowNorm_le (t := ε/2) (fun x => ?_) n).trans_lt ((add_lt_add_right hn _).trans_eq (add_halves ε))
    by_cases h : |a x| < ε/2
    · exact (min_le_right _ _).trans (h.le.trans (le_add_of_nonneg_right (le_min zero_le_one (abs_nonneg _))))
    · simp [indicator, h, (half_pos he).le]
  · refine mem_rowFilter.mpr (squeeze_zero (rowNorm_nonneg _) (fun n => ?_)
      (by simpa using h.div_const (min 1 ε)))
    rw [le_div_iff₀ (lt_min one_pos he), rowNorm, Finset.expect_mul]
    refine Finset.expect_le_expect fun i _ => ?_
    by_cases h : |a ⟨n, i⟩| < ε
    · simp [indicator, h]
    · simpa [indicator, h] using min_le_min_left 1 (not_lt.mp h)

def V : AddSubgroup Rows := (zeroAtFilterSubmodule ℤ (β := ℝ) rowFilter).toAddSubgroup

lemma isClosed_V : IsClosed (V : Set Rows) := by
  rw [show (V : Set Rows) = {a | Tendsto (rowNorm a) atTop (𝓝 0)} from Set.ext vanishes_iff]
  refine (LipschitzWith.uniformEquicontinuous (fun n (a : Rows) => rowNorm a n) 1 fun n =>
    .of_le_add fun a b => ?_).equicontinuous.isClosed_setOfPred_tendsto continuous_const
  exact (rowNorm_le_add (fun x => norm_le_norm_add_norm_sub' (a x) (b x)) n).trans
    (add_le_add le_rfl (le_dist a b n))

lemma separable_V : IsSeparable (V : Set Rows) := by
  refine ⟨range fun q : Cell →₀ ℚ => fun c => (q c : ℝ), countable_range _, fun a ha => ?_⟩
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((vanishes_iff a).mp ha).eventually_lt_const (half_pos he))
  choose q hq using fun c => exists_rat_near (a c) (half_pos he)
  refine ⟨_, ⟨.onFinset ((Finset.range N).sigma fun _ => .univ) (fun c => if c.1 < N then q c else 0)
    (by simp +contextual), rfl⟩, (dist_le fun n => ?_).trans_lt (half_lt_self he)⟩
  by_cases hn : n < N
  · exact Finset.expect_le Finset.univ_nonempty fun i _ =>
      min_le_of_right_le (by simpa [hn] using (hq ⟨n, i⟩).le)
  · simpa [rowNorm, hn] using (hN n (not_lt.mp hn)).le

instance : PolishSpace V := by
  have : CompleteSpace V := isClosed_V.completeSpace_coe
  have : SeparableSpace V := separable_V.separableSpace
  infer_instance

def coords : C(Point, ℝ) ≃+ ℝ × V where
  toFun f := (f .infinity, ⟨fun c => f (.cell c) - f .infinity,
    tendsto_sub_nhds_zero_iff.mpr ((continuous_point_iff _).mp f.continuous)⟩)
  invFun v := ⟨fun | .infinity => v.1 | .cell c => v.2.1 c + v.1, (continuous_point_iff _).mpr <|
    tendsto_sub_nhds_zero_iff.mp (by simpa only [add_sub_cancel_right] using! v.2.2)⟩
  left_inv f := ContinuousMap.ext fun x => by cases x; exacts [rfl, sub_add_cancel _ _]
  right_inv v := Prod.ext rfl (Subtype.ext (funext fun c => add_sub_cancel_right (v.2.1 c) v.1))
  map_add' _ _ := Prod.ext rfl (Subtype.ext (funext fun _ => add_sub_add_comm _ _ _ _))

lemma continuous_symm : Continuous coords.symm :=
  continuous_iff_continuousAt.mpr fun v => pointwise fun x => by
    cases x
    exacts [continuous_fst.tendsto v,
      (((eval_uc _).continuous.comp (continuous_subtype_val.comp continuous_snd)).add continuous_fst).tendsto v]

end
end BlockExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310647.main) := by
  intro h
  exact BlockExample.notPolish (h BlockExample.Point ⟨.induced BlockExample.coords inferInstance,
    fun s hs => ⟨_, hs.preimage BlockExample.continuous_symm,
      BlockExample.coords.toEquiv.preimage_symm_preimage s⟩,
    topologicalAddGroup_induced _, BlockExample.coords.toEquiv.polishSpace_induced⟩)
