import OMAStatements.S_mo_247806_c2

open Filter Topology OMA.S_mo_247806_c2

namespace CompositeContinuation

private theorem splitSeries {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 + (P s + C s) := by
  let f (n : ℕ) := 1 / ((n : ℂ) + 2) ^ s
  have h := Complex.summable_one_div_nat_cpow.mpr hs
  have hf : Summable f := by
    simpa [f] using (summable_nat_add_iff 2).mpr h
  have hp : Summable (fun n : ℕ => if (n + 2).Prime then f n else 0) := by
    apply (hf.indicator {n : ℕ | (n + 2).Prime}).congr
    intro n
    by_cases hn : (n + 2).Prime <;> simp [Set.indicator, hn]
  have hc : Summable (fun n : ℕ => if (n + 2).Prime then 0 else f n) := by
    apply (hf.indicator {n : ℕ | ¬ (n + 2).Prime}).congr
    intro n
    by_cases hn : (n + 2).Prime <;> simp [Set.indicator, hn]
  have h1 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    simpa using (summable_nat_add_iff 1).mpr h
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, h1.tsum_eq_zero_add]
  unfold P C
  rw [← hp.tsum_add hc]
  congr 1
  · simp
  apply tsum_congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, f]
  split <;> simp [add_assoc, one_add_one_eq_two]

private noncomputable def R : ℂ → ℂ :=
  Function.update (fun z : ℂ => riemannZeta z - 1 / (z - 1)) 1
    (Real.eulerMascheroniConstant : ℂ)

private theorem reg {z : ℂ} (h : z ≠ 1) :
    R z = riemannZeta z - 1 / (z - 1) :=
  Function.update_of_ne h _ _

private theorem regular (a : ℂ) : AnalyticAt ℂ R a := by
  have away : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ R z := by
    intro z hz
    have h : AnalyticAt ℂ (fun t : ℂ => riemannZeta t - 1 / (t - 1)) z :=
      (analyticOn_riemannZeta z hz).sub
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz))
    apply h.congr
    filter_upwards [eventually_ne_nhds hz] with t ht using (reg ht).symm
  by_cases ha : a = 1
  · subst a
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz using (away z hz).differentiableAt
    · exact continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div
  exact away a ha

private theorem mero (a : ℂ) : MeromorphicAt riemannZeta a := by
  have h : MeromorphicAt (fun z : ℂ => R z + 1 / (z - 1)) a :=
    (regular a).meromorphicAt.add ((MeromorphicAt.const 1 a).div
      (analyticAt_id.sub analyticAt_const).meromorphicAt)
  apply h.congr
  filter_upwards [Function.update_eventuallyEq_nhdsNE
    (fun z : ℂ => riemannZeta z - 1 / (z - 1)) 1 a (Real.eulerMascheroniConstant : ℂ)]
      with z hz
  change R z = _ at hz
  rw [hz]
  ring

private noncomputable def T (f : ℂ → ℂ) (z : ℂ) := riemannZeta z - 1 - f z

private theorem transport {F G : ℂ → ℂ} (base : G =ᶠ[𝓝[≠] (2 : ℂ)] T F)
    {a f} (h : Branch F a f) : Branch G a (T f) := by
  induction h with
  | start => exact Branch.start.change base
  | change _ e ih =>
    apply ih.change
    filter_upwards [e] with z hz
    simp only [T, hz]
  | chart _ ho hc ha hb hm ih =>
    refine ih.chart ho hc ha hb ?_
    exact fun z hz => ((mero z).sub (MeromorphicAt.const 1 z)).sub (hm z hz)

private theorem forward {a f} (h : Branch P a f) : Branch C a (T f) := by
  apply transport _ h
  have e : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with z hz
  simp only [T, splitSeries hz]
  ring

private theorem backward {a f} (h : Branch C a f) : Branch P a (T f) := by
  apply transport _ h
  have e : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with z hz
  simp only [T, splitSeries hz]
  ring

private theorem transferLog {a c} (h : LogModel P a c 0) : LogModel C a (-c) 1 := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨fun z => R z - 1 - A z, ((regular a).sub analyticAt_const).sub hA, ?_⟩
  have ne : ∀ᶠ w in 𝓝[≠] a, w ≠ (1 : ℂ) := by
    by_cases ha : a = 1
    · subst a
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds ha).filter_mono nhdsWithin_le_nhds
  filter_upwards [h, ne] with w hw hw1
  obtain ⟨L, hL, he, hb⟩ := hw
  refine ⟨L, hL, he, (forward hb).change ?_⟩
  filter_upwards [(eventually_ne_nhds hw1).filter_mono nhdsWithin_le_nhds] with z hz
  simp only [T, reg hz]
  ring

end CompositeContinuation

open CompositeContinuation

theorem OMA.solution : type_of% @OMA.S_mo_247806_c2.main := by
  refine ⟨?_, riemannZeta_residue_one, ?_⟩
  · intro a f
    refine ⟨fun h => forward h, fun h => (backward h).change ?_⟩
    filter_upwards with z
    simp only [T]
    ring
  · intro S c one domain logs
    refine ⟨?_, fun a ha => transferLog (logs a ha).2.2⟩
    intro a
    constructor
    · rw [← (domain a).1]
      exact ⟨fun ⟨_, h⟩ => ⟨_, backward h⟩, fun ⟨_, h⟩ => ⟨_, forward h⟩⟩
    intro f hf
    have hb := backward hf
    have ha : a ≠ 1 := fun e => ((domain a).1.mp ⟨_, hb⟩).2 (e.symm ▸ one)
    obtain ⟨g, hg, he⟩ := (domain a).2 _ hb
    refine ⟨T g, ((analyticOn_riemannZeta a ha).sub analyticAt_const).sub hg, ?_⟩
    filter_upwards [he] with z hz
    simp only [T, ← hz]
    ring
