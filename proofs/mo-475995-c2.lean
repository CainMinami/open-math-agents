import OMAStatements.S_mo_475995_c2
import Mathlib

namespace W475995
open OMA.S_mo_475995_c2 Filter Topology

private lemma net_iff {A : Type} (x : A → ℝ) (S : ℝ) : NetSum x S ↔ HasSum x S := by
  classical
  unfold NetSum HasSum
  rw [SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨b, hb⟩ := h (ε / 2) (by positivity)
    exact ⟨b, fun c hc => by rw [Real.dist_eq]; linarith [hb c hc]⟩
  · intro h ε hε
    obtain ⟨b, hb⟩ := h ε hε
    exact ⟨b, fun c hc => by have := hb c hc; rw [Real.dist_eq] at this; exact this.le⟩

private lemma exh_tendsto {A : Type} {a : ℕ → Finset A} (h : Exhausts a) : Tendsto a atTop atTop :=
  tendsto_atTop_finset_of_monotone h.1 h.2

private lemma build {A : Type} [Countable A] (Q : ℕ → Finset A → Finset A → Prop)
    (H : ∀ n s s', s ⊆ s' → ∃ t, s' ⊆ t ∧ Q n s t) :
    ∃ a, Exhausts a ∧ ∀ n, Q n (a n) (a (n + 1)) := by
  classical
  obtain ⟨_⟩ := nonempty_encodable A
  have H' : ∀ n s, ∃ t, s ∪ (Encodable.decode (α := A) n).toFinset ⊆ t ∧ Q n s t :=
    fun n s => H n s _ Finset.subset_union_left
  choose f hf hQ using H'
  let a : ℕ → Finset A := fun n => Nat.rec ∅ (fun n s => f n s) n
  have ha : ∀ n, a (n + 1) = f n (a n) := fun n => rfl
  refine ⟨a, ⟨monotone_nat_of_le_succ fun n => ?_, fun α => ⟨Encodable.encode α + 1, ?_⟩⟩, fun n => ?_⟩
  · rw [ha]; exact Finset.subset_union_left.trans (hf n (a n))
  · rw [ha]; exact hf _ _ (Finset.mem_union_right _ (by simp))
  · rw [ha]; exact hQ _ _

private lemma conv_summable {A : Type} [Countable A] (x : A → ℝ)
    (h : ∀ a, Exhausts a → ∃ S, SumAlong x a S) : Summable x := by
  classical
  by_contra hs
  rw [summable_iff_vanishing_norm] at hs
  push Not at hs
  obtain ⟨ε, hε, hs⟩ := hs
  obtain ⟨a, ha, hQ⟩ := build (fun _ s t => ε / 2 ≤ |∑ α ∈ t, x α - ∑ α ∈ s, x α|) (by
    intro n s s' hss
    obtain ⟨t, htd, ht⟩ := hs s'
    by_cases hc : ε / 2 ≤ |∑ α ∈ s', x α - ∑ α ∈ s, x α|
    · exact ⟨s', subset_rfl, hc⟩
    · refine ⟨s' ∪ t, Finset.subset_union_left, ?_⟩
      rw [Finset.sum_union htd.symm]
      rw [Real.norm_eq_abs] at ht
      push Not at hc
      have := abs_sub_abs_le_abs_sub (∑ α ∈ t, x α) (-(∑ α ∈ s', x α - ∑ α ∈ s, x α))
      rw [abs_neg] at this
      have e : ∑ α ∈ s', x α + ∑ α ∈ t, x α - ∑ α ∈ s, x α =
        ∑ α ∈ t, x α - -(∑ α ∈ s', x α - ∑ α ∈ s, x α) := by ring
      rw [e]; linarith)
  obtain ⟨S, hS⟩ := h a ha
  have h1 : Tendsto (fun n => |∑ α ∈ a (n + 1), x α - ∑ α ∈ a n, x α|) atTop (𝓝 |S - S|) :=
    ((hS.comp (tendsto_add_atTop_nat 1)).sub hS).abs
  have := ge_of_tendsto' h1 hQ
  simp at this
  linarith

private lemma greedy {A : Type} [DecidableEq A] (x : A → ℝ) (ε : ℝ) (hε : 0 < ε) (u : Finset A) :
    (∀ α ∈ u, 0 ≤ x α ∧ x α < ε) → ∀ c, 0 ≤ c → c ≤ ∑ α ∈ u, x α →
      ∃ v ⊆ u, |∑ α ∈ v, x α - c| < ε := by
  induction u using Finset.induction_on with
  | empty =>
    intro _ c h0 h1
    refine ⟨∅, subset_rfl, ?_⟩
    simp at h1 ⊢
    rw [abs_of_nonneg h0]; linarith
  | insert a u ha ih =>
    intro hx c h0 h1
    by_cases hc : c ≤ ∑ α ∈ u, x α
    · obtain ⟨v, hv, h⟩ := ih (fun α hα => hx α (Finset.mem_insert_of_mem hα)) c h0 hc
      exact ⟨v, hv.trans (Finset.subset_insert _ _), h⟩
    · refine ⟨insert a u, subset_rfl, ?_⟩
      have := hx a (Finset.mem_insert_self _ _)
      rw [abs_of_nonneg (by linarith)]
      rw [Finset.sum_insert ha]
      push Not at hc
      linarith

private lemma big {A : Type} [DecidableEq A] (x : A → ℝ) (hp : ¬ Summable fun α => max (x α) 0)
    (s : Finset A) (M : ℝ) : ∃ u, Disjoint u s ∧ (∀ α ∈ u, 0 ≤ x α) ∧ M ≤ ∑ α ∈ u, x α := by
  by_contra hcon
  push Not at hcon
  apply hp
  refine summable_of_sum_le (c := ∑ α ∈ s, max (x α) 0 + M) (fun α => le_max_right _ _) fun u => ?_
  have h1 := hcon ((u \ s).filter fun α => 0 ≤ x α)
    (Finset.disjoint_filter_filter_not s s (fun α => α ∈ s) |>.mono_left (by
      intro α hα; simp at hα ⊢; tauto) |> fun h => by
        rw [Finset.disjoint_left]; intro α hα; simp at hα; tauto)
    (fun α hα => (Finset.mem_filter.mp hα).2)
  have h2 : ∑ α ∈ u \ s, max (x α) 0 = ∑ α ∈ (u \ s).filter (fun α => 0 ≤ x α), x α := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (not_le.mp h).le
  have h3 : ∑ α ∈ u, max (x α) 0 ≤ ∑ α ∈ s ∪ (u \ s), max (x α) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro α hα; simp [hα]) fun _ _ _ => le_max_right _ _
  rw [Finset.sum_union Finset.disjoint_sdiff] at h3
  linarith

private lemma up {A : Type} [DecidableEq A] (x : A → ℝ) (hp : ¬ Summable fun α => max (x α) 0)
    (S ε : ℝ) (hε : 0 < ε) (s : Finset A) (hs : ∀ α ∉ s, |x α| < ε) (hle : ∑ α ∈ s, x α ≤ S) :
    ∃ t, s ⊆ t ∧ |∑ α ∈ t, x α - S| < ε := by
  obtain ⟨u, hd, h0, hM⟩ := big x hp s (S - ∑ α ∈ s, x α)
  obtain ⟨v, hv, h⟩ := greedy x ε hε u
    (fun α hα => ⟨h0 α hα, (le_abs_self _).trans_lt (hs α (Finset.disjoint_left.mp hd hα))⟩)
    (S - ∑ α ∈ s, x α) (by linarith) hM
  refine ⟨s ∪ v, Finset.subset_union_left, ?_⟩
  rw [Finset.sum_union (hd.mono_left hv).symm]
  convert h using 2; ring

private lemma approx {A : Type} [DecidableEq A] (x : A → ℝ) (h0 : Tendsto x cofinite (𝓝 0))
    (hp : ¬ Summable fun α => max (x α) 0) (hn : ¬ Summable fun α => max (-x α) 0)
    (S ε : ℝ) (hε : 0 < ε) (s : Finset A) :
    ∃ t, s ⊆ t ∧ |∑ α ∈ t, x α - S| < ε := by
  have hf : {α | ¬ |x α| < ε}.Finite := by
    have := (Metric.tendsto_nhds.mp h0) ε hε
    simpa [Filter.eventually_cofinite, Real.dist_eq] using this
  have hs' : ∀ α ∉ s ∪ hf.toFinset, |x α| < ε := by
    intro α hα
    by_contra hc
    exact hα (Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact hc))
  rcases le_total (∑ α ∈ s ∪ hf.toFinset, x α) S with hle | hle
  · obtain ⟨t, h1, h2⟩ := up x hp S ε hε _ hs' hle
    exact ⟨t, Finset.subset_union_left.trans h1, h2⟩
  · obtain ⟨t, h1, h2⟩ := up (fun α => - x α) hn (-S) ε hε (s ∪ hf.toFinset)
      (fun α hα => by rw [abs_neg]; exact hs' α hα) (by rw [Finset.sum_neg_distrib]; linarith)
    refine ⟨t, Finset.subset_union_left.trans h1, ?_⟩
    rw [Finset.sum_neg_distrib, ← abs_neg] at h2
    convert h2 using 2; ring

private lemma pos_ns {A : Type} (x : A → ℝ) (hs : ¬ Summable x) (a : ℕ → Finset A) (ha : Exhausts a)
    (S : ℝ) (hS : SumAlong x a S) : ¬ Summable fun α => max (x α) 0 := by
  intro hp
  apply hs
  have h1 : Tendsto (fun n => ∑ α ∈ a n, max (x α) 0) atTop (𝓝 (∑' α, max (x α) 0)) :=
    hp.hasSum.comp (exh_tendsto ha)
  have h2 : Tendsto (fun n => ∑ α ∈ a n, (max (x α) 0 - x α)) atTop (𝓝 (∑' α, max (x α) 0 - S)) := by
    simp_rw [Finset.sum_sub_distrib]; exact h1.sub hS
  have hnn : ∀ α, 0 ≤ max (x α) 0 - x α := fun α => sub_nonneg.mpr (le_max_left _ _)
  have hmono : Monotone (fun n => ∑ α ∈ a n, (max (x α) 0 - x α)) := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (ha.1 hmn) fun _ _ _ => hnn _
  have h3 : Summable fun α => max (x α) 0 - x α := by
    refine summable_of_sum_le hnn (c := ∑' α, max (x α) 0 - S) fun u => ?_
    obtain ⟨n, hn⟩ := ((exh_tendsto ha).eventually (eventually_ge_atTop u)).exists
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => hnn _).trans (hmono.ge_of_tendsto h2 n)
  simpa using hp.sub h3

end W475995

open W475995 Filter Topology OMA.S_mo_475995_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_475995_c2.main := by
  classical
  intro A _ x
  refine ⟨fun S => ⟨fun h a ha => ((net_iff x S).mp h).comp (exh_tendsto ha), fun h => ?_⟩,
    ⟨fun h => (conv_summable x h).abs, fun h a ha => ⟨_, h.of_abs.hasSum.comp (exh_tendsto ha)⟩⟩, ?_⟩
  · have hs := conv_summable x fun a ha => ⟨S, h a ha⟩
    obtain ⟨a, ha, -⟩ := build (A := A) (fun _ _ _ => True) fun _ _ s' _ => ⟨s', subset_rfl, trivial⟩
    have := tendsto_nhds_unique (hs.hasSum.comp (exh_tendsto ha)) (h a ha)
    rw [net_iff, ← this]; exact hs.hasSum
  · rintro h0 hns ⟨a, S0, ha, hS0⟩ S
    have hns' : ¬ Summable x := fun h => hns h.abs
    have hp := pos_ns x hns' a ha S0 hS0
    have hn := pos_ns (fun α => - x α) (fun h => hns' (by simpa using h.neg)) a ha (-S0)
      (by unfold SumAlong; simp_rw [Finset.sum_neg_distrib]; exact hS0.neg)
    obtain ⟨b, hb, hQ⟩ := build (fun n _ t => |∑ α ∈ t, x α - S| < 1 / ((n : ℝ) + 1))
      fun n _ s' _ => approx x h0 hp hn S _ (by positivity) s'
    refine ⟨b, hb, ?_⟩
    unfold SumAlong
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hQ n).le) tendsto_one_div_add_atTop_nhds_zero_nat
