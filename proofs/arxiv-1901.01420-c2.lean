import OMAStatements.S_arxiv_1901_01420_c2
import Mathlib

namespace GW1901

open Topology Set OMA.S_arxiv_1901_01420_c2

/-- A strategy that only looks at the last move and the number of moves. -/
theorem answer_last {M X : Type} (m₀ : M) (f : ℕ → M → Set X) (u : ℕ → M) (n : ℕ) :
    answer (fun l : List M => f l.length (l.getLastD m₀)) u n = f (n + 1) (u n) := by
  have h : (List.ofFn fun i : Fin (n + 1) => u i) = (List.ofFn fun i : Fin n => u i) ++ [u n] := by
    rw [List.ofFn_succ']; simp
  simp only [answer]
  rw [h]; simp

/-- general criterion: a choice `f` of smaller neighborhoods that forces nonempty intersections -/
theorem strong_of {X : Type} [TopologicalSpace X] (f : ℕ → Set X × X → Set X)
    (h1 : ∀ n U x, IsOpen U → x ∈ U → IsOpen (f n (U, x)) ∧ x ∈ f n (U, x) ∧ f n (U, x) ⊆ U)
    (h2 : ∀ (U : ℕ → Set X) (x : ℕ → X),
      (∀ n, IsOpen (U n) ∧ x n ∈ U n ∧ U (n + 1) ⊆ f (n + 1) (U n, x n)) → (⋂ n, U n).Nonempty) :
    StrongChoquet X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => ∅, fun U x => (hX.false (x 0)).elim⟩
  · refine ⟨fun l => f l.length (l.getLastD (∅, x₀)), fun U x => ?_⟩
    have e := answer_last ((∅ : Set X), x₀) f (fun n => (U n, x n))
    refine ⟨fun n hn _ => ?_, fun h => ?_⟩
    · rw [e]; exact h1 _ _ _ (hn n le_rfl).1 (hn n le_rfl).2
    · refine h2 U x fun n => ?_
      have := h n
      rwa [e] at this

theorem strong_imp {X : Type} [TopologicalSpace X] (h : StrongChoquet X) : Choquet X := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨fun _ => ∅, fun U => ⟨fun n hn _ => ?_, fun h => ?_⟩⟩
    · exact (hX.false (hn n le_rfl).2.some).elim
    · exact (hX.false (h 0).2.1.some).elim
  · obtain ⟨s, hs⟩ := h
    let p : Set X → X := fun U => if h : U.Nonempty then h.some else x₀
    have hp : ∀ U : Set X, U.Nonempty → p U ∈ U := by
      intro U hU; simp only [p, hU, dif_pos]; exact hU.some_mem
    refine ⟨fun l => s (l.map fun U => (U, p U)), fun U => ?_⟩
    have e : ∀ n, answer (fun l : List (Set X) => s (l.map fun U => (U, p U))) U n =
        answer s (fun n => (U n, p (U n))) n := by
      intro n; simp only [answer, List.map_ofFn]; rfl
    obtain ⟨h1, h2⟩ := hs U fun n => p (U n)
    refine ⟨fun n hn hk => ?_, fun h => ?_⟩
    · rw [e]
      have := h1 n (fun k hkn => ⟨(hn k hkn).1, hp _ (hn k hkn).2⟩) fun k hkn => by
        have := hk k hkn; rwa [e] at this
      exact ⟨this.1, ⟨_, this.2.1⟩, this.2.2⟩
    · refine h2 fun n => ?_
      have := h n
      rw [e] at this
      exact ⟨this.1, hp _ this.2.1, this.2.2⟩

theorem shrink {X : Type} [TopologicalSpace X] [RegularSpace X] {U N : Set X} {x : X} (hU : IsOpen U)
    (hx : x ∈ U) (hN : N ∈ 𝓝 x) : ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ closure V ⊆ U := by
  obtain ⟨C, ⟨hC, hCc⟩, hCs⟩ := (closed_nhds_basis x).mem_iff.1 (Filter.inter_mem (hU.mem_nhds hx) hN)
  exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hC,
    interior_subset.trans (hCs.trans inter_subset_right),
    (closure_minimal interior_subset hCc).trans (hCs.trans inter_subset_left)⟩

theorem strong_feebly (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (h : LocallyFeeblyCompactGroup G) : StrongChoquet G := by
  classical
  obtain ⟨W, hW, hWO⟩ := h
  have hN : ∀ x : G, {y | x⁻¹ * y ∈ W} ∈ 𝓝 x := by
    intro x
    have hc : ContinuousAt (fun y : G => x⁻¹ * y) x := by fun_prop
    exact hc.preimage_mem_nhds (by simpa using hW)
  have hch : ∀ q : Set G × G, ∃ V : Set G, IsOpen q.1 → q.2 ∈ q.1 →
      IsOpen V ∧ q.2 ∈ V ∧ V ⊆ {y | q.2⁻¹ * y ∈ W} ∧ closure V ⊆ q.1 := by
    rintro ⟨U, x⟩
    by_cases h : IsOpen U ∧ x ∈ U
    · obtain ⟨V, hV⟩ := shrink h.1 h.2 (hN x)
      exact ⟨V, fun _ _ => hV⟩
    · exact ⟨∅, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose V hV using hch
  refine strong_of (fun _ q => V q) (fun _ U x hU hx => ?_) fun U x hUx => ?_
  · obtain ⟨h1, h2, -, h4⟩ := hV (U, x) hU hx
    exact ⟨h1, h2, subset_closure.trans h4⟩
  · have hVn : ∀ n, _ := fun n => hV (U n, x n) (hUx n).1 (hUx n).2.1
    have hdec : ∀ n, V (U (n + 1), x (n + 1)) ⊆ V (U n, x n) := fun n =>
      (subset_closure.trans (hVn (n + 1)).2.2.2).trans (hUx n).2.2
    have h0 : ∀ n, V (U n, x n) ⊆ V (U 0, x 0) := by
      intro n
      induction n with
      | zero => exact subset_rfl
      | succ n ih => exact (hdec n).trans ih
    obtain ⟨z, hz⟩ := hWO (fun n => (fun y => x 0 * y) ⁻¹' V (U n, x n)) fun n => by
      refine ⟨(hVn n).1.preimage (by fun_prop), ⟨(x 0)⁻¹ * x n, ?_⟩, ?_, preimage_mono (hdec n)⟩
      · simpa using (hVn n).2.1
      · intro y hy
        have := (hVn 0).2.2.1 (h0 n hy)
        simpa using this
    refine ⟨x 0 * z, mem_iInter.2 fun n => (hVn n).2.2.2 ?_⟩
    have h3 := mem_iInter.1 hz n
    exact map_mem_closure (f := fun y => x 0 * y) (by fun_prop) h3 fun y hy => hy

theorem feebly_of_compact (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (h : LocallyCompactSpace G) : LocallyFeeblyCompactGroup G := by
  obtain ⟨W, hW, hW1⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨W, hW1, fun O hO => ?_⟩
  have hsub : ∀ n, closure (O n) ⊆ closure W := fun n => closure_mono (hO n).2.2.1
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => closure_mono (hO n).2.2.2) (fun n => (hO n).2.1.closure)
    (hW.closure.of_isClosed_subset isClosed_closure (hsub 0)) fun n => isClosed_closure

theorem strong_metric (X : Type) [TopologicalSpace X] (h : TopologicalSpace.IsCompletelyMetrizableSpace X) :
    StrongChoquet X := by
  classical
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hch : ∀ (n : ℕ) (q : Set X × X), ∃ V : Set X, IsOpen q.1 → q.2 ∈ q.1 →
      IsOpen V ∧ q.2 ∈ V ∧ V ⊆ Metric.ball q.2 (1 / ((n : ℝ) + 1)) ∧ closure V ⊆ q.1 := by
    rintro n ⟨U, x⟩
    by_cases h : IsOpen U ∧ x ∈ U
    · obtain ⟨V, hV⟩ := shrink h.1 h.2 (Metric.ball_mem_nhds x (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      exact ⟨V, fun _ _ => hV⟩
    · exact ⟨∅, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose V hV using hch
  refine strong_of V (fun n U x hU hx => ?_) fun U x hUx => ?_
  · obtain ⟨h1, h2, -, h4⟩ := hV n (U, x) hU hx
    exact ⟨h1, h2, subset_closure.trans h4⟩
  · have hVn : ∀ n, _ := fun n => hV (n + 1) (U n, x n) (hUx n).1 (hUx n).2.1
    have hUanti : Antitone U := antitone_nat_of_succ_le fun n =>
      (hUx n).2.2.trans (subset_closure.trans (hVn n).2.2.2)
    have hmem : ∀ n m, n < m → x m ∈ V (n + 1) (U n, x n) := fun n m hnm =>
      (hUx n).2.2 (hUanti (Nat.succ_le_of_lt hnm) (hUx m).2.1)
    have hmem' : ∀ n m, n ≤ m → x m ∈ V (n + 1) (U n, x n) := fun n m hnm => by
      rcases hnm.eq_or_lt with rfl | h
      · exact (hVn n).2.1
      · exact hmem n m h
    have hcau : CauchySeq x := by
      refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / (((n + 1 : ℕ) : ℝ) + 1))) ?_ ?_
      · intro n m N hn hm
        have h1 := (hVn N).2.2.1 (hmem' N n hn)
        have h2 := (hVn N).2.2.1 (hmem' N m hm)
        rw [Metric.mem_ball] at h1 h2
        have := dist_triangle_right (x n) (x m) (x N)
        linarith
      · have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        simpa using h3.const_mul 2
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨z, mem_iInter.2 fun n => (hVn n).2.2.2 ?_⟩
    exact mem_closure_of_tendsto hz ((Filter.eventually_ge_atTop n).mono fun m hm => hmem' n m hm)

end GW1901

open GW1901 OMA.S_arxiv_1901_01420_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01420_c2.main := by
  refine ⟨fun G _ _ _ h => ?_, fun G _ _ _ h => strong_imp h⟩
  have hs : StrongChoquet G := by
    rcases h with h | h | h
    · exact strong_feebly G (feebly_of_compact G h)
    · exact strong_feebly G h
    · exact strong_metric G h
  exact ⟨hs, strong_imp hs⟩
