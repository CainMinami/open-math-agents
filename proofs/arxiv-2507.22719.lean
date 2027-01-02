import OMAStatements.S_arxiv_2507_22719
import Mathlib
/-!
# Proof of Conjecture 5.6 of arXiv 2507.22719

Every vertex label is at most `n` in `G_n` and `2^r` divides every path count `p(v, r)`.
Summing over all vertices, the total number of length-`r` paths to label `n` in `G_n` is
`2^r * C(2n - r, n)`, by induction on `n` through the growth step. Then the right-hand side is
`2 ∑_{r ≤ n} C(2n - r, n) = 2 C(2n + 1, n) = C(2n + 2, n + 1)`.

This argument is the kernel-checked proof
`D5/S3/Combinatorics/Graph/SuperCatalanActionGraphRecurrence` in the repository
the-omega-institute/trureturing (Copyright the Omega Institute contributors, Apache-2.0),
used under Apache-2.0 and adapted to this statement.
-/

namespace OMA.P_arxiv_2507_22719

open OMA.S_arxiv_2507_22719 Finset Nat Function
open List hiding range

def Q (n : ℕ) : Tree → Prop
  | .node a cs => a ≤ n ∧ (∀ r, 2 ^ r ∣ paths (.node a cs) r n) ∧ ∀ c ∈ cs, Q n c

def T (r k : ℕ) : Tree → ℚ
  | .node a cs => paths (.node a cs) r k + (cs.map (T r k)).sum

theorem swap (cs : List Tree) (n) (f : Tree → ℕ → ℚ) :
    (cs.map fun c => ∑ i ∈ range n, f c i).sum = ∑ i ∈ range n, (cs.map (f · i)).sum :=
  Multiset.sum_map_sum (m := (cs : Multiset Tree))

theorem leaf (n) : Q n (.node n []) := by
  rw [Q]; exact ⟨le_rfl, fun r => by cases r <;> simp [paths], by simp⟩

theorem step (n : ℕ) : ∀ t, Q n t →
    Q (n + 1) (grow n t) ∧ paths (grow n t) 0 (n + 1) = 0 ∧
    (∀ r, (paths (grow n t) (r + 1) (n + 1) : ℚ) =
      ∑ i ∈ range (n + 1), (2 / 2 ^ i : ℚ) * paths t (r + i) n) ∧
    (∀ r, T r (n + 1) (grow n t) = ∑ i ∈ range (n + 1), (2 / 2 ^ i : ℚ) * T (r - 1 + i) n t) ∧
    ∀ r, ∑ v ∈ range (n + 1), (pathsFrom t r v n : ℚ) = T r n t
  | .node a cs, h => by
    rw [Q] at h
    obtain ⟨ha, hd, hc⟩ := h
    have ih := fun c m => step n c (hc c m)
    have e : ∀ cs, grow n (.node a cs) = .node a (cs.map (grow n) ++
        replicate (∑ r ∈ range (n + 1), paths (.node a cs) r n * 2 / 2 ^ r)
          (.node (n + 1) [])) := fun cs => by
      simp only [grow]; congr 2; induction cs <;> simp [*, grow]
    have hM : ((∑ r ∈ range (n + 1), paths (.node a cs) r n * 2 / 2 ^ r : ℕ) : ℚ) =
        ∑ i ∈ range (n + 1), (2 / 2 ^ i : ℚ) * paths (.node a cs) i n := by
      rw [cast_sum]
      exact sum_congr rfl fun i _ => by
        rw [cast_div_charZero ((hd i).mul_right 2)]; push_cast; ring
    have h0 : paths (grow n (.node a cs)) 0 (n + 1) = 0 := by
      rw [e, paths]; exact if_neg (by omega)
    have h1 : ∀ r, (paths (grow n (.node a cs)) (r + 1) (n + 1) : ℚ) =
        ∑ i ∈ range (n + 1), (2 / 2 ^ i : ℚ) * paths (.node a cs) (r + i) n := by
      intro r
      rw [e, paths]
      simp only [map_append, List.map_map, comp_def, List.sum_append, map_replicate,
        sum_replicate, smul_eq_mul, cast_add, cast_mul, cast_list_sum]
      cases r with
      | zero =>
        rw [map_congr_left fun c m => by rw [(ih c m).2.1, cast_zero]]
        simp [paths, hM]
      | succ r =>
        rw [map_congr_left fun c m => (ih c m).2.2.1 r, swap]
        simp [paths, add_right_comm, cast_list_sum, sum_map_mul_left, comp_def]
    refine ⟨?_, h0, h1, fun r => ?_, fun r => ?_⟩
    · rw [e, Q]
      refine ⟨by omega, fun r => ?_, forall_mem_append.2
        ⟨forall_mem_map.2 fun c m => (ih c m).1, fun x m => eq_of_mem_replicate m ▸ leaf _⟩⟩
      cases r with
        | zero => simp
        | succ r =>
          rw [← e]
          choose q hq using hd
          refine ⟨∑ i ∈ range (n + 1), q (r + i), ?_⟩
          qify
          rw [h1, mul_sum]
          exact sum_congr rfl fun i _ => by rw [hq]; push_cast; rw [pow_add, pow_succ]; field_simp
    · simp only [e, T, map_append, List.map_map, comp_def, List.sum_append, map_replicate,
        sum_replicate, map_congr_left fun c m => (ih c m).2.2.2.1 r, swap, map_nil, sum_nil,
        add_zero, nsmul_eq_mul, mul_add, sum_add_distrib, sum_map_mul_left]
      rw [← e]
      cases r with
      | zero => simp [h0, paths, hM, add_comm]
      | succ r => simp [h1, paths]
    · have f : ∀ cs v, pathsFrom (.node a cs) r v n =
          (if a = v then paths (.node a cs) r n else 0) + (cs.map (pathsFrom · r v n)).sum :=
        fun cs v => by simp only [pathsFrom]; congr 2; induction cs <;> simp [*]
      have : a < n + 1 := by omega
      simp [f, T, sum_add_distrib, cast_list_sum, this, comp_def]
      rw [← swap, map_congr_left fun c m => (ih c m).2.2.2.2 r]

theorem good : ∀ n, Q n (G n)
  | 0 => leaf 0
  | n + 1 => (step n _ (good n)).1

theorem closed (n r : ℕ) : T r n (G n) =
    2 ^ r * if r ≤ n then ((2 * n - r).choose n : ℚ) else 0 := by
  induction n generalizing r with
  | zero => cases r <;> simp [G, T, paths]
  | succ n ih =>
    have key (r) : (∑ i ∈ range (n + 1), if r + i ≤ n then (2 * n - (r + i)).choose n else 0) =
        if r ≤ n then (2 * n + 1 - r).choose (n + 1) else 0 := by
      rw [← sum_filter, show (range (n + 1)).filter (r + · ≤ n) = range (n + 1 - r) by
        ext; simp; omega]
      split_ifs
      · have := sum_range_add_choose (n - r) n
        rw [show n - r + n + 1 = 2 * n + 1 - r by omega, ← sum_range_reflect,
          show n - r + 1 = n + 1 - r by omega] at this
        rw [← this]
        exact sum_congr rfl fun i hi => by simp at hi; congr 1; omega
      · simp [show n + 1 - r = 0 by omega]
    rw [G, (step n _ (good n)).2.2.2.1]
    have main (r) : ∑ i ∈ range (n + 1), (2 / 2 ^ i : ℚ) * T (r + i) n (G n) =
        2 ^ (r + 1) * ((if r ≤ n then (2 * n + 1 - r).choose (n + 1) else 0 : ℕ) : ℚ) := by
      rw [← key, cast_sum, mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [ih, pow_add, pow_succ]; push_cast; field_simp
    rcases r with _ | r
    · have : (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose (n + 1) := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, choose_succ_succ, choose_symm_half]
        omega
      rw [Nat.zero_sub, main]
      simp [this]
    · rw [Nat.add_sub_cancel, main, show 2 * (n + 1) - (r + 1) = 2 * n + 1 - r by omega]
      simp

end OMA.P_arxiv_2507_22719

open OMA.P_arxiv_2507_22719 OMA.S_arxiv_2507_22719 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22719.main := by
  intro n
  have h := (closed (n + 1) 0).symm.trans ((step n _ (good n)).2.2.2.1 0)
  simpa [S, two_mul, Nat.cast_add_choose, K, (step n _ (good n)).2.2.2.2] using h
