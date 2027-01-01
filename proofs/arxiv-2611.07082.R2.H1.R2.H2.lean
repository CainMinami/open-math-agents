import OMAReductions.R_arxiv_2611_07082_R2_H1_R2

open Finset
open scoped BigOperators

namespace OMA.SparseHalfH2

-- ============================================================================
-- Section 1: Adjacency indicator and basic triangle-free regular graph sums
-- ============================================================================

private def adjR {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (x y : V) : ℝ :=
  if T.Adj x y then 1 else 0

private lemma adjR_symm {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (x y : V) :
    adjR T x y = adjR T y x := by
  simp only [adjR, T.adj_comm]

private lemma adjR_self {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) :
    adjR T x x = 0 := by
  simp [adjR]

private lemma adjR_sq {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (x y : V) :
    adjR T x y * adjR T x y = adjR T x y := by
  unfold adjR; split_ifs <;> ring

private lemma adjR_nonneg {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (x y : V) :
    0 ≤ adjR T x y := by
  unfold adjR; split_ifs <;> norm_num

private lemma adjR_le_one {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (x y : V) :
    adjR T x y ≤ 1 := by
  unfold adjR; split_ifs <;> norm_num

private lemma adjMatrix_eq_adjR {V : Type} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (x y : V) : T.adjMatrix ℝ x y = adjR T x y := by
  simp [SimpleGraph.adjMatrix_apply, adjR]

private lemma not_adj_of_common_nb {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (htf : T.CliqueFree 3) {u x y : V}
    (hux : T.Adj u x) (huy : T.Adj u y) : ¬ T.Adj x y := by
  intro hxy
  have hcl : T.IsNClique 3 ({u, x, y} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hux
      · exact huy
      · exact hux.symm
      · exact absurd rfl hab
      · exact hxy
      · exact huy.symm
      · exact hxy.symm
      · exact absurd rfl hab
    · have h1 : u ≠ x := hux.ne
      have h2 : u ≠ y := huy.ne
      have h3 : x ≠ y := hxy.ne
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h3]
      · simp [h1, h2]
  exact htf _ hcl

private lemma adjR_tri_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (x y z : V) :
    adjR T x y * adjR T y z * adjR T z x = 0 := by
  unfold adjR
  split_ifs with h1 h2 h3
  · exact absurd h2 (not_adj_of_common_nb htf h1 h3.symm)
  all_goals ring

private lemma card_neighborFinset_eq {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {d : ℕ}
    (hreg : T.IsRegularOfDegree d) (x : V) : (T.neighborFinset x).card = d := hreg x

private lemma sum_adjR_row {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d) (x : V) :
    (∑ y : V, adjR T x y) = (d : ℝ) := by
  unfold adjR
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : Finset.univ.filter (fun y => T.Adj x y) = T.neighborFinset x := by
    ext y; simp [T.mem_neighborFinset]
  rw [hfilt, card_neighborFinset_eq hreg x]

private lemma sum_adjR_col {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d) (y : V) :
    (∑ x : V, adjR T x y) = (d : ℝ) := by
  simp_rw [adjR_symm T _ y]
  exact sum_adjR_row T hreg y

private def cn {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (u v : V) : ℝ :=
  ∑ x : V, adjR T u x * adjR T v x

private def cn3 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) : ℝ :=
  ∑ x : V, adjR T u x * adjR T v x * adjR T w x

private def p3 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (u v : V) : ℝ :=
  ∑ x : V, ∑ y : V, adjR T u x * adjR T x y * adjR T y v

private def sumT4 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℝ :=
  ∑ u : V, ∑ v : V, cn T u v ^ 2

private def sumK23 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℝ :=
  ∑ u : V, ∑ v : V, cn T u v ^ 3

private def sumC5 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℝ :=
  ∑ u : V, ∑ v : V, ∑ w : V, adjR T u v * cn T u w * cn T v w

private lemma cn_symm {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (u v : V) :
    cn T u v = cn T v u := by
  unfold cn; refine Finset.sum_congr rfl fun x _ => by ring

private lemma cn_eq_card_inter {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (u v : V) :
    cn T u v = ((T.neighborFinset u ∩ T.neighborFinset v).card : ℝ) := by
  unfold cn adjR
  have h1 : ∀ x : V, (if T.Adj u x then (1 : ℝ) else 0) * (if T.Adj v x then (1 : ℝ) else 0) =
      if x ∈ T.neighborFinset u ∩ T.neighborFinset v then (1 : ℝ) else 0 := by
    intro x
    by_cases hu : T.Adj u x <;> by_cases hv : T.Adj v x <;>
      simp [hu, hv, T.mem_neighborFinset]
  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma adjR_mul_cn_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u v : V) :
    adjR T u v * cn T u v = 0 := by
  unfold cn
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := adjR_tri_eq_zero htf u v x
  rw [adjR_symm T x u] at h
  linarith

private lemma adjR_mul_cn3_eq_zero_12 {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u v w : V) :
    adjR T u v * cn3 T u v w = 0 := by
  unfold cn3
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := adjR_tri_eq_zero htf u v x
  rw [adjR_symm T x u] at h
  have h2 : adjR T u v * (adjR T u x * adjR T v x * adjR T w x) =
      (adjR T u v * adjR T v x * adjR T u x) * adjR T w x := by ring
  rw [h2, h, zero_mul]

private lemma adjR_mul_cn3_eq_zero_13 {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u v w : V) :
    adjR T u w * cn3 T u v w = 0 := by
  unfold cn3
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := adjR_tri_eq_zero htf u w x
  rw [adjR_symm T x u] at h
  have h2 : adjR T u w * (adjR T u x * adjR T v x * adjR T w x) =
      (adjR T u w * adjR T w x * adjR T u x) * adjR T v x := by ring
  rw [h2, h, zero_mul]

private lemma adjR_mul_cn3_eq_zero_23 {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u v w : V) :
    adjR T v w * cn3 T u v w = 0 := by
  unfold cn3
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := adjR_tri_eq_zero htf v w x
  rw [adjR_symm T x v] at h
  have h2 : adjR T v w * (adjR T u x * adjR T v x * adjR T w x) =
      (adjR T v w * adjR T w x * adjR T v x) * adjR T u x := by ring
  rw [h2, h, zero_mul]

private lemma p3_self_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u : V) :
    p3 T u u = 0 := by
  unfold p3
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  exact adjR_tri_eq_zero htf u x y

private lemma p3_symm {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (u v : V) :
    p3 T u v = p3 T v u := by
  unfold p3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [adjR_symm T u x, adjR_symm T x y, adjR_symm T y v]
  ring

private lemma sum_cn_row {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d) (u : V) :
    (∑ v : V, cn T u v) = (d : ℝ) ^ 2 := by
  unfold cn
  rw [Finset.sum_comm]
  have h1 : ∀ x : V, (∑ v : V, adjR T u x * adjR T v x) = adjR T u x * (d : ℝ) := fun x => by
    rw [← Finset.mul_sum, sum_adjR_col T hreg x]
  simp_rw [h1, ← Finset.sum_mul, sum_adjR_row T hreg u]
  ring

private lemma sum_cn_all {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, cn T u v) = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by
  simp_rw [sum_cn_row T hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_p3_all {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, p3 T u v) = (Fintype.card V : ℝ) * (d : ℝ) ^ 3 := by
  unfold p3
  have h1 : ∀ u : V, (∑ v : V, ∑ x : V, ∑ y : V, adjR T u x * adjR T x y * adjR T y v) =
      (d : ℝ) ^ 3 := by
    intro u
    rw [Finset.sum_comm]
    have h2 : ∀ x : V, (∑ v : V, ∑ y : V, adjR T u x * adjR T x y * adjR T y v) =
        adjR T u x * (d : ℝ) ^ 2 := by
      intro x
      rw [Finset.sum_comm]
      have h3 : ∀ y : V, (∑ v : V, adjR T u x * adjR T x y * adjR T y v) =
          adjR T u x * adjR T x y * (d : ℝ) := fun y => by
        rw [← Finset.mul_sum, sum_adjR_row T hreg y]
      simp_rw [h3, ← Finset.sum_mul, ← Finset.mul_sum, sum_adjR_row T hreg x]
      ring
    simp_rw [h2, ← Finset.sum_mul, sum_adjR_row T hreg u]
    ring
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_adjR_mul_p3 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    (∑ u : V, ∑ v : V, adjR T u v * p3 T u v) = sumT4 T := by
  unfold p3 sumT4 cn
  calc ∑ u : V, ∑ v : V, adjR T u v * ∑ x : V, ∑ y : V, adjR T u x * adjR T x y * adjR T y v
      = ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V, adjR T u v * adjR T u x * adjR T x y * adjR T y v := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ v : V, ∑ u : V, ∑ x : V, ∑ y : V, adjR T u v * adjR T u x * adjR T x y * adjR T y v :=
          Finset.sum_comm
    _ = ∑ v : V, ∑ x : V, ∑ u : V, ∑ y : V, adjR T u v * adjR T u x * adjR T x y * adjR T y v :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ v : V, ∑ x : V, (∑ u : V, adjR T v u * adjR T x u) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [adjR_symm T v u, adjR_symm T x u, adjR_symm T v y]
          ring

-- ============================================================================
-- Section 2: Exact finite-n moment identities and the 3-square T4 lower bound
-- ============================================================================

private def indE3 {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) : ℝ :=
  (1 - adjR T u v) * (1 - adjR T u w) * (1 - adjR T v w)

private def indK {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) : ℝ :=
  adjR T u v * (1 - adjR T u w) * (1 - adjR T v w)

private lemma indE3_nonneg {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) :
    0 ≤ indE3 T u v w := by
  unfold indE3
  have h1 : 0 ≤ 1 - adjR T u v := sub_nonneg.mpr (adjR_le_one T u v)
  have h2 : 0 ≤ 1 - adjR T u w := sub_nonneg.mpr (adjR_le_one T u w)
  have h3 : 0 ≤ 1 - adjR T v w := sub_nonneg.mpr (adjR_le_one T v w)
  positivity

private lemma indK_nonneg {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) :
    0 ≤ indK T u v w := by
  unfold indK
  have h1 : 0 ≤ adjR T u v := adjR_nonneg T u v
  have h2 : 0 ≤ 1 - adjR T u w := sub_nonneg.mpr (adjR_le_one T u w)
  have h3 : 0 ≤ 1 - adjR T v w := sub_nonneg.mpr (adjR_le_one T v w)
  positivity

private lemma sum_indE3 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w) =
      (Fintype.card V : ℝ) ^ 3 - 3 * (Fintype.card V : ℝ) ^ 2 * (d : ℝ) +
        3 * (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by
  have hexp : ∀ u v w : V, indE3 T u v w =
      1 - adjR T u v - adjR T u w - adjR T v w +
      adjR T u v * adjR T u w + adjR T u v * adjR T v w + adjR T u w * adjR T v w := by
    intro u v w
    unfold indE3
    have htri := adjR_tri_eq_zero htf u v w
    rw [adjR_symm T w u] at htri
    nlinarith
  have hinner : ∀ u v : V, (∑ w : V, indE3 T u v w) =
      (Fintype.card V : ℝ) - (Fintype.card V : ℝ) * adjR T u v - 2 * (d : ℝ) +
      2 * (d : ℝ) * adjR T u v + cn T u v := by
    intro u v
    simp_rw [hexp u v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, sum_adjR_row T hreg]
    change (Fintype.card V : ℝ) - (Fintype.card V : ℝ) * adjR T u v - (d : ℝ) - (d : ℝ) +
      adjR T u v * (d : ℝ) + adjR T u v * (d : ℝ) + cn T u v = _
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    sum_adjR_row T hreg, sum_cn_row T hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma sum_indE3_mul_cn12 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v) =
      (Fintype.card V : ℝ) ^ 2 * (d : ℝ) ^ 2 -
        2 * (Fintype.card V : ℝ) * (d : ℝ) ^ 3 + sumT4 T := by
  have hstep : ∀ u v w : V, indE3 T u v w * cn T u v =
      (1 - adjR T u w - adjR T v w + adjR T u w * adjR T v w) * cn T u v := by
    intro u v w
    unfold indE3
    have h0 := adjR_mul_cn_eq_zero htf u v
    calc (1 - adjR T u v) * (1 - adjR T u w) * (1 - adjR T v w) * cn T u v
        = (1 - adjR T u w) * (1 - adjR T v w) * (cn T u v - adjR T u v * cn T u v) := by ring
      _ = _ := by rw [h0]; ring
  have hinner : ∀ u v : V, (∑ w : V, indE3 T u v w * cn T u v) =
      ((Fintype.card V : ℝ) - 2 * (d : ℝ)) * cn T u v + cn T u v ^ 2 := by
    intro u v
    simp_rw [hstep u v, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_adjR_row T hreg]
    change ((Fintype.card V : ℝ) - (d : ℝ) - (d : ℝ) + cn T u v) * cn T u v = _
    ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_cn_all T hreg]
  unfold sumT4
  ring

private lemma sum_indE3_mul_cn12_sq {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v ^ 2) =
      ((Fintype.card V : ℝ) - 2 * (d : ℝ)) * sumT4 T + sumK23 T := by
  have hstep : ∀ u v w : V, indE3 T u v w * cn T u v ^ 2 =
      (1 - adjR T u w - adjR T v w + adjR T u w * adjR T v w) * cn T u v ^ 2 := by
    intro u v w
    unfold indE3
    have h0 := adjR_mul_cn_eq_zero htf u v
    calc (1 - adjR T u v) * (1 - adjR T u w) * (1 - adjR T v w) * cn T u v ^ 2
        = (1 - adjR T u w) * (1 - adjR T v w) * cn T u v * (cn T u v - adjR T u v * cn T u v) := by
            ring
      _ = _ := by rw [h0]; ring
  have hinner : ∀ u v : V, (∑ w : V, indE3 T u v w * cn T u v ^ 2) =
      ((Fintype.card V : ℝ) - 2 * (d : ℝ)) * cn T u v ^ 2 + cn T u v ^ 3 := by
    intro u v
    simp_rw [hstep u v, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_adjR_row T hreg]
    change ((Fintype.card V : ℝ) - (d : ℝ) - (d : ℝ) + cn T u v) * cn T u v ^ 2 = _
    ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold sumT4 sumK23
  ring

private lemma sum_indE3_mul_cn12_cn13 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn T u w)) =
      (Fintype.card V : ℝ) * (d : ℝ) ^ 4 - sumC5 T := by
  have hstep : ∀ u v w : V, indE3 T u v w * (cn T u v * cn T u w) =
      cn T u v * cn T u w - adjR T v w * cn T v u * cn T w u := by
    intro u v w
    unfold indE3
    have h1 := adjR_mul_cn_eq_zero htf u v
    have h2 := adjR_mul_cn_eq_zero htf u w
    rw [cn_symm T v u, cn_symm T w u]
    calc (1 - adjR T u v) * (1 - adjR T u w) * (1 - adjR T v w) * (cn T u v * cn T u w)
        = (1 - adjR T v w) * (cn T u v - adjR T u v * cn T u v) *
            (cn T u w - adjR T u w * cn T u w) := by ring
      _ = _ := by rw [h1, h2]; ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have hA : (∑ u : V, ∑ v : V, ∑ w : V, cn T u v * cn T u w) =
      (Fintype.card V : ℝ) * (d : ℝ) ^ 4 := by
    have h1 : ∀ u : V, (∑ v : V, ∑ w : V, cn T u v * cn T u w) = (d : ℝ) ^ 4 := fun u => by
      simp_rw [← Finset.mul_sum, sum_cn_row T hreg u, ← Finset.sum_mul, sum_cn_row T hreg u]
      ring
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB : (∑ u : V, ∑ v : V, ∑ w : V, adjR T v w * cn T v u * cn T w u) = sumC5 T := by
    unfold sumC5
    calc ∑ u : V, ∑ v : V, ∑ w : V, adjR T v w * cn T v u * cn T w u
        = ∑ v : V, ∑ u : V, ∑ w : V, adjR T v w * cn T v u * cn T w u := Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, adjR T v w * cn T v u * cn T w u :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
  rw [hA, hB]

private lemma indE3_mul_cn3 {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u v w : V) :
    indE3 T u v w * cn3 T u v w = cn3 T u v w := by
  unfold indE3
  have h12 := adjR_mul_cn3_eq_zero_12 htf u v w
  have h13 := adjR_mul_cn3_eq_zero_13 htf u v w
  have h23 := adjR_mul_cn3_eq_zero_23 htf u v w
  have hA : (1 - adjR T v w) * cn3 T u v w = cn3 T u v w := by linarith
  have hB : (1 - adjR T u w) * cn3 T u v w = cn3 T u v w := by linarith
  have hC : (1 - adjR T u v) * cn3 T u v w = cn3 T u v w := by linarith
  calc (1 - adjR T u v) * (1 - adjR T u w) * (1 - adjR T v w) * cn3 T u v w
      = (1 - adjR T u v) * ((1 - adjR T u w) * ((1 - adjR T v w) * cn3 T u v w)) := by ring
    _ = cn3 T u v w := by rw [hA, hB, hC]

private lemma sum_indE3_mul_cn3 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn3 T u v w) =
      (Fintype.card V : ℝ) * (d : ℝ) ^ 3 := by
  simp_rw [indE3_mul_cn3 htf]
  unfold cn3
  have h1 : ∀ u v : V, (∑ w : V, ∑ x : V, adjR T u x * adjR T v x * adjR T w x) =
      cn T u v * (d : ℝ) := by
    intro u v
    rw [Finset.sum_comm]
    have h2 : ∀ x : V, (∑ w : V, adjR T u x * adjR T v x * adjR T w x) =
        adjR T u x * adjR T v x * (d : ℝ) := fun x => by
      rw [← Finset.mul_sum, sum_adjR_col T hreg x]
    simp_rw [h2, ← Finset.sum_mul]
    rfl
  simp_rw [h1, ← Finset.sum_mul, sum_cn_all T hreg]
  ring

private lemma sum_indE3_mul_cn12_cn3 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn3 T u v w)) =
      (d : ℝ) * sumT4 T := by
  have hstep : ∀ u v w : V, indE3 T u v w * (cn T u v * cn3 T u v w) =
      cn T u v * cn3 T u v w := fun u v w => by
    rw [show indE3 T u v w * (cn T u v * cn3 T u v w) =
      cn T u v * (indE3 T u v w * cn3 T u v w) by ring, indE3_mul_cn3 htf]
  simp_rw [hstep]
  have h1 : ∀ u v : V, (∑ w : V, cn T u v * cn3 T u v w) = cn T u v ^ 2 * (d : ℝ) := by
    intro u v
    rw [← Finset.mul_sum]
    unfold cn3
    rw [Finset.sum_comm]
    have h2 : ∀ x : V, (∑ w : V, adjR T u x * adjR T v x * adjR T w x) =
        adjR T u x * adjR T v x * (d : ℝ) := fun x => by
      rw [← Finset.mul_sum, sum_adjR_col T hreg x]
    simp_rw [h2, ← Finset.sum_mul]
    change cn T u v * (cn T u v * (d : ℝ)) = _
    ring
  simp_rw [h1, ← Finset.sum_mul]
  unfold sumT4
  ring

private lemma sum_indE3_mul_cn3_sq {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (htf : T.CliqueFree 3) :
    (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn3 T u v w ^ 2) = sumK23 T := by
  have hstep : ∀ u v w : V, indE3 T u v w * cn3 T u v w ^ 2 = cn3 T u v w ^ 2 := fun u v w => by
    rw [show indE3 T u v w * cn3 T u v w ^ 2 =
      (indE3 T u v w * cn3 T u v w) * cn3 T u v w by ring, indE3_mul_cn3 htf, sq]
  simp_rw [hstep]
  unfold cn3 sumK23 cn
  have hexp : ∀ u v w : V, (∑ x : V, adjR T u x * adjR T v x * adjR T w x) ^ 2 =
      ∑ x : V, ∑ y : V, (adjR T u x * adjR T u y) * (adjR T v x * adjR T v y) *
        (adjR T w x * adjR T w y) := by
    intro u v w
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hexp]
  have hsw1 : ∀ u v : V, (∑ w : V, ∑ x : V, ∑ y : V,
      (adjR T u x * adjR T u y) * (adjR T v x * adjR T v y) * (adjR T w x * adjR T w y)) =
      ∑ x : V, ∑ y : V, (adjR T u x * adjR T u y) * (adjR T v x * adjR T v y) *
        (∑ w : V, adjR T w x * adjR T w y) := by
    intro u v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hsw1]
  have hsw2 : ∀ u : V, (∑ v : V, ∑ x : V, ∑ y : V,
      (adjR T u x * adjR T u y) * (adjR T v x * adjR T v y) *
        (∑ w : V, adjR T w x * adjR T w y)) =
      ∑ x : V, ∑ y : V, (adjR T u x * adjR T u y) *
        (∑ v : V, adjR T v x * adjR T v y) * (∑ w : V, adjR T w x * adjR T w y) := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hsw2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hsym : (∑ w : V, adjR T w x * adjR T w y) = ∑ w : V, adjR T x w * adjR T y w :=
    Finset.sum_congr rfl fun w _ => by rw [adjR_symm T w x, adjR_symm T w y]
  rw [hsym]
  ring

private lemma sum_indK {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w) =
      (Fintype.card V : ℝ) * (d : ℝ) * ((Fintype.card V : ℝ) - 2 * (d : ℝ)) := by
  have hexp : ∀ u v w : V, indK T u v w =
      adjR T u v - adjR T u v * adjR T u w - adjR T u v * adjR T v w := by
    intro u v w
    unfold indK
    have htri := adjR_tri_eq_zero htf u v w
    rw [adjR_symm T w u] at htri
    nlinarith
  have hinner : ∀ u v : V, (∑ w : V, indK T u v w) =
      adjR T u v * ((Fintype.card V : ℝ) - 2 * (d : ℝ)) := by
    intro u v
    simp_rw [hexp u v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, sum_adjR_row T hreg]
    ring
  simp_rw [hinner, ← Finset.sum_mul, sum_adjR_row T hreg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

private lemma sum_indK_mul_cn13 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w) =
      (Fintype.card V : ℝ) * (d : ℝ) ^ 3 - sumT4 T := by
  have hstep : ∀ u v w : V, indK T u v w * cn T u w =
      adjR T u v * cn T u w - adjR T u v * adjR T v w * cn T u w := by
    intro u v w
    unfold indK
    have h0 := adjR_mul_cn_eq_zero htf u w
    calc adjR T u v * (1 - adjR T u w) * (1 - adjR T v w) * cn T u w
        = adjR T u v * (1 - adjR T v w) * (cn T u w - adjR T u w * cn T u w) := by ring
      _ = _ := by rw [h0]; ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have hA : (∑ u : V, ∑ v : V, ∑ w : V, adjR T u v * cn T u w) =
      (Fintype.card V : ℝ) * (d : ℝ) ^ 3 := by
    have h1 : ∀ u : V, (∑ v : V, ∑ w : V, adjR T u v * cn T u w) = (d : ℝ) ^ 3 := fun u => by
      simp_rw [← Finset.mul_sum, sum_cn_row T hreg u, ← Finset.sum_mul, sum_adjR_row T hreg u]
      ring
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB : (∑ u : V, ∑ v : V, ∑ w : V, adjR T u v * adjR T v w * cn T u w) = sumT4 T := by
    have h1 : ∀ u : V, (∑ v : V, ∑ w : V, adjR T u v * adjR T v w * cn T u w) =
        ∑ w : V, cn T u w ^ 2 := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul]
      have hcn : (∑ v : V, adjR T u v * adjR T v w) = cn T u w := by
        unfold cn; exact Finset.sum_congr rfl fun v _ => by rw [adjR_symm T v w]
      rw [hcn, sq]
    simp_rw [h1]; rfl
  rw [hA, hB]

private lemma sum_indK_mul_cn13_sq {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w ^ 2) =
      (d : ℝ) * sumT4 T - sumK23 T := by
  have hstep : ∀ u v w : V, indK T u v w * cn T u w ^ 2 =
      adjR T u v * cn T u w ^ 2 - adjR T u v * adjR T v w * cn T u w ^ 2 := by
    intro u v w
    unfold indK
    have h0 := adjR_mul_cn_eq_zero htf u w
    calc adjR T u v * (1 - adjR T u w) * (1 - adjR T v w) * cn T u w ^ 2
        = adjR T u v * (1 - adjR T v w) * cn T u w * (cn T u w - adjR T u w * cn T u w) := by
            ring
      _ = _ := by rw [h0]; ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have hA : (∑ u : V, ∑ v : V, ∑ w : V, adjR T u v * cn T u w ^ 2) = (d : ℝ) * sumT4 T := by
    have h1 : ∀ u : V, (∑ v : V, ∑ w : V, adjR T u v * cn T u w ^ 2) =
        (d : ℝ) * ∑ w : V, cn T u w ^ 2 := fun u => by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_adjR_row T hreg u]
    simp_rw [h1, ← Finset.mul_sum]; rfl
  have hB : (∑ u : V, ∑ v : V, ∑ w : V, adjR T u v * adjR T v w * cn T u w ^ 2) = sumK23 T := by
    have h1 : ∀ u : V, (∑ v : V, ∑ w : V, adjR T u v * adjR T v w * cn T u w ^ 2) =
        ∑ w : V, cn T u w ^ 3 := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul]
      have hcn : (∑ v : V, adjR T u v * adjR T v w) = cn T u w := by
        unfold cn; exact Finset.sum_congr rfl fun v _ => by rw [adjR_symm T v w]
      rw [hcn]; ring
    simp_rw [h1]; rfl
  rw [hA, hB]

private lemma sum_indK_mul_cn13_cn23 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (htf : T.CliqueFree 3) :
    (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * (cn T u w * cn T v w)) = sumC5 T := by
  unfold sumC5
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  unfold indK
  have h1 := adjR_mul_cn_eq_zero htf u w
  have h2 := adjR_mul_cn_eq_zero htf v w
  calc adjR T u v * (1 - adjR T u w) * (1 - adjR T v w) * (cn T u w * cn T v w)
      = adjR T u v * (cn T u w - adjR T u w * cn T u w) *
          (cn T v w - adjR T v w * cn T v w) := by ring
    _ = _ := by rw [h1, h2]; ring

private lemma indE3_symm_swap23 {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) :
    indE3 T u v w = indE3 T u w v := by
  unfold indE3; rw [adjR_symm T v w]; ring

private lemma indE3_symm_cyc {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) :
    indE3 T u v w = indE3 T v w u := by
  unfold indE3; rw [adjR_symm T u v, adjR_symm T u w]; ring

private lemma indK_symm_swap12 {V : Type} (T : SimpleGraph V) [DecidableRel T.Adj] (u v w : V) :
    indK T u v w = indK T v u w := by
  unfold indK; rw [adjR_symm T u v]; ring

private lemma cn3_symm_swap23 {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (u v w : V) : cn3 T u v w = cn3 T u w v := by
  unfold cn3; exact Finset.sum_congr rfl fun x _ => by ring

private lemma cn3_symm_cyc {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (u v w : V) : cn3 T u v w = cn3 T v w u := by
  unfold cn3; exact Finset.sum_congr rfl fun x _ => by ring

private lemma eval_S1_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (α : ℝ) :
    let n : ℝ := (Fintype.card V : ℝ)
    0 ≤ α ^ 2 * (n ^ 3 - 3 * n ^ 2 * (d : ℝ) + 3 * n * (d : ℝ) ^ 2) +
      6 * α * (n ^ 2 * (d : ℝ) ^ 2 - 2 * n * (d : ℝ) ^ 3 + sumT4 T) -
      6 * α * (n * (d : ℝ) ^ 3) +
      3 * ((n - 2 * (d : ℝ)) * sumT4 T + sumK23 T) +
      6 * (n * (d : ℝ) ^ 4 - sumC5 T) -
      18 * ((d : ℝ) * sumT4 T) +
      9 * sumK23 T := by
  intro n
  have hS1_nn : 0 ≤ ∑ u : V, ∑ v : V, ∑ w : V,
      indE3 T u v w * (α + cn T u v + cn T u w + cn T v w - 3 * cn3 T u v w) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun w _ => mul_nonneg (indE3_nonneg T u v w) (sq_nonneg _)
  have hE3_0 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w) =
      n ^ 3 - 3 * n ^ 2 * (d : ℝ) + 3 * n * (d : ℝ) ^ 2 := sum_indE3 T htf hreg
  have hE3_12 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v) =
      n ^ 2 * (d : ℝ) ^ 2 - 2 * n * (d : ℝ) ^ 3 + sumT4 T := sum_indE3_mul_cn12 T htf hreg
  have hE3_13 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u w) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      rw [indE3_symm_swap23 T u w v]
  have hE3_23 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T v w) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v := by
    calc ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T v w
        = ∑ v : V, ∑ u : V, ∑ w : V, indE3 T u v w * cn T v w := Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, indE3 T u v w * cn T v w :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, indE3 T v w u * cn T v w :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
              Finset.sum_congr rfl fun u _ => by rw [indE3_symm_cyc T u v w]
  have hE3_12_sq : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v ^ 2) =
      (n - 2 * (d : ℝ)) * sumT4 T + sumK23 T := sum_indE3_mul_cn12_sq T htf hreg
  have hE3_13_sq : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u w ^ 2) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      rw [indE3_symm_swap23 T u w v]
  have hE3_23_sq : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T v w ^ 2) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T u v ^ 2 := by
    calc ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn T v w ^ 2
        = ∑ v : V, ∑ u : V, ∑ w : V, indE3 T u v w * cn T v w ^ 2 := Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, indE3 T u v w * cn T v w ^ 2 :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, indE3 T v w u * cn T v w ^ 2 :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
              Finset.sum_congr rfl fun u _ => by rw [indE3_symm_cyc T u v w]
  have hE3_12_13 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn T u w)) =
      n * (d : ℝ) ^ 4 - sumC5 T := sum_indE3_mul_cn12_cn13 T htf hreg
  have hE3_12_23 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn T v w)) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn T u w) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [indE3_symm_cyc T u v w, indE3_symm_swap23 T v w u, cn_symm T u v]
  have hE3_13_23 : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u w * cn T v w)) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn T u w) := by
    calc ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u w * cn T v w)
        = ∑ u : V, ∑ w : V, ∑ v : V, indE3 T u v w * (cn T u w * cn T v w) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ w : V, ∑ u : V, ∑ v : V, indE3 T u v w * (cn T u w * cn T v w) := Finset.sum_comm
      _ = ∑ w : V, ∑ u : V, ∑ v : V, indE3 T w u v * (cn T w u * cn T w v) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => by
                rw [indE3_symm_cyc T u v w, indE3_symm_cyc T v w u, cn_symm T u w, cn_symm T v w]
  have hE3_t : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn3 T u v w) =
      n * (d : ℝ) ^ 3 := sum_indE3_mul_cn3 T htf hreg
  have hE3_12_t : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn3 T u v w)) =
      (d : ℝ) * sumT4 T := sum_indE3_mul_cn12_cn3 T htf hreg
  have hE3_13_t : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u w * cn3 T u v w)) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn3 T u v w) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      rw [indE3_symm_swap23 T u w v, cn3_symm_swap23 T u w v]
  have hE3_23_t : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T v w * cn3 T u v w)) =
      ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T u v * cn3 T u v w) := by
    calc ∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * (cn T v w * cn3 T u v w)
        = ∑ v : V, ∑ u : V, ∑ w : V, indE3 T u v w * (cn T v w * cn3 T u v w) := Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, indE3 T u v w * (cn T v w * cn3 T u v w) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ u : V, indE3 T v w u * (cn T v w * cn3 T v w u) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
              Finset.sum_congr rfl fun u _ => by rw [indE3_symm_cyc T u v w, cn3_symm_cyc T u v w]
  have hE3_t_sq : (∑ u : V, ∑ v : V, ∑ w : V, indE3 T u v w * cn3 T u v w ^ 2) =
      sumK23 T := sum_indE3_mul_cn3_sq T htf
  have hpt : ∀ u v w : V,
      indE3 T u v w * (α + cn T u v + cn T u w + cn T v w - 3 * cn3 T u v w) ^ 2 =
      α ^ 2 * indE3 T u v w +
      2 * α * (indE3 T u v w * cn T u v) +
      2 * α * (indE3 T u v w * cn T u w) +
      2 * α * (indE3 T u v w * cn T v w) -
      6 * α * (indE3 T u v w * cn3 T u v w) +
      indE3 T u v w * cn T u v ^ 2 +
      indE3 T u v w * cn T u w ^ 2 +
      indE3 T u v w * cn T v w ^ 2 +
      2 * (indE3 T u v w * (cn T u v * cn T u w)) +
      2 * (indE3 T u v w * (cn T u v * cn T v w)) +
      2 * (indE3 T u v w * (cn T u w * cn T v w)) -
      6 * (indE3 T u v w * (cn T u v * cn3 T u v w)) -
      6 * (indE3 T u v w * (cn T u w * cn3 T u v w)) -
      6 * (indE3 T u v w * (cn T v w * cn3 T u v w)) +
      9 * (indE3 T u v w * cn3 T u v w ^ 2) := fun u v w => by ring
  have heq : (∑ u : V, ∑ v : V, ∑ w : V,
      indE3 T u v w * (α + cn T u v + cn T u w + cn T v w - 3 * cn3 T u v w) ^ 2) =
      α ^ 2 * (n ^ 3 - 3 * n ^ 2 * (d : ℝ) + 3 * n * (d : ℝ) ^ 2) +
      6 * α * (n ^ 2 * (d : ℝ) ^ 2 - 2 * n * (d : ℝ) ^ 3 + sumT4 T) -
      6 * α * (n * (d : ℝ) ^ 3) +
      3 * ((n - 2 * (d : ℝ)) * sumT4 T + sumK23 T) +
      6 * (n * (d : ℝ) ^ 4 - sumC5 T) -
      18 * ((d : ℝ) * sumT4 T) +
      9 * sumK23 T := by
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hE3_13, hE3_23, hE3_13_sq, hE3_23_sq, hE3_12_23, hE3_13_23, hE3_13_t, hE3_23_t,
      hE3_0, hE3_12, hE3_12_sq, hE3_12_13, hE3_t, hE3_12_t, hE3_t_sq]
    ring
  rw [← heq]
  exact hS1_nn

private lemma eval_S2_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (β : ℝ) :
    let n : ℝ := (Fintype.card V : ℝ)
    0 ≤ (9 / 2 : ℝ) * (
      2 * ((d : ℝ) * sumT4 T - sumK23 T) + 2 * sumC5 T -
      4 * β * (n * (d : ℝ) ^ 3 - sumT4 T) +
      β ^ 2 * (n * (d : ℝ) * (n - 2 * (d : ℝ)))) := by
  intro n
  have hS2_nn : 0 ≤ (9 / 2 : ℝ) * ∑ u : V, ∑ v : V, ∑ w : V,
      indK T u v w * (cn T u w + cn T v w - β) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (indK_nonneg T u v w) (sq_nonneg _))
  have hK_0 : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w) =
      n * (d : ℝ) * (n - 2 * (d : ℝ)) := sum_indK T htf hreg
  have hK_13 : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w) =
      n * (d : ℝ) ^ 3 - sumT4 T := sum_indK_mul_cn13 T htf hreg
  have hK_23 : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T v w) =
      ∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun w _ => by rw [indK_symm_swap12 T u v w]
  have hK_13_sq : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w ^ 2) =
      (d : ℝ) * sumT4 T - sumK23 T := sum_indK_mul_cn13_sq T htf hreg
  have hK_23_sq : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T v w ^ 2) =
      ∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun w _ => by rw [indK_symm_swap12 T u v w]
  have hK_cross : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * (cn T u w * cn T v w)) =
      sumC5 T := sum_indK_mul_cn13_cn23 T htf
  have hpt : ∀ u v w : V,
      indK T u v w * (cn T u w + cn T v w - β) ^ 2 =
      indK T u v w * cn T u w ^ 2 + indK T u v w * cn T v w ^ 2 +
      2 * (indK T u v w * (cn T u w * cn T v w)) -
      2 * β * (indK T u v w * cn T u w) -
      2 * β * (indK T u v w * cn T v w) +
      β ^ 2 * indK T u v w := fun u v w => by ring
  have heq : (9 / 2 : ℝ) * (∑ u : V, ∑ v : V, ∑ w : V,
      indK T u v w * (cn T u w + cn T v w - β) ^ 2) =
      (9 / 2 : ℝ) * (
        2 * ((d : ℝ) * sumT4 T - sumK23 T) + 2 * sumC5 T -
        4 * β * (n * (d : ℝ) ^ 3 - sumT4 T) +
        β ^ 2 * (n * (d : ℝ) * (n - 2 * (d : ℝ)))) := by
    congr 1
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hK_23, hK_23_sq, hK_0, hK_13, hK_13_sq, hK_cross]
    ring
  rw [← heq]
  exact hS2_nn

private lemma eval_S3_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) :
    0 ≤ (3 / 2 : ℝ) * (2 * ((d : ℝ) * sumT4 T - sumK23 T) - 2 * sumC5 T) := by
  have hS3_nn : 0 ≤ (3 / 2 : ℝ) * ∑ u : V, ∑ v : V, ∑ w : V,
      indK T u v w * (cn T u w - cn T v w) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (indK_nonneg T u v w) (sq_nonneg _))
  have hK_13_sq : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w ^ 2) =
      (d : ℝ) * sumT4 T - sumK23 T := sum_indK_mul_cn13_sq T htf hreg
  have hK_23_sq : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T v w ^ 2) =
      ∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * cn T u w ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun w _ => by rw [indK_symm_swap12 T u v w]
  have hK_cross : (∑ u : V, ∑ v : V, ∑ w : V, indK T u v w * (cn T u w * cn T v w)) =
      sumC5 T := sum_indK_mul_cn13_cn23 T htf
  have hpt : ∀ u v w : V,
      indK T u v w * (cn T u w - cn T v w) ^ 2 =
      indK T u v w * cn T u w ^ 2 + indK T u v w * cn T v w ^ 2 -
      2 * (indK T u v w * (cn T u w * cn T v w)) := fun u v w => by ring
  have heq : (3 / 2 : ℝ) * (∑ u : V, ∑ v : V, ∑ w : V,
      indK T u v w * (cn T u w - cn T v w) ^ 2) =
      (3 / 2 : ℝ) * (2 * ((d : ℝ) * sumT4 T - sumK23 T) - 2 * sumC5 T) := by
    congr 1
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hK_23_sq, hK_13_sq, hK_cross]
    ring
  rw [← heq]
  exact hS3_nn

private lemma master_T4_bound {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let r : ℝ := (d : ℝ) / n
    let T4 : ℝ := sumT4 T / n ^ 4
    (84 / 5 * r - 129 / 50) * T4 ≥
      1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500 := by
  intro n r T4
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hD : (d : ℝ) = r * n := by dsimp only [r]; field_simp [hn_pos.ne']
  have hT4_eq : sumT4 T = T4 * n ^ 4 := by dsimp only [T4]; field_simp [hn_pos.ne']
  have h1 := eval_S1_nonneg T htf hreg ((-9 / 50 : ℝ) * n)
  have h2 := eval_S2_nonneg T htf hreg ((8 / 5 * r - 1 / 4) * n)
  have h3 := eval_S3_nonneg T htf hreg
  have hsum : 0 ≤
      ((84 / 5 * r - 129 / 50) * T4 -
      (1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500)) * n ^ 5 := by
    have hadd : 0 ≤
        (((-9 / 50 : ℝ) * n) ^ 2 * (n ^ 3 - 3 * n ^ 2 * (d : ℝ) + 3 * n * (d : ℝ) ^ 2) +
          6 * ((-9 / 50 : ℝ) * n) * (n ^ 2 * (d : ℝ) ^ 2 - 2 * n * (d : ℝ) ^ 3 + sumT4 T) -
          6 * ((-9 / 50 : ℝ) * n) * (n * (d : ℝ) ^ 3) +
          3 * ((n - 2 * (d : ℝ)) * sumT4 T + sumK23 T) +
          6 * (n * (d : ℝ) ^ 4 - sumC5 T) -
          18 * ((d : ℝ) * sumT4 T) +
          9 * sumK23 T) +
        (9 / 2 : ℝ) * (
          2 * ((d : ℝ) * sumT4 T - sumK23 T) + 2 * sumC5 T -
          4 * ((8 / 5 * r - 1 / 4) * n) * (n * (d : ℝ) ^ 3 - sumT4 T) +
          ((8 / 5 * r - 1 / 4) * n) ^ 2 * (n * (d : ℝ) * (n - 2 * (d : ℝ)))) +
        (3 / 2 : ℝ) * (2 * ((d : ℝ) * sumT4 T - sumK23 T) - 2 * sumC5 T) := by
      dsimp only at h1 h2; linarith
    have hid :
        (((-9 / 50 : ℝ) * n) ^ 2 * (n ^ 3 - 3 * n ^ 2 * (d : ℝ) + 3 * n * (d : ℝ) ^ 2) +
          6 * ((-9 / 50 : ℝ) * n) * (n ^ 2 * (d : ℝ) ^ 2 - 2 * n * (d : ℝ) ^ 3 + sumT4 T) -
          6 * ((-9 / 50 : ℝ) * n) * (n * (d : ℝ) ^ 3) +
          3 * ((n - 2 * (d : ℝ)) * sumT4 T + sumK23 T) +
          6 * (n * (d : ℝ) ^ 4 - sumC5 T) -
          18 * ((d : ℝ) * sumT4 T) +
          9 * sumK23 T) +
        (9 / 2 : ℝ) * (
          2 * ((d : ℝ) * sumT4 T - sumK23 T) + 2 * sumC5 T -
          4 * ((8 / 5 * r - 1 / 4) * n) * (n * (d : ℝ) ^ 3 - sumT4 T) +
          ((8 / 5 * r - 1 / 4) * n) ^ 2 * (n * (d : ℝ) * (n - 2 * (d : ℝ)))) +
        (3 / 2 : ℝ) * (2 * ((d : ℝ) * sumT4 T - sumK23 T) - 2 * sumC5 T) =
        ((84 / 5 * r - 129 / 50) * T4 -
        (1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
          3681 / 20000 * r - 81 / 2500)) * n ^ 5 := by
      rw [hD, hT4_eq]; ring
    linarith
  have hn5 : 0 < n ^ 5 := pow_pos hn_pos 5
  have hdiv : 0 ≤ (84 / 5 * r - 129 / 50) * T4 -
      (1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500) := nonneg_of_mul_nonneg_left hsum hn5
  linarith

-- ============================================================================
-- Section 3: Exact rational Bernstein and SOS polynomial certificates
-- ============================================================================

private noncomputable def q0Fn (r : ℝ) : ℝ := -187 / 5000 + 1 / 4 * r

private noncomputable def q1Fn (r : ℝ) : ℝ := -259 / 1000 + 567 / 1000 * r

private noncomputable def QFn (r c : ℝ) : ℝ := q0Fn r + q1Fn r * c - 1 / 3 * c ^ 2

private lemma poly_edge_left {r : ℝ} (hlo : (3 / 13 : ℝ) ≤ r) (hhi : r ≤ 11 / 40) :
    (84 / 5 * r - 129 / 50) * (r ^ 2 / 2 - 27 / 256 * r) ≤
      1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500 := by
  have ht : 0 ≤ r - 3 / 13 := by linarith
  have hs : 0 ≤ 11 / 40 - r := by linarith
  have hid : (279841 / 73116160000 : ℝ) *
      ((1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500) -
        (84 / 5 * r - 129 / 50) * (r ^ 2 / 2 - 27 / 256 * r)) =
      (9078507 / 9139520000 : ℝ) * (11 / 40 - r) ^ 4 +
      (131411187 / 28121600000 : ℝ) * (r - 3 / 13) * (11 / 40 - r) ^ 3 +
      (3755613 / 676000000 : ℝ) * (r - 3 / 13) ^ 2 * (11 / 40 - r) ^ 2 +
      (1423287 / 832000000 : ℝ) * (r - 3 / 13) ^ 3 * (11 / 40 - r) +
      (81 / 8000000 : ℝ) * (r - 3 / 13) ^ 4 := by ring
  have hrhs : 0 ≤ (9078507 / 9139520000 : ℝ) * (11 / 40 - r) ^ 4 +
      (131411187 / 28121600000 : ℝ) * (r - 3 / 13) * (11 / 40 - r) ^ 3 +
      (3755613 / 676000000 : ℝ) * (r - 3 / 13) ^ 2 * (11 / 40 - r) ^ 2 +
      (1423287 / 832000000 : ℝ) * (r - 3 / 13) ^ 3 * (11 / 40 - r) +
      (81 / 8000000 : ℝ) * (r - 3 / 13) ^ 4 := by positivity
  linarith

private lemma poly_edge_right {r : ℝ} (hlo : (79 / 250 : ℝ) ≤ r) :
    (84 / 5 * r - 129 / 50) * (r ^ 2 / 2 - 27 / 256 * r) ≤
      1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500 := by
  have ht : 0 ≤ r - 79 / 250 := by linarith
  have hid : (1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500) -
        (84 / 5 * r - 129 / 50) * (r ^ 2 / 2 - 27 / 256 * r) =
      (502076739 / 6250000000000 : ℝ) +
      (1841678289 / 25000000000 : ℝ) * (r - 79 / 250) +
      (65607231 / 25000000 : ℝ) * (r - 79 / 250) ^ 2 +
      (144261 / 6250 : ℝ) * (r - 79 / 250) ^ 3 +
      (1146 / 25 : ℝ) * (r - 79 / 250) ^ 4 := by ring
  have hrhs : 0 ≤ (502076739 / 6250000000000 : ℝ) +
      (1841678289 / 25000000000 : ℝ) * (r - 79 / 250) +
      (65607231 / 25000000 : ℝ) * (r - 79 / 250) ^ 2 +
      (144261 / 6250 : ℝ) * (r - 79 / 250) ^ 3 +
      (1146 / 25 : ℝ) * (r - 79 / 250) ^ 4 := by positivity
  linarith

private lemma poly_pad_bound {r c : ℝ} (hlo : (11 / 40 : ℝ) ≤ r) (hhi : r ≤ 79 / 250) :
    QFn r c ≤ 27 / 256 * (1 - 2 * r + c) ^ 2 - r * (1 / 2 - 2 * r + c) := by
  have ht : 0 ≤ r - 11 / 40 := by linarith
  have hs : 0 ≤ 79 / 250 - r := by linarith
  let Rpad : ℝ := (27 / 256 * (1 - 2 * r + c) ^ 2 - r * (1 / 2 - 2 * r + c) - QFn r c) -
      (337 / 768 : ℝ) * (c + (22557 / 42125 - 95466 / 42125 * r)) ^ 2
  have hsq : 0 ≤ (337 / 768 : ℝ) * (c + (22557 / 42125 - 95466 / 42125 * r)) ^ 2 := by positivity
  have hR_id : (1681 / 1000000 : ℝ) * Rpad =
      (12779077 / 33700000000 : ℝ) * (79 / 250 - r) ^ 2 +
      (35795811 / 210625000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) +
      (48402281 / 658203125000 : ℝ) * (r - 11 / 40) ^ 2 := by
    dsimp only [Rpad, QFn, q0Fn, q1Fn]; ring
  have hR_nn : 0 ≤ (12779077 / 33700000000 : ℝ) * (79 / 250 - r) ^ 2 +
      (35795811 / 210625000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) +
      (48402281 / 658203125000 : ℝ) * (r - 11 / 40) ^ 2 := by positivity
  have hRpad_nn : 0 ≤ Rpad := by linarith
  dsimp only [Rpad] at hRpad_nn
  linarith

private lemma poly_sum_bound {r : ℝ} (hlo : (11 / 40 : ℝ) ≤ r) (hhi : r ≤ 79 / 250) :
    0 ≤ (84 / 5 * r - 129 / 50) * (q0Fn r * (1 - r) + q1Fn r * r ^ 2 - r ^ 3) +
      (2 / 3 : ℝ) * (1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
        3681 / 20000 * r - 81 / 2500) := by
  have ht : 0 ≤ r - 11 / 40 := by linarith
  have hs : 0 ≤ 79 / 250 - r := by linarith
  have hid : (2825761 / 1000000000000 : ℝ) *
      ((84 / 5 * r - 129 / 50) * (q0Fn r * (1 - r) + q1Fn r * r ^ 2 - r ^ 3) +
        (2 / 3 : ℝ) * (1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
          3681 / 20000 * r - 81 / 2500)) =
      (40907 / 1600000000 : ℝ) * (79 / 250 - r) ^ 4 +
      (74891639 / 80000000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) ^ 3 +
      (866487807 / 500000000000 : ℝ) * (r - 11 / 40) ^ 2 * (79 / 250 - r) ^ 2 +
      (498129061 / 625000000000 : ℝ) * (r - 11 / 40) ^ 3 * (79 / 250 - r) +
      (789238993 / 19531250000000 : ℝ) * (r - 11 / 40) ^ 4 := by
    dsimp only [q0Fn, q1Fn]; ring
  have hrhs : 0 ≤ (40907 / 1600000000 : ℝ) * (79 / 250 - r) ^ 4 +
      (74891639 / 80000000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) ^ 3 +
      (866487807 / 500000000000 : ℝ) * (r - 11 / 40) ^ 2 * (79 / 250 - r) ^ 2 +
      (498129061 / 625000000000 : ℝ) * (r - 11 / 40) ^ 3 * (79 / 250 - r) +
      (789238993 / 19531250000000 : ℝ) * (r - 11 / 40) ^ 4 := by positivity
  linarith

private lemma poly_shr_bound {r c : ℝ} (hlo : (11 / 40 : ℝ) ≤ r) (hhi : r ≤ 79 / 250) :
    QFn r c * (1 / 2 - c) ^ 2 ≤ 27 / 256 * (r - c) ^ 2 := by
  have ht : 0 ≤ r - 11 / 40 := by linarith
  have hs : 0 ≤ 79 / 250 - r := by linarith
  let Pshr : ℝ := 27 / 256 * (r - c) ^ 2 - QFn r c * (1 / 2 - c) ^ 2
  let p1 : ℝ := -1701 / 2000 * r - 223 / 2000
  let k : ℝ := 2 / 5 * r - 11 / 100
  let R2 : ℝ := -964467 / 4000000 * r ^ 2 - 77323 / 6000000 * r + 54587 / 1500000
  let R1 : ℝ := 567 / 2500 * r ^ 2 - 162389 / 1200000 * r + 719 / 37500
  let R0 : ℝ := 1001 / 19200 * r ^ 2 - 199 / 6000 * r + 319 / 60000
  have hR2_id : (1681 / 1000000 : ℝ) * R2 =
      (93522613 / 6400000000 : ℝ) * (79 / 250 - r) ^ 2 +
      (1395615601 / 60000000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) +
      (6181525859 / 750000000000 : ℝ) * (r - 11 / 40) ^ 2 := by
    dsimp only [R2]; ring
  have hR2_pos : 0 < R2 := by
    have hsum : 0 < (93522613 / 6400000000 : ℝ) * (79 / 250 - r) ^ 2 +
        (1395615601 / 60000000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) +
        (6181525859 / 750000000000 : ℝ) * (r - 11 / 40) ^ 2 := by
      have hmin : 0 < (79 / 250 - r) ^ 2 + (r - 11 / 40) ^ 2 := by nlinarith
      nlinarith [mul_nonneg ht hs]
    linarith
  have hD_id : (2825761 / 1000000000000 : ℝ) * (4 * R2 * R0 - R1 ^ 2) =
      (119758147847 / 16384000000000000 : ℝ) * (79 / 250 - r) ^ 4 +
      (552726426811 / 38400000000000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) ^ 3 +
      (26229766580869 / 2880000000000000000 : ℝ) * (r - 11 / 40) ^ 2 * (79 / 250 - r) ^ 2 +
      (101138719511 / 36000000000000000 : ℝ) * (r - 11 / 40) ^ 3 * (79 / 250 - r) +
      (1496614603813 / 3000000000000000000 : ℝ) * (r - 11 / 40) ^ 4 := by
    dsimp only [R2, R1, R0]; ring
  have hD_nn : 0 ≤ 4 * R2 * R0 - R1 ^ 2 := by
    have hrhs : 0 ≤ (119758147847 / 16384000000000000 : ℝ) * (79 / 250 - r) ^ 4 +
        (552726426811 / 38400000000000000 : ℝ) * (r - 11 / 40) * (79 / 250 - r) ^ 3 +
        (26229766580869 / 2880000000000000000 : ℝ) * (r - 11 / 40) ^ 2 * (79 / 250 - r) ^ 2 +
        (101138719511 / 36000000000000000 : ℝ) * (r - 11 / 40) ^ 3 * (79 / 250 - r) +
        (1496614603813 / 3000000000000000000 : ℝ) * (r - 11 / 40) ^ 4 := by positivity
    linarith
  have hdecomp : 4 * R2 * Pshr =
      (4 / 3 : ℝ) * R2 * (c ^ 2 + p1 * c + k) ^ 2 +
      (2 * R2 * c + R1) ^ 2 + (4 * R2 * R0 - R1 ^ 2) := by
    dsimp only [Pshr, QFn, q0Fn, q1Fn, p1, k, R2, R1, R0]; ring
  have h4RP_nn : 0 ≤ 4 * R2 * Pshr := by
    rw [hdecomp]
    have h1 : 0 ≤ (4 / 3 : ℝ) * R2 * (c ^ 2 + p1 * c + k) ^ 2 := by positivity
    have h2 : 0 ≤ (2 * R2 * c + R1) ^ 2 := sq_nonneg _
    linarith
  have hPshr_nn : 0 ≤ Pshr := by nlinarith
  dsimp only [Pshr] at hPshr_nn
  linarith

-- ============================================================================
-- Section 4: Explicit fractional weightings (edge and two-neighborhood)
-- ============================================================================

private lemma edge_weighting {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (u v : V) :
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, w i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, w i * (∑ j, T.adjMatrix ℝ i j * w j)) / 2 =
        ((Fintype.card V : ℝ) * (d : ℝ) - 2 * p3 T u v) / 8 := by
  let f : V → ℝ := fun i => adjR T u i - adjR T v i
  let w : V → ℝ := fun i => (1 + f i) / 2
  have hf_sum : (∑ i : V, f i) = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, sum_adjR_row T hreg u, sum_adjR_row T hreg v, sub_self]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    dsimp only [w, f]
    have hu0 := adjR_nonneg T u i
    have hu1 := adjR_le_one T u i
    have hv0 := adjR_nonneg T v i
    have hv1 := adjR_le_one T v i
    constructor <;> linarith
  · dsimp only [w]
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hf_sum, zero_div, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · have hquad_f : (∑ i : V, ∑ j : V, f i * adjR T i j * f j) = -2 * p3 T u v := by
      have hpt : ∀ i j : V, f i * adjR T i j * f j =
          adjR T u i * adjR T i j * adjR T j u +
          adjR T v i * adjR T i j * adjR T j v -
          adjR T u i * adjR T i j * adjR T j v -
          adjR T v i * adjR T i j * adjR T j u := fun i j => by
        dsimp only [f]
        rw [adjR_symm T j u, adjR_symm T j v]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      change p3 T u u + p3 T v v - p3 T u v - p3 T v u = -2 * p3 T u v
      rw [p3_self_eq_zero htf u, p3_self_eq_zero htf v, p3_symm T v u]
      ring
    have hsum_all : (∑ i : V, ∑ j : V, adjR T i j) = (Fintype.card V : ℝ) * (d : ℝ) := by
      simp_rw [sum_adjR_row T hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlin1 : (∑ i : V, ∑ j : V, f i * adjR T i j) = 0 := by
      simp_rw [← Finset.mul_sum, sum_adjR_row T hreg, ← Finset.sum_mul, hf_sum, zero_mul]
    have hlin2 : (∑ i : V, ∑ j : V, adjR T i j * f j) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_adjR_col T hreg, ← Finset.mul_sum, hf_sum, mul_zero]
    have hexp : (∑ i : V, w i * (∑ j : V, T.adjMatrix ℝ i j * w j)) =
        ((∑ i : V, ∑ j : V, adjR T i j) +
         (∑ i : V, ∑ j : V, f i * adjR T i j) +
         (∑ i : V, ∑ j : V, adjR T i j * f j) +
         (∑ i : V, ∑ j : V, f i * adjR T i j * f j)) / 4 := by
      simp_rw [adjMatrix_eq_adjR, Finset.mul_sum]
      have hpt : ∀ i j : V, w i * (adjR T i j * w j) =
          (adjR T i j + f i * adjR T i j + adjR T i j * f j + f i * adjR T i j * f j) / 4 :=
        fun i j => by dsimp only [w]; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hexp, hsum_all, hlin1, hlin2, hquad_f]
    ring

private lemma sum_union_adjR {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u v : V) :
    (∑ i ∈ T.neighborFinset u ∪ T.neighborFinset v,
      ∑ j ∈ T.neighborFinset u ∪ T.neighborFinset v, adjR T i j) = 2 * p3 T u v := by
  let U : Finset V := T.neighborFinset u ∪ T.neighborFinset v
  have hmem : ∀ x : V, x ∈ U ↔ T.Adj u x ∨ T.Adj v x := fun x => by
    simp [U, T.mem_neighborFinset]
  have hind_u : ∀ x y : V, T.Adj u x → T.Adj u y → ¬ T.Adj x y := fun x y hx hy =>
    not_adj_of_common_nb htf hx hy
  have hind_v : ∀ x y : V, T.Adj v x → T.Adj v y → ¬ T.Adj x y := fun x y hx hy =>
    not_adj_of_common_nb htf hx hy
  have hpt : ∀ i j : V, (if i ∈ U ∧ j ∈ U then adjR T i j else 0) =
      adjR T u i * adjR T i j * adjR T j v + adjR T v i * adjR T i j * adjR T j u := by
    intro i j
    by_cases hij : T.Adj i j
    · by_cases hui : T.Adj u i <;> by_cases hvi : T.Adj v i <;>
        by_cases huj : T.Adj u j <;> by_cases hvj : T.Adj v j <;>
        first
        | exact absurd hij (hind_u i j hui huj)
        | exact absurd hij (hind_v i j hvi hvj)
        | simp [adjR, hmem, hij, hui, hvi, huj, hvj, T.adj_comm]
    · simp [adjR, hij]
  calc ∑ i ∈ U, ∑ j ∈ U, adjR T i j
      = ∑ i : V, ∑ j : V, if i ∈ U ∧ j ∈ U then adjR T i j else 0 := by
          have h1 : ∀ i : V, (∑ j : V, if i ∈ U ∧ j ∈ U then adjR T i j else 0) =
              if i ∈ U then ∑ j ∈ U, adjR T i j else 0 := by
            intro i
            by_cases hi : i ∈ U
            · simp [hi]
            · simp [hi]
          simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ i : V, ∑ j : V,
          (adjR T u i * adjR T i j * adjR T j v + adjR T v i * adjR T i j * adjR T j u) := by
          simp_rw [hpt]
    _ = p3 T u v + p3 T v u := by
          simp_rw [Finset.sum_add_distrib]; rfl
    _ = 2 * p3 T u v := by rw [p3_symm T v u]; ring

private lemma nonedge_pad_weighting {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (u v : V)
    (hle : 2 * (T.neighborFinset u ∪ T.neighborFinset v).card ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) :
    let U := T.neighborFinset u ∪ T.neighborFinset v
    let n : ℝ := (Fintype.card V : ℝ)
    let s : ℝ := (U.card : ℝ)
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, w i) = n / 2 ∧
      (∑ i, w i * (∑ j, T.adjMatrix ℝ i j * w j)) / 2 =
        (p3 T u v + (d : ℝ) * (n / 2 - s)) / (4 * (1 - s / n) ^ 2) := by
  intro U n s
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have h2s : 2 * s ≤ n := by dsimp only [s, n]; exact_mod_cast hle
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hns_pos : 0 < n - s := by linarith
  let β : ℝ := (n / 2 - s) / (n - s)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hns_pos.le
  have hβ1 : β ≤ 1 := (div_le_one hns_pos).mpr (by linarith)
  let w : V → ℝ := fun i => if i ∈ U then 1 else β
  have hcard_UcR : ((Uᶜ : Finset V).card : ℝ) = n - s := by
    have hle' : U.card ≤ Fintype.card V := by
      change (T.neighborFinset u ∪ T.neighborFinset v).card ≤ Fintype.card V
      omega
    rw [Finset.card_compl, Nat.cast_sub hle']
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i; dsimp only [w]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨hβ0, hβ1⟩]
  · rw [← Finset.sum_add_sum_compl U w]
    have h1 : (∑ i ∈ U, w i) = s := by
      have : ∀ i ∈ U, w i = 1 := fun i hi => by simp [w, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ i ∈ Uᶜ, w i) = (n - s) * β := by
      have : ∀ i ∈ Uᶜ, w i = β := fun i hi => by simp [w, Finset.mem_compl.mp hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_UcR]
    rw [h1, h2]
    dsimp only [β]
    field_simp [hns_pos.ne']
    ring
  · have hUU : (∑ i ∈ U, ∑ j ∈ U, adjR T i j) = 2 * p3 T u v := sum_union_adjR T htf u v
    have hUUc : (∑ i ∈ U, ∑ j ∈ Uᶜ, adjR T i j) = (d : ℝ) * s - 2 * p3 T u v := by
      have htot : (∑ i ∈ U, ∑ j : V, adjR T i j) = (d : ℝ) * s := by
        simp_rw [sum_adjR_row T hreg, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      have hsp : (∑ i ∈ U, ∑ j : V, adjR T i j) =
          (∑ i ∈ U, ∑ j ∈ U, adjR T i j) + (∑ i ∈ U, ∑ j ∈ Uᶜ, adjR T i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl U _).symm
      linarith
    have hUcU : (∑ i ∈ Uᶜ, ∑ j ∈ U, adjR T i j) = (d : ℝ) * s - 2 * p3 T u v := by
      rw [Finset.sum_comm]
      have hsym : ∀ j ∈ U, ∀ i ∈ Uᶜ, adjR T i j = adjR T j i := fun j _ i _ => adjR_symm T i j
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => hsym j hj i hi]
      exact hUUc
    have hUcUc : (∑ i ∈ Uᶜ, ∑ j ∈ Uᶜ, adjR T i j) =
        (d : ℝ) * n - 2 * (d : ℝ) * s + 2 * p3 T u v := by
      have htot : (∑ i : V, ∑ j : V, adjR T i j) = (d : ℝ) * n := by
        simp_rw [sum_adjR_row T hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]; rfl
      have hpart : (∑ i : V, ∑ j : V, adjR T i j) =
          (∑ i ∈ U, ∑ j ∈ U, adjR T i j) + (∑ i ∈ U, ∑ j ∈ Uᶜ, adjR T i j) +
          (∑ i ∈ Uᶜ, ∑ j ∈ U, adjR T i j) + (∑ i ∈ Uᶜ, ∑ j ∈ Uᶜ, adjR T i j) := by
        rw [← Finset.sum_add_sum_compl U (fun i => ∑ j : V, adjR T i j)]
        have h1 : ∀ i ∈ U, (∑ j : V, adjR T i j) =
            (∑ j ∈ U, adjR T i j) + (∑ j ∈ Uᶜ, adjR T i j) :=
          fun i _ => (Finset.sum_add_sum_compl U _).symm
        have h2 : ∀ i ∈ Uᶜ, (∑ j : V, adjR T i j) =
            (∑ j ∈ U, adjR T i j) + (∑ j ∈ Uᶜ, adjR T i j) :=
          fun i _ => (Finset.sum_add_sum_compl U _).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      linarith
    have hquad : (∑ i : V, w i * (∑ j : V, T.adjMatrix ℝ i j * w j)) =
        2 * p3 T u v + 2 * β * ((d : ℝ) * s - 2 * p3 T u v) +
        β ^ 2 * ((d : ℝ) * n - 2 * (d : ℝ) * s + 2 * p3 T u v) := by
      simp_rw [adjMatrix_eq_adjR]
      rw [← Finset.sum_add_sum_compl U (fun i => w i * (∑ j : V, adjR T i j * w j))]
      have hA : (∑ i ∈ U, w i * (∑ j : V, adjR T i j * w j)) =
          2 * p3 T u v + β * ((d : ℝ) * s - 2 * p3 T u v) := by
        have h1 : ∀ i ∈ U, w i * (∑ j : V, adjR T i j * w j) =
            (∑ j ∈ U, adjR T i j) + β * (∑ j ∈ Uᶜ, adjR T i j) := by
          intro i hi
          rw [show w i = 1 by simp [w, hi], one_mul,
            ← Finset.sum_add_sum_compl U (fun j => adjR T i j * w j)]
          have c1 : (∑ j ∈ U, adjR T i j * w j) = ∑ j ∈ U, adjR T i j :=
            Finset.sum_congr rfl fun j hj => by rw [show w j = 1 by simp [w, hj], mul_one]
          have c2 : (∑ j ∈ Uᶜ, adjR T i j * w j) = β * ∑ j ∈ Uᶜ, adjR T i j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j hj => by
              rw [show w j = β by simp [w, Finset.mem_compl.mp hj], mul_comm]
          rw [c1, c2]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, hUU, hUUc]
      have hB : (∑ i ∈ Uᶜ, w i * (∑ j : V, adjR T i j * w j)) =
          β * ((d : ℝ) * s - 2 * p3 T u v) +
          β ^ 2 * ((d : ℝ) * n - 2 * (d : ℝ) * s + 2 * p3 T u v) := by
        have h1 : ∀ i ∈ Uᶜ, w i * (∑ j : V, adjR T i j * w j) =
            β * (∑ j ∈ U, adjR T i j) + β ^ 2 * (∑ j ∈ Uᶜ, adjR T i j) := by
          intro i hi
          rw [show w i = β by simp [w, Finset.mem_compl.mp hi],
            ← Finset.sum_add_sum_compl U (fun j => adjR T i j * w j)]
          have c1 : (∑ j ∈ U, adjR T i j * w j) = ∑ j ∈ U, adjR T i j :=
            Finset.sum_congr rfl fun j hj => by rw [show w j = 1 by simp [w, hj], mul_one]
          have c2 : (∑ j ∈ Uᶜ, adjR T i j * w j) = β * ∑ j ∈ Uᶜ, adjR T i j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j hj => by
              rw [show w j = β by simp [w, Finset.mem_compl.mp hj], mul_comm]
          rw [c1, c2]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hUcU, hUcUc]
      rw [hA, hB]; ring
    rw [hquad]
    have h1s_ne : (1 - s / n) ≠ 0 := by
      have : 0 < 1 - s / n := by
        rw [sub_pos, div_lt_one hn_pos]; linarith
      exact this.ne'
    dsimp only [β]
    field_simp [hns_pos.ne', hn_pos.ne', h1s_ne]
    ring

private lemma nonedge_shrink_weighting {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (u v : V)
    (hgt : Fintype.card V < 2 * (T.neighborFinset u ∪ T.neighborFinset v).card)
    (hd : 2 * d < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let c : ℝ := cn T u v
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, w i) = n / 2 ∧
      (∑ i, w i * (∑ j, T.adjMatrix ℝ i j * w j)) / 2 =
        ((n / 2 - c) / (2 * ((d : ℝ) - c))) ^ 2 * p3 T u v := by
  intro n c
  let I0 : Finset V := T.neighborFinset u ∩ T.neighborFinset v
  let U : Finset V := T.neighborFinset u ∪ T.neighborFinset v
  let D : Finset V := U \ I0
  have hI0_sub : I0 ⊆ U := Finset.inter_subset_left.trans Finset.subset_union_left
  have hI0_card : (I0.card : ℝ) = c := (cn_eq_card_inter T u v).symm
  have hU_card_nat : U.card + I0.card = 2 * d := by
    have h := Finset.card_union_add_card_inter (T.neighborFinset u) (T.neighborFinset v)
    rw [card_neighborFinset_eq hreg u, card_neighborFinset_eq hreg v] at h
    change (T.neighborFinset u ∪ T.neighborFinset v).card +
      (T.neighborFinset u ∩ T.neighborFinset v).card = 2 * d
    omega
  have hD_card_nat : D.card = 2 * d - 2 * I0.card := by
    have h : D.card = U.card - (I0 ∩ U).card := Finset.card_sdiff
    rw [Finset.inter_eq_left.mpr hI0_sub] at h
    omega
  have hI0_le_d : I0.card ≤ d := by
    have h : I0.card ≤ (T.neighborFinset u).card := Finset.card_le_card Finset.inter_subset_left
    rwa [card_neighborFinset_eq hreg u] at h
  have hD_card : (D.card : ℝ) = 2 * ((d : ℝ) - c) := by
    have h2 : 2 * I0.card ≤ 2 * d := by omega
    rw [hD_card_nat, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hI0_card]
    ring
  have hU_gt : n < 2 * (2 * (d : ℝ) - c) := by
    have hU_R : (U.card : ℝ) = 2 * (d : ℝ) - c := by
      have hcast : ((U.card + I0.card : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ) := by
        exact_mod_cast hU_card_nat
      push_cast at hcast
      rw [hI0_card] at hcast
      linarith
    have hgtR : n < 2 * (U.card : ℝ) := by dsimp only [n]; exact_mod_cast hgt
    linarith
  have hc_lt_half : c < n / 2 := by
    have h1 : (I0.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hI0_le_d
    have h2 : 2 * (d : ℝ) < n := by dsimp only [n]; exact_mod_cast hd
    linarith
  have hdc_pos : 0 < (d : ℝ) - c := by linarith
  let γ : ℝ := (n / 2 - c) / (2 * ((d : ℝ) - c))
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  have hγ1 : γ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let w : V → ℝ := fun i => if i ∈ I0 then 1 else if i ∈ D then γ else 0
  have hdisj : Disjoint I0 D := Finset.disjoint_sdiff
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i; dsimp only [w]; split_ifs <;>
      first | exact ⟨zero_le_one, le_rfl⟩ | exact ⟨hγ0, hγ1⟩ | exact ⟨le_rfl, zero_le_one⟩
  · have hsupp : ∀ i : V, w i = (if i ∈ I0 then (1 : ℝ) else 0) + (if i ∈ D then γ else 0) := by
      intro i; dsimp only [w]
      by_cases h1 : i ∈ I0
      · have h2 : i ∉ D := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · simp [h1]
    simp_rw [hsupp, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      hI0_card, hD_card]
    dsimp only [γ]
    field_simp [hdc_pos.ne']
    ring
  · have hI0_no_U : ∀ i ∈ I0, ∀ j ∈ U, ¬ T.Adj i j := by
      intro i hi j hj hij
      have ⟨hiu, hiv⟩ := Finset.mem_inter.mp hi
      rcases Finset.mem_union.mp hj with hju | hjv
      · exact not_adj_of_common_nb htf ((T.mem_neighborFinset u i).mp hiu)
          ((T.mem_neighborFinset u j).mp hju) hij
      · exact not_adj_of_common_nb htf ((T.mem_neighborFinset v i).mp hiv)
          ((T.mem_neighborFinset v j).mp hjv) hij
    have hpt : ∀ i j : V, w i * (adjR T i j * w j) =
        γ ^ 2 * (if i ∈ U ∧ j ∈ U then adjR T i j else 0) := by
      intro i j
      by_cases hij : T.Adj i j
      · by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U
        · have hi_not_I0 : i ∉ I0 := fun h => hI0_no_U i h j hjU hij
          have hj_not_I0 : j ∉ I0 := fun h => hI0_no_U j h i hiU hij.symm
          have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hiU, hi_not_I0⟩
          have hjD : j ∈ D := Finset.mem_sdiff.mpr ⟨hjU, hj_not_I0⟩
          simp only [w, hi_not_I0, hj_not_I0, hiD, hjD, hiU, hjU, ↓reduceIte, and_self]
          ring
        · have hj_not_I0 : j ∉ I0 := fun h => hjU (hI0_sub h)
          have hj_not_D : j ∉ D := fun h => hjU (Finset.sdiff_subset h)
          simp [w, hjU, hj_not_I0, hj_not_D]
        · have hi_not_I0 : i ∉ I0 := fun h => hiU (hI0_sub h)
          have hi_not_D : i ∉ D := fun h => hiU (Finset.sdiff_subset h)
          simp [w, hiU, hi_not_I0, hi_not_D]
        · have hi_not_I0 : i ∉ I0 := fun h => hiU (hI0_sub h)
          have hi_not_D : i ∉ D := fun h => hiU (Finset.sdiff_subset h)
          simp [w, hiU, hi_not_I0, hi_not_D]
      · simp [adjR, hij]
    have hsum_eq : (∑ i : V, w i * (∑ j : V, T.adjMatrix ℝ i j * w j)) =
        γ ^ 2 * (2 * p3 T u v) := by
      simp_rw [adjMatrix_eq_adjR, Finset.mul_sum, hpt, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ i : V, (∑ j : V, if i ∈ U ∧ j ∈ U then adjR T i j else 0) =
          if i ∈ U then ∑ j ∈ U, adjR T i j else 0 := by
        intro i
        by_cases hi : i ∈ U
        · simp [hi]
        · simp [hi]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact sum_union_adjR T htf u v
    rw [hsum_eq]
    dsimp only [γ]
    ring

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

private lemma exists_edge_of_not_bip {V : Type} {T : SimpleGraph V}
    (hnc : ¬ T.Colorable 2) : ∃ u v : V, T.Adj u v := by
  by_contra hno
  push Not at hno
  apply hnc
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun {u v} huv => absurd huv (hno u v)⟩

private lemma h2_edge_case {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d)
    {u₀ v₀ : V} (huv₀ : T.Adj u₀ v₀) (hn_nat : 0 < Fintype.card V)
    (hT4_ge : ((d : ℝ) / (Fintype.card V : ℝ)) ^ 2 / 2 -
        27 / 256 * ((d : ℝ) / (Fintype.card V : ℝ)) ≤
      sumT4 T / (Fintype.card V : ℝ) ^ 4) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn_nat
  let r : ℝ := (d : ℝ) / n
  let T4 : ℝ := sumT4 T / n ^ 4
  have hD : (d : ℝ) = r * n := by dsimp only [r]; field_simp [hn_pos.ne']
  have hT4_eq : sumT4 T = T4 * n ^ 4 := by dsimp only [T4]; field_simp [hn_pos.ne']
  have hex : ∃ u v : V, T.Adj u v ∧ (n * (d : ℝ) - 2 * p3 T u v) / 8 ≤ 27 / 1024 * n ^ 2 := by
    by_contra hno
    push Not at hno
    have hsum_gt : (∑ u : V, ∑ v : V, adjR T u v * (27 / 1024 * n ^ 2)) <
        ∑ u : V, ∑ v : V, adjR T u v * ((n * (d : ℝ) - 2 * p3 T u v) / 8) := by
      have hle : ∀ u v : V, adjR T u v * (27 / 1024 * n ^ 2) ≤
          adjR T u v * ((n * (d : ℝ) - 2 * p3 T u v) / 8) := by
        intro u v
        by_cases huv : T.Adj u v
        · have hlt := hno u v huv
          simp [adjR, huv, hlt.le]
        · simp [adjR, huv]
      have hlt0 : adjR T u₀ v₀ * (27 / 1024 * n ^ 2) <
          adjR T u₀ v₀ * ((n * (d : ℝ) - 2 * p3 T u₀ v₀) / 8) := by
        have hlt := hno u₀ v₀ huv₀
        simp [adjR, huv₀, hlt]
      refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => hle u v)
        ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun v _ => hle u₀ v)
          ⟨v₀, Finset.mem_univ v₀, hlt0⟩⟩
    have hlhs : (∑ u : V, ∑ v : V, adjR T u v * (27 / 1024 * n ^ 2)) =
        n * (d : ℝ) * (27 / 1024 * n ^ 2) := by
      simp_rw [← Finset.sum_mul, sum_adjR_row T hreg, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]; rfl
    have hrhs : (∑ u : V, ∑ v : V, adjR T u v * ((n * (d : ℝ) - 2 * p3 T u v) / 8)) =
        ((n * (d : ℝ)) ^ 2 - 2 * sumT4 T) / 8 := by
      have hpt : ∀ u v : V, adjR T u v * ((n * (d : ℝ) - 2 * p3 T u v) / 8) =
          (n * (d : ℝ) * adjR T u v - 2 * (adjR T u v * p3 T u v)) / 8 := fun u v => by ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : (∑ u : V, ∑ v : V, adjR T u v) = n * (d : ℝ) := by
        simp_rw [sum_adjR_row T hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      rw [h1, sum_adjR_mul_p3 T]
      ring
    rw [hlhs, hrhs, hD, hT4_eq] at hsum_gt
    have hdiff : (r * n) * n * (27 / 1024 * n ^ 2) - ((n * (r * n)) ^ 2 - 2 * (T4 * n ^ 4)) / 8 =
        n ^ 4 / 4 * (T4 - (r ^ 2 / 2 - 27 / 256 * r)) := by ring
    have hnn : 0 ≤ n ^ 4 / 4 * (T4 - (r ^ 2 / 2 - 27 / 256 * r)) := by
      have hsub : 0 ≤ T4 - (r ^ 2 / 2 - 27 / 256 * r) := sub_nonneg.mpr hT4_ge
      positivity
    linarith
  obtain ⟨u, v, _, hbound⟩ := hex
  obtain ⟨w, hw_b, hw_s, hw_q⟩ := edge_weighting T htf hreg u v
  exact ⟨w, hw_b, hw_s, by rw [hw_q]; exact hbound⟩

private lemma exists_good_nonedge {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d)
    (u₀ : V) (hn_nat : 0 < Fintype.card V)
    (hr1 : (11 / 40 : ℝ) ≤ (d : ℝ) / (Fintype.card V : ℝ))
    (hr2 : (d : ℝ) / (Fintype.card V : ℝ) ≤ (79 / 250 : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ)
    let r : ℝ := (d : ℝ) / n
    ∃ u v : V, ¬ T.Adj u v ∧ p3 T u v / n ^ 2 ≤ QFn r (cn T u v / n) := by
  intro n r
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn_nat
  have hD : (d : ℝ) = r * n := by dsimp only [r]; field_simp [hn_pos.ne']
  let T4 : ℝ := sumT4 T / n ^ 4
  have hT4_eq : sumT4 T = T4 * n ^ 4 := by dsimp only [T4]; field_simp [hn_pos.ne']
  have hmaster := master_T4_bound T htf hreg hn_nat
  have hcT_pos : 0 < 84 / 5 * r - 129 / 50 := by linarith
  have hsum_le : (∑ u : V, ∑ v : V,
      (1 - adjR T u v) * (p3 T u v / n ^ 2 - QFn r (cn T u v / n))) ≤ 0 := by
    have hpt : ∀ u v : V,
        (1 - adjR T u v) * (p3 T u v / n ^ 2 - QFn r (cn T u v / n)) =
        (p3 T u v - adjR T u v * p3 T u v) / n ^ 2 -
        q0Fn r * (1 - adjR T u v) -
        (q1Fn r / n) * cn T u v +
        (1 / (3 * n ^ 2)) * cn T u v ^ 2 := by
      intro u v
      have h0 := adjR_mul_cn_eq_zero htf u v
      have h1 : (1 - adjR T u v) * cn T u v = cn T u v := by linarith
      have h2 : (1 - adjR T u v) * cn T u v ^ 2 = cn T u v ^ 2 := by
        calc (1 - adjR T u v) * cn T u v ^ 2 = ((1 - adjR T u v) * cn T u v) * cn T u v := by ring
          _ = cn T u v ^ 2 := by rw [h1]; ring
      dsimp only [QFn]
      calc (1 - adjR T u v) * (p3 T u v / n ^ 2 - (q0Fn r + q1Fn r * (cn T u v / n) - 1 / 3 * (cn T u v / n) ^ 2))
          = (p3 T u v - adjR T u v * p3 T u v) / n ^ 2 - q0Fn r * (1 - adjR T u v) -
            (q1Fn r / n) * ((1 - adjR T u v) * cn T u v) +
            (1 / (3 * n ^ 2)) * ((1 - adjR T u v) * cn T u v ^ 2) := by ring
        _ = _ := by rw [h1, h2]
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum]
    have hA1 : (∑ _u : V, ∑ _v : V, (1 : ℝ)) = n ^ 2 := by simp [n, sq]
    have hA2 : (∑ u : V, ∑ v : V, adjR T u v) = n * (d : ℝ) := by
      simp_rw [sum_adjR_row T hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    rw [sum_p3_all T hreg, sum_adjR_mul_p3 T, hA1, hA2, sum_cn_all T hreg]
    change (n * (d : ℝ) ^ 3 - sumT4 T) / n ^ 2 - q0Fn r * (n ^ 2 - n * (d : ℝ)) -
      q1Fn r / n * (n * (d : ℝ) ^ 2) + 1 / (3 * n ^ 2) * sumT4 T ≤ 0
    have hsimp : (n * (d : ℝ) ^ 3 - sumT4 T) / n ^ 2 - q0Fn r * (n ^ 2 - n * (d : ℝ)) -
        q1Fn r / n * (n * (d : ℝ) ^ 2) + 1 / (3 * n ^ 2) * sumT4 T =
        -n ^ 2 * (q0Fn r * (1 - r) + q1Fn r * r ^ 2 - r ^ 3 + (2 / 3 : ℝ) * T4) := by
      rw [hD, hT4_eq]
      field_simp [hn_pos.ne']
      ring
    rw [hsimp]
    have hpoly := poly_sum_bound hr1 hr2
    have hinner : 0 ≤ q0Fn r * (1 - r) + q1Fn r * r ^ 2 - r ^ 3 + (2 / 3 : ℝ) * T4 := by
      have hmul : 0 ≤ (84 / 5 * r - 129 / 50) *
          (q0Fn r * (1 - r) + q1Fn r * r ^ 2 - r ^ 3 + (2 / 3 : ℝ) * T4) := by
        dsimp only at hmaster; linarith
      exact nonneg_of_mul_nonneg_right hmul hcT_pos
    nlinarith [sq_nonneg n]
  by_contra hno
  push Not at hno
  have hsum_pos : 0 < ∑ u : V, ∑ v : V,
      (1 - adjR T u v) * (p3 T u v / n ^ 2 - QFn r (cn T u v / n)) := by
    have hnn : ∀ u v : V, 0 ≤ (1 - adjR T u v) * (p3 T u v / n ^ 2 - QFn r (cn T u v / n)) := by
      intro u v
      by_cases huv : T.Adj u v
      · simp [adjR, huv]
      · have hgt := hno u v huv
        simp only [adjR, huv, ↓reduceIte, sub_zero, one_mul]
        linarith
    have hpos0 : 0 < (1 - adjR T u₀ u₀) * (p3 T u₀ u₀ / n ^ 2 - QFn r (cn T u₀ u₀ / n)) := by
      have hna : ¬ T.Adj u₀ u₀ := T.loopless.irrefl u₀
      have hgt := hno u₀ u₀ hna
      simp only [adjR, hna, ↓reduceIte, sub_zero, one_mul]
      linarith
    have h0 : (0 : ℝ) = ∑ _u : V, ∑ _v : V, (0 : ℝ) := by simp
    rw [h0]
    refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => hnn u v)
      ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun v _ => hnn u₀ v)
        ⟨u₀, Finset.mem_univ u₀, hpos0⟩⟩
  linarith

private lemma h2_nonedge_case {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d)
    (u₀ : V) (hn_nat : 0 < Fintype.card V) (hd_half : 2 * d < Fintype.card V)
    (hr1 : (11 / 40 : ℝ) ≤ (d : ℝ) / (Fintype.card V : ℝ))
    (hr2 : (d : ℝ) / (Fintype.card V : ℝ) ≤ (79 / 250 : ℝ)) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn_nat
  let r : ℝ := (d : ℝ) / n
  have hD : (d : ℝ) = r * n := by dsimp only [r]; field_simp [hn_pos.ne']
  obtain ⟨u, v, _, hbound⟩ := exists_good_nonedge T htf hreg u₀ hn_nat hr1 hr2
  let U : Finset V := T.neighborFinset u ∪ T.neighborFinset v
  let cR : ℝ := cn T u v / n
  have hc_eq : cn T u v = cR * n := by dsimp only [cR]; field_simp [hn_pos.ne']
  have hU_card : (U.card : ℝ) = 2 * (d : ℝ) - cn T u v := by
    have h := Finset.card_union_add_card_inter (T.neighborFinset u) (T.neighborFinset v)
    rw [card_neighborFinset_eq hreg u, card_neighborFinset_eq hreg v] at h
    have hcast : ((U.card + (T.neighborFinset u ∩ T.neighborFinset v).card : ℕ) : ℝ) =
        ((2 * d : ℕ) : ℝ) := by
      change (((T.neighborFinset u ∪ T.neighborFinset v).card +
        (T.neighborFinset u ∩ T.neighborFinset v).card : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ)
      exact_mod_cast (show (T.neighborFinset u ∪ T.neighborFinset v).card +
        (T.neighborFinset u ∩ T.neighborFinset v).card = 2 * d by omega)
    push_cast at hcast
    rw [← cn_eq_card_inter T u v] at hcast
    linarith
  by_cases hle : 2 * U.card ≤ Fintype.card V
  · obtain ⟨w, hw_b, hw_s, hw_q⟩ := nonedge_pad_weighting T htf hreg u v hle hn_nat
    refine ⟨w, hw_b, hw_s, ?_⟩
    rw [hw_q]
    have hpad := poly_pad_bound (c := cR) hr1 hr2
    have h1s : 1 - (U.card : ℝ) / n = 1 - 2 * r + cR := by
      rw [hU_card, hD, hc_eq]; field_simp [hn_pos.ne']; ring
    have h1s_pos : 0 < 1 - (U.card : ℝ) / n := by
      have h2U : 2 * (U.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hle
      rw [sub_pos, div_lt_one hn_pos]; linarith
    rw [div_le_iff₀ (by positivity)]
    have hstep : p3 T u v / n ^ 2 ≤ 27 / 256 * (1 - 2 * r + cR) ^ 2 - r * (1 / 2 - 2 * r + cR) :=
      hbound.trans hpad
    have hmul := mul_le_mul_of_nonneg_right hstep (sq_nonneg n)
    have hlhs : p3 T u v / n ^ 2 * n ^ 2 = p3 T u v := by field_simp [hn_pos.ne']
    rw [hlhs] at hmul
    have hrhs_eq : (27 / 256 * (1 - 2 * r + cR) ^ 2 - r * (1 / 2 - 2 * r + cR)) * n ^ 2 +
        (d : ℝ) * (n / 2 - (U.card : ℝ)) =
        27 / 1024 * n ^ 2 * (4 * (1 - (U.card : ℝ) / n) ^ 2) := by
      rw [h1s, hU_card, hD, hc_eq]; ring
    linarith
  · have hgt : Fintype.card V < 2 * U.card := not_le.mp hle
    obtain ⟨w, hw_b, hw_s, hw_q⟩ := nonedge_shrink_weighting T htf hreg u v hgt hd_half
    refine ⟨w, hw_b, hw_s, ?_⟩
    rw [hw_q]
    have hshr := poly_shr_bound (c := cR) hr1 hr2
    have hdc_pos : 0 < r - cR := by
      have hU_gt : n < 2 * (2 * (d : ℝ) - cn T u v) := by
        have : n < 2 * (U.card : ℝ) := by dsimp only [n]; exact_mod_cast hgt
        linarith
      have h1 : n < n * (2 * (2 * r - cR)) := by
        calc n < 2 * (2 * (d : ℝ) - cn T u v) := hU_gt
          _ = n * (2 * (2 * r - cR)) := by rw [hD, hc_eq]; ring
      have h2 : 1 < 2 * (2 * r - cR) := by nlinarith
      linarith
    have hrat : ((n / 2 - cn T u v) / (2 * ((d : ℝ) - cn T u v))) ^ 2 * p3 T u v =
        (1 / 2 - cR) ^ 2 * (p3 T u v / n ^ 2) / (4 * (r - cR) ^ 2) * n ^ 2 := by
      rw [hD, hc_eq]
      have hdcn : r * n - cR * n ≠ 0 := by
        have : 0 < (r - cR) * n := mul_pos hdc_pos hn_pos
        linarith
      field_simp [hn_pos.ne', hdc_pos.ne', hdcn]
      ring
    rw [hrat]
    have hmul : (1 / 2 - cR) ^ 2 * (p3 T u v / n ^ 2) ≤ (1 / 2 - cR) ^ 2 * QFn r cR :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    have hcomb : (1 / 2 - cR) ^ 2 * (p3 T u v / n ^ 2) ≤ 27 / 256 * (r - cR) ^ 2 := by
      linarith
    have hdiv : (1 / 2 - cR) ^ 2 * (p3 T u v / n ^ 2) / (4 * (r - cR) ^ 2) ≤ 27 / 1024 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg n)

private lemma h2_proof : OMA.R_arxiv_2611_07082_R2_H1_R2.H2 := by
  intro V _ _ T _ d htf hreg hnc h29 h13 _ _
  obtain ⟨u₀, v₀, huv₀⟩ := exists_edge_of_not_bip hnc
  have hn_nat : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u₀⟩
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn_nat
  let r : ℝ := (d : ℝ) / n
  have hr_lo : (3 / 13 : ℝ) < r := by
    dsimp only [r]
    rw [div_lt_div_iff₀ (by norm_num) hn_pos]
    have h13R : (3 : ℝ) * n < 13 * (d : ℝ) := by dsimp only [n]; exact_mod_cast h13
    linarith
  have hd_half : 2 * d < Fintype.card V := by omega
  by_cases hedge : r ≤ 11 / 40 ∨ 79 / 250 ≤ r
  · have hmaster := master_T4_bound T htf hreg hn_nat
    have hcT_pos : 0 < 84 / 5 * r - 129 / 50 := by linarith
    have hpoly : (84 / 5 * r - 129 / 50) * (r ^ 2 / 2 - 27 / 256 * r) ≤
        1146 / 25 * r ^ 4 - 1323 / 50 * r ^ 3 + 51453 / 10000 * r ^ 2 -
          3681 / 20000 * r - 81 / 2500 := by
      rcases hedge with h1 | h2
      · exact poly_edge_left hr_lo.le h1
      · exact poly_edge_right h2
    have hT4_ge : r ^ 2 / 2 - 27 / 256 * r ≤ sumT4 T / n ^ 4 := by
      have hmul : 0 ≤ (84 / 5 * r - 129 / 50) * (sumT4 T / n ^ 4 - (r ^ 2 / 2 - 27 / 256 * r)) := by
        dsimp only at hmaster; linarith
      have hsub := nonneg_of_mul_nonneg_right hmul hcT_pos
      linarith
    exact h2_edge_case T htf hreg huv₀ hn_nat hT4_ge
  · push Not at hedge
    exact h2_nonedge_case T htf hreg u₀ hn_nat hd_half hedge.1.le hedge.2.le

end OMA.SparseHalfH2

theorem OMA.solution : OMA.R_arxiv_2611_07082_R2_H1_R2.H2 :=
  OMA.SparseHalfH2.h2_proof
