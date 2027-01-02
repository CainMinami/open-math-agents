import OMAReductions.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1
import Mathlib

/-!
# A saturated extension problem on a core of 26 vertices

Counting identities and basic tables adapted from the merged H1 proof by @Pampasgras.
The independent-block approach builds on @HenryHe520's notes for the middle degrees.

* `estimates` proves bounds on the two sides separately. The strengthened twelve-vertex
  argument excludes degree sum 50 and analyzes the equality case of 9D - T ≥ 360.
  D counts ordered edges and T counts ordered triangles. On thirteen vertices the
  degree sum 64 would force a specific matching on the four neighbours of each
  degree-four vertex. The triangle formed with its two low-degree neighbours gives a
  contradiction. The order-twenty bound uses both this exclusion and equality analysis.
* `blocks` chooses an independent five P in the link and an independent four Q through a
  low-degree vertex on the far side. Above average degree four, P is a whole neighbourhood.
* In the three remaining problems G is used only on X ∪ Y, of size 26. P and Q are labels
  for nine neighbourhoods M in this core. A pair of labels in opposite blocks can be joined
  precisely when their common mask contains no edge, after saturating the cut. E recovers
  the graph outside the root. Every missing edge across the cut needs a blocking edge.
* For each independent Z in the core and L in Q with no edges to Z, count all the labels
  of P missing Z and blocked from every member of L. All these labels extend Z ∪ L at once.
  The analogous count with Y and Q excludes independent fives on the far side.
-/

namespace OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1_H3_R1

open Finset

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 4000 in
open Classical in
/-- Separate estimates for arbitrary vertex sets of the indicated sizes. The first
conclusion also chooses the independent five, the second works with any threshold k. -/
theorem estimates {V : Type} [DecidableEq V] :
    (∀ (G : SimpleGraph V) (D : Finset V), (∀ I ⊆ D, ¬ G.IsNClique 3 I) →
      (∀ I ⊆ D, ¬ Gᶜ.IsNClique 6 I) → 15 ≤ #D → #D ≤ 17 →
      let a := (G.induce (D : Set V)).edgeSet.ncard
      (if #D = 15 then 25 else if #D = 16 then 31 else 38) ≤ a ∧ 2 * a ≤ 5 * #D ∧
      ∃ P ⊆ D, Gᶜ.IsNClique 5 P ∧ (a ≤ 2 * #D ∨ ∃ x ∈ D, D.filter (G.Adj x) = P)) ∧
    (∀ (G : SimpleGraph V) (J : Finset V), (∀ I ⊆ J, ¬ G.IsNClique 4 I) →
      (∀ I ⊆ J, ¬ Gᶜ.IsNClique 5 I) → 18 ≤ #J → #J ≤ 20 →
      let b := (G.induce (J : Set V)).edgeSet.ncard
      (if #J = 20 then 64 else if #J = 19 then 55 else 47) ≤ b ∧
      ∀ k : ℕ, k + 10 ≤ #J → 2 * b < (k + 1) * #J →
        ∃ Q ⊆ J, Gᶜ.IsNClique 4 Q ∧ ∃ q ∈ Q, #(J.filter (G.Adj q)) ≤ k) := by
  /- The pairs `(s, t)` that the recursion visits. -/
  let pairs : List (ℕ × ℕ) :=
    [(2, 1), (2, 2), (3, 1), (2, 3), (3, 2), (4, 1), (2, 4), (3, 3), (4, 2), (5, 1), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1), (3, 5), (4, 4), (5, 3), (6, 2), (4, 5), (6, 3)]

  /- Entry `n` of `table s t` is `(T, c, l, m)`: `T` bounds the arcs from below, `(c, l, m)` proves it. -/
  let table : ℕ → ℕ → List (ℤ × ℤ × ℤ × ℤ)
    | 2, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
    | 2, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
    | 3, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
    | 2, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
    | 3, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (1000000, 1, 0, 1)]
    | 4, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
    | 2, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
    | 3, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 1000000, 1000000),
      (10, 1, 500000, 1000000), (1000000, 1, 0, 1)]
    | 4, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
      (1000000, 1, 0, 1)]
    | 5, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
    | 2, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
    | 3, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 4, 2), (4, 1, 5, 4),
      (6, 1, 10, 10), (12, 1, 7, 12), (20, 1, 4, 10), (1000000, 1, 0, 1)]
    | 4, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
      (12, 1, 500000, 1000000), (21, 3, 1000001, 3000000), (32, 2, 500001, 2000000),
      (1000000, 1, 0, 1)]
    | 5, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
      (12, 3, 1000000, 3000000), (1000000, 1, 0, 1)]
    | 6, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
    | 3, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
      (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 12, 12), (14, 1, 9, 14), (20, 1, 12, 24), (30, 1, 9, 24),
      (40, 1, 6, 20), (52, 1, 250000, 1000000), (1000000, 1, 0, 1)]
    | 4, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 4, 2), (4, 1, 5, 4),
      (6, 1, 8, 8), (10, 1, 7, 10), (14, 1, 8, 14), (18, 1, 14, 28), (27, 1, 11, 29),
      (36, 1, 10, 32), (46, 1, 13, 49), (58, 1, 10, 44), (70, 1, 200000, 1000000),
      (90, 3, 500002, 3000000), (112, 7, 1000003, 7000000), (136, 1, 125000, 1000000),
      (1000000, 1, 0, 1)]
    | 5, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
      (12, 1, 8, 16), (18, 1, 7, 18), (24, 3, 1000000, 3000000), (36, 2, 500001, 2000000),
      (50, 5, 1000004, 5000000), (66, 3, 500003, 3000000), (84, 7, 1000004, 7000000),
      (104, 1, 125000, 1000000), (1000000, 1, 0, 1)]
    | 6, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
      (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (1000000, 1, 0, 1)]
    | 4, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
      (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 10, 10), (12, 1, 9, 12), (16, 1, 10, 16),
      (20, 1, 11, 20), (24, 1, 17, 34), (33, 1, 14, 35), (42, 1, 15, 44), (51, 1, 14, 47),
      (60, 1, 16, 60), (71, 1, 13, 54), (84, 1, 16, 74), (97, 1, 15, 76), (110, 1, 16, 88),
      (125, 1, 25, 148), (144, 1, 22, 144), (165, 1, 21, 150), (186, 1, 24, 186),
      (212, 1, 17, 144), (242, 1, 14, 130), (275, 1, 11, 112), (315, 1, 8, 90), (372, 1, 5, 64),
      (1000000, 1, 0, 1)]
    | 6, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
      (12, 1, 8, 16), (18, 1, 7, 18), (24, 1, 10, 30), (32, 1, 9, 32), (40, 1, 250000, 1000000),
      (55, 5, 1000003, 5000000), (72, 3, 500003, 3000000), (91, 7, 1000009, 7000000),
      (112, 2, 250003, 2000000), (135, 3, 333337, 3000000), (160, 1, 100001, 1000000),
      (187, 11, 1000005, 11000000), (216, 3, 250000, 3000000), (1000000, 1, 0, 1)]
    | _, _ => []


  /- 1 if `x` and `y` are adjacent, else 0. -/
  let adj (G : SimpleGraph V) (x y : V) : ℤ := if G.Adj x y then 1 else 0

  /- The number of ordered adjacent pairs from `A` to `B`; for `A = B` twice the number of edges. -/
  let arcs (G : SimpleGraph V) (A B : Finset V) : ℤ := ∑ x ∈ A, ∑ y ∈ B, adj G x y

  /- The neighbours of `v` in `S`. -/
  let near (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

  /- The vertices of `S` other than `v` that are not adjacent to `v`. -/
  let far (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
    (S.filter fun x => ¬ G.Adj v x).erase v

  /- `S` contains no clique of size `s` and no independent set of size `t`. -/
  let Good (G : SimpleGraph V) (s t : ℕ) (S : Finset V) : Prop :=
    (∀ I ⊆ S, ¬ G.IsNClique s I) ∧ ∀ I ⊆ S, ¬ Gᶜ.IsNClique t I

  have adj_comm (G : SimpleGraph V) (x y : V) : adj G x y = adj G y x :=
    if_congr (G.adj_comm x y) rfl rfl

  have adj_self (G : SimpleGraph V) (x : V) : adj G x x = 0 := by simp [adj]

  have mem_near {G : SimpleGraph V} {S : Finset V} {v x : V} :
      x ∈ near G S v ↔ x ∈ S ∧ G.Adj v x := by simp [near]

  have mem_far {G : SimpleGraph V} {S : Finset V} {v x : V} :
      x ∈ far G S v ↔ x ≠ v ∧ x ∈ S ∧ ¬ G.Adj v x := by simp [far]

  have arcs_comm (G : SimpleGraph V) (A B : Finset V) : arcs G A B = arcs G B A := by
    unfold arcs
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => adj_comm G _ _

  have arcs_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ arcs G A B :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => by unfold adj; split <;> norm_num

  /- `S` consists of the neighbours of `v`, of `v` itself, and of the other vertices. -/
  have split_sum (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) (h : V → ℤ) :
      ∑ y ∈ S, h y = ∑ y ∈ near G S v, h y + (h v + ∑ y ∈ far G S v, h y) := by
    classical
    have h1 : h v + ∑ y ∈ far G S v, h y = ∑ y ∈ S.filter (fun x => ¬ G.Adj v x), h y := by
      unfold far
      convert add_sum_erase (S.filter fun x => ¬ G.Adj v x) h (mem_filter.mpr ⟨hv, G.irrefl⟩)
    rw [h1]
    unfold near
    convert (sum_filter_add_sum_filter_not S (G.Adj v) h).symm

  have adj_near {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ near G S v) :
      adj G v x = 1 := by simp [adj, (mem_near.mp hx).2]

  have adj_far {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ far G S v) :
      adj G v x = 0 := by simp [adj, (mem_far.mp hx).2.2]

  have row_sum (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
      ∑ y ∈ S, adj G v y = #(near G S v) := by
    rw [split_sum G hv, sum_congr rfl fun x hx => adj_near hx, adj_self,
      sum_congr rfl fun x hx => adj_far hx]
    simp

  have card_split (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
      #(far G S v) = #S - 1 - #(near G S v) ∧ #(near G S v) < #S := by
    have h := split_sum G hv fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    omega

  /- Edges inside the non-neighbours of `v`, counted through the degrees of the neighbours. -/
  have vertex_identity (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
      arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S =
        arcs G S S + arcs G (near G S v) (near G S v) := by
    have h1 : arcs G S S = arcs G (near G S v) S + (∑ y ∈ S, adj G v y + arcs G (far G S v) S) :=
      split_sum G hv fun x => ∑ y ∈ S, adj G x y
    have h2 (A : Finset V) : arcs G A S =
        arcs G A (near G S v) + (∑ x ∈ A, adj G x v + arcs G A (far G S v)) := by
      unfold arcs
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => split_sum G hv _
    have h3 : ∑ x ∈ near G S v, adj G x v = #(near G S v) := by
      rw [sum_congr rfl fun x hx => (adj_comm G x v).trans (adj_near hx)]
      simp
    have h4 : ∑ x ∈ far G S v, adj G x v = 0 :=
      sum_eq_zero fun x hx => (adj_comm G x v).trans (adj_far hx)
    have h5 := arcs_comm G (far G S v) (near G S v)
    have h6 := h2 (near G S v)
    have h7 := h2 (far G S v)
    have h8 := row_sum G hv
    linarith

  have sum_near (G : SimpleGraph V) (S : Finset V) :
      ∑ v ∈ S, arcs G (near G S v) S = ∑ x ∈ S, (#(near G S x) : ℤ) ^ 2 := by
    classical
    have h (v : V) : arcs G (near G S v) S = ∑ x ∈ S, adj G v x * ∑ y ∈ S, adj G x y := by
      unfold arcs near
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : G.Adj v x <;> simp [adj, h]
    simp_rw [h]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_mul, sum_congr rfl fun v _ => adj_comm G v x, row_sum G hx, sq]

  have arcs_compl (G : SimpleGraph V) (S : Finset V) :
      arcs Gᶜ S S + arcs G S S = #S * (#S - 1 : ℤ) := by
    unfold arcs
    rw [← sum_add_distrib]
    have h : ∀ x ∈ S, ∑ y ∈ S, adj Gᶜ x y + ∑ y ∈ S, adj G x y = (#S - 1 : ℤ) := by
      intro x hx
      rw [← sum_add_distrib]
      have e (y : V) : adj Gᶜ x y + adj G x y = 1 - if x = y then 1 else 0 := by
        by_cases hxy : x = y
        · subst hxy; simp [adj]
        · by_cases ha : G.Adj x y <;> simp [adj, ha, hxy]
      simp_rw [e]
      rw [sum_sub_distrib]
      simp [hx]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

  have good_far {G : SimpleGraph V} {s t : ℕ} {S : Finset V} {v : V} (h : Good G s (t + 1) S)
      (hv : v ∈ S) : Good G s t (far G S v) := by
    have hsub : far G S v ⊆ S := fun x hx => (mem_far.mp hx).2.1
    refine ⟨fun I hI => h.1 I (hI.trans hsub), fun I hI hc => ?_⟩
    refine h.2 (insert v I) (insert_subset hv (hI.trans hsub)) (hc.insert fun b hb => ?_)
    have hb' := mem_far.mp (hI hb)
    exact (G.compl_adj v b).mpr ⟨hb'.1.symm, hb'.2.2⟩

  have good_near {G : SimpleGraph V} {s t : ℕ} {S : Finset V} {v : V} (h : Good G (s + 1) t S)
      (hv : v ∈ S) : Good Gᶜ t s (near G S v) := by
    have hsub : near G S v ⊆ S := fun x hx => (mem_near.mp hx).1
    refine ⟨fun I hI => h.2 I (hI.trans hsub), fun I hI hc => ?_⟩
    rw [compl_compl] at hc
    exact h.1 (insert v I) (insert_subset hv (hI.trans hsub))
      (hc.insert fun b hb => (mem_near.mp (hI hb)).2)

  have good_one {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good G s t S)
      (hst : s = 1 ∨ t = 1) : S = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases hst with rfl | rfl
    · exact h.1 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])
    · exact h.2 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])

  /- Table values from this size on mean that no such set exists. -/
  let inf : ℤ := 1000000

  /- `T s t n`: a lower bound for `arcs` on `n` vertices without `s`-clique and independent `t`-set. -/
  let T (s t n : ℕ) : ℤ := ((table s t).getD n (inf, 0, 0, 0)).1

  /- One table entry `(T, c, l, m)` follows from the entries for smaller sets. -/
  let Entry (s t n : ℕ) (e : ℤ × ℤ × ℤ × ℤ) : Prop :=
    e.1 ≤ 0 ∨ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 * (e.1 - 1) < e.2.2.2 * n ∧ ∀ d < n,
      e.2.1 * (n * d - d * d - d - T s (t - 1) (n - 1 - d) - T t (s - 1) d) ≤ e.2.2.1 * d - e.2.2.2

  let _ (s t n : ℕ) (e : ℤ × ℤ × ℤ × ℤ) : Decidable (Entry s t n e) := by
    unfold Entry; infer_instance

  /- The table is closed under the recursion and every entry is justified. -/
  have table_ok : ∀ p ∈ pairs, T p.1 p.2 0 = 0 ∧ (p.1 = 1 ∨ p.2 = 1 ∨
      2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (p.1, p.2 - 1) ∈ pairs ∧ (p.2, p.1 - 1) ∈ pairs ∧
      2 ≤ (table p.1 p.2).length ∧ (table p.1 p.2).length ≤ 100 ∧
      T p.1 p.2 ((table p.1 p.2).length - 1) = inf ∧
      ∀ n < (table p.1 p.2).length, 0 < n →
        Entry p.1 p.2 n ((table p.1 p.2).getD n (inf, 0, 0, 0))) := by
    (clear! V; decide +kernel +revert)

  /- One step of the recursion: the entry for `n = #S` from the bounds for all smaller sets. -/
  have step (G : SimpleGraph V) {s t : ℕ} {S : Finset V} (h : Good G (s + 1) (t + 1) S)
      (far_bound : ∀ F, Good G (s + 1) t F → T (s + 1) t #F ≤ arcs G F F)
      (near_bound : ∀ N, Good Gᶜ (t + 1) s N → T (t + 1) s #N ≤ arcs Gᶜ N N)
      (e : ℤ × ℤ × ℤ × ℤ) (he : Entry (s + 1) (t + 1) #S e) : e.1 ≤ arcs G S S := by
    rcases he with he | ⟨hc, hl, hr, hd⟩
    · exact he.trans (arcs_nonneg G S S)
    have hD : arcs G S S = ∑ v ∈ S, (#(near G S v) : ℤ) := sum_congr rfl fun v hv => row_sum G hv
    have hid : ∑ v ∈ S, (arcs G (far G S v) (far G S v) - arcs G (near G S v) (near G S v)
        + 2 * (#(near G S v) : ℤ) ^ 2 - #S * #(near G S v)) = 0 := by
      have h1 : ∑ v ∈ S, (arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S) =
          ∑ v ∈ S, (arcs G S S + arcs G (near G S v) (near G S v)) :=
        sum_congr rfl fun v hv => vertex_identity G hv
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_near, sum_const, nsmul_eq_mul]
        at h1 ⊢
      rw [← hD]
      linarith
    have hw : ∀ v ∈ S, e.2.1 * (arcs G (far G S v) (far G S v) - arcs G (near G S v) (near G S v)
        + 2 * (#(near G S v) : ℤ) ^ 2 - #S * #(near G S v)) ≥ e.2.2.2 - e.2.2.1 * #(near G S v) := by
      intro v hv
      obtain ⟨hF, hN⟩ := card_split G hv
      have h1 := far_bound _ (good_far h hv)
      have h2 := near_bound _ (good_near h hv)
      have h3 := arcs_compl G (near G S v)
      have h4 := hd _ hN
      rw [hF] at h1
      simp only [Nat.add_sub_cancel] at h4
      nlinarith
    have h5 := sum_le_sum hw
    rw [← mul_sum, hid, sum_sub_distrib, ← mul_sum, ← hD] at h5
    simp only [sum_const, nsmul_eq_mul, mul_zero] at h5
    by_contra hlt
    have h6 : arcs G S S ≤ e.1 - 1 := by omega
    have h7 := mul_le_mul_of_nonneg_left h6 hl
    linarith

  /- Every table value is a true lower bound. -/
  have arcs_ge : ∀ k s t : ℕ, s + t ≤ k → (s, t) ∈ pairs → ∀ (G : SimpleGraph V) (S : Finset V),
      Good G s t S → T s t #S ≤ arcs G S S := by
    intro k
    induction k with
    | zero =>
      intro s t hk hp G S h
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
      have := table_ok _ hp
      simp at this
    | succ k ih =>
      intro s t hk hp G S h
      obtain ⟨h0, h1⟩ := table_ok _ hp
      dsimp only at h0 h1
      by_cases hst : s = 1 ∨ t = 1
      · rw [good_one h hst, card_empty, h0]
        exact arcs_nonneg G _ _
      obtain ⟨hs, ht, hp1, hp2, hlen, hlen', hlast, hentry⟩ :=
        (h1.resolve_left fun e => hst (Or.inl e)).resolve_left fun e => hst (Or.inr e)
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hp1 hp2
      have small (S : Finset V) (h : Good G (s + 1) (t + 1) S)
          (hn : #S < (table (s + 1) (t + 1)).length) : T (s + 1) (t + 1) #S ≤ arcs G S S := by
        rcases Nat.eq_zero_or_pos #S with h0' | hpos
        · rw [h0', h0]; exact arcs_nonneg G _ _
        · exact step G h (fun F hF => ih _ _ (by omega) hp1 G F hF)
            (fun N hN => ih _ _ (by omega) hp2 Gᶜ N hN) _ (hentry _ hn hpos)
      by_cases hn : #S < (table (s + 1) (t + 1)).length
      · exact small S h hn
      · obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq
          (show (table (s + 1) (t + 1)).length - 1 ≤ #S by omega)
        have h2 := small S' ⟨fun I hI => h.1 I (hI.trans hS'), fun I hI => h.2 I (hI.trans hS')⟩
          (by omega)
        rw [hcard, hlast] at h2
        have h3 := arcs_compl G S'
        have h4 := arcs_nonneg Gᶜ S' S'
        have h5 : (#S' : ℤ) ≤ 99 := by omega
        have h6 : (0 : ℤ) ≤ #S' := by positivity
        unfold inf at h2
        nlinarith

  /- `arcs` counts every edge of the induced subgraph twice. -/
  have two_mul_ncard (G : SimpleGraph V) (X : Set V) (F : Finset V) (hF : ∀ x, x ∈ F ↔ x ∈ X) :
      2 * ((G.induce X).edgeSet.ncard : ℤ) = arcs G F F := by
    classical
    have : Fintype X := Fintype.ofFinset F hF
    have h1 := (G.induce X).sum_degrees_eq_twice_card_edges
    have h2 : (G.induce X).edgeSet.ncard = #(G.induce X).edgeFinset := by
      rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
    rw [h2]
    have h3 : arcs G F F = ∑ x : X, ((G.induce X).degree x : ℤ) := by
      unfold arcs
      rw [sum_subtype F hF]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_subtype F hF, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
      push_cast
      exact sum_congr rfl fun y _ => by simp [adj]
    rw [h3]
    exact_mod_cast h1.symm

  /- Six times the number of triangles in `S`: the pairs of adjacent neighbours, summed over `S`. -/
  let tri (G : SimpleGraph V) (S : Finset V) : ℤ :=
    ∑ w ∈ S, arcs G (near G S w) (near G S w)

  /- The sum of the squared degrees inside `S`. -/
  let sq (G : SimpleGraph V) (S : Finset V) : ℤ := ∑ w ∈ S, (#(near G S w) : ℤ) ^ 2

  have adj_sq (G : SimpleGraph V) (x y : V) : adj G x y * adj G x y = adj G x y := by
    unfold adj; split <;> norm_num

  have near_sum (G : SimpleGraph V) (S : Finset V) (w : V) (h : V → ℤ) :
      ∑ x ∈ near G S w, h x = ∑ x ∈ S, adj G w x * h x := by
    unfold near
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : G.Adj w x <;> simp [adj, hx]

  have card_near (G : SimpleGraph V) (S : Finset V) (w : V) :
      (#(near G S w) : ℤ) = ∑ x ∈ S, adj G w x := by
    have h := near_sum G S w fun _ => 1
    simpa using h

  have far_sum (G : SimpleGraph V) {S : Finset V} {w : V} (hw : w ∈ S) (h : V → ℤ) :
      ∑ x ∈ far G S w, h x = ∑ x ∈ S, (1 - adj G w x - if w = x then 1 else 0) * h x := by
    have h1 := split_sum G hw h
    rw [near_sum] at h1
    simp only [sub_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, hw, if_true]
    linarith

  have tri_eq (G : SimpleGraph V) (S : Finset V) :
      tri G S = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, adj G x y * (adj G x z * adj G y z) := by
    unfold tri arcs
    refine sum_congr rfl fun x _ => ?_
    rw [near_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [near_sum, mul_sum]

  /- The triangles among the non-neighbours of `w` are those that contain no neighbour of `w`. -/
  have tri_far (G : SimpleGraph V) {S : Finset V} {w : V} (hw : w ∈ S) :
      tri G (far G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
        (1 - adj G w x) * (1 - adj G w y) * (1 - adj G w z) *
          (adj G x y * (adj G x z * adj G y z)) := by
    rw [tri_eq, far_sum G hw]
    refine sum_congr rfl fun x _ => ?_
    rw [far_sum G hw, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [far_sum G hw, mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have e1 := adj_sq G x y
    have e2 := adj_sq G x z
    have e3 := adj_sq G y z
    by_cases hx : w = x
    · subst hx
      have h0 := adj_self G w
      simp only [h0, if_true]
      linear_combination ((1 - adj G w z) * adj G w z * adj G y z) * e1
    by_cases hy : w = y
    · subst hy
      have h0 := adj_self G w
      have hs := adj_comm G x w
      simp only [h0, if_true, hx, if_false, hs]
      rw [hs] at e1
      linear_combination ((1 - adj G w z) * adj G x z * adj G w z) * e1
    by_cases hz : w = z
    · subst hz
      have h0 := adj_self G w
      have hs := adj_comm G x w
      simp only [h0, if_true, hx, hy, if_false, hs]
      rw [hs] at e2
      linear_combination ((1 - adj G w y) * adj G x y * adj G y w) * e2
    simp only [hx, hy, hz, if_false]
    ring

  have sum_in (S : Finset V) (g : V → V → V → V → ℤ) :
      ∑ w ∈ S, ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g w x y z =
        ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S, g w x y z := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm

  have swap_xy (S : Finset V) (g : V → V → V → ℤ) :
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g x y z = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g y x z := sum_comm

  have swap_yz (S : Finset V) (g : V → V → V → ℤ) :
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g x y z = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g x z y :=
    sum_congr rfl fun _ _ => sum_comm

  /- Triangles among the non-neighbours, summed over all vertices. -/
  have sum_tri_far (G : SimpleGraph V) (S : Finset V) :
      ∑ w ∈ S, tri G (far G S w) = ∑ w ∈ S, ((#S - 3 * #(near G S w)) *
        arcs G (near G S w) (near G S w) - tri G (near G S w) + 3 * sq G (near G S w)) := by
    classical
    let a := adj G
    let t : V → V → V → ℤ := fun x y z => a x y * (a x z * a y z)
    let d : V → ℤ := fun x => ∑ w ∈ S, a x w
    let c : V → V → ℤ := fun x y => ∑ w ∈ S, a x w * a y w
    have sa (x y : V) : a x y = a y x := adj_comm G x y
    have t1 (x y z : V) : t x y z = t y x z := by simp only [t]; rw [sa y x]; ring
    have t2 (x y z : V) : t x y z = t x z y := by simp only [t]; rw [sa z y]; ring
    have c1 (x y : V) : c x y = c y x := sum_congr rfl fun w _ => mul_comm _ _
    have hA (w : V) : arcs G (near G S w) (near G S w) = ∑ y ∈ S, ∑ z ∈ S, t w y z := by
      unfold arcs
      rw [near_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [near_sum, mul_sum]
    have hd (w : V) : (#(near G S w) : ℤ) = d w := card_near G S w
    have hT (w : V) : tri G (near G S w) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, a w x * (a w y * (a w z * t x y z)) := by
      rw [tri_eq, near_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [near_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [near_sum, mul_sum, mul_sum]
    have hQ (w : V) : sq G (near G S w) = ∑ y ∈ S, ∑ z ∈ S, t w y z * c w y := by
      unfold sq
      rw [near_sum]
      refine sum_congr rfl fun y _ => ?_
      have : (#(near G (near G S w) y) : ℤ) = c w y := by
        rw [card_near, near_sum]
      rw [this, ← sum_mul]
      have : ∑ z ∈ S, t w y z = a w y * c w y := by simp only [t, c, mul_sum]
      rw [this]
      ring
    -- the left side, with the sum over `w` innermost
    have left : ∑ w ∈ S, tri G (far G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
        (t x y z * (#S - d x - d y - d z + c x y + c x z + c y z)) -
        ∑ w ∈ S, tri G (near G S w) := by
      have l1 : ∑ w ∈ S, tri G (far G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S,
          (1 - a w x) * (1 - a w y) * (1 - a w z) * t x y z := by
        rw [sum_congr rfl fun w hw => tri_far G hw, sum_in]
      have l2 : ∑ w ∈ S, tri G (near G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S,
          a w x * (a w y * (a w z * t x y z)) := by
        rw [sum_congr rfl fun w _ => hT w, sum_in]
      rw [l1, l2]
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      have hn : (#S : ℤ) = ∑ w ∈ S, 1 := by simp
      simp only [d, c, hn, mul_add, mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [sa w x, sa w y, sa w z]
      ring
    have s1 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d y = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d x := by
      rw [swap_xy]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t1]
    have s2 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d z = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d x := by
      rw [swap_yz, ← s1]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t2]
    have s3 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x z =
        ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x y := by
      rw [swap_yz]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t2]
    have s4 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c y z =
        ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x y := by
      rw [swap_xy, ← s3]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t1]
    have right : ∑ w ∈ S, ((#S - 3 * #(near G S w)) * arcs G (near G S w) (near G S w) -
        tri G (near G S w) + 3 * sq G (near G S w)) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (t x y z * (#S - 3 * d x + 3 * c x y)) -
        ∑ w ∈ S, tri G (near G S w) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [hA, hd, hQ]
      have : ∑ y ∈ S, ∑ z ∈ S, t w y z * (#S - 3 * d w + 3 * c w y) =
          (#S - 3 * d w) * ∑ y ∈ S, ∑ z ∈ S, t w y z + 3 * ∑ y ∈ S, ∑ z ∈ S, t w y z * c w y := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      rw [this]
      ring
    rw [left, right]
    congr 1
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at s1 s2 s3 s4 ⊢
    have k1 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * (3 * d x) =
        3 * ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d x := by
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    have k2 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * (3 * c x y) =
        3 * ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x y := by
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    rw [k1, k2]
    linarith

  have triple_subset {S : Finset V} {w x y : V} (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
      ({w, x, y} : Finset V) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

  /- Without triangles the neighbours of a vertex span no edge. -/
  have near_indep {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 t S) {w : V}
      (hw : w ∈ S) : arcs G (near G S w) (near G S w) = 0 := by
    unfold arcs
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    have hx' := mem_near.mp hx
    have hy' := mem_near.mp hy
    unfold adj
    refine if_neg fun hxy => h.1 {w, x, y} (triple_subset hw hx'.1 hy'.1) ?_
    exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hx'.2, hy'.2, hxy⟩

  have tri_zero {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 t S) : tri G S = 0 :=
    sum_eq_zero fun _ hw => near_indep h hw

  have deg_lt {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 t S) {w : V}
      (hw : w ∈ S) : #(near G S w) < t := by
    by_contra! hge
    obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hge
    refine h.2 I (hI.trans fun x hx => (mem_near.mp hx).1) ⟨?_, hc⟩
    intro x hx y hy hxy
    have hx' := mem_near.mp (hI hx)
    have hy' := mem_near.mp (hI hy)
    refine (G.compl_adj x y).mpr ⟨hxy, fun ha => ?_⟩
    exact h.1 {w, x, y} (triple_subset hw hx'.1 hy'.1)
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx'.2, hy'.2, ha⟩)

  have good_swap {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good Gᶜ t s S) :
      Good G s t S := ⟨fun I hI => by simpa using h.2 I hI, h.1⟩

  have good_compl {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good G s t S) :
      Good Gᶜ t s S := ⟨h.2, fun I hI => by simpa using h.1 I hI⟩

  have size_ok {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (hp : (s, t) ∈ pairs)
      (h : Good G s t S) (hS : #S ≤ 99) : T s t #S < inf := by
    have h1 := arcs_ge _ s t le_rfl hp G S h
    have h2 := arcs_compl G S
    have h3 := arcs_nonneg Gᶜ S S
    have h4 : (#S : ℤ) ≤ 99 := by exact_mod_cast hS
    have h5 : (0 : ℤ) ≤ #S := by positivity
    unfold inf
    nlinarith

  have arcs_even (G : SimpleGraph V) (S : Finset V) : arcs G S S % 2 = 0 := by
    have h := two_mul_ncard G (S : Set V) S fun x => by simp
    omega

  /- A vertex of degree `k` is possible in a triangle-free set of `n` vertices without an independent
  `t`-set. -/
  let degOk (t n k : ℕ) : Prop := k < t ∧ T 3 (t - 1) (n - 1 - k) < inf

  let _ (t n k : ℕ) : Decidable (degOk t n k) := by unfold degOk; infer_instance

  /- All candidates for the sum of the degrees and the sum of their squares in such a set, listed by
  the numbers `a, b, c, e` of vertices of degree 1, 2, 3 and 4. -/
  let seqs (t n : ℕ) : List (ℤ × ℤ) :=
    (List.range (n + 1)).flatMap fun a => (List.range (n + 1 - a)).flatMap fun b =>
      (List.range (n + 1 - a - b)).flatMap fun c => (List.range (n + 1 - a - b - c)).flatMap fun e =>
        if (n - a - b - c - e = 0 ∨ degOk t n 0) ∧ (a = 0 ∨ degOk t n 1) ∧ (b = 0 ∨ degOk t n 2) ∧
          (c = 0 ∨ degOk t n 3) ∧ (e = 0 ∨ degOk t n 4) ∧ ((a : ℤ) + 2 * b + 3 * c + 4 * e) % 2 = 0 ∧
          T 3 t n ≤ (a : ℤ) + 2 * b + 3 * c + 4 * e ∧
          (a : ℤ) + 2 * b + 3 * c + 4 * e ≤ n * (n - 1) - T t 3 n
        then [((a : ℤ) + 2 * b + 3 * c + 4 * e, (a : ℤ) + 4 * b + 9 * c + 16 * e)] else []

  have mem_seqs {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 (t + 1) S)
      (ht : t + 1 ≤ 5) (hp1 : (3, t + 1) ∈ pairs) (hp2 : (t + 1, 3) ∈ pairs) (hp3 : (3, t) ∈ pairs)
      (hn : #S ≤ 99) : (arcs G S S, sq G S) ∈ seqs (t + 1) #S := by
    classical
    let c : ℕ → ℕ := fun j => #(S.filter fun x => #(near G S x) = j)
    have fiber (g : ℕ → ℤ) : ∑ x ∈ S, g #(near G S x) =
        c 0 * g 0 + c 1 * g 1 + c 2 * g 2 + c 3 * g 3 + c 4 * g 4 := by
      have maps : ∀ x ∈ S, #(near G S x) ∈ range 5 := fun x hx =>
        mem_range.mpr ((deg_lt h hx).trans_le ht)
      rw [← sum_fiberwise_of_maps_to maps]
      have e (j : ℕ) : ∑ x ∈ S.filter (fun x => #(near G S x) = j), g #(near G S x) = c j * g j := by
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
      simp only [e, sum_range_succ, sum_range_zero, zero_add]
    have hD : arcs G S S = c 1 + 2 * c 2 + 3 * c 3 + 4 * c 4 := by
      have e : arcs G S S = ∑ x ∈ S, (#(near G S x) : ℤ) := sum_congr rfl fun x hx => row_sum G hx
      rw [e, fiber fun k => (k : ℤ)]
      push_cast
      ring
    have hQ : sq G S = c 1 + 4 * c 2 + 9 * c 3 + 16 * c 4 := by
      unfold sq
      rw [fiber fun k => (k : ℤ) ^ 2]
      push_cast
      ring
    have hN : #S = c 0 + c 1 + c 2 + c 3 + c 4 := by
      have e := fiber fun _ => 1
      simp only [sum_const, nsmul_eq_mul, mul_one] at e
      exact_mod_cast e
    have ok (j : ℕ) : c j = 0 ∨ degOk (t + 1) #S j := by
      rcases Nat.eq_zero_or_pos (c j) with h0 | hpos
      · exact Or.inl h0
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨hx, hj⟩ := mem_filter.mp hx
      have h1 := deg_lt h hx
      have h2 := card_split G hx
      have h3 := size_ok hp3 (good_far h hx) (by omega)
      rw [h2.1, hj] at h3
      exact Or.inr ⟨hj ▸ h1, h3⟩
    have low := arcs_ge _ 3 (t + 1) le_rfl hp1 G S h
    have high := arcs_ge _ (t + 1) 3 le_rfl hp2 Gᶜ S (good_compl h)
    have total := arcs_compl G S
    have even := arcs_even G S
    unfold seqs
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨c 1, by omega, c 2, by omega, c 3, by omega, c 4, by omega, ?_⟩
    have h0 : #S - c 1 - c 2 - c 3 - c 4 = c 0 := by omega
    rw [h0, ← hD, ← hQ, if_pos ⟨ok 0, ok 1, ok 2, ok 3, ok 4, even, low, by linarith⟩]
    simp

  /- Triangles of `G` and of its complement together, through the degrees in the complement. -/
  have tri_compl (G : SimpleGraph V) (S : Finset V) : tri G S + tri Gᶜ S =
      #S * (#S - 1) * (#S - 2) - 3 * (#S - 1) * arcs Gᶜ S S + 3 * sq Gᶜ S := by
    have e (x : V) (hx : x ∈ S) : arcs G (near G S x) (near G S x) =
        (#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x)) -
        (arcs Gᶜ S S + arcs Gᶜ (near Gᶜ S x) (near Gᶜ S x) - 2 * arcs Gᶜ (near Gᶜ S x) S) := by
      have h1 : near G S x = far Gᶜ S x := by
        ext y
        rw [mem_near, mem_far, G.compl_adj]
        constructor
        · rintro ⟨hy, ha⟩
          exact ⟨ha.ne', hy, fun hn => hn.2 ha⟩
        · rintro ⟨hne, hy, hn⟩
          exact ⟨hy, by_contra fun ha => hn ⟨hne.symm, ha⟩⟩
      have h2 := vertex_identity Gᶜ hx
      have h3 := arcs_compl G (far Gᶜ S x)
      have h4 := card_split Gᶜ hx
      have h5 : (#(far Gᶜ S x) : ℤ) = #S - 1 - #(near Gᶜ S x) := by omega
      rw [h1]
      rw [h5] at h3
      linarith
    have hD : arcs Gᶜ S S = ∑ x ∈ S, (#(near Gᶜ S x) : ℤ) :=
      sum_congr rfl fun x hx => row_sum Gᶜ hx
    have h1 : tri G S = ∑ x ∈ S, ((#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x)) -
        (arcs Gᶜ S S + arcs Gᶜ (near Gᶜ S x) (near Gᶜ S x) - 2 * arcs Gᶜ (near Gᶜ S x) S)) :=
      sum_congr rfl e
    have h2 : ∑ x ∈ S, ((#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x))) =
        #S * ((#S - 1) * (#S - 2)) - (2 * #S - 3) * arcs Gᶜ S S + sq Gᶜ S := by
      have : ∀ x ∈ S, ((#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x))) =
          (#S - 1) * (#S - 2) - (2 * #S - 3) * #(near Gᶜ S x) + (#(near Gᶜ S x) : ℤ) ^ 2 :=
        fun x _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← hD]
    rw [h1, sum_sub_distrib, h2, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_near, sum_const,
      nsmul_eq_mul]
    unfold tri sq
    ring

  /- The summand in the two identities, retaining its value to analyze equality. -/
  let share (G : SimpleGraph V) (S : Finset V) (w : V) (a b p r : ℤ) : ℤ :=
    a * #(near G S w) - b * arcs G (near G S w) (near G S w) +
      p * (arcs G (far G S w) (far G S w) - arcs G (near G S w) (near G S w) +
        2 * (#(near G S w) : ℤ) ^ 2 - #S * #(near G S w)) +
      r * (tri G (far G S w) - (#S - 3 * #(near G S w)) * arcs G (near G S w) (near G S w) -
        3 * sq G (near G S w))

  have sum_share {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G (3 + 1) t S)
      (a b p r : ℤ) : ∑ w ∈ S, share G S w a b p r = a * arcs G S S - b * tri G S := by
    have hD : arcs G S S = ∑ w ∈ S, (#(near G S w) : ℤ) := sum_congr rfl fun w hw => row_sum G hw
    have i2 : ∑ w ∈ S, (arcs G (far G S w) (far G S w) - arcs G (near G S w) (near G S w) +
        2 * (#(near G S w) : ℤ) ^ 2 - #S * #(near G S w)) = 0 := by
      have h1 : ∑ v ∈ S, (arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S) =
          ∑ v ∈ S, (arcs G S S + arcs G (near G S v) (near G S v)) :=
        sum_congr rfl fun v hv => vertex_identity G hv
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_near, sum_const, nsmul_eq_mul]
        at h1 ⊢
      rw [← hD]
      linarith
    have i3 : ∑ w ∈ S, (tri G (far G S w) - (#S - 3 * #(near G S w)) *
        arcs G (near G S w) (near G S w) - 3 * sq G (near G S w)) = 0 := by
      have h1 := sum_tri_far G S
      have h2 : ∀ w ∈ S, tri G (near G S w) = 0 := fun w hw =>
        tri_zero (good_swap (good_near h hw))
      have h3 : ∑ w ∈ S, ((#S - 3 * #(near G S w)) * arcs G (near G S w) (near G S w) -
          tri G (near G S w) + 3 * sq G (near G S w)) = ∑ w ∈ S, ((#S - 3 * #(near G S w)) *
          arcs G (near G S w) (near G S w) + 3 * sq G (near G S w)) :=
        sum_congr rfl fun w hw => by rw [h2 w hw, sub_zero]
      rw [h3] at h1
      simp only [sum_add_distrib, sum_sub_distrib] at h1 ⊢
      linarith
    unfold share
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum (a := p), i2, ← mul_sum (a := r), i3,
      sum_sub_distrib, ← mul_sum (a := a), ← mul_sum (a := b), ← hD]
    unfold tri
    ring

  /- A local certificate for two triangle-free degree sequences, on opposite sides. -/
  let cost44 (m d : ℕ) (a b p r : ℤ) (x y : ℤ × ℤ) : ℤ :=
    let f : ℤ := ((m - 1 - d : ℕ) : ℤ)
    a * d - b * x.1 + p * (f * (f - 1) - y.1 - x.1 + 2 * (d : ℤ) ^ 2 - m * d) +
      r * (f * (f - 1) * (f - 2) - 3 * (f - 1) * y.1 + 3 * y.2 -
        (m - 3 * d) * x.1 - 3 * x.2)

  have point44 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X < 18)
      {w : V} (hw : w ∈ X) (a b p r : ℤ) :
      ∃ d < #X, T 3 4 d < inf ∧ T 3 4 (#X - 1 - d) < inf ∧ ∃ x ∈ seqs 4 d, ∃ y ∈ seqs 4 (#X - 1 - d),
        d = #(near G X w) ∧ x.1 = arcs G (near G X w) (near G X w) ∧
        (((#X - 1 - d : ℕ) : ℤ) * (((#X - 1 - d : ℕ) : ℤ) - 1) - y.1 =
          arcs G (far G X w) (far G X w)) ∧ cost44 #X d a b p r x y = share G X w a b p r := by
    have gn : Good G 3 4 (near G X w) := good_swap (good_near h hw)
    have gf : Good Gᶜ 3 4 (far G X w) := good_compl (good_far (t := 3) h hw)
    obtain ⟨cf, cn⟩ := card_split G hw
    have x := mem_seqs gn (by norm_num) (by decide) (by decide) (by decide) (by omega)
    have y := mem_seqs gf (by norm_num) (by decide) (by decide) (by decide) (by omega)
    have sx := size_ok (by decide) gn (by omega)
    have sy := size_ok (by decide) gf (by omega)
    rw [cf] at y sy
    refine ⟨_, cn, sx, sy, _, x, _, y, rfl, rfl, ?_⟩
    have hF := arcs_compl G (far G X w)
    have hT := tri_compl G (far G X w)
    rw [tri_zero gf, add_zero] at hT
    have eq := sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hF).symm
    unfold cost44 share
    dsimp only
    rw [← cf, eq, hT]
    exact ⟨rfl, rfl⟩

  let Valid44 (m : ℕ) (a b p r K : ℤ) : Prop :=
    ∀ d < m, T 3 4 d < inf → T 3 4 (m - 1 - d) < inf → ∀ x ∈ seqs 4 d, ∀ y ∈ seqs 4 (m - 1 - d), K ≤ cost44 m d a b p r x y

  have bound44 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X)
      {m : ℕ} (hm : #X = m) (hs : m < 18) {a b p r K : ℤ} (hc : Valid44 m a b p r K) :
      m * K ≤ a * arcs G X X - b * tri G X := by
    subst m
    rw [← sum_share h a b p r]
    have e : (#X : ℤ) * K = ∑ _ ∈ X, K := by rw [sum_const, nsmul_eq_mul]
    rw [e]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨d, hd, sx, sy, x, hx, y, hy, _, _, _, hc'⟩ := point44 h hs hw a b p r
    rw [← hc']
    exact hc d hd sx sy x hx y hy

  /- A nonedge with many common neighbours forces high degrees. -/
  have pair12 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 12)
      {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hn : ¬ G.Adj x y) :
      7 + #(near G X x ∩ near G X y) ≤ #(near G X x) + #(near G X y) := by
    have hy' : y ∈ far G X x := mem_far.mpr ⟨hne.symm, hy, hn⟩
    have gh : Good Gᶜ 3 4 (far G X x) := good_compl (good_far h hx)
    have bd := deg_lt gh hy'
    have eq : near Gᶜ (far G X x) y = far G (far G X x) y := by
      ext z
      simp only [mem_near, mem_far, SimpleGraph.compl_adj]
      grind
    rw [eq] at bd
    have union : near G X x ∪ near G X y = near G X x ∪ near G (far G X x) y := by
      ext z
      simp only [mem_union, mem_near, mem_far]
      by_cases hz : z = x
      · subst z; simp [hn, G.adj_comm y x]
      tauto
    have du : Disjoint (near G X x) (near G (far G X x) y) := by
      exact disjoint_left.mpr fun _ ha hb => (mem_far.mp (mem_near.mp hb).1).2.2 (mem_near.mp ha).2
    have c := card_union_add_card_inter (near G X x) (near G X y)
    rw [union, card_union_of_disjoint du] at c
    have c₁ := card_split G hx
    have c₂ := card_split G hy'
    omega

  /- On twelve vertices, eliminate degree sum 50 by separating degrees 4 and above 4. -/
  have arcs12 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 12) :
      52 ≤ arcs G X X := by
    have hD : arcs G X X = ∑ w ∈ X, (#(near G X w) : ℤ) := sum_congr rfl fun w hw => row_sum G hw
    have k : Valid44 12 60 0 9 (-1) 246 := by unfold Valid44; (clear! V; clear * -; decide +kernel +revert)
    have e₁ := bound44 h hm (by decide) k
    have he := arcs_even G X
    by_contra! fail
    have D : arcs G X X = 50 := by omega
    have lo3 (v : V) (hv : v ∈ X) : 3 ≤ #(near G X v) := by
      have gf : Good Gᶜ 3 4 (far G X v) := good_compl (good_far h hv)
      have cf := card_split G hv
      have sz := size_ok (by decide) gf (by omega)
      have num : ∀ j < 12, T 3 4 j < inf → j ≤ 8 := by (clear! V; clear * -; decide +kernel +revert)
      have := num _ (by omega) sz
      omega
    have lo4 (v : V) (hv : v ∈ X) : 4 ≤ #(near G X v) := by
      by_contra! hlt
      have d : #(near G X v) = 3 := by have := lo3 v hv; omega
      have gn : Good G 3 4 (near G X v) := good_swap (good_near h hv)
      have ne : ∃ x ∈ near G X v, ∃ y ∈ near G X v, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra! no
        exact gn.1 _ (Subset.refl _) ⟨fun x hx y hy hxy => no x hx y hy hxy, d⟩
      obtain ⟨x, hx, y, hy, xy, na⟩ := ne
      have count : #(((near G X v).erase x).erase y) = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm, hy⟩), card_erase_of_mem hx, d]
      obtain ⟨z,hz⟩ := card_eq_one.mp count
      have zz : z ∈ ((near G X v).erase x).erase y := by rw [hz]; simp
      obtain ⟨zy, zz'⟩ := mem_erase.mp zz
      obtain ⟨zx, zv⟩ := mem_erase.mp zz'
      have triN : near G X v = {x,y,z} := by
        rw [← hz, insert_erase (mem_erase.mpr ⟨xy.symm, hy⟩), insert_erase hx]
      obtain ⟨xX,vx⟩ := mem_near.mp hx
      obtain ⟨yX,vy⟩ := mem_near.mp hy
      obtain ⟨zX,vz⟩ := mem_near.mp zv
      have p := pair12 h hm xX yX xy na
      have q := lo3 z zX
      have cf := (card_split G hv).1
      rw [hm, d] at cf
      have up := arcs_ge _ 4 3 le_rfl (by decide) G _ (good_far h hv)
      rw [cf, show T 4 3 (12-1-3) = 32 by decide] at up
      have idv := vertex_identity G hv
      rw [triN] at idv
      have dis : adj G x y = 0 := by simp [adj,na]
      simp only [arcs, sum_insert (show x ∉ ({y,z} : Finset V) by simp [xy,zx.symm]),
        sum_insert (show y ∉ ({z} : Finset V) by simp [zy.symm]), sum_singleton,
        row_sum G xX, row_sum G yX, row_sum G zX, adj_self, adj_comm G y x, dis, adj_comm G z x,
        adj_comm G z y] at idv
      change (∑ i ∈ far G X v, ∑ j ∈ far G X v, adj G i j) ≥ 32 at up
      unfold arcs at D
      have co : v ∈ near G X x ∩ near G X y := mem_inter.mpr
        ⟨mem_near.mpr ⟨hv,vx.symm⟩,mem_near.mpr ⟨hv,vy.symm⟩⟩
      have pos := card_pos.mpr ⟨v, co⟩
      have ax : adj G x z ≤ 1 := by unfold adj; split <;> norm_num
      have ay : adj G y z ≤ 1 := by unfold adj; split <;> norm_num
      have xz : G.Adj x z := by
        by_contra nx
        have : adj G x z = 0 := by simp [adj,nx]
        omega
      have yz : G.Adj y z := by
        by_contra ny
        have : adj G y z = 0 := by simp [adj,ny]
        omega
      have co' : z ∈ near G X x ∩ near G X y := mem_inter.mpr
        ⟨mem_near.mpr ⟨zX,xz⟩,mem_near.mpr ⟨zX,yz⟩⟩
      have two := one_lt_card.mpr ⟨v,co,z,co',vz.ne⟩
      omega
    let H := X.filter fun x => 5 ≤ #(near G X x)
    have hH (x : V) : x ∈ H ↔ x ∈ X ∧ 5 ≤ #(near G X x) := mem_filter
    have HH : #H ≤ 2 := by
      have b := sum_le_sum (s := X) (fun w hw => show
          4 + (if 5 ≤ #(near G X w) then (1 : ℤ) else 0) ≤ #(near G X w) by
        have := lo4 w hw
        split <;> omega)
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ← hD] at b
      change (#X : ℤ) * 4 + #H * 1 ≤ arcs G X X at b
      omega
    have existsH : H.Nonempty := by
      by_contra emp
      have b := sum_le_sum (s := X) (fun w hw => show (#(near G X w) : ℤ) ≤ 4 by
        by_contra! ex
        exact emp ⟨w,(hH w).mpr ⟨hw,by omega⟩⟩)
      rw [sum_const,nsmul_eq_mul,← hD] at b
      omega
    obtain ⟨x,xH⟩ := existsH
    obtain ⟨xX,dx⟩ := (hH x).mp xH
    let L := near G X x \ H
    have large : 4 ≤ #L := by
      have sub : near G X x ∩ H ⊆ H.erase x := fun u hu =>
        mem_erase.mpr ⟨(mem_near.mp (mem_inter.mp hu).1).2.ne', (mem_inter.mp hu).2⟩
      have b := card_le_card sub
      rw [card_erase_of_mem xH] at b
      have eq := card_sdiff_add_card_inter (near G X x) H
      unfold L
      omega
    have meet (v : V) (hv : v ∈ L) : #(near G X v ∩ H) = 2 := by
      obtain ⟨hv',vH⟩ := mem_sdiff.mp hv
      obtain ⟨vX,xv⟩ := mem_near.mp hv'
      have dv : #(near G X v) = 4 := by
        have := lo4 v vX
        have high : ¬ 5 ≤ #(near G X v) := fun hh => vH ((hH v).mpr ⟨vX,hh⟩)
        omega
      let M := near G X v
      have xM : x ∈ M := mem_near.mpr ⟨xX,xv.symm⟩
      have hM : M ⊆ X := fun _ hu => (mem_near.mp hu).1
      have xx : x ∈ M ∩ H := mem_inter.mpr ⟨xM,xH⟩
      change #(M ∩ H) = 2
      have cc := card_le_card (show M ∩ H ⊆ H from inter_subset_right)
      by_contra fail'
      have onlyx : M ∩ H = {x} := by
        have m := card_pos.mpr ⟨x,xx⟩
        obtain ⟨u,hu⟩ := card_eq_one.mp (show #(M ∩ H) = 1 by omega)
        rw [hu] at xx ⊢
        rw [mem_singleton.mp xx]
      have low (u : V) (hu : u ∈ M.erase x) : #(near G X u) ≤ 4 := by
        obtain ⟨ux,uM⟩ := mem_erase.mp hu
        by_contra! hi
        have uH := (hH u).mpr ⟨hM uM,hi⟩
        have um : u ∈ M ∩ H := mem_inter.mpr ⟨uM,uH⟩
        rw [onlyx] at um
        exact ux (mem_singleton.mp um)
      have one (u : V) (hu : u ∈ M) : #(near G (M.erase x) u) ≤ 1 := by
        by_contra! more
        obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp more
        obtain ⟨s',us⟩ := mem_near.mp hs
        obtain ⟨t',ut⟩ := mem_near.mp ht
        have vs := (mem_near.mp (mem_erase.mp s').2).2
        have vt := (mem_near.mp (mem_erase.mp t').2).2
        have gn : Good G 3 4 M := good_swap (good_near h vX)
        have no : ¬ G.Adj s t := fun ha => gn.1 _ (triple_subset hu (mem_erase.mp s').2
          (mem_erase.mp t').2) (SimpleGraph.is3Clique_triple_iff.mpr ⟨us,ut,ha⟩)
        have com (z : V) (hz : z ∈ X) (zs : G.Adj z s) (zt : G.Adj z t) :
            z ∈ near G X s ∩ near G X t :=
          mem_inter.mpr ⟨mem_near.mpr ⟨hz,zs.symm⟩, mem_near.mpr ⟨hz,zt.symm⟩⟩
        have b := pair12 h hm (hM (mem_erase.mp s').2) (hM (mem_erase.mp t').2) st no
        have big := one_lt_card.mpr ⟨v,com v vX vs vt,u,com u (hM hu) us ut,(mem_near.mp hu).2.ne⟩
        have bs := low s s'
        have bt := low t t'
        omega
      have small : arcs G M M ≤ 4 := by
        have b := sum_le_sum (s := M) (fun u hu => show
            (∑ y ∈ M.erase x, adj G u y) ≤ (1 : ℤ) by rw [← card_near]; exact_mod_cast one u hu)
        rw [sum_const,nsmul_eq_mul,show #M = 4 from dv] at b
        have cross : arcs G M M = arcs G M (M.erase x) + ∑ u ∈ M, adj G x u := by
          unfold arcs
          rw [← sum_add_distrib]
          exact sum_congr rfl fun u _ => by rw [adj_comm G x u, sum_erase_add _ _ xM]
        have bx := one x xM
        have tx := card_near G (M.erase x) x
        rw [sum_erase_eq_sub xM, adj_self, sub_zero] at tx
        change arcs G M (M.erase x) ≤ (↑(4 : ℕ) : ℤ) * 1 at b
        have ev := arcs_even G M
        omega
      have vId := vertex_identity G vX
      have up := arcs_ge _ 4 3 le_rfl (by decide) G _ (good_far h vX)
      rw [(card_split G vX).1, hm, dv, show T 4 3 (12-1-4) = 21 by decide] at up
      have ev := arcs_even G (far G X v)
      have dn := sum_le_sum (s := M.erase x) (fun u hu => show
          (4 : ℤ) ≤ ∑ y ∈ X, adj G u y by
        rw [row_sum G (hM (mem_of_mem_erase hu))]
        exact_mod_cast lo4 u (hM (mem_of_mem_erase hu)))
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem xM, show #M = 4 from dv, sum_erase_eq_sub xM,
        row_sum G xX] at dn
      change (↑(4 - 1 : ℕ) : ℤ) * 4 ≤ arcs G M X - #(near G X x) at dn
      change _ + 2 * arcs G M X = _ + arcs G M M at vId
      omega
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #L by omega)
    have m := meet v hv
    have H2 : #H = 2 := by
      have sm : near G X v ∩ H ⊆ H := inter_subset_right
      have := card_le_card sm
      omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(H.erase x) by rw [card_erase_of_mem xH,H2]; decide)
    obtain ⟨yx,yH⟩ := mem_erase.mp hy
    obtain ⟨yX,dy⟩ := (hH y).mp yH
    have shared : L ⊆ near G X x ∩ near G X y := by
      intro z hz
      have sub : near G X z ∩ H ⊆ H := inter_subset_right
      have allH := eq_of_subset_of_card_le sub (by rw [meet z hz, H2])
      have yz : y ∈ near G X z ∩ H := allH.symm ▸ yH
      exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,
        mem_near.mpr ⟨(mem_near.mp (mem_sdiff.mp hz).1).1, (mem_near.mp (mem_inter.mp yz).1).2.symm⟩⟩
    have big := card_le_card shared
    by_cases xy : G.Adj x y
    · have gn : Good G 3 4 (near G X x) := good_swap (good_near h xX)
      have b := deg_lt gn (mem_near.mpr ⟨yX,xy⟩)
      have eq : near G (near G X x) y = near G X x ∩ near G X y := by ext; simp [mem_near]; tauto
      rw [eq] at b
      omega
    · have b := pair12 h hm xX yX yx.symm xy
      have ub := sum_le_sum (s := (X.erase x).erase y) (fun z hz => show
          (4 : ℤ) ≤ #(near G X z) by
        exact_mod_cast lo4 z (mem_of_mem_erase (mem_of_mem_erase hz)))
      have ym := mem_erase.mpr ⟨yx,yX⟩
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem ym, card_erase_of_mem xX,
        sum_erase_eq_sub ym, sum_erase_eq_sub xX, ← hD, hm] at ub
      omega


  have tri_six (G : SimpleGraph V) (X : Finset V) : tri G X % 6 = 0 := by
    induction X using Finset.induction_on with
    | empty => simp [tri]
    | @insert v S hv ih =>
      let t (x y z : V) := adj G x y * (adj G x z * adj G y z)
      have eq (Y : Finset V) : tri G Y = ∑ x ∈ Y, ∑ y ∈ Y, ∑ z ∈ Y, t x y z := tri_eq G Y
      have a (x : V) : t v v x = 0 := by simp [t,adj_self]
      have b (x : V) : t v x v = 0 := by simp [t,adj_self]
      have d (x y : V) : t x v y = t v x y := by unfold t; rw [adj_comm G x v]; ring
      have e (x y : V) : t x y v = t v x y := by
        unfold t; rw [adj_comm G x v, adj_comm G y v]; ring
      have f : arcs G (near G S v) (near G S v) = ∑ x ∈ S, ∑ y ∈ S, t v x y := by
        unfold arcs
        rw [near_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [near_sum, mul_sum]
      have h := eq (insert v S)
      simp only [sum_insert hv, sum_add_distrib, a, b, d, e, sum_const_zero,
        zero_add, ← f, ← eq S] at h
      have he := arcs_even G (near G S v)
      omega

  have regular6 {G : SimpleGraph V} {Y : Finset V} (h : Good G 3 4 Y) (hm : #Y = 6)
      (pos : 0 < arcs G Y Y) (sq3 : sq G Y = 3 * arcs G Y Y) : arcs G Y Y = 18 := by
    have le (x : V) (hx : x ∈ Y) : (#(near G Y x) : ℤ) ^ 2 ≤ 3 * #(near G Y x) := by
      have b := deg_lt h hx
      interval_cases #(near G Y x) <;> norm_num
    have hD : arcs G Y Y = ∑ x ∈ Y, (#(near G Y x) : ℤ) := sum_congr rfl fun x hx => row_sum G hx
    have eq : ∀ x ∈ Y, (#(near G Y x) : ℤ) ^ 2 = 3 * #(near G Y x) := by
      apply (sum_eq_sum_iff_of_le le).mp
      rw [← mul_sum, ← hD]
      exact sq3
    have z (x : V) (hx : x ∈ Y) : #(near G Y x) = 0 ∨ #(near G Y x) = 3 := by
      have q := eq x hx
      have pr : (#(near G Y x) : ℤ) * ((#(near G Y x) : ℤ) - 3) = 0 := by linarith only [q]
      rcases mul_eq_zero.mp pr with p | p <;> omega
    have reg (x : V) (hx : x ∈ Y) : #(near G Y x) = 3 := by
      rcases z x hx with hx' | hx'
      · have iso (y : V) (hy : y ∈ Y) : ¬ G.Adj x y := fun ha =>
          (not_lt_of_ge hx'.le) (card_pos.mpr ⟨y, mem_near.mpr ⟨hy,ha⟩⟩)
        have zeros (y : V) (hy : y ∈ Y) : #(near G Y y) = 0 := by
          by_cases yx : y = x
          · exact yx.symm ▸ hx'
          have yy : y ∈ far G Y x := mem_far.mpr ⟨yx,hy,iso y hy⟩
          have b := deg_lt (good_far h hx) yy
          have same : near G (far G Y x) y = near G Y y := by
            ext w
            simp only [mem_far,mem_near]
            exact ⟨fun e => ⟨e.1.2.1,e.2⟩,
              fun e => ⟨⟨fun t => iso y hy (t ▸ e.2.symm),e.1,iso w e.1⟩,e.2⟩⟩
          rw [same] at b
          have := z y hy
          omega
        rw [hD, sum_eq_zero fun y hy => by rw [zeros y hy]; simp] at pos
        omega
      · exact hx'
    rw [hD, sum_congr rfl fun x hx => by rw [reg x hx], sum_const, nsmul_eq_mul, hm]
    norm_num

  have gap12 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 12) :
      678 ≤ 15 * arcs G X X - tri G X := by
    have D := arcs12 h hm
    have k : Valid44 12 54 6 6 (-1) 180 := by unfold Valid44; (clear! V; clear * -; decide +kernel +revert)
    have bd := bound44 h hm (by decide) k
    have ev := arcs_even G X
    have ed := tri_six G X
    by_contra! fail
    have eqD : arcs G X X = 52 := by omega
    have eqT : tri G X = 108 := by omega
    have ge (w : V) (hw : w ∈ X) : 180 ≤ share G X w 54 6 6 (-1) := by
      obtain ⟨d, hd, sx, sy, x, hx, y, hy, _, _, _, hc⟩ := point44 h (by omega) hw 54 6 6 (-1)
      rw [hm] at hd sy hy hc
      rw [← hc]
      exact k d hd sx sy x hx y hy
    have eq : ∑ _ ∈ X, (180 : ℤ) = ∑ w ∈ X, share G X w 54 6 6 (-1) := by
      rw [sum_const, nsmul_eq_mul, hm, sum_share h]
      omega
    have loc (w : V) (hw : w ∈ X) :
        #(near G X w) ≤ 5 ∧ (arcs G (near G X w) (near G X w) ≤ 2 * #(near G X w) ∨
        (#(near G X w) = 5 ∧ arcs G (near G X w) (near G X w) = 12 ∧
          sq Gᶜ (far G X w) = 3 * arcs Gᶜ (far G X w) (far G X w) ∧
          0 < arcs Gᶜ (far G X w) (far G X w))) := by
      have rows : ∀ d < 12, T 3 4 d < inf → T 3 4 (11 - d) < inf → ∀ x ∈ seqs 4 d,
          ∀ y ∈ seqs 4 (11 - d), cost44 12 d 54 6 6 (-1) x y = 180 →
          d ≤ 5 ∧ (x.1 ≤ 2 * d ∨ (d = 5 ∧ x.1 = 12 ∧ y.2 = 3 * y.1 ∧ 0 < y.1)) := by (clear! V; clear * -; decide +kernel +revert)
      have gn : Good G 3 4 (near G X w) := good_swap (good_near h hw)
      have gf : Good Gᶜ 3 4 (far G X w) := good_compl (good_far (t := 3) h hw)
      obtain ⟨cf, cn⟩ := card_split G hw
      have x := mem_seqs gn (by norm_num) (by decide) (by decide) (by decide) (by omega)
      have y := mem_seqs gf (by norm_num) (by decide) (by decide) (by decide) (by omega)
      have sx := size_ok (by decide) gn (by omega)
      have sy := size_ok (by decide) gf (by omega)
      have hF := arcs_compl G (far G X w)
      have hT := tri_compl G (far G X w)
      rw [tri_zero gf, add_zero] at hT
      have eF := sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hF).symm
      rw [hm] at cn cf
      rw [cf] at sy y
      apply rows _ cn sx sy _ x _ y
      rw [(sum_eq_sum_iff_of_le ge).mp eq w hw]
      unfold cost44 share
      dsimp only
      rw [hm, ← cf, eF, hT]
    have low (w : V) (hw : w ∈ X) :
        arcs G (near G X w) (near G X w) ≤ 2 * #(near G X w) := by
      rcases (loc w hw).2 with yes | ⟨d,n,q,p⟩
      · exact yes
      have gf : Good Gᶜ 3 4 (far G X w) := good_compl (good_far h hw)
      have cf := (card_split G hw).1
      rw [hm,d] at cf
      have reg := regular6 gf cf p q
      have c := arcs_compl G (far G X w)
      rw [cf] at c
      have hi := sum_le_sum (s := near G X w) (fun u hu => show (∑ z ∈ X, adj G u z) ≤ (5 : ℤ) by
        rw [row_sum G (mem_near.mp hu).1]
        exact_mod_cast (loc u (mem_near.mp hu).1).1)
      rw [sum_const,nsmul_eq_mul,d] at hi
      change arcs G (near G X w) X ≤ (↑(5 : ℕ) : ℤ) * 5 at hi
      have idw := vertex_identity G hw
      norm_num at c hi
      omega
    have hD : arcs G X X = ∑ w ∈ X, (#(near G X w) : ℤ) := sum_congr rfl fun w hw => row_sum G hw
    have ls := sum_le_sum low
    rw [← mul_sum, ← hD] at ls
    unfold tri at eqT
    omega

  /- A nonedge with many common neighbours forces high degrees. -/
  have mask_pair {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 13)
      {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hn : ¬ G.Adj x y) :
      8 + #(near G X x ∩ near G X y) ≤ #(near G X x) + #(near G X y) := by
    have hy' : y ∈ far G X x := mem_far.mpr ⟨hne.symm, hy, hn⟩
    have gh : Good Gᶜ 3 4 (far G X x) := good_compl (good_far h hx)
    have bd := deg_lt gh hy'
    have eq : near Gᶜ (far G X x) y = far G (far G X x) y := by
      ext z
      simp only [mem_near, mem_far, SimpleGraph.compl_adj]
      grind
    rw [eq] at bd
    have union : near G X x ∪ near G X y = near G X x ∪ near G (far G X x) y := by
      ext z
      simp only [mem_union, mem_near, mem_far]
      by_cases hz : z = x
      · subst z; simp [hn, G.adj_comm y x]
      tauto
    have du : Disjoint (near G X x) (near G (far G X x) y) := by
      exact disjoint_left.mpr fun _ ha hb => (mem_far.mp (mem_near.mp hb).1).2.2 (mem_near.mp ha).2
    have c := card_union_add_card_inter (near G X x) (near G X y)
    rw [union, card_union_of_disjoint du] at c
    have c₁ := card_split G hx
    have c₂ := card_split G hy'
    omega

  /- Classify the four neighbours of a degree-four vertex by the six possible
  edges and the four excess degrees. A star cannot fit its leaves into eight far vertices. -/
  have mask13 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 13)
      (D : arcs G X X = 64) (lo : ∀ v ∈ X, 4 ≤ #(near G X v))
      {v : V} (hv : v ∈ X) (d : #(near G X v) = 4) :
      arcs G (far G X v) (far G X v) = 32 ∧ ∃ a b c e : V, near G X v = {a,b,c,e} ∧
        #(near G X a) = 4 ∧ #(near G X b) = 4 ∧ #(near G X c) = 5 ∧ #(near G X e) = 5 ∧
        G.Adj a b ∧ G.Adj c e ∧ ¬ G.Adj a c ∧ ¬ G.Adj a e ∧ ¬ G.Adj b c ∧ ¬ G.Adj b e := by
    let fork (A B C D E F i j k l : ℕ) : Prop :=
      A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 0 ∧ E = 0 ∧ F = 0 ∧ i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 1
    let mates (A B C D E F i j k l : ℕ) : Prop :=
      A = 1 ∧ F = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 1
    let check (A B C D E i j : ℕ) : Prop := A = 0 → 1 + B*D + C*E ≤ i+j
    let need (A B C D E : ℕ) : ℕ := if A = 0 then 1 + B*D + C*E else 0
    have masks : ∀ A < 2, ∀ B < 2, ∀ C < 2, ∀ D < 2, ∀ E < 2, ∀ F < 2,
        A+B+D ≤ 2 → A+C+E ≤ 2 → B+C+F ≤ 2 → D+E+F ≤ 2 →
        need A B C D E + need F B D C E ≤ A+B+C+D+E+F →
        need B A C D F + need E A D C F ≤ A+B+C+D+E+F →
        need C A B E F + need D A E B F ≤ A+B+C+D+E+F →
        (A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 0 ∧ E = 0 ∧ F = 0 ∨
         A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 1 ∧ E = 1 ∧ F = 0 ∨
         A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 1 ∧ E = 0 ∧ F = 1 ∨
         A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0 ∧ E = 1 ∧ F = 1 ∨
         A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 1 ∨
         A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0 ∧ E = 1 ∧ F = 0 ∨
         A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 1 ∧ E = 0 ∧ F = 0) := by
      intro A hA B hB C hC U hU E hE F hF
      interval_cases A <;> interval_cases B <;> interval_cases C <;> interval_cases U <;>
        interval_cases E <;> interval_cases F <;> norm_num [need]
    have rows : ∀ A < 2, ∀ B < 2, ∀ C < 2, ∀ D < 2, ∀ E < 2, ∀ F < 2,
        A+B+D ≤ 2 → A+C+E ≤ 2 → B+C+F ≤ 2 → D+E+F ≤ 2 →
        ∀ i j k l : ℕ, i+j+k+l ≤ A+B+C+D+E+F →
        check A B C D E i j →
        check B A C D F i k →
        check C A B E F i l →
        check D A E B F j k →
        check E A D C F j l →
        check F B D C E k l →
        i+j+k+l = A+B+C+D+E+F ∧
        (fork A B C D E F i j k l ∨
         fork A D E B C F j i k l ∨
         fork B D F A C E k i j l ∨
         fork C E F A B D l i j k ∨
         mates A B C D E F i j k l ∨
         mates B A C D F E i k j l ∨
         mates C A B E F D i l j k ∨
         mates D A E B F C j k i l ∨
         mates E A D C F B j l i k ∨
         mates F B D C E A k l i j) := by
      intro A hA B hB C hC U hU E hE F hF t₁ t₂ t₃ t₄ i j k l hs n₁ n₂ n₃ n₄ n₅ n₆
      have cv {a b c e f p q : ℕ} (hh : check a b c e f p q) : need a b c e f ≤ p + q := by
        unfold need
        split
        · exact hh ‹a = 0›
        · exact Nat.zero_le _
      have m := masks A hA B hB C hC U hU E hE F hF t₁ t₂ t₃ t₄
        (by have := cv n₁; have := cv n₆; omega)
        (by have := cv n₂; have := cv n₅; omega)
        (by have := cv n₃; have := cv n₄; omega)
      rcases m with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      all_goals
        norm_num [check, fork, mates] at hs n₁ n₂ n₃ n₄ n₅ n₆ ⊢
        omega
    let M := near G X v
    let R := far G X v
    let bit (x y : V) : ℕ := if G.Adj x y then 1 else 0
    let ex (x : V) : ℕ := #(near G X x) - 4
    have bit2 (x y : V) : bit x y < 2 := by unfold bit; split <;> decide
    have sym (x y : V) : bit x y = bit y x := if_congr (G.adj_comm x y) rfl rfl
    have ev (x y : V) : adj G x y = (bit x y : ℤ) := by simp [adj,bit]
    have one {x y : V} : bit x y = 1 → G.Adj x y := by simp [bit]
    have zero {x y : V} : bit x y = 0 → ¬ G.Adj x y := by simp [bit]
    have sub : M ⊆ X := fun _ hw => (mem_near.mp hw).1
    have gn : Good G 3 4 M := good_swap (good_near h hv)
    have cr : #R = 8 := by
      have := (card_split G hv).1
      unfold R
      omega
    have low : 32 ≤ arcs G R R := by
      have hp := arcs_ge _ 4 3 le_rfl (by decide) G R (good_far h hv)
      rw [cr,show T 4 3 8 = 32 by decide] at hp
      exact hp
    have tr {x y z : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
        bit x y + bit x z + bit y z ≤ 2 := by
      have b₁ := bit2 x y
      have b₂ := bit2 x z
      have b₃ := bit2 y z
      by_contra! no
      exact gn.1 _ (triple_subset hx hy hz)
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨one (by omega),one (by omega),one (by omega)⟩)
    have edgeTest {x y z w : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M)
        (xy : x ≠ y) (zw : z ≠ w) :
        check (bit x y) (bit x z) (bit x w) (bit y z) (bit y w) (ex x) (ex y) := by
      intro no
      let K := near G X x ∩ near G X y
      have b := mask_pair h hm (sub hx) (sub hy) xy (zero no)
      have vk : v ∈ K := mem_inter.mpr ⟨mem_near.mpr ⟨hv,(mem_near.mp hx).2.symm⟩,
        mem_near.mpr ⟨hv,(mem_near.mp hy).2.symm⟩⟩
      have ind (u : V) (hu : u ∈ M) :
          (if u ∈ K then 1 else (0 : ℕ)) = bit x u * bit y u := by
        by_cases xu : G.Adj x u <;> by_cases yu : G.Adj y u <;>
          simp [K,mem_near,sub hu,bit,xu,yu]
      have sk : ({z,w} : Finset V).filter (fun u => u ∈ K) ⊆ K.erase v := by
        intro u hu
        obtain ⟨u',ku⟩ := mem_filter.mp hu
        refine mem_erase.mpr ⟨?_,ku⟩
        simp only [mem_insert,mem_singleton] at u'
        rcases u' with rfl | rfl
        · exact (mem_near.mp hz).2.ne'
        · exact (mem_near.mp hw).2.ne'
      have subc := card_le_card sk
      rw [card_filter, sum_insert (show z ∉ ({w} : Finset V) from by simp [zw]), sum_singleton,
        ind z hz, ind w hw, card_erase_of_mem vk] at subc
      have pos := card_pos.mpr ⟨v,vk⟩
      change 8 + #K ≤ _ at b
      unfold ex
      omega
    have ex_val {x : V} (hx : x ∈ M) : #(near G X x) = ex x + 4 := by
      have := lo x (sub hx)
      unfold ex
      omega
    have reject (a b c e : V) (eq : M = {a,b,c,e}) (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e)
        (shape : fork (bit a b) (bit a c) (bit a e) (bit b c) (bit b e) (bit c e)
          (ex a) (ex b) (ex c) (ex e)) : False := by
      obtain ⟨ab,ac,ae,bc0,be0,ce0,_,db,dc,de⟩ := shape
      have ha : a ∈ M := by simp [eq]
      have hb : b ∈ M := by simp [eq]
      have hc : c ∈ M := by simp [eq]
      have he : e ∈ M := by simp [eq]
      have arms (u : V) (hu : u ∈ M) (du : ex u = 1)
          (degree : bit u a + bit u b + bit u c + bit u e = 1) : #(near G R u) = 3 := by
        have su := split_sum G hv (adj G u)
        rw [row_sum G (sub hu), ← card_near, ← card_near, adj_comm G u v, adj_near hu] at su
        have m : #(near G M u) = 1 := by
          have m' := card_near G M u
          rw [eq, sum_insert (by simp [(one ab).ne, (one ac).ne, (one ae).ne]),
            sum_insert (by simp [bc,be]), sum_insert (by simp [ce]), sum_singleton] at m'
          simp only [ev] at m'
          rw [eq]
          omega
        change _ = (#(near G M u) : ℤ) + (1 + #(near G R u)) at su
        have := ex_val hu
        omega
      have split {u w : V} (hu : u ∈ M) (hw : w ∈ M) (au : G.Adj a u) (aw : G.Adj a w)
          (du : ex u = 1) (dw : ex w = 1) (uw : u ≠ w) (no : ¬ G.Adj u w) :
          Disjoint (near G R u) (near G R w) := by
        refine disjoint_left.mpr fun z zu zw => ?_
        have zR := (mem_near.mp zu).1
        have zf := mem_far.mp zR
        have zne : a ≠ z := fun e' => zf.2.2 (e' ▸ (mem_near.mp ha).2)
        have inside : ({v,a,z} : Finset V) ⊆ near G X u ∩ near G X w := by
          refine triple_subset ?_ ?_ ?_
          · exact mem_inter.mpr ⟨mem_near.mpr ⟨hv,(mem_near.mp hu).2.symm⟩,
              mem_near.mpr ⟨hv,(mem_near.mp hw).2.symm⟩⟩
          · exact mem_inter.mpr ⟨mem_near.mpr ⟨sub ha,au.symm⟩,mem_near.mpr ⟨sub ha,aw.symm⟩⟩
          · exact mem_inter.mpr ⟨mem_near.mpr ⟨zf.2.1,(mem_near.mp zu).2⟩,
              mem_near.mpr ⟨zf.2.1,(mem_near.mp zw).2⟩⟩
        have cnt := card_le_card inside
        rw [card_eq_three.mpr ⟨v,a,z,(mem_near.mp ha).2.ne,zf.1.symm,zne,rfl⟩] at cnt
        have nb := mask_pair h hm (sub hu) (sub hw) uw no
        rw [ex_val hu,ex_val hw] at nb
        omega
      have self (y : V) : bit y y = 0 := by simp [bit]
      have bb := arms b hb db (by rw [sym b a, ab, self,bc0,be0])
      have cc := arms c hc dc (by rw [sym c a, ac, sym c b, bc0,self,ce0])
      have ee := arms e he de (by rw [sym e a, ae, sym e b, be0,sym e c,ce0,self])
      have d₁ := split hb hc (one ab) (one ac) db dc bc (zero bc0)
      have d₂ := split hb he (one ab) (one ae) db de be (zero be0)
      have d₃ := split hc he (one ac) (one ae) dc de ce (zero ce0)
      have subR (u : V) : near G R u ⊆ R := fun _ ht => (mem_near.mp ht).1
      have upper := card_le_card (union_subset (union_subset (subR b) (subR c)) (subR e))
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d₂,d₃⟩),card_union_of_disjoint d₁] at upper
      omega
    have finish (a b c e : V) (eq : M = {a,b,c,e})
        (shape : mates (bit a b) (bit a c) (bit a e) (bit b c) (bit b e) (bit c e)
          (ex a) (ex b) (ex c) (ex e)) :
        ∃ a b c e : V, near G X v = {a,b,c,e} ∧ #(near G X a) = 4 ∧ #(near G X b) = 4 ∧
          #(near G X c) = 5 ∧ #(near G X e) = 5 ∧ G.Adj a b ∧ G.Adj c e ∧
          ¬ G.Adj a c ∧ ¬ G.Adj a e ∧ ¬ G.Adj b c ∧ ¬ G.Adj b e := by
      obtain ⟨ab,ce,ac,ae,bc,be,da,db,dc,de⟩ := shape
      refine ⟨a,b,c,e,eq,?_,?_,?_,?_,one ab,one ce,zero ac,zero ae,zero bc,zero be⟩
      · rw [ex_val (show a ∈ M by simp [eq]),da]
      · rw [ex_val (show b ∈ M by simp [eq]),db]
      · rw [ex_val (show c ∈ M by simp [eq]),dc]
      · rw [ex_val (show e ∈ M by simp [eq]),de]
    obtain ⟨a,b,c,e,ab,ac,ae,bc,be,ce,hM⟩ := card_eq_four.mp d
    change M = _ at hM
    have ha : a ∈ M := by simp [hM]
    have hb : b ∈ M := by simp [hM]
    have hc : c ∈ M := by simp [hM]
    have he : e ∈ M := by simp [hM]
    have idv := vertex_identity G hv
    change arcs G R R + 2 * arcs G M X = arcs G X X + arcs G M M at idv
    have mx : arcs G M X = (ex a : ℤ) + ex b + ex c + ex e + 16 := by
      unfold arcs
      rw [hM, sum_insert (by simp [ab,ac,ae]), sum_insert (by simp [bc,be]),
        sum_insert (by simp [ce]),sum_singleton,row_sum G (sub ha), row_sum G (sub hb),
        row_sum G (sub hc),row_sum G (sub he),ex_val ha,ex_val hb,ex_val hc,ex_val he]
      omega
    have bit_self (u : V) : bit u u = 0 := by simp [bit]
    have mm : arcs G M M = 2 * ((bit a b : ℤ) + bit a c + bit a e +
        bit b c + bit b e + bit c e) := by
      unfold arcs
      rw [hM]
      simp only [sum_insert (show a ∉ ({b,c,e} : Finset V) by simp [ab,ac,ae]),
        sum_insert (show b ∉ ({c,e} : Finset V) by simp [bc,be]),
        sum_insert (show c ∉ ({e} : Finset V) by simp [ce]),sum_singleton,ev,bit_self,
        sym b a, sym c a, sym c b, sym e a, sym e b, sym e c]
      ring
    rw [mx,mm,D] at idv
    have s : ex a + ex b + ex c + ex e ≤ bit a b + bit a c + bit a e + bit b c +
        bit b e + bit c e := by omega
    have tests := rows (bit a b) (bit2 a b) (bit a c) (bit2 a c) (bit a e) (bit2 a e)
      (bit b c) (bit2 b c) (bit b e) (bit2 b e) (bit c e) (bit2 c e)
      (tr ha hb hc)
      (tr ha hb he)
      (tr ha hc he)
      (tr hb hc he)
      (ex a) (ex b) (ex c) (ex e) s
      (edgeTest ha hb hc he ab ce)
      (by simpa only [sym c b] using (edgeTest ha hc hb he ac be))
      (by simpa only [sym e b, sym e c] using (edgeTest ha he hb hc ae bc))
      (by simpa only [sym b a, sym c a] using (edgeTest hb hc ha he bc ae))
      (by simpa only [sym b a, sym e a, sym e c] using (edgeTest hb he ha hc be ac))
      (by simpa only [sym c a, sym c b, sym e a, sym e b] using (edgeTest hc he ha hb ce ab))
    have eqE := tests.1
    refine ⟨by clear tests; change arcs G R R = 32; omega, ?_⟩
    rcases tests.2 with t | t | t | t | t | t | t | t | t | t
    · exfalso
      exact reject a b c e (hM) bc be ce
        t
    · exfalso
      exact reject b a c e (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto) ac ae ce
        (by rw [sym b a]; exact t)
    · exfalso
      exact reject c a b e (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto) ab ae be
        (by rw [sym c a, sym c b]; exact t)
    · exfalso
      exact reject e a b c (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto) ab ac bc
        (by rw [sym e a, sym e b, sym e c]; exact t)
    · exact finish a b c e hM t
    · exact finish a c b e (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto)
        (by rw [sym c b]; exact t)
    · exact finish a e b c (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto)
        (by rw [sym e b, sym e c]; exact t)
    · exact finish b c a e (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto)
        (by rw [sym b a, sym c a]; exact t)
    · exact finish b e a c (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto)
        (by rw [sym b a, sym e a, sym e c]; exact t)
    · exact finish c e a b (by rw [hM]; ext; simp only [mem_insert,mem_singleton]; clear * -; tauto)
        (by rw [sym c a, sym c b, sym e a, sym e b]; exact t)

  /- In the degree-sum 64 case, a triangle of degree-four vertices would leave
  four vertices missing the triangle. Inside those four the degrees are zero or two,
  and sum to four. This is impossible in a simple graph. -/
  have triangle13 {G : SimpleGraph V} {X : Finset V}
      (h : Good G 4 4 X) (hm : #X = 13) (D : arcs G X X = 64)
      (lo : ∀ v ∈ X, 4 ≤ #(near G X v))
      (mask : ∀ v ∈ X, #(near G X v) = 4 →
        arcs G (far G X v) (far G X v) = 32 ∧
        ∃ a b c e : V, near G X v = {a,b,c,e} ∧ #(near G X a) = 4 ∧
          #(near G X b) = 4 ∧ #(near G X c) = 5 ∧ #(near G X e) = 5 ∧
          G.Adj a b ∧ G.Adj c e ∧ ¬ G.Adj a c ∧ ¬ G.Adj a e ∧ ¬ G.Adj b c ∧ ¬ G.Adj b e) :
      False := by
    classical
    let deg (x : V) : ℤ := #(near G X x)
    have dsum : ∑ x ∈ X, deg x = 64 := (sum_congr rfl fun x hx => (row_sum G hx).symm).trans D
    have some4 : ∃ v ∈ X, #(near G X v) = 4 := by
      by_contra! no
      have a := sum_le_sum (s := X) fun x hx => show (5 : ℤ) ≤ deg x by
        unfold deg
        have := no x hx
        have := lo x hx
        omega
      rw [sum_const, nsmul_eq_mul, hm, dsum] at a
      norm_num at a
    obtain ⟨v, hv, dv⟩ := some4
    obtain ⟨_, a, b, c, e, n, da, db, _, _, ab, _⟩ := mask v hv dv
    have ⟨ha, va⟩ := mem_near.mp (show a ∈ near G X v by rw [n]; simp)
    have ⟨hb, vb⟩ := mem_near.mp (show b ∈ near G X v by rw [n]; simp)
    let L : Finset V := {v,a,b}
    have lcl : G.IsNClique 3 L := SimpleGraph.is3Clique_triple_iff.mpr ⟨va,vb,ab⟩
    have lx : L ⊆ X := triple_subset hv ha hb
    have dl (x : V) (hx : x ∈ L) : #(near G X x) = 4 := by
      simp only [L,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have local5 (x : V) (hx : x ∈ L) (z : V) (hz : z ∈ X) (out : z ∉ L) (xz : G.Adj x z) :
        deg z = 5 ∧ ∀ y ∈ L, y ≠ x → ¬ G.Adj y z := by
      obtain ⟨_, i, j, k, l, eq, di, dj, dk, dl', _, _, ik, il, jk, jl⟩ :=
        mask x (lx hx) (dl x hx)
      have subset : L.erase x ⊆ {i,j} := by
        intro y hy
        obtain ⟨ne, yl⟩ := mem_erase.mp hy
        have m : y ∈ near G X x := mem_near.mpr ⟨lx yl,lcl.isClique hx yl ne.symm⟩
        have dy := dl y yl
        rw [eq] at m
        simp only [mem_insert,mem_singleton] at m ⊢
        rcases m with rfl | rfl | rfl | rfl <;> first | simp | omega
      have same : L.erase x = {i,j} := eq_of_subset_of_card_le subset (by
        rw [card_erase_of_mem hx, lcl.card_eq]
        exact card_le_two)
      have mm : z ∈ near G X x := mem_near.mpr ⟨hz,xz⟩
      have no : z ∉ ({i,j} : Finset V) := by rw [← same]; exact fun hy => out (mem_of_mem_erase hy)
      rw [eq] at mm
      simp only [mem_insert,mem_singleton] at mm no
      have zz : z = k ∨ z = l := by tauto
      constructor
      · unfold deg
        rcases zz with rfl | rfl <;> omega
      · intro y hy ne
        have yy := subset (mem_erase.mpr ⟨ne,hy⟩)
        simp only [mem_insert,mem_singleton] at yy
        rcases yy with rfl | rfl <;> rcases zz with rfl | rfl <;> assumption
    let W := X \ L
    let S := W.filter fun z => ∃ x ∈ L, G.Adj x z
    let Z := W \ S
    have ws : S ⊆ W := filter_subset ..
    have wz : Z ⊆ W := sdiff_subset
    have xw : W ⊆ X := sdiff_subset
    have xz : Z ⊆ X := wz.trans xw
    have dS (z : V) (hz : z ∈ S) : deg z = 5 ∧ #(near G L z) = 1 := by
      obtain ⟨wz', x, xl, edge⟩ := mem_filter.mp hz
      obtain ⟨dz, ok⟩ := local5 x xl z (xw wz') (mem_sdiff.mp wz').2 edge
      refine ⟨dz, card_eq_one.mpr ⟨x, ?_⟩⟩
      ext y
      rw [mem_near, mem_singleton]
      exact ⟨fun he => by_contra (fun ne => ok y he.1 ne he.2.symm), fun eq => eq.symm ▸ ⟨xl,edge.symm⟩⟩
    have noZ (z : V) (hz : z ∈ Z) (x : V) (hx : x ∈ L) : ¬ G.Adj x z :=
      fun e' => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨wz hz, x, hx, e'⟩)
    have lin (z : V) (hz : z ∈ L) : #(near G L z) = 2 := by
      have eq : near G L z = L.erase z := by
        ext y
        rw [mem_near, mem_erase]
        exact ⟨fun e' => ⟨e'.2.ne',e'.1⟩, fun e' => ⟨e'.2,lcl.isClique hz e'.2 e'.1.symm⟩⟩
      rw [eq,card_erase_of_mem hz,lcl.card_eq]
    have partition (f : V → ℤ) : ∑ x ∈ X, f x =
        ∑ x ∈ L, f x + ∑ x ∈ S, f x + ∑ x ∈ Z, f x := by
      have l : ∑ x ∈ W, f x + ∑ x ∈ L, f x = ∑ x ∈ X, f x := sum_sdiff lx
      have s : ∑ x ∈ Z, f x + ∑ x ∈ S, f x = ∑ x ∈ W, f x := sum_sdiff ws
      linarith only [l,s]
    have sumL : arcs G L X = 12 := by
      unfold arcs
      rw [sum_congr rfl fun x hx => (row_sum G (lx hx)).trans (by rw [dl x hx]),
        sum_const,nsmul_eq_mul,lcl.card_eq]
      norm_num
    have ns : #S = 6 := by
      have eq : ∑ x ∈ X, (#(near G L x) : ℤ) = arcs G X L :=
        sum_congr rfl fun x _ => card_near G L x
      have z0 (z : V) (hz : z ∈ Z) : #(near G L z) = 0 :=
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx => noZ z hz x
          (mem_near.mp hx).1 (mem_near.mp hx).2.symm)
      rw [arcs_comm, sumL, partition, sum_congr rfl fun x hx => by rw [lin x hx],
        sum_congr (s₁ := S) rfl fun x hx => by rw [(dS x hx).2],sum_congr (s₁ := Z) rfl fun x hx => by rw [z0 x hx],
        sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,lcl.card_eq] at eq
      omega
    have nz : #Z = 4 := by
      rw [show Z = W \ S from rfl,card_sdiff_of_subset ws,show W = X \ L from rfl,
        card_sdiff_of_subset lx,hm,lcl.card_eq,ns]
    have zs : ∑ z ∈ Z, deg z = 22 := by
      have ll : ∀ x ∈ L, deg x = 4 := fun x hx => by unfold deg; rw [dl x hx]; norm_num
      rw [partition, sum_congr rfl ll, sum_congr rfl fun x hx => (dS x hx).1,
        sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,lcl.card_eq,ns] at dsum
      omega
    have far4 (x : V) (hx : x ∈ L) (z : V) (hz : z ∈ far G X x) :
        ∑ y ∈ far G X x, adj G z y = 4 := by
      let F := far G X x
      have nF : #F = 8 := by rw [show F = far G X x from rfl, (card_split G (lx hx)).1,hm,dl x hx]
      have gf : Good Gᶜ 3 4 F := good_compl (good_far h (lx hx))
      have le : ∀ w ∈ F, (4 : ℤ) ≤ ∑ y ∈ F, adj G w y := by
        intro w hw
        have e : near Gᶜ F w = far G F w := by
          ext y
          simp only [mem_near, mem_far, SimpleGraph.compl_adj]
          grind
        have g := deg_lt gf hw
        rw [e] at g
        rw [row_sum G hw]
        have := card_split G hw
        omega
      have eq : ∑ _ ∈ F, (4 : ℤ) = arcs G F F := by
        rw [sum_const,nsmul_eq_mul,nF,(mask x (lx hx) (dl x hx)).1]
        norm_num
      exact ((sum_eq_sum_iff_of_le le).mp eq z hz).symm
    have rel (z : V) (hz : z ∈ Z) : (#(near G Z z) : ℤ) + 2 * deg z = 12 := by
      have row (x : V) (hx : x ∈ L) :
          ∑ y ∈ near G X x, adj G z y = deg z - 4 := by
        have out := (mem_sdiff.mp (wz hz)).2
        have ff : z ∈ far G X x := mem_far.mpr ⟨fun h' => out (h'.symm ▸ hx), xz hz, noZ z hz x hx⟩
        have t := split_sum G (lx hx) (adj G z)
        have zero : adj G z x = 0 := (adj_comm G _ _).trans (adj_far ff)
        rw [row_sum G (xz hz), zero, far4 x hx z ff] at t
        unfold deg
        omega
      have u : ∑ x ∈ L, ∑ y ∈ near G X x, adj G z y =
          ∑ y ∈ X, (#(near G L y) : ℤ) * adj G z y := by
        simp_rw [near_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, card_near, sum_congr rfl fun x _ => adj_comm G x y]
      have zr (y : V) (hy : y ∈ Z) : #(near G L y) = 0 :=
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx => noZ y hy x
          (mem_near.mp hx).1 (mem_near.mp hx).2.symm)
      have zero (x : V) (hx : x ∈ L) : adj G z x = 0 :=
        (adj_comm G _ _).trans (if_neg (noZ z hz x hx))
      rw [sum_congr rfl row,sum_const,nsmul_eq_mul,lcl.card_eq,partition,
        sum_eq_zero (fun x hx => by rw [zero x hx, mul_zero]),
        sum_congr rfl (fun x hx => by rw [(dS x hx).2, Nat.cast_one, one_mul]),
        sum_eq_zero (s := Z) (fun x hx => by rw [zr x hx, Nat.cast_zero, zero_mul])] at u
      have t := partition (adj G z)
      rw [row_sum G (xz hz),sum_eq_zero zero, ← card_near G Z z] at t
      unfold deg at u ⊢
      norm_num at u t
      linarith only [u, t]
    have total : ∑ z ∈ Z, (#(near G Z z) : ℤ) = 4 := by
      have eq := sum_congr (s₁ := Z) rfl rel
      rw [sum_add_distrib, ← mul_sum, zs, sum_const, nsmul_eq_mul, nz] at eq
      omega
    have two (x : V) (hx : x ∈ Z) (y : V) (hy : y ∈ Z) (xy : G.Adj x y) :
        #(near G Z x) = 2 := by
      have u := rel x hx
      have t := (card_split G hx).2
      have p := card_pos.mpr (show (near G Z x).Nonempty from ⟨y,mem_near.mpr ⟨hy,xy⟩⟩)
      omega
    have edge : ∃ x ∈ Z, ∃ y ∈ Z, G.Adj x y := by
      by_contra! no
      have he : ∀ x ∈ Z, (#(near G Z x) : ℤ) = 0 := by
        intro x hx
        rw [card_near]
        exact sum_eq_zero fun y hy => if_neg (no x hx y hy)
      rw [sum_eq_zero he] at total
      norm_num at total
    obtain ⟨x,hx,y,hy,xy⟩ := edge
    have xx : x ∉ near G Z x := by simp [mem_near]
    have sub : insert x (near G Z x) ⊆ Z := insert_subset hx fun _ t => (mem_near.mp t).1
    have sm : ∑ t ∈ insert x (near G Z x), (#(near G Z t) : ℤ) ≤ 4 := by
      rw [← total]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    have val (t : V) (ht : t ∈ insert x (near G Z x)) : (#(near G Z t) : ℤ) = 2 := by
      rcases mem_insert.mp ht with rfl | hit
      · exact_mod_cast two t hx y hy xy
      · exact_mod_cast two t (mem_near.mp hit).1 x hx (mem_near.mp hit).2.symm
    rw [sum_congr rfl val, sum_const, nsmul_eq_mul, card_insert_of_notMem xx,
      two x hx y hy xy] at sm
    norm_num at sm

  /- The first multiplier and parity force degree sum at least 64. The four-neighbour
  analysis and the triangle calculation rule out equality. -/
  have thirteen {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 13) :
      66 ≤ arcs G X X := by
    have k : Valid44 13 40 0 8 (-1) 192 := by unfold Valid44; (clear! V; clear * -; decide +kernel +revert)
    have e := bound44 h hm (by decide) k
    have hp := arcs_even G X
    by_contra! hl
    have D : arcs G X X = 64 := by omega
    have lo (v : V) (hv : v ∈ X) : 4 ≤ #(near G X v) := by
      have gf : Good Gᶜ 3 4 (far G X v) := good_compl (good_far h hv)
      have cf := card_split G hv
      have sz := size_ok (by decide) gf (by omega)
      have num : ∀ j < 13, T 3 4 j < inf → j ≤ 8 := by (clear! V; clear * -; decide +kernel +revert)
      have := num _ (by omega) sz
      omega
    exact triangle13 h hm D lo fun _ hv dv => mask13 h hm D lo hv dv

  /- A second supporting line and the divisibility of the triangle count. -/
  have gap13 {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X = 13) :
      846 ≤ 15 * arcs G X X - tri G X := by
    have k : Valid44 13 880 80 128 (-21) 3552 := by unfold Valid44; (clear! V; clear * -; decide +kernel +revert)
    have e := bound44 h hm (by decide) k
    have hp := arcs_even G X
    have ht := tri_six G X
    have d := thirteen h hm
    omega

  /- Bounds for 15 times the degree sum less the ordered triangle count.
  The two exceptional rows have separate proofs above. -/
  let mult (m : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ := match m with
    | 9 => (252, 36, 78, -13, 1008)
    | 10 => (375, 4, 6, -1, 150)
    | 11 => (510, 7, 12, -2, 324)
    | 12 => (678, 1, 0, 0, 0)
    | 13 => (846, 1, 0, 0, 0)
    | 14 => (1008, 2, 6, -1, 144)
    | 15 => (1200, 3, 9, -1, 240)
    | 16 => (1432, 12, 38, -5, 1074)
    | 17 => (1632, 1, 0, 0, 96)
    | _ => (0, 1, 0, 0, 0)

  have four_four {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (hm : #X < 18) :
      (mult #X).1 ≤ 15 * arcs G X X - tri G X := by
    by_cases h₁ : #X = 12
    · rw [h₁]
      exact gap12 h h₁
    by_cases h₂ : #X = 13
    · rw [h₂]
      exact gap13 h h₂
    have ok : ∀ m < 18, m ≠ 12 → m ≠ 13 →
        (mult m).2.1 * ((mult m).1 - 1) < m * (mult m).2.2.2.2 ∧ 0 < (mult m).2.1 ∧
        Valid44 m (15 * (mult m).2.1) (mult m).2.1 (mult m).2.2.1 (mult m).2.2.2.1
          (mult m).2.2.2.2 := by unfold Valid44; (clear! V; clear * -; decide +kernel +revert)
    obtain ⟨hr, hc, hv⟩ := ok #X hm h₁ h₂
    have key := bound44 h rfl hm hv
    by_contra! hlt
    have hl : 15 * arcs G X X - tri G X ≤ (mult #X).1 - 1 := by omega
    have ht := mul_le_mul_of_nonneg_left hl hc.le
    linarith only [ht, key, hr]

  /- The top-level test can be made separately at each internal degree i in the link.
  This avoids enumerating the degree sequences of (3,5) graphs. -/
  have bound45 {G : SimpleGraph V} {J : Finset V} (h : Good G 4 5 J)
      {n : ℕ} (hn : #J = n) (hs : n ≤ 20) (a K : ℤ)
      (test : ∀ d < n, T 3 5 d < inf → T 4 4 (n - 1 - d) < inf → n - 1 - d < 18 ∧
        ∀ i < (5 : ℕ), K ≤ a * d + (mult (n - 1 - d)).1 + 15 * (2 * (d : ℤ) ^ 2 - n * d) +
          d * (((n : ℤ) - 15 - 3 * d) * i + 3 * (i : ℤ) ^ 2)) :
      n * K ≤ a * arcs G J J := by
    have e := sum_share h a 0 15 (-1)
    rw [zero_mul, sub_zero] at e
    rw [← e, ← hn, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun w hw => ?_
    have gn : Good G 3 5 (near G J w) := good_swap (good_near h hw)
    have gf : Good G 4 4 (far G J w) := good_far (t := 4) h hw
    obtain ⟨cf, cn⟩ := card_split G hw
    rw [hn] at cf cn
    have sx := size_ok (by decide) gn (by omega)
    have sy := size_ok (by decide) gf (by omega)
    rw [cf] at sy
    obtain ⟨hsmall, loc⟩ := test _ cn sx sy
    have ff := four_four gf (by omega)
    rw [cf] at ff
    let N := near G J w
    let c := (n : ℤ) - 15 - 3 * #N
    let f (i : ℕ) := c * i + 3 * (i : ℤ) ^ 2
    obtain ⟨i, hi, hm⟩ := exists_min_image (range 5) f ⟨0, by simp⟩
    have key := loc i (mem_range.mp hi)
    have lo : ∑ _ ∈ N, f i ≤ ∑ x ∈ N, (c * #(near G N x) + 3 * (#(near G N x) : ℤ) ^ 2) :=
      sum_le_sum fun x hx => hm _ (mem_range.mpr (deg_lt gn hx))
    have de : ∑ x ∈ N, (#(near G N x) : ℤ) = arcs G N N :=
      sum_congr rfl fun x hx => (row_sum G hx).symm
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum, de] at lo
    change (#N : ℤ) * f i ≤ c * arcs G N N + 3 * sq G N at lo
    unfold f c N at lo
    unfold share
    rw [hn]
    linarith only [key, ff, lo]

  have lower18 {G : SimpleGraph V} {J : Finset V} (h : Good G 4 5 J) (hJ : #J = 18) :
      94 ≤ arcs G J J := by
    have key := bound45 h hJ (by decide) 156 798 (by (clear! V; clear * -; decide +kernel +revert))
    have ht := arcs_even G J
    omega

  have lower19 {G : SimpleGraph V} {J : Finset V} (h : Good G 4 5 J) (hJ : #J = 19) :
      110 ≤ arcs G J J := by
    have key := bound45 h hJ (by decide) 157 894 (by (clear! V; clear * -; decide +kernel +revert))
    have ht := arcs_even G J
    omega

  /- The critical degrees are 6 and 7. Two supporting lines on each near side
  give an extra unit at degree 7 by parity. Equality would separate the two degrees. -/
  have lower20 {G : SimpleGraph V} {J : Finset V} (h : Good G 4 5 J) (hJ : #J = 20) :
      128 ≤ arcs G J J := by
    have test : ∀ d < 20, T 3 5 d < inf → T 4 4 (19 - d) < inf →
        19 - d < 18 ∧ ∀ j < (2 : ℕ), ∀ i < (5 : ℕ),
          (if d = 7 then 881 else if d = 6 then 882 else (883 : ℤ)) ≤
            140 * d + (mult (19 - d)).1 + 15 * (2 * (d : ℤ) ^ 2 - 20 * d) +
            d * ((5 - 3 * (d : ℤ)) * i + 3 * (i : ℤ) ^ 2 +
              (2 * (j : ℤ) - 1) * ((i : ℤ) - (if d = 7 then 3 else 2))) := by (clear! V; clear * -; decide +kernel +revert)
    have point (w : V) (hw : w ∈ J) :
        882 ≤ share G J w 140 0 15 (-1) ∧
        (882 = share G J w 140 0 15 (-1) →
          (#(near G J w) = 6 ∧ arcs G (near G J w) (near G J w) = 12) ∨
            #(near G J w) = 7) := by
      have gn : Good G 3 5 (near G J w) := good_swap (good_near h hw)
      have gf : Good G 4 4 (far G J w) := good_far (t := 4) h hw
      obtain ⟨cf, cn⟩ := card_split G hw
      rw [hJ] at cf cn
      have sx := size_ok (by decide) gn (by omega)
      have sy := size_ok (by decide) gf (by omega)
      rw [cf] at sy
      obtain ⟨hs, loc⟩ := test _ cn sx sy
      have ff := four_four gf (by omega)
      rw [cf] at ff
      let N := near G J w
      let b : ℤ := if #N = 7 then 3 else 2
      let k : ℤ := if #N = 7 then 881 else if #N = 6 then 882 else 883
      have bound (j : ℕ) (hj : j < 2) :
          k ≤ share G J w 140 0 15 (-1) + (2 * (j : ℤ) - 1) * (arcs G N N - #N * b) := by
        let c : ℤ := 5 - 3 * (#N : ℤ)
        let r : ℤ := 2 * (j : ℤ) - 1
        let f (i : ℕ) := c * i + 3 * (i : ℤ) ^ 2 + r * ((i : ℤ) - b)
        obtain ⟨i, hi, hm⟩ := exists_min_image (range 5) f ⟨0, by simp⟩
        have key : k ≤ 140 * #N + (mult (19 - #N)).1 +
            15 * (2 * (#N : ℤ) ^ 2 - 20 * #N) + #N * f i := loc j hj i (mem_range.mp hi)
        have lo : ∑ _ ∈ N, f i ≤ ∑ x ∈ N, (c * #(near G N x) + 3 * (#(near G N x) : ℤ) ^ 2 +
            r * ((#(near G N x) : ℤ) - b)) :=
          sum_le_sum fun x hx => hm _ (mem_range.mpr (deg_lt gn hx))
        have de : ∑ x ∈ N, (#(near G N x) : ℤ) = arcs G N N :=
          sum_congr rfl fun x hx => (row_sum G hx).symm
        rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
          ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, de] at lo
        change (#N : ℤ) * f i ≤ c * arcs G N N + 3 * sq G N + r * (arcs G N N - #N * b) at lo
        change (mult (19 - #N)).1 ≤ _ at ff
        unfold share
        rw [hJ]
        unfold c r at lo
        unfold N at lo key ff ⊢
        push_cast
        linear_combination key + ff + lo
      have low := bound 0 (by decide)
      have high := bound 1 (by decide)
      have par := arcs_even G N
      unfold k b at low high
      change 882 ≤ _ ∧ (882 = _ → (#N = 6 ∧ arcs G N N = 12) ∨ #N = 7)
      by_cases h7 : #N = 7
      · rw [if_pos h7, if_pos h7, h7] at low high
        norm_num at low high
        omega
      rw [if_neg h7, if_neg h7] at low high
      by_cases h6 : #N = 6
      · rw [if_pos h6, h6] at low high
        norm_num at low high
        omega
      rw [if_neg h6] at low high
      norm_num at low high
      omega
    by_contra! small
    have ge : ∀ w ∈ J, (882 : ℤ) ≤ share G J w 140 0 15 (-1) := fun w hw => (point w hw).1
    have total : ∑ w ∈ J, share G J w 140 0 15 (-1) = 140 * arcs G J J := by
      rw [sum_share h, zero_mul, sub_zero]
    have cst : ∑ _ ∈ J, (882 : ℤ) = 17640 := by rw [sum_const, nsmul_eq_mul, hJ]; norm_num
    have degSum : arcs G J J = 126 := by
      have le := sum_le_sum ge
      rw [total, cst] at le
      have par := arcs_even G J
      omega
    have eq : ∑ _ ∈ J, (882 : ℤ) = ∑ w ∈ J, share G J w 140 0 15 (-1) := by
      rw [total, cst, degSum]
      norm_num
    have loc (w : V) (hw : w ∈ J) := (point w hw).2 ((sum_eq_sum_iff_of_le ge).mp eq w hw)
    have row (w : V) (hw : w ∈ J) : (6 : ℤ) ≤ ∑ y ∈ J, adj G w y := by
      rw [row_sum G hw]
      rcases loc w hw with h6 | h7 <;> omega
    have six (w : V) (hw : w ∈ J) (hw6 : #(near G J w) = 6)
        (z : V) (hz : z ∈ near G J w) : #(near G J z) = 6 := by
      have cf := (card_split G hw).1
      have ff := thirteen (good_far (t := 4) h hw) (by omega)
      have idw := vertex_identity G hw
      have ne := ((loc w hw).resolve_right (by omega)).2
      have ge₆ : ∀ x ∈ near G J w, (6 : ℤ) ≤ ∑ y ∈ J, adj G x y :=
        fun x hx => row x (mem_near.mp hx).1
      have eq₆ : ∑ _ ∈ near G J w, (6 : ℤ) = ∑ x ∈ near G J w, ∑ y ∈ J, adj G x y := by
        refine le_antisymm (sum_le_sum ge₆) ?_
        rw [sum_const, nsmul_eq_mul, hw6]
        change arcs G (near G J w) J ≤ _
        omega
      have e := (sum_eq_sum_iff_of_le ge₆).mp eq₆ z hz
      rw [row_sum G (mem_near.mp hz).1] at e
      omega
    let R := J.filter fun w => #(near G J w) = 7
    have cnt : #R = 6 := by
      have rep : arcs G J J = ∑ w ∈ J, ((6 : ℤ) + if #(near G J w) = 7 then 1 else 0) := by
        refine sum_congr rfl fun w hw => ?_
        rw [row_sum G hw]
        rcases loc w hw with h6 | h7
        · rw [h6.1]
          norm_num
        · rw [h7]
          norm_num
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hJ] at rep
      unfold R
      omega
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #R by omega)
    obtain ⟨hwJ, hw7⟩ := mem_filter.mp hw
    have sub : near G J w ⊆ R := by
      intro z hz
      obtain ⟨hzJ, ha⟩ := mem_near.mp hz
      refine mem_filter.mpr ⟨hzJ, ?_⟩
      rcases loc z hzJ with h6 | h7
      · have eq₆ := six z hzJ h6.1 w (mem_near.mpr ⟨hwJ, ha.symm⟩)
        omega
      · exact h7
    have le := card_le_card sub
    omega

  /- Degree deficiency for the three triangle-free links. -/
  have link_bounds {G : SimpleGraph V} {A : Finset V} (ha : Good G 3 6 A)
      (hs : 15 ≤ #A) (ht : #A ≤ 17) :
      (if #A = 15 then 49 else if #A = 16 then 61 else 76) ≤ arcs G A A ∧
        arcs G A A ≤ 5 * #A := by
    have high := arcs_ge _ 6 3 le_rfl (by decide) Gᶜ A (good_compl ha)
    have total := arcs_compl G A
    let e : ℤ × ℤ × ℤ × ℤ := if #A = 15 then (49, 1, 11, 36) else
        if #A = 16 then (61, 1, 12, 46) else (76, 1, 9, 40)
    have entry : Entry 3 6 #A e := by
      unfold e
      interval_cases #A <;> (clear! V; clear * -; decide +kernel +revert)
    have low := step (s := 2) (t := 5) G ha
      (fun F hF => arcs_ge _ 3 5 le_rfl (by decide) G F hF)
      (fun N hN => arcs_ge _ 6 2 le_rfl (by decide) Gᶜ N hN) e entry
    have eq : T 6 3 #A = (#A : ℤ) * (#A - 1) - 5 * #A := by
      interval_cases #A <;> (clear! V; clear * -; decide +kernel +revert)
    refine ⟨?_, by linarith⟩
    unfold e at low
    split_ifs at low ⊢ <;> exact low

  /- If the link has average degree above four, take all five neighbours of
  a degree-five vertex. Otherwise the (3,5) bound still gives an independent five. -/
  have pivot_A {G : SimpleGraph V} {A : Finset V} (ha : Good G 3 6 A)
      (hs : 15 ≤ #A) (ht : #A ≤ 17) :
      ∃ P ⊆ A, Gᶜ.IsNClique 5 P ∧
        (arcs G A A ≤ 4 * #A ∨ ∃ x ∈ A, near G A x = P) := by
    classical
    by_cases small : arcs G A A ≤ 4 * #A
    · suffices ∃ P ⊆ A, Gᶜ.IsNClique 5 P by
        obtain ⟨P, hP, hi⟩ := this
        exact ⟨P, hP, hi, Or.inl small⟩
      by_contra! he
      have g : Good G 3 5 A := ⟨ha.1, he⟩
      have t := size_ok (by decide) g (by omega)
      interval_cases #A <;> revert t <;> (clear! V; clear * -; decide +kernel +revert)
    have h : ∃ x ∈ A, #(near G A x) = 5 := by
      by_contra! no
      have le : ∀ x ∈ A, ∑ y ∈ A, adj G x y ≤ 4 := by
        intro x hx
        rw [row_sum G hx]
        have d := deg_lt ha hx
        have := no x hx
        omega
      have s := sum_le_sum le
      rw [sum_const, nsmul_eq_mul] at s
      exact small (s.trans_eq (mul_comm _ _))
    obtain ⟨x, hx, hd⟩ := h
    refine ⟨near G A x, fun y hy => (mem_near.mp hy).1, ⟨?_, hd⟩, Or.inr ⟨x, hx, rfl⟩⟩
    intro y hy z hz hne
    have ey := mem_near.mp hy
    have ez := mem_near.mp hz
    exact (G.compl_adj y z).mpr ⟨hne, fun e => ha.1 _ (triple_subset hx ey.1 ez.1)
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨ey.2, ez.2, e⟩)⟩

  /- Choose an independent four through a low-degree vertex on the far side. -/
  have pivot_B {G : SimpleGraph V} {B : Finset V} (hb : Good G 4 5 B)
      (k : ℕ) (hs : k + 10 ≤ #B) (ht : #B ≤ 20) (he : arcs G B B < (k + 1 : ℤ) * #B) :
      ∃ Q ⊆ B, Gᶜ.IsNClique 4 Q ∧ ∃ q ∈ Q, #(near G B q) ≤ k := by
    classical
    have hx : ∃ x ∈ B, #(near G B x) ≤ k := by
      by_contra! no
      have ge : ∀ x ∈ B, (k + 1 : ℤ) ≤ ∑ y ∈ B, adj G x y := by
        intro x hx
        rw [row_sum G hx]
        have := no x hx
        omega
      have e := sum_le_sum ge
      rw [sum_const, nsmul_eq_mul, mul_comm] at e
      exact he.not_ge e
    obtain ⟨x, hx, hdeg⟩ := hx
    have split := card_split G hx
    have hf : ∃ I ⊆ far G B x, Gᶜ.IsNClique 3 I := by
      by_contra! h
      have g : Good G 4 3 (far G B x) := ⟨(good_far hb hx).1, h⟩
      have t := size_ok (by decide) g (by omega)
      have lim : ∀ n < 21, T 4 3 n < inf → n < 9 := by (clear! V; clear * -; decide +kernel +revert)
      have := lim _ (by omega) t
      omega
    obtain ⟨I, hi, hc⟩ := hf
    refine ⟨insert x I, insert_subset hx (fun y hy => (mem_far.mp (hi hy)).2.1),
      hc.insert ?_, x, mem_insert_self .., hdeg⟩
    intro y hy
    obtain ⟨hne, _, hna⟩ := mem_far.mp (hi hy)
    exact (G.compl_adj x y).mpr ⟨hne.symm, hna⟩


  constructor
  · intro F D hd hi dl dh
    have da : Good F 3 6 D := ⟨hd, hi⟩
    obtain ⟨lb, ub⟩ := link_bounds da dl dh
    have ed := two_mul_ncard F (D : Set V) D fun x => by simp
    refine ⟨?_, by omega, ?_⟩
    · split_ifs at lb ⊢ <;> omega
    · obtain ⟨P, hp, ci, pd⟩ := pivot_A da dl dh
      exact ⟨P, hp, ci, pd.imp_left (by omega)⟩
  · intro F J hj hi jl jh
    have jb : Good F 4 5 J := ⟨hj, hi⟩
    have ej := two_mul_ncard F (J : Set V) J fun x => by simp
    constructor
    · rcases (show #J = 18 ∨ #J = 19 ∨ #J = 20 by omega) with h | h | h
      · have := lower18 jb h
        split_ifs <;> omega
      · have := lower19 jb h
        split_ifs <;> omega
      · have := lower20 jb h
        split_ifs
        omega
    · intro k hk he
      apply pivot_B jb k hk jh
      rw [← ej]
      exact_mod_cast he

open Classical in
/-- Numerical bounds and a choice of two independent blocks with prescribed pivots. -/
theorem blocks {V : Type} [DecidableEq V] (F : SimpleGraph V) (D J : Finset V)
    (freeD : ∀ I ⊆ D, ¬ F.IsNClique 3 I) (indD : ∀ I ⊆ D, ¬ Fᶜ.IsNClique 6 I)
    (freeJ : ∀ I ⊆ J, ¬ F.IsNClique 4 I) (indJ : ∀ I ⊆ J, ¬ Fᶜ.IsNClique 5 I)
    (dlo : 15 ≤ #D) (dhi : #D ≤ 17) (size : #J + #D = 35)
    (bad : (F.induce (J : Set V)).edgeSet.ncard + #D ^ 2 ≤
      (F.induce (D : Set V)).edgeSet.ncard + 18 * #D) :
    let a := (F.induce (D : Set V)).edgeSet.ncard
    let b := (F.induce (J : Set V)).edgeSet.ncard
    (if #D = 15 then 25 else if #D = 16 then 31 else 38) ≤ a ∧ 2 * a ≤ 5 * #D ∧
    (if #D = 15 then 64 else if #D = 16 then 55 else 47) ≤ b ∧
    (∃ P ⊆ D, Fᶜ.IsNClique 5 P ∧ (a ≤ 2 * #D ∨ ∃ x ∈ D, D.filter (F.Adj x) = P)) ∧
    (∃ Q ⊆ J, Fᶜ.IsNClique 4 Q ∧ ∃ q ∈ Q, #(J.filter (F.Adj q)) + #D ≤ 23) := by
  obtain ⟨lb, ub, hp⟩ := estimates.1 F D freeD indD dlo dhi
  obtain ⟨lower, existQ⟩ := estimates.2 F J freeJ indJ (by omega) (by omega)
  refine ⟨lb, ub, ?_, hp, ?_⟩
  · split_ifs at lower ⊢ <;> omega
  · have bd : 2 * (F.induce (J : Set V)).edgeSet.ncard < (23 - #D + 1) * #J := by
      rcases (show #D = 15 ∨ #D = 16 ∨ #D = 17 by omega) with h | h | h <;>
        rw [h] at bad ⊢ <;> norm_num at bad ⊢ <;> omega
    obtain ⟨Q, hq, hi, q, hq', hd⟩ := existQ (23 - #D) (by omega) bd
    exact ⟨Q, hq, hi, q, hq', by omega⟩

open Classical in
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 36)) (X Y P Q : Finset (Fin 36)) (M : Fin 36 → Finset (Fin 36)),
  let U := X ∪ Y;
  let a := (G.induce (X : Set (Fin 36))).edgeSet.ncard + ∑ p ∈ P, #(M p ∩ X);
  let b := (G.induce (Y : Set (Fin 36))).edgeSet.ncard + ∑ q ∈ Q, #(M q ∩ Y);
  let blocked := fun p q => ∃ x ∈ M p ∩ M q, ∃ y ∈ M p ∩ M q, G.Adj x y;
  let E := fun x y => if x ∈ U then (if y ∈ U then G.Adj x y else x ∈ M y)
    else if y ∈ U then y ∈ M x
    else ((x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) ∧ ¬ blocked x y;
  #X = 10 → #Y = 16 → #P = 5 → #Q = 4 → Disjoint X Y → Disjoint P Q → Disjoint U (P ∪ Q) →
  25 ≤ a → a ≤ 37 → 64 ≤ b → b ≤ a + 45 →
  (∃ q ∈ Q, #(M q ∩ Y) ≤ 8) →
  (a ≤ 30 ∨ ∃ x ∈ X, (∀ y ∈ X, ¬ G.Adj x y) ∧ ∀ p ∈ P, x ∈ M p) →
  (∀ I ⊆ U, ¬ G.IsNClique 4 I) → (∀ I ⊆ X, ¬ G.IsNClique 3 I) →
  (∀ r ∈ P ∪ Q, M r ⊆ U ∧ ∀ I ⊆ M r, ¬ G.IsNClique 3 I) →
  (∀ p ∈ P, Gᶜ.IsClique ↑(M p ∩ X) ∧ #(M p ∩ X) ≤ 5) →
  (∀ Z ⊆ Y, Gᶜ.IsClique Z → #Z + #(Q.filter fun q => Disjoint Z (M q)) ≤ 4) →
  (∀ Z ⊆ U, Gᶜ.IsClique Z → ∀ L ⊆ Q, (∀ q ∈ L, Disjoint Z (M q)) →
    #Z + #L + #(P.filter fun p => Disjoint Z (M p) ∧ ∀ q ∈ L, blocked p q) ≤ 5) →
  (∀ x ∈ X ∪ P, ∀ y ∈ Y ∪ Q, ¬ E x y →
    ∃ z ∈ (X ∪ P) ∪ (Y ∪ Q), ∃ w ∈ (X ∪ P) ∪ (Y ∪ Q), E x z ∧ E y z ∧ E x w ∧ E y w ∧ E z w) →
  False

open Classical in
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 36)) (X Y P Q : Finset (Fin 36)) (M : Fin 36 → Finset (Fin 36)),
  let U := X ∪ Y;
  let a := (G.induce (X : Set (Fin 36))).edgeSet.ncard + ∑ p ∈ P, #(M p ∩ X);
  let b := (G.induce (Y : Set (Fin 36))).edgeSet.ncard + ∑ q ∈ Q, #(M q ∩ Y);
  let blocked := fun p q => ∃ x ∈ M p ∩ M q, ∃ y ∈ M p ∩ M q, G.Adj x y;
  let E := fun x y => if x ∈ U then (if y ∈ U then G.Adj x y else x ∈ M y)
    else if y ∈ U then y ∈ M x
    else ((x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) ∧ ¬ blocked x y;
  #X = 11 → #Y = 15 → #P = 5 → #Q = 4 → Disjoint X Y → Disjoint P Q → Disjoint U (P ∪ Q) →
  31 ≤ a → a ≤ 40 → 55 ≤ b → b ≤ a + 32 →
  (∃ q ∈ Q, #(M q ∩ Y) ≤ 7) →
  (a ≤ 32 ∨ ∃ x ∈ X, (∀ y ∈ X, ¬ G.Adj x y) ∧ ∀ p ∈ P, x ∈ M p) →
  (∀ I ⊆ U, ¬ G.IsNClique 4 I) → (∀ I ⊆ X, ¬ G.IsNClique 3 I) →
  (∀ r ∈ P ∪ Q, M r ⊆ U ∧ ∀ I ⊆ M r, ¬ G.IsNClique 3 I) →
  (∀ p ∈ P, Gᶜ.IsClique ↑(M p ∩ X) ∧ #(M p ∩ X) ≤ 5) →
  (∀ Z ⊆ Y, Gᶜ.IsClique Z → #Z + #(Q.filter fun q => Disjoint Z (M q)) ≤ 4) →
  (∀ Z ⊆ U, Gᶜ.IsClique Z → ∀ L ⊆ Q, (∀ q ∈ L, Disjoint Z (M q)) →
    #Z + #L + #(P.filter fun p => Disjoint Z (M p) ∧ ∀ q ∈ L, blocked p q) ≤ 5) →
  (∀ x ∈ X ∪ P, ∀ y ∈ Y ∪ Q, ¬ E x y →
    ∃ z ∈ (X ∪ P) ∪ (Y ∪ Q), ∃ w ∈ (X ∪ P) ∪ (Y ∪ Q), E x z ∧ E y z ∧ E x w ∧ E y w ∧ E z w) →
  False

open Classical in
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 36)) (X Y P Q : Finset (Fin 36)) (M : Fin 36 → Finset (Fin 36)),
  let U := X ∪ Y;
  let a := (G.induce (X : Set (Fin 36))).edgeSet.ncard + ∑ p ∈ P, #(M p ∩ X);
  let b := (G.induce (Y : Set (Fin 36))).edgeSet.ncard + ∑ q ∈ Q, #(M q ∩ Y);
  let blocked := fun p q => ∃ x ∈ M p ∩ M q, ∃ y ∈ M p ∩ M q, G.Adj x y;
  let E := fun x y => if x ∈ U then (if y ∈ U then G.Adj x y else x ∈ M y)
    else if y ∈ U then y ∈ M x
    else ((x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) ∧ ¬ blocked x y;
  #X = 12 → #Y = 14 → #P = 5 → #Q = 4 → Disjoint X Y → Disjoint P Q → Disjoint U (P ∪ Q) →
  38 ≤ a → a ≤ 42 → 47 ≤ b → b ≤ a + 17 →
  (∃ q ∈ Q, #(M q ∩ Y) ≤ 6) →
  (a ≤ 34 ∨ ∃ x ∈ X, (∀ y ∈ X, ¬ G.Adj x y) ∧ ∀ p ∈ P, x ∈ M p) →
  (∀ I ⊆ U, ¬ G.IsNClique 4 I) → (∀ I ⊆ X, ¬ G.IsNClique 3 I) →
  (∀ r ∈ P ∪ Q, M r ⊆ U ∧ ∀ I ⊆ M r, ¬ G.IsNClique 3 I) →
  (∀ p ∈ P, Gᶜ.IsClique ↑(M p ∩ X) ∧ #(M p ∩ X) ≤ 5) →
  (∀ Z ⊆ Y, Gᶜ.IsClique Z → #Z + #(Q.filter fun q => Disjoint Z (M q)) ≤ 4) →
  (∀ Z ⊆ U, Gᶜ.IsClique Z → ∀ L ⊆ Q, (∀ q ∈ L, Disjoint Z (M q)) →
    #Z + #L + #(P.filter fun p => Disjoint Z (M p) ∧ ∀ q ∈ L, blocked p q) ≤ 5) →
  (∀ x ∈ X ∪ P, ∀ y ∈ Y ∪ Q, ¬ E x y →
    ∃ z ∈ (X ∪ P) ∪ (Y ∪ Q), ∃ w ∈ (X ∪ P) ∪ (Y ∪ Q), E x z ∧ E y z ∧ E x w ∧ E y w ∧ E z w) →
  False

section
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 4000 in
open Classical in
theorem main : H1 → H2 → H3 → OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1.H3 := by
  /- 1 if `x` and `y` are adjacent, else 0. -/
  let adj (G : SimpleGraph (Fin 36)) (x y : Fin 36) : ℤ := if G.Adj x y then 1 else 0

  /- The number of ordered adjacent pairs from `A` to `B`; for `A = B` twice the number of edges. -/
  let arcs (G : SimpleGraph (Fin 36)) (A B : Finset (Fin 36)) : ℤ := ∑ x ∈ A, ∑ y ∈ B, adj G x y

  /- The neighbours of `v` in `S`. -/
  let near (G : SimpleGraph (Fin 36)) (S : Finset (Fin 36)) (v : Fin 36) : Finset (Fin 36) := S.filter (G.Adj v)

  /- The vertices of `S` other than `v` that are not adjacent to `v`. -/
  let far (G : SimpleGraph (Fin 36)) (S : Finset (Fin 36)) (v : Fin 36) : Finset (Fin 36) :=
    (S.filter fun x => ¬ G.Adj v x).erase v

  /- `S` contains no clique of size `s` and no independent set of size `t`. -/
  let Good (G : SimpleGraph (Fin 36)) (s t : ℕ) (S : Finset (Fin 36)) : Prop :=
    (∀ I ⊆ S, ¬ G.IsNClique s I) ∧ ∀ I ⊆ S, ¬ Gᶜ.IsNClique t I

  have adj_comm (G : SimpleGraph (Fin 36)) (x y : Fin 36) : adj G x y = adj G y x :=
    if_congr (G.adj_comm x y) rfl rfl

  have mem_near {G : SimpleGraph (Fin 36)} {S : Finset (Fin 36)} {v x : Fin 36} :
      x ∈ near G S v ↔ x ∈ S ∧ G.Adj v x := by simp [near]

  have mem_far {G : SimpleGraph (Fin 36)} {S : Finset (Fin 36)} {v x : Fin 36} :
      x ∈ far G S v ↔ x ≠ v ∧ x ∈ S ∧ ¬ G.Adj v x := by simp [far]

  have arcs_comm (G : SimpleGraph (Fin 36)) (A B : Finset (Fin 36)) : arcs G A B = arcs G B A := by
    unfold arcs
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => adj_comm G _ _

  /- `S` consists of the neighbours of `v`, of `v` itself, and of the other vertices. -/
  have split_sum (G : SimpleGraph (Fin 36)) {S : Finset (Fin 36)} {v : Fin 36} (hv : v ∈ S) (h : Fin 36 → ℤ) :
      ∑ y ∈ S, h y = ∑ y ∈ near G S v, h y + (h v + ∑ y ∈ far G S v, h y) := by
    classical
    have h1 : h v + ∑ y ∈ far G S v, h y = ∑ y ∈ S.filter (fun x => ¬ G.Adj v x), h y := by
      unfold far
      convert add_sum_erase (S.filter fun x => ¬ G.Adj v x) h (mem_filter.mpr ⟨hv, G.irrefl⟩)
    rw [h1]
    unfold near
    convert (sum_filter_add_sum_filter_not S (G.Adj v) h).symm

  have card_split (G : SimpleGraph (Fin 36)) {S : Finset (Fin 36)} {v : Fin 36} (hv : v ∈ S) :
      #(far G S v) = #S - 1 - #(near G S v) ∧ #(near G S v) < #S := by
    have h := split_sum G hv fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    omega

  have good_far {G : SimpleGraph (Fin 36)} {s t : ℕ} {S : Finset (Fin 36)} {v : Fin 36} (h : Good G s (t + 1) S)
      (hv : v ∈ S) : Good G s t (far G S v) := by
    have hsub : far G S v ⊆ S := fun x hx => (mem_far.mp hx).2.1
    refine ⟨fun I hI => h.1 I (hI.trans hsub), fun I hI hc => ?_⟩
    refine h.2 (insert v I) (insert_subset hv (hI.trans hsub)) (hc.insert fun b hb => ?_)
    have hb' := mem_far.mp (hI hb)
    exact (G.compl_adj v b).mpr ⟨hb'.1.symm, hb'.2.2⟩

  have good_near {G : SimpleGraph (Fin 36)} {s t : ℕ} {S : Finset (Fin 36)} {v : Fin 36} (h : Good G (s + 1) t S)
      (hv : v ∈ S) : Good Gᶜ t s (near G S v) := by
    have hsub : near G S v ⊆ S := fun x hx => (mem_near.mp hx).1
    refine ⟨fun I hI => h.2 I (hI.trans hsub), fun I hI hc => ?_⟩
    rw [compl_compl] at hc
    exact h.1 (insert v I) (insert_subset hv (hI.trans hsub))
      (hc.insert fun b hb => (mem_near.mp (hI hb)).2)

  /- `arcs` counts every edge of the induced subgraph twice. -/
  have two_mul_ncard (G : SimpleGraph (Fin 36)) (X : Set (Fin 36)) (F : Finset (Fin 36)) (hF : ∀ x, x ∈ F ↔ x ∈ X) :
      2 * ((G.induce X).edgeSet.ncard : ℤ) = arcs G F F := by
    classical
    have : Fintype X := Fintype.ofFinset F hF
    have h1 := (G.induce X).sum_degrees_eq_twice_card_edges
    have h2 : (G.induce X).edgeSet.ncard = #(G.induce X).edgeFinset := by
      rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
    rw [h2]
    have h3 : arcs G F F = ∑ x : X, ((G.induce X).degree x : ℤ) := by
      unfold arcs
      rw [sum_subtype F hF]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_subtype F hF, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
      push_cast
      exact sum_congr rfl fun y _ => by simp [adj]
    rw [h3]
    exact_mod_cast h1.symm

  have near_sum (G : SimpleGraph (Fin 36)) (S : Finset (Fin 36)) (w : Fin 36) (h : Fin 36 → ℤ) :
      ∑ x ∈ near G S w, h x = ∑ x ∈ S, adj G w x * h x := by
    unfold near
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : G.Adj w x <;> simp [adj, hx]

  have card_near (G : SimpleGraph (Fin 36)) (S : Finset (Fin 36)) (w : Fin 36) :
      (#(near G S w) : ℤ) = ∑ x ∈ S, adj G w x := by
    have h := near_sum G S w fun _ => 1
    simpa using h

  have triple_subset {S : Finset (Fin 36)} {w x y : Fin 36} (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
      ({w, x, y} : Finset (Fin 36)) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

  have deg_lt {G : SimpleGraph (Fin 36)} {t : ℕ} {S : Finset (Fin 36)} (h : Good G 3 t S) {w : Fin 36}
      (hw : w ∈ S) : #(near G S w) < t := by
    by_contra! hge
    obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hge
    refine h.2 I (hI.trans fun x hx => (mem_near.mp hx).1) ⟨?_, hc⟩
    intro x hx y hy hxy
    have hx' := mem_near.mp (hI hx)
    have hy' := mem_near.mp (hI hy)
    refine (G.compl_adj x y).mpr ⟨hxy, fun ha => ?_⟩
    exact h.1 {w, x, y} (triple_subset hw hx'.1 hy'.1)
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx'.2, hy'.2, ha⟩)

  have good_swap {G : SimpleGraph (Fin 36)} {s t : ℕ} {S : Finset (Fin 36)} (h : Good Gᶜ t s S) :
      Good G s t S := ⟨fun I hI => by simpa using h.2 I hI, h.1⟩

  /- Edge decomposition around an independent block. -/
  have split_edges {G : SimpleGraph (Fin 36)} {S P U : Finset (Fin 36)} (hp : P ⊆ S)
      (hi : Gᶜ.IsClique P) (hu : S \ P ⊆ U) :
      arcs G S S = 2 * (((G.induce (↑(S \ P) : Set (Fin 36))).edgeSet.ncard : ℤ) +
        ↑(∑ p ∈ P, #(near G U p ∩ (S \ P)))) := by
    classical
    let X := S \ P
    have hs : S = X ∪ P := (sdiff_union_of_subset hp).symm
    have hd : Disjoint X P := sdiff_disjoint
    have zero : arcs G P P = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      exact if_neg fun e => ((G.compl_adj x y).mp (hi hx hy e.ne)).2 e
    have split (T : Finset (Fin 36)) : arcs G S T = arcs G X T + arcs G P T := by
      rw [hs]
      exact sum_union hd
    have eq : arcs G P X = ↑(∑ p ∈ P, #(near G U p ∩ X)) := by
      push_cast
      refine sum_congr rfl fun p _ => ?_
      have e : near G U p ∩ X = near G X p := by
        ext y
        simp only [mem_inter, mem_near]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hu h.1, h.2⟩, h.1⟩⟩
      rw [e, card_near]
    have ex := two_mul_ncard G (X : Set (Fin 36)) X fun y => by simp
    rw [split, arcs_comm G X S, arcs_comm G P S, split, split, zero, arcs_comm G X P, eq, ← ex]
    change _ = 2 * (((G.induce (X : Set (Fin 36))).edgeSet.ncard : ℤ) + ↑(∑ p ∈ P, #(near G U p ∩ X)))
    ring
  /- On any edge, two other common neighbours cannot be adjacent. -/
  have safe_edge {G : SimpleGraph (Fin 36)} {S : Finset (Fin 36)} (h : Good G 4 6 S)
      {p q x y : Fin 36} (hp : p ∈ S) (hq : q ∈ S) (hx : x ∈ S) (hy : y ∈ S)
      (hpq : G.Adj p q) (hpx : G.Adj p x) (hqx : G.Adj q x)
      (hpy : G.Adj p y) (hqy : G.Adj q y) : ¬ G.Adj x y := by
    intro hxy
    have tr : G.IsNClique 3 {q, x, y} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hqx, hqy, hxy⟩
    refine h.1 _ (insert_subset hp (triple_subset hq hx hy)) (tr.insert ?_)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

  /- Join two cliques along a complete cut. -/
  have join_cliques {G : SimpleGraph (Fin 36)} {R T : Finset (Fin 36)}
      (hr : G.IsClique R) (ht : G.IsClique T) (he : ∀ x ∈ R, ∀ y ∈ T, G.Adj x y) :
      G.IsClique ↑(R ∪ T) ∧ #(R ∪ T) = #R + #T := by
    have hd : Disjoint R T := disjoint_left.mpr fun x hx hy => (he x hx x hy).ne rfl
    refine ⟨?_, card_union_of_disjoint hd⟩
    intro x hx y hy hxy
    rcases mem_union.mp hx with xr | xt <;> rcases mem_union.mp hy with yr | yt
    · exact hr xr yr hxy
    · exact he x xr y yt
    · exact (he y yr x xt).symm
    · exact ht xt yt hxy

  /- Weights of vertices that must simultaneously extend an independent set.
  Only edges internal to the smaller graph and its masks occur in the two tests. -/
  have weighted {G : SimpleGraph (Fin 36)} {S B X Y P Q : Finset (Fin 36)}
      (h : Good G 4 6 S) (hb : Good G 4 5 B) (hp : Gᶜ.IsClique P) (hq : Gᶜ.IsClique Q)
      (hpq : Disjoint P Q) (hd : Disjoint (X ∪ Y) (P ∪ Q))
      (hyb : Y ⊆ B) (hqb : Q ⊆ B) (hus : X ∪ Y ⊆ S) (hps : P ⊆ S) (hqs : Q ⊆ S) :
      let U := X ∪ Y
      let M := near G U
      let blocked := fun p q => ∃ x ∈ M p ∩ M q, ∃ y ∈ M p ∩ M q, G.Adj x y
      (∀ Z ⊆ Y, Gᶜ.IsClique Z → #Z + #(Q.filter fun q => Disjoint Z (M q)) ≤ 4) ∧
      (∀ Z ⊆ U, Gᶜ.IsClique Z → ∀ L ⊆ Q, (∀ q ∈ L, Disjoint Z (M q)) →
        #Z + #L + #(P.filter fun p => Disjoint Z (M p) ∧ ∀ q ∈ L, blocked p q) ≤ 5) := by
    let U := X ∪ Y
    let M := near G U
    let blocked := fun p q => ∃ x ∈ M p ∩ M q, ∃ y ∈ M p ∩ M q, G.Adj x y
    have indep_limit {s t : ℕ} {T R : Finset (Fin 36)} (h0 : Good G s (t + 1) T)
        (hr : R ⊆ T) (hi : Gᶜ.IsClique R) : #R ≤ t := by
      by_contra! hlt
      obtain ⟨I, hi', hn⟩ := exists_subset_card_eq (show t + 1 ≤ #R from hlt)
      exact h0.2 I (hi'.trans hr) ⟨hi.subset (coe_subset.mpr hi'), hn⟩
    have miss {Z : Finset (Fin 36)} {r : Fin 36} (hz : Z ⊆ U) (hr : r ∈ P ∪ Q)
        (hm : Disjoint Z (M r)) (z : Fin 36) (hz' : z ∈ Z) : Gᶜ.Adj z r := by
      refine (G.compl_adj z r).mpr ⟨fun e => disjoint_left.mp hd (hz hz') (e.symm ▸ hr),
        fun e => disjoint_left.mp hm hz' (mem_near.mpr ⟨hz hz', e.symm⟩)⟩
    have obstacle (p : Fin 36) (hp' : p ∈ P) (q : Fin 36) (hq' : q ∈ Q) (hf : blocked p q) :
        Gᶜ.Adj q p := by
      obtain ⟨x, hx, y, hy, e⟩ := hf
      obtain ⟨hpx, hqx⟩ := mem_inter.mp hx
      obtain ⟨hpy, hqy⟩ := mem_inter.mp hy
      refine (G.compl_adj q p).mpr ⟨fun eq => disjoint_left.mp hpq hp' (eq ▸ hq'), fun he => ?_⟩
      exact safe_edge h (hps hp') (hqs hq') (hus (mem_near.mp hpx).1) (hus (mem_near.mp hpy).1)
        he.symm (mem_near.mp hpx).2 (mem_near.mp hqx).2 (mem_near.mp hpy).2 (mem_near.mp hqy).2 e
    constructor
    · intro Z hz hi
      let R := Q.filter fun q => Disjoint Z (M q)
      have hr : R ⊆ Q := filter_subset _ _
      obtain ⟨hjoin, hsize⟩ := join_cliques hi (hq.subset (coe_subset.mpr hr))
        fun z hz' q hq' => miss (hz.trans subset_union_right) (mem_union_right P (hr hq'))
          (mem_filter.mp hq').2 z hz'
      have key := indep_limit (t := 4) hb (union_subset (hz.trans hyb) (hr.trans hqb)) hjoin
      rw [hsize] at key
      exact key
    · intro Z hz hi L hl hm
      let R := P.filter fun p => Disjoint Z (M p) ∧ ∀ q ∈ L, blocked p q
      have hr : R ⊆ P := filter_subset _ _
      obtain ⟨hzl, nzl⟩ := join_cliques hi (hq.subset (coe_subset.mpr hl))
        fun z hz' q hq' => miss hz (mem_union_right P (hl hq')) (hm q hq') z hz'
      obtain ⟨hjoin, hsize⟩ := join_cliques hzl (hp.subset (coe_subset.mpr hr)) fun z hz' p hp' => by
        obtain ⟨h1, h2⟩ := (mem_filter.mp hp').2
        rcases mem_union.mp hz' with hZ | hL
        · exact miss hz (mem_union_left Q (hr hp')) h1 z hZ
        · exact obstacle p (hr hp') z (hl hL) (h2 z hL)
      have key := indep_limit (t := 5) h
        (union_subset (union_subset (hz.trans hus) (hl.trans hqs)) (hr.trans hps)) hjoin
      rw [hsize, nzl] at key
      exact key
  /- Saturate only the cut. Every missing crossing edge then has an adjacent
  pair of common neighbours, and the graphs on both sides stay unchanged. -/
  have saturate {G : SimpleGraph (Fin 36)} {A B : Finset (Fin 36)}
      (h : Good G 4 6 univ) (d : Disjoint A B) :
      ∃ H : SimpleGraph (Fin 36), Good H 4 6 univ ∧
        (∀ x y, x ∉ A ∨ y ∉ B → y ∉ A ∨ x ∉ B → (G.Adj x y ↔ H.Adj x y)) ∧
        ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y →
          ∃ z w, H.Adj x z ∧ H.Adj y z ∧ H.Adj x w ∧ H.Adj y w ∧ H.Adj z w := by
    classical
    let family : Set (SimpleGraph (Fin 36)) := {F | G ≤ F ∧ F.CliqueFree 4 ∧
      ∀ a b, a ∉ A ∨ b ∉ B → b ∉ A ∨ a ∉ B → F.Adj a b → G.Adj a b}
    obtain ⟨H, hH⟩ := (Set.toFinite family).exists_maximal
      ⟨G, le_rfl, fun I => h.1 I (subset_univ _), fun _ _ _ _ e => e⟩
    obtain ⟨le, free, keep⟩ := hH.prop
    refine ⟨H, ⟨fun I _ => free I, fun I hi hc => h.2 I hi (hc.mono (compl_le_compl le))⟩,
      fun a b ha hb => ⟨fun e => le e, keep a b ha hb⟩, ?_⟩
    intro x hx y hy hn
    have ne : x ≠ y := fun e => disjoint_left.mp d hx (e.symm ▸ hy)
    have blocked : ¬ (H ⊔ SimpleGraph.edge x y).CliqueFree 4 := by
      intro hc
      refine hH.not_prop_of_gt (H.lt_sup_edge _ _ ne hn)
        ⟨le.trans le_sup_left, hc, ?_⟩
      intro a b ha hb e
      rcases (SimpleGraph.sup_adj ..).mp e with g | g
      · exact keep a b ha hb g
      rcases ((SimpleGraph.edge_adj ..).mp g).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ha.elim (fun f => f hx) (fun f => f hy)).elim
      · exact (hb.elim (fun f => f hx) (fun f => f hy)).elim
    obtain ⟨T, ht⟩ := _root_.not_forall_not.mp blocked
    have tx := free.mem_of_sup_edge_isNClique ht
    have ht' : (H ⊔ SimpleGraph.edge y x).IsNClique 4 T := SimpleGraph.edge_comm x y ▸ ht
    have ty := free.mem_of_sup_edge_isNClique ht'
    have tx' : H.IsNClique 3 (T.erase x) := ht.erase_of_sup_edge_of_mem tx
    have ty' : H.IsNClique 3 (T.erase y) := ht'.erase_of_sup_edge_of_mem ty
    let R := (T.erase x).erase y
    have hr : H.IsNClique 2 R := tx'.erase_of_mem (mem_erase_of_ne_of_mem ne.symm ty)
    have common (z : Fin 36) (hz : z ∈ R) : H.Adj x z ∧ H.Adj y z := by
      obtain ⟨hzy, hzx⟩ := mem_erase.mp hz
      obtain ⟨hne, hzt⟩ := mem_erase.mp hzx
      exact ⟨ty'.isClique (mem_erase_of_ne_of_mem ne tx) (mem_erase_of_ne_of_mem hzy hzt) hne.symm,
        tx'.isClique (mem_erase_of_ne_of_mem ne.symm ty) hzx hzy.symm⟩
    obtain ⟨z, w, hzw, he⟩ := card_eq_two.mp hr.card_eq
    have hz : z ∈ R := by rw [he]; simp
    have hw : w ∈ R := by rw [he]; simp
    exact ⟨z, w, (common z hz).1, (common z hz).2, (common w hw).1, (common w hw).2,
      hr.isClique hz hw hzw⟩
  intro ha15 ha16 ha17 F hc hi v hd
  let A := near F univ v
  let B := far F univ v
  have ab : Disjoint A B := disjoint_left.mpr fun _ hx hy =>
    (mem_far.mp hy).2.2 (mem_near.mp hx).2
  have na : F.neighborSet v = A := by ext x; simp [A, mem_near]
  have sa : {x | F.Adj v x} = (A : Set (Fin 36)) := na
  have sb : {x | x ≠ v ∧ ¬ F.Adj v x} = (B : Set (Fin 36)) := by ext x; simp [B, mem_far]
  rw [na, Set.ncard_coe_finset] at hd ⊢
  rw [sa, sb]
  by_contra! bad
  have goodF : Good F 4 6 univ := ⟨fun I _ => hc I, fun I _ => hi I⟩
  obtain ⟨G, good, keep, sat⟩ := saturate goodF ab
  have root (x : Fin 36) : F.Adj v x ↔ G.Adj v x :=
    keep v x (Or.inl (by simp [A, mem_near])) (Or.inr (by simp [B, mem_far]))
  have ag : A = near G univ v := by ext x; simp [A, mem_near, root]
  have bg : B = far G univ v := by ext x; simp [B, mem_far, root]
  have fixed (D : Finset (Fin 36)) (h : D = A ∨ D = B) :
      (F.induce (D : Set (Fin 36))).edgeSet.ncard = (G.induce (D : Set (Fin 36))).edgeSet.ncard := by
    have e : arcs F D D = arcs G D D := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => if_congr (keep x y ?_ ?_) rfl rfl
      all_goals
        rcases h with rfl | rfl
        · exact Or.inr (disjoint_left.mp ab (by assumption))
        · exact Or.inl (disjoint_left.mp ab.symm (by assumption))
    have l := two_mul_ncard F (D : Set (Fin 36)) D fun x => by simp
    have r := two_mul_ncard G (D : Set (Fin 36)) D fun x => by simp
    omega
  rw [fixed A (Or.inl rfl), fixed B (Or.inr rfl)] at bad
  have ga : Good G 3 6 A := by rw [ag]; exact good_swap (good_near good (mem_univ v))
  have gb : Good G 4 5 B := by rw [bg]; exact good_far good (mem_univ v)
  have sizes : #B + #A = 35 := by
    obtain ⟨f, n⟩ := card_split F (mem_univ v)
    rw [card_univ, Fintype.card_fin] at f n
    unfold A B
    omega
  have kfree : G.CliqueFree 4 := fun I => good.1 I (subset_univ _)
  have away (x : Fin 36) (hx : x ∈ B) (z : Fin 36) (e : G.Adj x z) : z ∈ A ∪ B := by
    have ne : z ≠ v := by
      rintro rfl
      exact (mem_far.mp hx).2.2 ((root _).mpr e.symm)
    by_cases h : F.Adj v z <;> simp [A, B, mem_far, mem_near, h, ne]
  obtain ⟨low, high, lower, ⟨P, hp, cp, pivot⟩, ⟨Q, hq, cq, q, hqQ, qlow⟩⟩ :=
    blocks G A B ga.1 ga.2 gb.1 gb.2 hd.1 hd.2 sizes bad
  let X := A \ P
  let Y := B \ Q
  let U := X ∪ Y
  let M := near G U
  have px := cp.card_eq
  have qy := cq.card_eq
  have nx : #X = #A - 5 := by rw [show X = A \ P from rfl, card_sdiff_of_subset hp, px]
  have ny : #Y = #B - 4 := by rw [show Y = B \ Q from rfl, card_sdiff_of_subset hq, qy]
  have xa : X ⊆ A := sdiff_subset
  have yb : Y ⊆ B := sdiff_subset
  have pq := ab.mono hp hq
  have xy := ab.mono xa yb
  have sep : Disjoint U (P ∪ Q) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨sdiff_disjoint, ab.mono xa hq⟩,
      disjoint_union_right.mpr ⟨ab.symm.mono yb hp, sdiff_disjoint⟩⟩
  let a := (G.induce (X : Set (Fin 36))).edgeSet.ncard + ∑ p ∈ P, #(M p ∩ X)
  let b := (G.induce (Y : Set (Fin 36))).edgeSet.ncard + ∑ r ∈ Q, #(M r ∩ Y)
  have ea : (G.induce (A : Set (Fin 36))).edgeSet.ncard = a := by
    have t := two_mul_ncard G (A : Set (Fin 36)) A fun x => by simp
    rw [split_edges (U := U) hp cp.isClique subset_union_left] at t
    unfold a M X
    omega
  have eb : (G.induce (B : Set (Fin 36))).edgeSet.ncard = b := by
    have t := two_mul_ncard G (B : Set (Fin 36)) B fun x => by simp
    rw [split_edges (U := U) hq cq.isClique subset_union_right] at t
    unfold b M Y
    omega
  rw [ea] at low high pivot
  rw [eb] at lower
  rw [ea, eb] at bad
  have pqlo : #(M q ∩ Y) + #A ≤ 23 := by
    have sub : M q ∩ Y ⊆ B.filter (G.Adj q) := by
      intro y hy
      exact mem_filter.mpr ⟨yb (mem_inter.mp hy).2, (mem_near.mp (mem_inter.mp hy).1).2⟩
    exact (Nat.add_le_add_right (card_le_card sub) _).trans qlow
  have star : a ≤ 2 * #A ∨ ∃ x ∈ X, (∀ y ∈ X, ¬ G.Adj x y) ∧ ∀ p ∈ P, x ∈ M p := by
    refine pivot.imp_right ?_
    rintro ⟨x, hx, eq⟩
    have ax : x ∈ X := mem_sdiff.mpr ⟨hx, fun h => G.irrefl (mem_filter.mp (eq.symm ▸ h)).2⟩
    refine ⟨x, ax, fun y hy e => (mem_sdiff.mp hy).2 (eq ▸ mem_filter.mpr ⟨xa hy, e⟩), ?_⟩
    intro p hp'
    exact mem_near.mpr ⟨mem_union_left _ ax, (mem_filter.mp (eq.symm ▸ hp')).2.symm⟩
  have core : ∀ I ⊆ U, ¬ G.IsNClique 4 I := fun I _ => kfree I
  have link : ∀ I ⊆ X, ¬ G.IsNClique 3 I := fun I hs => ga.1 I (hs.trans xa)
  have rows : ∀ r ∈ P ∪ Q, M r ⊆ U ∧ ∀ I ⊆ M r, ¬ G.IsNClique 3 I := by
    intro r _
    refine ⟨fun _ hy => (mem_near.mp hy).1, fun I hs hI => ?_⟩
    exact kfree _ (hI.insert fun y hy => (mem_near.mp (hs hy)).2)
  have columns : ∀ p ∈ P, Gᶜ.IsClique ↑(M p ∩ X) ∧ #(M p ∩ X) ≤ 5 := by
    intro p h
    have sub : M p ∩ X ⊆ near G A p := fun _ hx =>
      mem_near.mpr ⟨xa (mem_inter.mp hx).2, (mem_near.mp (mem_inter.mp hx).1).2⟩
    refine ⟨?_, (card_le_card sub).trans (Nat.le_of_lt_succ (deg_lt ga (hp h)))⟩
    intro x hx y hy ne
    have xx := mem_near.mp (sub hx)
    have yy := mem_near.mp (sub hy)
    exact (G.compl_adj x y).mpr ⟨ne, fun e => ga.1 _ (triple_subset (hp h) xx.1 yy.1)
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨xx.2, yy.2, e⟩)⟩
  obtain ⟨coverY, cover⟩ := weighted good gb cp.isClique cq.isClique pq sep yb hq
    (subset_univ _) (subset_univ _) (subset_univ _)
  -- The common-neighbour test reconstructs all twenty entries between P and Q.
  let blocked := fun p q => ∃ x ∈ M p ∩ M q, ∃ y ∈ M p ∩ M q, G.Adj x y
  let E := fun x y => if x ∈ U then (if y ∈ U then G.Adj x y else x ∈ M y)
    else if y ∈ U then y ∈ M x
    else ((x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) ∧ ¬ blocked x y
  have xu : X ∪ P = A := sdiff_union_of_subset hp
  have yu : Y ∪ Q = B := sdiff_union_of_subset hq
  have all (x : Fin 36) (hx : x ∈ A ∪ B) (out : x ∉ U) : x ∈ P ∨ x ∈ Q := by
    rw [← xu, ← yu, mem_union, mem_union, mem_union] at hx
    exact hx.elim (fun r => Or.inl (r.resolve_left fun e => out (mem_union_left _ e)))
      (fun r => Or.inr (r.resolve_left fun e => out (mem_union_right _ e)))
  have clean (p : Fin 36) (hpp : p ∈ P) (r : Fin 36) (hrr : r ∈ Q) (z : Fin 36)
      (ep : G.Adj p z) (er : G.Adj r z) : z ∈ U := by
    by_contra hz
    rcases all z (away r (hq hrr) z er) hz with l | l
    · exact ((G.compl_adj p z).mp (cp.isClique hpp l ep.ne)).2 ep
    · exact ((G.compl_adj r z).mp (cq.isClique hrr l er.ne)).2 er
  have force (p : Fin 36) (hpp : p ∈ P) (r : Fin 36) (hrr : r ∈ Q)
      (e : ¬ G.Adj p r) : blocked p r := by
    obtain ⟨z, w, ez, fz, ew, fw, zw⟩ := sat p (hp hpp) r (hq hrr) e
    have hz := clean p hpp r hrr z ez fz
    have hw := clean p hpp r hrr w ew fw
    exact ⟨z, mem_inter.mpr ⟨mem_near.mpr ⟨hz, ez⟩, mem_near.mpr ⟨hz, fz⟩⟩,
      w, mem_inter.mpr ⟨mem_near.mpr ⟨hw, ew⟩, mem_near.mpr ⟨hw, fw⟩⟩, zw⟩
  have decode (x : Fin 36) (hx : x ∈ A ∪ B) (y : Fin 36) (hy : y ∈ A ∪ B) :
      E x y ↔ G.Adj x y := by
    by_cases u : x ∈ U
    · by_cases t : y ∈ U
      · simp [E, u, t]
      · simp [E, u, t, M, mem_near, G.adj_comm y x]
    by_cases t : y ∈ U
    · simp [E, u, t, M, mem_near]
    simp only [E, u, t, if_false]
    constructor
    · rintro ⟨hxy, ok⟩
      rcases hxy with ⟨l, r⟩ | ⟨l, r⟩
      · exact by_contra (fun e => ok (force x l y r e))
      · refine (G.adj_comm x y).mpr (by_contra fun e => ok ?_)
        have b := force y r x l e
        unfold blocked at b ⊢
        rwa [inter_comm (M x) (M y)]
    · intro e
      refine ⟨?_, ?_⟩
      · rcases all x hx u with l | l <;> rcases all y hy t with r | r
        · exact (((G.compl_adj x y).mp (cp.isClique l r e.ne)).2 e).elim
        · exact Or.inl ⟨l, r⟩
        · exact Or.inr ⟨l, r⟩
        · exact (((G.compl_adj x y).mp (cq.isClique l r e.ne)).2 e).elim
      · rintro ⟨z, hz, w, hw, edge⟩
        obtain ⟨a₁, a₂⟩ := mem_inter.mp hz
        obtain ⟨b₁, b₂⟩ := mem_inter.mp hw
        exact safe_edge good (mem_univ x) (mem_univ y) (mem_univ z) (mem_univ w) e
          (mem_near.mp a₁).2 (mem_near.mp a₂).2 (mem_near.mp b₁).2 (mem_near.mp b₂).2 edge
  have maximal : ∀ x ∈ X ∪ P, ∀ y ∈ Y ∪ Q, ¬ E x y →
      ∃ z ∈ (X ∪ P) ∪ (Y ∪ Q), ∃ w ∈ (X ∪ P) ∪ (Y ∪ Q), E x z ∧ E y z ∧ E x w ∧ E y w ∧ E z w := by
    rw [xu, yu]
    intro x hx y hy no
    have l := mem_union_left B hx
    have r := mem_union_right A hy
    obtain ⟨z, w, ez, fz, ew, fw, zw⟩ := sat x hx y hy (fun e => no ((decode x l y r).mpr e))
    have hz := away y hy z fz
    have hw := away y hy w fw
    exact ⟨z, hz, w, hw, (decode x l z hz).mpr ez, (decode y r z hz).mpr fz, (decode x l w hw).mpr ew,
      (decode y r w hw).mpr fw, (decode z hz w hw).mpr zw⟩
  rcases (show #A = 15 ∨ #A = 16 ∨ #A = 17 by omega) with d | d | d
  · rw [d] at bad star low lower
    norm_num at bad star low lower
    exact ha15 G X Y P Q M (by omega) (by omega) px qy xy pq sep low (by omega) lower
      (by omega) ⟨q, hqQ, by omega⟩ star core link rows columns coverY cover maximal
  · rw [d] at bad star low lower
    norm_num at bad star low lower
    exact ha16 G X Y P Q M (by omega) (by omega) px qy xy pq sep low (by omega) lower
      (by omega) ⟨q, hqQ, by omega⟩ star core link rows columns coverY cover maximal
  · rw [d] at bad star low lower
    norm_num at bad star low lower
    exact ha17 G X Y P Q M (by omega) (by omega) px qy xy pq sep low (by omega) lower
      (by omega) ⟨q, hqQ, by omega⟩ star core link rows columns coverY cover maximal

end

end OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1_H3_R1
