import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R2

-- Reduction chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.H1.R1 of step chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.H1
-- Credit: @0thomas

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R2_H1_R1

/-!
For a deficient vertex u with only deficient neighbors, use the rerouting
test in the parent reduction. In each column t count the gains from u and
from an adjacent v, for every dart. At distances strictly less than
d(u,t)-1 the valence is four. Each vertex of positive distance has a
predecessor, contributing an additional unit. Combine this with five
times the column sum, then bound the closed balls that occur. Two
further rows contribute savings to dart endpoints outside ball five.

On the loss side, the distance estimates at u exclude an initial and a
final portion of each shortest walk. Keep only the middle edges.
This improves the total gain budget by adding the positive differences
d(s,t) - d(u,s) for s distinct from u. Count these with distance balls.

The fourth ball of a quartic graph contains at most 161 vertices. Using
the order instead gives a second estimate. The two comparison problems
below use the two bounds over overlapping ranges of usefulness, with
orders through 180 assigned to the first to balance the checks. They
are independent finite graph constructions and can be verified separately.
The two unbounded cases concern a leaf and a triangle respectively.

The double-counting identities and degree bounds marked below come from
the parent reduction. The orientation argument there is used for every
row before specializing to the rows used here.
-/

open Finset SimpleGraph Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {u v t : Fin n}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/997466b554aee0637d4848ce6c41a5da3d4879ee/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean#L177-L189 (via LTS Wiki)
private lemma twice_wiener (G : SimpleGraph (Fin n)) :
    2 * wiener G = ∑ s, ∑ t, G.dist s t := by
  let f (s t : Fin n) := if s < t then G.dist s t else 0
  have hp (s t) : G.dist s t = f s t + f t s := by
    rcases lt_trichotomy s t with h | h | h
    · simp [f, h, h.not_gt]
    · simp [f, h]
    · simp [f, h, h.not_gt, SimpleGraph.dist_comm (G := G) (u := s) (v := t)]
  have hs : (∑ s, ∑ t, G.dist s t) = 2 * ∑ s, ∑ t, f s t := by
    simp_rw [hp, sum_add_distrib]
    rw [sum_comm (f := fun s t => f t s), two_mul]
  unfold wiener
  rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/997466b554aee0637d4848ce6c41a5da3d4879ee/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean#L518-L588 (via LTS Wiki)
private lemma dart_reverse (G : SimpleGraph (Fin n)) (f : G.Dart → ℕ) :
    (∑ d : G.Dart, f d.symm) = ∑ d, f d :=
  Equiv.sum_comp (Dart.symm_involutive.toPerm : G.Dart ≃ G.Dart) f

/-- For each vertex other than t take both orientations of an edge one step
closer to t. No edge can be used for two different vertices. -/
private lemma predecessor_sum (hc : G.Connected) (t : Fin n) (p : ℕ → ℕ) :
    2 * (∑ x ∈ univ.erase t, p (G.dist x t)) ≤
      ∑ d : G.Dart, p (1 + min (G.dist d.fst t) (G.dist d.snd t)) := by
  let q := fun d : G.Dart => if G.dist d.fst t = 1 + G.dist d.snd t then p (G.dist d.fst t) else 0
  have step (x : Fin n) (hx : x ∈ univ.erase t) :
      p (G.dist x t) ≤ ∑ d : G.Dart with d.fst = x, q d := by
    obtain ⟨r, hr⟩ := hc.exists_walk_length_eq_dist x t
    cases r with
    | nil => exact (notMem_erase _ _ hx).elim
    | @cons _ y _ he r =>
      let d : G.Dart := ⟨(x, y), he⟩
      have hy : G.dist x t = 1 + G.dist y t := by
        have ht := hc.dist_triangle (u := x) (v := y) (w := t)
        rw [dist_eq_one_iff_adj.mpr he] at ht
        rw [Walk.length_cons] at hr
        have := dist_le r
        omega
      have hq : q d = p (G.dist x t) := if_pos hy
      exact hq.ge.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ d, rfl⟩))
  have hsum : (∑ x ∈ univ.erase t, p (G.dist x t)) ≤ ∑ d, q d := by
    refine (sum_le_sum step).trans ?_
    rw [← sum_fiberwise (univ : Finset G.Dart) (fun d : G.Dart => d.fst) q]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  refine (Nat.mul_le_mul_left 2 hsum).trans ?_
  rw [two_mul]
  have hrev := dart_reverse G q
  nth_rw 2 [← hrev]
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  change (if G.dist d.fst t = 1 + G.dist d.snd t then p (G.dist d.fst t) else 0) +
    (if G.dist d.snd t = 1 + G.dist d.fst t then p (G.dist d.snd t) else 0) ≤ _
  split
  · next h =>
    rw [if_neg (by omega), add_zero, min_eq_right (by omega), h]
  · rw [zero_add]
    split
    · next h => rw [min_eq_left (by omega), h]
    · exact Nat.zero_le _

private lemma gain_orientation {a b c d m : ℕ} (h₁ : m ≤ a + b) (h₂ : m ≤ c + d) :
    m - (a + d) + (m - (b + c)) ≤ m - (min a c + min b d) := by
  omega

private lemma both_gains (hc : G.Connected) (u : Fin n) (d : G.Dart) :
    let r := fun z => 1 + min (G.dist d.fst z) (G.dist d.snd z)
    let f := fun z => min (G.dist u z) (r z)
    2 * (∑ s, ∑ t, (G.dist s t - (G.dist u s + r t))) ≤
      ∑ s, ∑ t, (G.dist s t - (f s + f t)) := by
  intro r f
  have hp (z) : G.dist d.fst z ≤ r z := by
    have hd := hc.dist_triangle (u := d.fst) (v := d.snd) (w := z)
    rw [dist_eq_one_iff_adj.mpr d.adj] at hd
    dsimp only [r]
    omega
  have via (z s t) : G.dist s t ≤ G.dist z s + G.dist z t := by
    rw [SimpleGraph.dist_comm (G := G) (u := z) (v := s)]
    exact hc.dist_triangle
  have hst (s t) : G.dist s t - (G.dist u s + r t) + (G.dist t s - (G.dist u t + r s)) ≤
      G.dist s t - (f s + f t) := by
    rw [SimpleGraph.dist_comm (G := G) (u := t) (v := s)]
    exact gain_orientation (via u s t) ((via d.fst s t).trans (Nat.add_le_add (hp s) (hp t)))
  have h := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => hst s t
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun s t => G.dist t s - (G.dist u t + r s)), ← two_mul] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/997466b554aee0637d4848ce6c41a5da3d4879ee/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean#L607-L671 (via LTS Wiki)
variable {b : Fin n → ℕ → ℕ}

private lemma first_ball (hc : G.Connected) (s : Fin n) :
    (univ.filter fun t => G.dist t s ≤ 1) = insert s (G.neighborFinset s) := by
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset]
  rw [← hc.dist_eq_zero_iff, SimpleGraph.adj_comm (u := s), ← dist_eq_one_iff_adj]
  omega

private lemma first_size (hc : G.Connected)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    b t 1 = G.degree t + 1 := by
  rw [hb, ← sum_filter, ← card_eq_sum_ones, first_ball hc t, card_insert_of_notMem]
  · rw [card_neighborFinset_eq_degree]
  · simp

/-- Count two orientations of every predecessor edge. Edges internal to
the ball at radius r are counted in both radii. -/
private lemma ball_growth (hc : Chemical G)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) (r : ℕ) :
    b t (r + 1) + (∑ x with G.dist x t ≤ r, (4 - G.degree x)) ≤
      3 * b t r + 2 := by
  let p := fun m : ℕ => (if m ≤ r then 1 else 0) + (if m ≤ r + 1 then 1 else 0)
  let q := fun d : G.Dart => if G.dist d.fst t ≤ r then 1 else 0
  have he (d : G.Dart) : p (1 + min (G.dist d.fst t) (G.dist d.snd t)) ≤ q d + q d.symm := by
    have hxy := hc.1.dist_triangle (u := d.fst) (v := d.snd) (w := t)
    have hyx := hc.1.dist_triangle (u := d.snd) (v := d.fst) (w := t)
    rw [dist_eq_one_iff_adj.mpr d.adj] at hxy
    rw [dist_eq_one_iff_adj.mpr d.adj.symm] at hyx
    change _ ≤ (if G.dist d.fst t ≤ r then 1 else 0) + (if G.dist d.snd t ≤ r then 1 else 0)
    dsimp only [p]
    split_ifs <;> omega
  have hsum := (predecessor_sum hc.1 t p).trans (sum_le_sum fun d _ => he d)
  rw [sum_add_distrib (s := (univ : Finset G.Dart)), dart_reverse G q] at hsum
  have hvol : (∑ x ∈ univ.erase t, p (G.dist x t)) + 2 = b t r + b t (r + 1) := by
    have h := sum_erase_add univ (fun x => p (G.dist x t)) (mem_univ t)
    rw [hb, hb]
    simpa [p, sum_add_distrib] using h
  have hdeg : (∑ d, q d) + (∑ x with G.dist x t ≤ r, (4 - G.degree x)) = 4 * b t r := by
    rw [← sum_fiberwise (univ : Finset G.Dart) (fun d : G.Dart => d.fst) q, sum_filter,
        hb, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hx : (∑ d : G.Dart with d.fst = x, q d) =
        (if G.dist x t ≤ r then G.degree x else 0) := by
      calc
        _ = ∑ d : G.Dart with d.fst = x, (if G.dist x t ≤ r then 1 else 0) := by
          refine sum_congr rfl fun d hd => ?_
          dsimp only [q]
          rw [(mem_filter.mp hd).2]
        _ = _ := by split <;> simp [G.dart_fst_fiber_card_eq_degree]
    rw [hx]
    split
    · simpa using Nat.add_sub_of_le (hc.2 x)
    · simp
  omega

private lemma ball_caps (hc : Chemical G)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    b t 2 ≤ 17 ∧ b t 3 ≤ 3 * b t 2 + 2 := by
  have h1 := ball_growth hc hb t 1
  have h2 := ball_growth hc hb t 2
  rw [first_size hc.1 hb, one_add_one_eq_two] at h1
  rw [show 2 + 1 = (3 : ℕ) by rfl] at h2
  have := hc.2 t
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/997466b554aee0637d4848ce6c41a5da3d4879ee/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean#L1131-L1180 (via LTS Wiki)
private lemma closed_pair (hc : G.Connected) (hu : G.degree u = 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (hall : ∀ v, G.Adj u v → G.degree v < 4) : b u 2 ≤ 5 := by
  let N := G.neighborFinset u
  let A := insert u N
  let ext := fun x => G.neighborFinset x \ A
  have hn : #N = 2 := (card_neighborFinset_eq_degree ..).trans hu
  have ha : #A = 3 := by
    rw [show A = insert u N from rfl, card_insert_of_notMem (by simp [N]), hn]
  have hdef (y) (hy : y ∈ A) : G.degree y < 4 := by
    rcases mem_insert.mp hy with rfl | h
    · omega
    · exact hall _ ((G.mem_neighborFinset _ _).mp h)
  have small (x) (hx : x ∈ N) : #(ext x) ≤ 1 := by
    have hxa : x ∈ A := mem_insert_of_mem hx
    have hs : A.erase x ⊆ G.neighborFinset x := by
      intro y hy
      obtain ⟨hyx, hya⟩ := mem_erase.mp hy
      exact (G.mem_neighborFinset _ _).mpr (hcl x y (hdef x hxa) (hdef y hya) (Ne.symm hyx))
    have hle : ext x ⊆ G.neighborFinset x \ A.erase x := by
      intro y hy
      obtain ⟨h, he⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨h, fun h' => he (mem_of_mem_erase h')⟩
    refine (card_le_card hle).trans ?_
    rw [card_sdiff_of_subset hs, card_erase_of_mem hxa, ha, card_neighborFinset_eq_degree]
    have := hdef x hxa
    omega
  have cover : (univ.filter fun x => G.dist x u ≤ 2) ⊆ A ∪ N.biUnion ext := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact mem_union.mpr (.inl hxa)
    have h2 : G.dist x u = 2 := by
      have h := (mem_filter.mp hx).2
      have h' : ¬ G.dist x u ≤ 1 := fun he =>
        hxa (by rw [show A = insert u (G.neighborFinset u) from rfl, ← first_ball hc u]; exact mem_filter.mpr ⟨mem_univ x, he⟩)
      omega
    have he : G.edist x u = 2 := by
      rw [← (hc x u).coe_dist_eq_edist, h2]
      norm_num
    obtain ⟨y, hy⟩ := (edist_eq_two_iff.mp he).2.2
    obtain ⟨hxy, huy⟩ := G.mem_commonNeighbors.mp hy
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨y, (G.mem_neighborFinset _ _).mpr huy,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm, hxa⟩⟩))
  rw [hb, ← sum_filter, ← card_eq_sum_ones]
  have h1 := (card_le_card cover).trans (card_union_le _ _)
  have h2 := card_biUnion_le.trans (sum_le_sum small)
  rw [sum_const, hn, smul_eq_mul] at h2
  omega

/-- If every counted edge is at least a and b from the ends, only the
middle part of the walk can contribute. Count each edge at most twice
even when the walk is not simple. -/
private lemma middle_darts (hc : G.Connected) {s t : Fin n} (p : G.Walk s t)
    (a b : ℕ) (D : Finset G.Dart) (h : ∀ d ∈ D, d.edge ∈ p.edges ∧
      a ≤ min (G.dist d.fst s) (G.dist d.snd s) ∧
      b ≤ min (G.dist d.fst t) (G.dist d.snd t)) :
    #D ≤ 2 * (p.length - (a+b)) := by
  induction p generalizing a D with
  | nil =>
    have hempty : D = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      simpa using (h d hd).1
    simp [hempty]
  | @cons s y t e p ih =>
    let head := fun d : G.Dart => d.edge = s(s,y)
    have rest : #({d ∈ D | ¬head d}) ≤ 2 * (p.length - (a-1+b)) := by
      refine ih (a-1) _ ?_
      intro d hd
      obtain ⟨hd,hn⟩ := mem_filter.mp hd
      obtain ⟨hm,hs,ht⟩ := h d hd
      rw [Walk.edges_cons, List.mem_cons] at hm
      refine ⟨hm.resolve_left hn, ?_, ht⟩
      have h₁ := hc.dist_triangle (u := d.fst) (v := y) (w := s)
      have h₂ := hc.dist_triangle (u := d.snd) (v := y) (w := s)
      rw [dist_eq_one_iff_adj.mpr e.symm] at h₁ h₂
      omega
    rw [← card_filter_add_card_filter_not head, Walk.length_cons]
    by_cases non : (D.filter head).Nonempty
    · have hsize : #(D.filter head) ≤ 2 := by
        have hsub : D.filter head ⊆ univ.filter (fun d : G.Dart => d.edge = s(s,y)) :=
          fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩
        exact (card_le_card hsub).trans (G.dart_edge_fiber_card _ ((G.mem_edgeSet).mpr e)).le
      obtain ⟨d,hd⟩ := non
      obtain ⟨hmem,hs,ht⟩ := h d (mem_filter.mp hd).1
      have he : s(d.fst, d.snd) = s(s,y) := (mem_filter.mp hd).2
      have hzero : a = 0 ∧ b ≤ p.length := by
        have hp := dist_le p
        rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
          rw [h₁, h₂] at hs ht <;> rw [SimpleGraph.dist_self] at hs <;> omega
      omega
    · rw [not_nonempty_iff_eq_empty.mp non, card_empty]
      omega

/-- Charging the mandatory edges of a geodesic. An edge near s cannot
raise the distance when the path via u already reaches t in time. The
analogous restriction holds at the other end. -/
private lemma middle_loss (hc : G.Connected) (u s t : Fin n) :
    (∑ d : G.Dart, if
      (¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t) ∧
        G.dist s t <
          min (G.dist u s) (1 + min (G.dist d.fst s) (G.dist d.snd s)) +
          min (G.dist u t) (1 + min (G.dist d.fst t) (G.dist d.snd t))
      then 1 else 0) +
      2 * (G.dist s t - G.dist u s) + 2 * (G.dist t s - G.dist u t) ≤
      2 * G.dist s t := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist s t
  rw [← sum_filter, ← card_eq_sum_ones, SimpleGraph.dist_comm (G := G) (u := t) (v := s)]
  let D := univ.filter fun d : G.Dart =>
    (¬ ∃ q : (G.deleteEdges {d.edge}).Walk s t, q.length = G.dist s t) ∧
      G.dist s t <
        min (G.dist u s) (1 + min (G.dist d.fst s) (G.dist d.snd s)) +
        min (G.dist u t) (1 + min (G.dist d.fst t) (G.dist d.snd t))
  have hm : #D ≤ 2 * (p.length - ((G.dist s t - G.dist u t) + (G.dist s t - G.dist u s))) := by
    refine middle_darts hc p _ _ D ?_
    intro d hd
    obtain ⟨hdel,hl⟩ := (mem_filter.mp hd).2
    refine ⟨?_, by omega, by omega⟩
    by_contra hn
    exact hdel ⟨p.toDeleteEdge d.edge hn, (p.length_transfer _).trans hp⟩
  have ht := hc.dist_triangle (u := s) (v := u) (w := t)
  rw [SimpleGraph.dist_comm (G := G) (u := s) (v := u)] at ht
  change #D + _ + _ ≤ _
  omega

/-- The extra contribution beyond the row at u is the sum of positive
differences d(s,t) - d(u,s) over s distinct from u. -/
private lemma sharpened_total (hc : G.Connected) (u : Fin n)
    (hstep : ∀ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      (∑ s, ∑ t, (G.dist s t - (f s + f t))) ≤
        ∑ s, ∑ t, if (¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t) ∧
          G.dist s t < f s + f t then 1 else 0) :
    (∑ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      ∑ s, ∑ t, (G.dist s t - (f s + f t))) + 4 * (∑ t, G.dist u t) +
      4 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) ≤ 4 * wiener G := by
  have hs := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => middle_loss hc u s t
  simp only [sum_add_distrib, ← mul_sum] at hs
  rw [sum_comm (f := fun s t => G.dist t s - G.dist u t), ← twice_wiener] at hs
  have hh := sum_le_sum (s := univ) fun d _ => hstep d
  dsimp only at hh ⊢
  have he := sum_erase_add (univ : Finset (Fin n))
    (fun s => ∑ t, (G.dist s t - G.dist u s)) (mem_univ u)
  simp only [SimpleGraph.dist_self, Nat.sub_zero] at he
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset G.Dart))] at hs
  omega

/-- Count four terms in the positive-part distance sum, by the
intermediate integer r with d(u,s) ≤ r < d(s,t). -/
private lemma shell_savings (hc : Chemical G) (u : Fin n)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) :
    (b u 1 - 1) * (n - 5) + (b u 2 - 1) * (n - 17) +
      (b u 3 - 1) * (n - 53) + (b u 4 - 1) * (n - 161) ≤
      ∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s) := by
  let q := fun s t (r : ℕ) => if G.dist u s ≤ r then if r < G.dist s t then 1 else 0 else 0
  have term (s t) : q s t 1 + q s t 2 + q s t 3 + q s t 4 ≤ G.dist s t - G.dist u s := by
    dsimp only [q]
    split_ifs <;> omega
  have bound (s : Fin n) (r m : ℕ) (h : b s r ≤ m) :
      (if G.dist u s ≤ r then 1 else 0) * (n - m) ≤ ∑ t, q s t r := by
    by_cases hd : G.dist u s ≤ r
    · simp only [q, if_pos hd, one_mul]
      have hsum : b s r + (∑ t, if r < G.dist s t then 1 else 0) = n := by
        rw [hb, ← sum_add_distrib]
        have e (t : Fin n) : (if G.dist t s ≤ r then 1 else 0) +
            (if r < G.dist s t then 1 else 0) = (1 : ℕ) := by
          rw [SimpleGraph.dist_comm (G := G) (u := t) (v := s)]
          split_ifs <;> omega
        simp [e]
      omega
    · simp [hd]
  have entry (s : Fin n) :
      (if G.dist u s ≤ 1 then 1 else 0) * (n - 5) +
      (if G.dist u s ≤ 2 then 1 else 0) * (n - 17) +
      (if G.dist u s ≤ 3 then 1 else 0) * (n - 53) +
      (if G.dist u s ≤ 4 then 1 else 0) * (n - 161) ≤ ∑ t, (G.dist s t - G.dist u s) := by
    have hc₁ := first_size hc.1 hb s
    have hd := hc.2 s
    have hc₂ := ball_caps hc hb s
    have hc₄ := ball_growth hc hb s 3
    change b s 4 + _ ≤ 3 * b s 3 + 2 at hc₄
    have h := sum_le_sum (s := univ) fun t _ => term s t
    simp only [sum_add_distrib] at h
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (bound s 1 5 (by omega)) (bound s 2 17 (by omega))) (bound s 3 53 (by omega)))
      (bound s 4 161 (by omega))).trans h
  have e (r : ℕ) : (∑ s ∈ univ.erase u, if G.dist u s ≤ r then 1 else 0) = b u r - 1 := by
    have h := sum_erase_add univ (fun s => if G.dist s u ≤ r then 1 else 0) (mem_univ u)
    simp only [SimpleGraph.dist_self, zero_le, if_true] at h
    rw [hb, ← h, Nat.add_sub_cancel]
    exact sum_congr rfl fun s _ => by rw [SimpleGraph.dist_comm]
  have h := sum_le_sum (s := univ.erase u) fun s _ => entry s
  simpa only [sum_add_distrib, ← sum_mul, e] using h

/-- All deficiency lies in the closed neighborhood of u. Subtracting
the four units at each larger radius gives B(r+1)-1 ≤ 3(B(r)-1). -/
private lemma shell_credit (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (h₅ : b u 5 ≤ 83) :
    (n + 589) * b u 5 ≤
      2 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) + 3 * n + 58647 := by
  have grow (r : ℕ) (hr : 1 ≤ r) : b u (r+1) + 2 ≤ 3 * b u r := by
    have localDef : (∑ x with G.dist x u ≤ r, (4 - G.degree x)) = 4 := by
      refine Eq.trans (sum_subset (subset_univ _) ?_) hdef
      intro x _ hx
      have hxu : x ≠ u := by
        rintro rfl
        exact hx (mem_filter.mpr ⟨mem_univ _, by simp⟩)
      have h : ¬ G.degree x < 4 := fun h =>
        hx (mem_filter.mpr ⟨mem_univ _, (dist_eq_one_iff_adj.mpr
          (hcl x u h (by omega) hxu)).le.trans hr⟩)
      omega
    have hg := ball_growth hc hb u r
    rw [localDef] at hg
    omega
  have g₁ := grow 1 (by decide)
  have g₂ := grow 2 (by decide)
  have g₃ := grow 3 (by decide)
  have g₄ := grow 4 (by decide)
  norm_num at g₁ g₂ g₃ g₄
  have piece (p x c : ℕ) (h : b u 5 ≤ p * x + 1) :
      n * b u 5 ≤ p * (x * (n - c)) + (n - c) + c * b u 5 := by
    have hf := Nat.mul_le_mul_right (n - c) h
    rw [add_mul, one_mul, mul_assoc, mul_comm (b u 5)] at hf
    have hupp := Nat.mul_le_mul_right (b u 5) (show n ≤ n - c + c by omega)
    rw [add_mul] at hupp
    omega
  have s₁ := piece 81 (b u 1 - 1) 5 (by omega)
  have s₂ := piece 27 (b u 2 - 1) 17 (by omega)
  have s₃ := piece 9 (b u 3 - 1) 53 (by omega)
  have s₄ := piece 3 (b u 4 - 1) 161 (by omega)
  have hs := shell_savings hc u hb
  have hmul := Nat.mul_le_mul_left n h₅
  rw [add_mul]
  omega

/-- For vertices nearer than k-1, all four outgoing darts contribute the
truncated difference. At every vertex other than the target within distance
k-1, one dart towards t contributes a further unit. -/
private lemma spoke_count (hc : G.Connected) (t : Fin n) (k : ℕ)
    (h : ∀ x, G.dist x t + 1 < k → G.degree x = 4) :
    (∑ x, (4 * (k - (G.dist x t + 1)) + if G.dist x t < k then 1 else 0)) ≤
      (∑ d : G.Dart, (k - (1 + min (G.dist d.fst t) (G.dist d.snd t)))) +
        (if 0 < k then 1 else 0) := by
  let g := fun d : G.Dart => k - (1 + min (G.dist d.fst t) (G.dist d.snd t))
  have one (x : Fin n) :
      4 * (k - (G.dist x t + 1)) + (if G.dist x t < k then 1 else 0) ≤
        (∑ d : G.Dart with d.fst = x, g d) + (if x = t then if 0 < k then 1 else 0 else 0) := by
    let E := univ.filter fun d : G.Dart => d.fst = x
    have low (d : G.Dart) (hd : d ∈ E) : k - (G.dist x t + 1) ≤ g d := by
      have hx : d.fst = x := (mem_filter.mp hd).2
      dsimp only [g]
      rw [hx]
      omega
    have hf : 4 * (k - (G.dist x t + 1)) = ∑ _ ∈ E, (k - (G.dist x t + 1)) := by
      rw [sum_const, smul_eq_mul, show #E = G.degree x from G.dart_fst_fiber_card_eq_degree x]
      by_cases hp : G.dist x t + 1 < k
      · rw [h x hp]
      · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero, mul_zero]
    rw [hf]
    by_cases hxt : x = t
    · have hif : (if G.dist x t < k then 1 else 0) = (if 0 < k then 1 else 0) := by simp [hxt]
      rw [if_pos hxt, hif]
      exact Nat.add_le_add_right (sum_le_sum low) _
    rw [if_neg hxt, add_zero]
    split
    · next hk =>
      refine Nat.succ_le_of_lt (sum_lt_sum low ?_)
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x t
      cases p with
      | nil => exact (hxt rfl).elim
      | @cons _ y _ he q =>
        let d : G.Dart := ⟨(x, y), he⟩
        refine ⟨d, mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩
        change k - (G.dist x t + 1) < k - (1 + min (G.dist x t) (G.dist y t))
        rw [Walk.length_cons] at hp
        have := dist_le q
        omega
    · rw [add_zero]
      exact sum_le_sum low
  have H := sum_le_sum (s := univ) fun x _ => one x
  conv_rhs at H => rw [sum_add_distrib, sum_fiberwise, sum_ite_eq', if_pos (mem_univ t)]
  exact H

private lemma neighbor_three (hu : G.degree u ≤ 2) (he : G.Adj u v)
    (hall : ∀ x, G.Adj u x → G.degree x < 4)
    (hdef : (∑ z, (4 - G.degree z)) = 4) : G.degree v = 3 := by
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun z => 4 - G.degree z)
    (subset_univ (insert u (G.neighborFinset u))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp), hdef] at ht
  have hv := hall v he
  by_contra hn
  have hh : (∑ _ ∈ G.neighborFinset u, 1) < ∑ x ∈ G.neighborFinset u, (4 - G.degree x) := by
    refine sum_lt_sum ?_ ⟨v, (G.mem_neighborFinset u v).mpr he, by omega⟩
    intro x hx
    have := hall x ((G.mem_neighborFinset u x).mp hx)
    omega
  rw [sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree] at hh
  omega

/-- Count u and its neighbor v as before, and use both other neighbors
of v as well. Each gains at least one unit to each dart endpoint lying
outside the fifth ball. -/
private lemma four_rows (hc : G.Connected) (he : G.Adj u v) (hv : G.degree v = 3)
    (d : G.Dart) :
    let r := fun t => 1 + min (G.dist d.fst t) (G.dist d.snd t)
    let f := fun t => min (G.dist u t) (r t)
    let z := fun t => if 5 < G.dist u t then 1 else 0
    2 * (∑ t, ((G.dist u t - r t) + (G.dist u t - 2 - r t))) + 4 * (z d.fst + z d.snd) ≤
      ∑ s, ∑ t, (G.dist s t - (f s + f t)) := by
  intro r f z
  let a := fun s => ∑ t, (G.dist s t - (G.dist u s + r t))
  let X := (G.neighborFinset v).erase u
  have hX : #X = 2 := by
    dsimp only [X]
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr he.symm),
      card_neighborFinset_eq_degree, hv]
  have hsmall (s : Fin n) (hs : s ∈ X) : z d.fst + z d.snd ≤ a s := by
    have hs' := (G.mem_neighborFinset v s).mp (mem_of_mem_erase hs)
    have hds := hc.dist_triangle (u := u) (v := v) (w := s)
    rw [dist_eq_one_iff_adj.mpr he, dist_eq_one_iff_adj.mpr hs'] at hds
    have hi (t : Fin n) (h : r t = 1) : z t ≤ G.dist s t - (G.dist u s + r t) := by
      have ht := hc.dist_triangle (u := u) (v := s) (w := t)
      dsimp only [z]
      split <;> omega
    have hsub := sum_le_sum_of_subset_of_nonneg
      (f := fun t => G.dist s t - (G.dist u s + r t))
      (subset_univ ({d.fst, d.snd} : Finset (Fin n))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair d.adj.ne] at hsub
    exact (Nat.add_le_add (hi d.fst (by simp [r])) (hi d.snd (by simp [r]))).trans hsub
  have ha := sum_le_sum hsmall
  rw [sum_const, smul_eq_mul, hX] at ha
  have hsub : a u + a v + ∑ s ∈ X, a s ≤ ∑ s, a s := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := a)
      (subset_univ (insert u (insert v X))) (fun _ _ _ => Nat.zero_le _)
    rwa [sum_insert (by simp [X, he.ne]), sum_insert (by simp [X]), ← add_assoc] at hh
  have hpair : (∑ t, ((G.dist u t - r t) + (G.dist u t - 2 - r t))) ≤ a u + a v := by
    dsimp only [a]
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have h := hc.dist_triangle (u := u) (v := v) (w := t)
    rw [dist_eq_one_iff_adj.mpr he] at h
    rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr he]
    omega
  have htotal : 2 * (∑ s, a s) ≤ ∑ s, ∑ t, (G.dist s t - (f s + f t)) :=
    both_gains hc u d
  omega

private lemma far_darts (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) :
    let z := fun t => if 5 < G.dist u t then 1 else 0
    (∑ d : G.Dart, (z d.fst + z d.snd)) + 8 * b u 5 = 8 * n := by
  intro z
  let f := fun d : G.Dart => z d.fst
  have one (x : Fin n) : (∑ d : G.Dart with d.fst = x, f d) +
      4 * (if G.dist x u ≤ 5 then 1 else 0) = 4 := by
    have eq : (∑ d : G.Dart with d.fst = x, f d) = G.degree x * z x := by
      calc
        _ = ∑ _d : G.Dart with _d.fst = x, z x := by
          refine sum_congr rfl fun d hd => ?_
          dsimp only [f]
          rw [(mem_filter.mp hd).2]
        _ = _ := by rw [sum_const, smul_eq_mul, G.dart_fst_fiber_card_eq_degree]
    rw [eq, SimpleGraph.dist_comm (G := G) (u := x) (v := u)]
    dsimp only [z]
    by_cases h : 5 < G.dist u x
    · have hne : u ≠ x := by rintro rfl; simp at h
      have hx : G.degree x = 4 := by
        have := hc.2 x
        by_contra h'
        have hh := dist_eq_one_iff_adj.mpr (hcl u x (by omega) (by omega) hne)
        omega
      simp [h, hx, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  have H := sum_congr (s₁ := univ) (s₂ := univ) rfl fun x _ => one x
  rw [sum_add_distrib, sum_fiberwise, ← mul_sum, ← hb, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at H
  change (∑ d, (f d + f d.symm)) + _ = _
  rw [sum_add_distrib, dart_reverse]
  omega

/-- Combine the restriction to the middle of each path, the two full
rows, and the two extra rows evaluated at the endpoints. -/
private lemma enhanced_budget (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (he : G.Adj u v) (hv : G.degree v = 3)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (hm : (∑ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      ∑ s, ∑ t, (G.dist s t - (f s + f t))) + 4 * (∑ t, G.dist u t) +
      4 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) ≤ 4 * wiener G)
    {P : Fin n → ℕ} (hP : ∀ t, P t =
      (∑ d : G.Dart, ((G.dist u t - (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
        (G.dist u t - 2 - (1 + min (G.dist d.fst t) (G.dist d.snd t))))) +
      2 * G.dist u t + 5 * (∑ x, G.dist x t)) :
    (∑ t, P t) + 2 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) +
      16 * n ≤ 12 * wiener G + 16 * b u 5 := by
  have h := sum_le_sum (s := univ) fun d _ => four_rows hc.1 he hv d
  have far := far_darts hc hu hcl hb
  dsimp only at h hm far
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s := (univ : Finset G.Dart))] at h
  simp_rw [hP]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_comm (f := fun t x => G.dist x t), ← twice_wiener]
  omega

/-- Aggregate a pointwise inequality for the weight of the distance j
from t. The positive and negative corrections are closed ball counts. -/
private lemma charge_row (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    {P : Fin n → ℕ} (hP : ∀ t, P t =
      (∑ d : G.Dart, ((G.dist u t - (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
        (G.dist u t - 2 - (1 + min (G.dist d.fst t) (G.dist d.snd t))))) +
      2 * G.dist u t + 5 * (∑ x, G.dist x t)) (t : Fin n)
    (A a₀ a₁ a₂ c₀ c₁ c₂ c₃ c₄ : ℕ) :
    let k := G.dist u t
    (∀ j : ℕ, A + a₀ * (if j ≤ 0 then 1 else 0) + a₁ * (if j ≤ 1 then 1 else 0) +
      a₂ * (if j ≤ 2 then 1 else 0) ≤
      (4 * (k - (j + 1)) + if j < k then 1 else 0) +
      (4 * (k - 2 - (j + 1)) + if j < k - 2 then 1 else 0) + 5 * j +
      c₀ * (if j ≤ 0 then 1 else 0) + c₁ * (if j ≤ 1 then 1 else 0) +
      c₂ * (if j ≤ 2 then 1 else 0) + c₃ * (if j ≤ 3 then 1 else 0) +
      c₄ * (if j ≤ 4 then 1 else 0)) →
    A * n + a₀ * b t 0 + a₁ * b t 1 + a₂ * b t 2 + 2 * k ≤
      P t + (if 0 < k then 1 else 0) + (if 0 < k - 2 then 1 else 0) +
      c₀ * b t 0 + c₁ * b t 1 + c₂ * b t 2 + c₃ * b t 3 + c₄ * b t 4 := by
  intro k hp
  have reg (x : Fin n) (hx : G.dist x t + 1 < k) : G.degree x = 4 := by
    have hh := hc.2 x
    by_contra hne
    have hxu : x ≠ u := by
      intro h
      rw [h] at hx
      dsimp only [k] at hx
      omega
    have hd := hc.1.dist_triangle (u := u) (v := x) (w := t)
    rw [dist_eq_one_iff_adj.mpr (hcl u x (by omega) (by omega) (Ne.symm hxu))] at hd
    exact (not_lt_of_ge (hd.trans (add_comm 1 _).le)) hx
  have h₁ := spoke_count hc.1 t k reg
  have h₂ := spoke_count hc.1 t (k - 2) (fun x hx => reg x (by omega))
  have hs := sum_le_sum (s := univ) fun x _ => hp (G.dist x t)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hs h₁ h₂
  rw [hP, sum_add_distrib (s := (univ : Finset G.Dart)), mul_comm A n]
  simp only [hb]
  dsimp only [k] at hs h₁ h₂ ⊢
  omega

private lemma zero_ball (hc : G.Connected)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    b t 0 = 1 := by
  simp [hb, hc.dist_eq_zero_iff]

/-- Count actual distance shells. A vertex at positive radius spends at
least one of its bonds on a predecessor, leaving at most three successors. -/
private lemma shell_growth (hc : Chemical G)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) (r : ℕ) :
    b t (r+2) + 3 * b t r ≤ 4 * b t (r+1) := by
  let S := fun k : ℕ => univ.filter fun x => G.dist x t = k
  have pred (i : Fin n) (k : ℕ) (hh : G.dist i t = k+1) :
      ∃ j, G.Adj i j ∧ G.dist j t = k := by
    obtain ⟨p, hp⟩ := hc.1.exists_walk_length_eq_dist i t
    cases p with
    | nil => simp at hh
    | @cons _ y _ he q =>
      refine ⟨y, he, ?_⟩
      have ht := hc.1.dist_triangle (u := i) (v := y) (w := t)
      rw [dist_eq_one_iff_adj.mpr he] at ht
      rw [Walk.length_cons] at hp
      have := dist_le q
      omega
  let next := fun x => G.neighborFinset x ∩ S (r+2)
  have small (x : Fin n) (hx : x ∈ S (r+1)) : #(next x) ≤ 3 := by
    obtain ⟨y, he, hy⟩ := pred _ _ (mem_filter.mp hx).2
    have sub : next x ⊆ (G.neighborFinset x).erase y := by
      intro z hz
      obtain ⟨ha, hb'⟩ := mem_inter.mp hz
      have hd : G.dist z t = r+2 := (mem_filter.mp hb').2
      refine mem_erase.mpr ⟨?_, ha⟩
      rintro rfl
      omega
    have h := card_le_card sub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).mpr he), card_neighborFinset_eq_degree] at h
    have := hc.2 x
    omega
  have cover : S (r+2) ⊆ (S (r+1)).biUnion next := by
    intro x hx
    obtain ⟨y, he, hy⟩ := pred x (r+1) (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr he.symm, hx⟩⟩
  have hs := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum small))
  rw [sum_const, smul_eq_mul] at hs
  have step (k : ℕ) : b t k + #(S (k+1)) = b t (k+1) := by
    dsimp only [S]
    rw [hb, hb, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  have h₁ := step r
  have h₂ : b t (r+1) + #(S (r+2)) = b t (r+2) := step (r+1)
  omega

/-- Only two edges can leave the deficient clique. For a leaf the
deficit count sharpens the second ball, and for a triangle we use
adjacency of the two deficient neighbors. -/
private lemma center_caps (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hall : ∀ v, G.Adj u v → G.degree v < 4)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) :
    b u 0 = 1 ∧ b u 1 ≤ 3 ∧ b u 2 ≤ 5 ∧ b u 3 ≤ 11 ∧ b u 4 ≤ 29 ∧ b u 5 ≤ 83 := by
  have localDef : (∑ x with G.dist x u ≤ 1, (4 - G.degree x)) = 4 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) hdef
    intro x _ hx
    have hxu : x ≠ u := by
      rintro rfl
      exact hx (mem_filter.mpr ⟨mem_univ _, by simp⟩)
    have h : ¬ G.degree x < 4 := fun h =>
      hx (mem_filter.mpr ⟨mem_univ _, (dist_eq_one_iff_adj.mpr (hcl x u h (by omega) hxu)).le⟩)
    omega
  have h₂ := ball_growth hc hb u 1
  rw [localDef, one_add_one_eq_two] at h₂
  have first := first_size hc.1 hb u
  have thin : b u 2 ≤ b u 1 + 2 := by
    rcases hu.eq_or_lt with he | he
    · have h := closed_pair hc.1 he hcl hb hall
      omega
    · omega
  have h₀ := zero_ball hc.1 hb u
  have h₃ := shell_growth hc hb u 1
  have h₄ := shell_growth hc hb u 2
  have h₅ := shell_growth hc hb u 3
  norm_num at h₃ h₄ h₅
  omega

/-- Seven distance ranges suffice. The low and high bounds differ in
whether the fourth ball is bounded by the order or by 161. For the last
range use both b4 ≤ 9 b2 + 8 and the exact size of the first ball. -/
private lemma row_bounds (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    {P : Fin n → ℕ} (hP : ∀ t, P t =
      (∑ d : G.Dart, ((G.dist u t - (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
        (G.dist u t - 2 - (1 + min (G.dist d.fst t) (G.dist d.snd t))))) +
      2 * G.dist u t + 5 * (∑ x, G.dist x t)) (t : Fin n) :
    let k := G.dist u t
    (26 * n ≤ P t + 82 + 2 * (if k ≤ 0 then 1 else 0) +
      10 * (if k ≤ 1 then 1 else 0) + 34 * (if k ≤ 2 then 1 else 0) +
      114 * (if k ≤ 3 then 1 else 0) + 354 * (if k ≤ 4 then 1 else 0) +
      (n + 589) * (if k ≤ 5 then 1 else 0)) ∧
    (76 * n + 76 ≤ 3 * P t + 6 * (if k ≤ 0 then 1 else 0) +
      30 * (if k ≤ 1 then 1 else 0) + 102 * (if k ≤ 2 then 1 else 0) +
      342 * (if k ≤ 3 then 1 else 0) + (3 * n + 579) * (if k ≤ 4 then 1 else 0) +
      (13 * n + 157) * (if k ≤ 5 then 1 else 0)) := by
  dsimp only
  have hb₀ := zero_ball hc.1 hb t
  have hb₁ := first_size hc.1 hb t
  have hdeg := hc.2 t
  have regular (h : 2 ≤ G.dist u t) : G.degree t = 4 := by
    by_contra ht
    have hut : u ≠ t := by rintro rfl; simp at h
    have hh := dist_eq_one_iff_adj.mpr (hcl u t (by omega) (by omega) hut)
    omega
  have sizes := ball_caps hc hb t
  have hb₄ := ball_growth hc hb t 3
  change b t 4 + _ ≤ 3 * b t 3 + 2 at hb₄
  have cap : b t 4 ≤ n := by
    rw [hb, ← sum_filter, ← card_eq_sum_ones]
    exact (card_filter_le _ _).trans (by simp)
  have row := charge_row hc hu hcl hb hP t
  by_cases hk : G.dist u t ≤ 5
  · interval_cases h : G.dist u t
    · have hrow := row 25 0 0 0 5 5 5 5 5
      dsimp only at hrow
      specialize hrow (by
        intro j
        by_cases hj : j ≤ 4
        · interval_cases j <;> decide
        · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
            if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega), if_neg hj]
          omega)
      norm_num at hrow ⊢
      omega
    · have hrow := row 25 0 0 0 4 5 5 5 5
      dsimp only at hrow
      specialize hrow (by
        intro j
        by_cases hj : j ≤ 4
        · interval_cases j <;> decide
        · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
            if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega), if_neg hj]
          omega)
      norm_num at hrow ⊢
      omega
    · have hrow := row 25 0 0 0 1 4 5 5 5
      dsimp only at hrow
      specialize hrow (by
        intro j
        by_cases hj : j ≤ 4
        · interval_cases j <;> decide
        · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
            if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega), if_neg hj]
          omega)
      norm_num at hrow ⊢
      omega
    · have hrow := row 25 0 0 0 0 1 4 5 5
      dsimp only at hrow
      specialize hrow (by
        intro j
        by_cases hj : j ≤ 4
        · interval_cases j <;> decide
        · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
            if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega), if_neg hj]
          omega)
      norm_num at hrow ⊢
      omega
    · have hrow := row 25 3 0 0 0 0 1 4 5
      dsimp only at hrow
      specialize hrow (by
        intro j
        by_cases hj : j ≤ 4
        · interval_cases j <;> decide
        · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
            if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega), if_neg hj]
          omega)
      norm_num at hrow ⊢
      omega
    · have hrow := row 25 3 3 0 0 0 0 1 4
      dsimp only at hrow
      specialize hrow (by
        intro j
        by_cases hj : j ≤ 4
        · interval_cases j <;> decide
        · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
            if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega), if_neg hj]
          omega)
      have hr := regular (by omega)
      norm_num at hrow ⊢
      omega
  · have hrow := row 26 3 3 3 0 0 0 0 1
    specialize hrow (by
      intro j
      by_cases hj : j ≤ 5
      · interval_cases j <;> norm_num <;> split_ifs <;> omega
      · simp only [if_neg (show ¬ j ≤ 0 by omega), if_neg (show ¬ j ≤ 1 by omega),
          if_neg (show ¬ j ≤ 2 by omega), if_neg (show ¬ j ≤ 3 by omega),
          if_neg (show ¬ j ≤ 4 by omega)]
        omega)
    have hr := regular (by omega)
    rw [if_pos (show 0 < G.dist u t by omega), if_pos (show 0 < G.dist u t - 2 by omega)] at hrow
    simp only [if_neg (show ¬ G.dist u t ≤ 0 by omega), if_neg (show ¬ G.dist u t ≤ 1 by omega),
      if_neg (show ¬ G.dist u t ≤ 2 by omega), if_neg (show ¬ G.dist u t ≤ 3 by omega),
      if_neg (show ¬ G.dist u t ≤ 4 by omega), if_neg hk, mul_zero, add_zero]
    omega

/-- Summing the row estimates gives two independent quadratic bounds on
the Wiener index, without assuming any upper bound on the order. -/
private lemma quadratic_bounds (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hall : ∀ v, G.Adj u v → G.degree v < 4)
    (he : G.Adj u v)
    (hm : (∑ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      ∑ s, ∑ t, (G.dist s t - (f s + f t))) + 4 * (∑ t, G.dist u t) +
      4 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) ≤ 4 * wiener G) :
    26 * (n * n) ≤ 12 * wiener G + 69 * n + 71697 ∧
    76 * (n * n) ≤ 36 * wiener G + 1090 * n + 34190 := by
  let P := fun t =>
      (∑ d : G.Dart, ((G.dist u t - (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
        (G.dist u t - 2 - (1 + min (G.dist d.fst t) (G.dist d.snd t))))) +
      2 * G.dist u t + 5 * (∑ x, G.dist x t)
  let B := fun t (r : ℕ) => ∑ x, if G.dist x t ≤ r then 1 else 0
  have hb (t r) : B t r = ∑ x, if G.dist x t ≤ r then 1 else 0 := rfl
  have hP (t) : P t =
      (∑ d : G.Dart, ((G.dist u t - (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
        (G.dist u t - 2 - (1 + min (G.dist d.fst t) (G.dist d.snd t))))) +
      2 * G.dist u t + 5 * (∑ x, G.dist x t) := rfl
  have hv := neighbor_three hu he hall hdef
  have hT := enhanced_budget hc hu hcl he hv hb hm hP
  obtain ⟨b₀,b₁,b₂,b₃,b₄,b₅⟩ := center_caps hc hu hcl hdef hall hb
  have h := row_bounds hc hu hcl hb hP
  have high := sum_le_sum (s := univ) fun t _ => (h t).1
  have low := sum_le_sum (s := univ) fun t _ => (h t).2
  have hs (r : ℕ) : (∑ t, if G.dist u t ≤ r then 1 else 0) = B u r := by
    rw [hb]
    exact sum_congr rfl fun t _ => by rw [SimpleGraph.dist_comm]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, hs] at high low
  have order : B u 5 ≤ n := by
    rw [hb, ← sum_filter, ← card_eq_sum_ones]
    exact (card_filter_le _ _).trans (by simp)
  have h₅ := shell_credit hc hu hcl hdef hb b₅
  have l₄ := Nat.mul_le_mul_left (3*n+579) b₄
  have l₅ := Nat.mul_le_mul_left (13*n+157) b₅
  omega

/-- Use the order as the cap for the fourth ball. -/
def H1 : Prop := ∀ n : ℕ, 101 ≤ n → n ≤ 180 →
  ∃ K : SimpleGraph (Fin n), Chemical K ∧
    36 * wiener K + 1090 * n + 34190 < 76 * (n * n)

/-- Use the valence bound as the cap for the fourth ball. -/
def H2 : Prop := ∀ n : ℕ, 181 ≤ n → n ≤ 240 →
  ∃ K : SimpleGraph (Fin n), Chemical K ∧
    12 * wiener K + 69 * n + 71697 < 26 * (n * n)

/-- A leaf with a deficient neighbor. -/
def H3 : Prop := ∀ n : ℕ, 240 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ x y, G.degree x < 4 → G.degree y < 4 → x ≠ y → G.Adj x y) →
    (∑ x, (4 - G.degree x)) = 4 →
    ∀ u, G.degree u = 1 → (∀ v, G.Adj u v → G.degree v < 4) →
    (∑ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      ∑ s, ∑ t, (G.dist s t - (f s + f t))) + 4 * (∑ t, G.dist u t) +
      4 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) ≤ 4 * wiener G →
    26 * (n * n) ≤ 12 * wiener G + 69 * n + 71697 →
    76 * (n * n) ≤ 36 * wiener G + 1090 * n + 34190 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- A degree-two vertex in a triangle of deficient vertices. -/
def H4 : Prop := ∀ n : ℕ, 240 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ x y, G.degree x < 4 → G.degree y < 4 → x ≠ y → G.Adj x y) →
    (∑ x, (4 - G.degree x)) = 4 →
    ∀ u, G.degree u = 2 → (∀ v, G.Adj u v → G.degree v < 4) →
    (∑ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      ∑ s, ∑ t, (G.dist s t - (f s + f t))) + 4 * (∑ t, G.dist u t) +
      4 * (∑ s ∈ univ.erase u, ∑ t, (G.dist s t - G.dist u s)) ≤ 4 * wiener G →
    26 * (n * n) ≤ 12 * wiener G + 69 * n + 71697 →
    76 * (n * n) ≤ 36 * wiener G + 1090 * n + 34190 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → H3 → H4 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R2.H1 := by
  intro h₁ h₂ h₃ h₄ n hn G hc hcl hdef hex htest
  obtain ⟨u, hu, hall⟩ := hex
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hd := hc.1.preconnected.degree_pos_of_nontrivial u
  obtain ⟨v, he⟩ := (G.degree_pos_iff_exists_adj u).mp hd
  have hm := sharpened_total hc.1 u (htest u hu).1
  obtain ⟨high, low⟩ := quadratic_bounds hc hu hcl hdef hall he hm
  rcases le_or_gt n 180 with h | h
  · obtain ⟨K, hK, hW⟩ := h₁ n hn h
    exact ⟨K, hK, by omega⟩
  rcases le_or_gt n 240 with h' | h'
  · obtain ⟨K, hK, hW⟩ := h₂ n h h'
    exact ⟨K, hK, by omega⟩
  rcases hu.eq_or_lt with heq | hlt
  · exact h₄ n h' G hc hcl hdef u heq hall hm high low
  · exact h₃ n h' G hc hcl hdef u (by omega) hall hm high low

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R2_H1_R1
