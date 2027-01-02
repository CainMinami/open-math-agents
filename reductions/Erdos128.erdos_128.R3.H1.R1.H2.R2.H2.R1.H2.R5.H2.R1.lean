import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5
import Mathlib
/-!
An actual sparse floor-half for every finite subgraph of a triangle-free graph with a complete circular Andrasfai blowup core occupying 358/359 of its vertices. The index, individual fibre sizes, missing legal edges in the subgraph, and compatible outside attachments are arbitrary. A separate exact inequality counts the extra advantage of an independent reserve anticomplete to the core and genuine edges outside it. This is not a solution of all Erdos 128 and does not assume that a general large homomorphic core can always be completed. Credit @osvo #306596 for the cyclic minimising prefix, circle window density/independent reserve argument, @iskamag for preliminary Andrasfai/independence lemmas from R2, @damred for the strengthened large-core stability and reserve-density tradeoff, and all authors of the inherited 3961/10000 high-density theorem (especially @damred, with Razborov's local pentagon framework).
-/
-- Credit: @damred, @osvo, @iskamag
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R1
section
namespace GammaWindowJan2
open Finset SimpleGraph
open scoped Classical
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

lemma sum_adj_union {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J S : Finset V}
    (hdisj : Disjoint J S) :
    ∑ u ∈ J ∪ S, #((J ∪ S).filter (G.Adj u)) =
      (∑ u ∈ J, #(J.filter (G.Adj u))) +
      2 * (∑ w ∈ S, #(J.filter (G.Adj w))) +
      (∑ u ∈ S, #(S.filter (G.Adj u))) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((J ∪ S).filter (G.Adj u)) = #(J.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hJS : ∑ u ∈ J, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(J.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

lemma exists_sorted_equiv {V : Type} [Fintype V] (key : V → ℕ) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j : Fin (Fintype.card V), i ≤ j → key (e i) ≤ key (e j) := by
  classical
  let L := (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : L.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpair : L.Pairwise (fun a b => key a ≤ key b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
      (Finset.univ : Finset V).toList
    exact h.imp (fun {a b} hab => by simpa only [decide_eq_true_eq] using hab)
  let fn : Fin (Fintype.card V) → V := fun i => L[i.val]'(by omega)
  have hbij : Function.Bijective fn := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hget : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget
      exact Fin.ext hidx
    · intro x
      have hxmem : x ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxmem
      exact ⟨⟨idx, by omega⟩, rfl⟩
  refine ⟨Equiv.ofBijective fn hbij, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact (List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hlt

lemma rotate_prefix {m : ℕ} (hm : 0 < m) (g : ℕ → ℤ)
    (hp : ∀ i, g (i + m) = g i)
    (hs : 0 ≤ ∑ i ∈ range m, g i) :
    ∃ t : ℕ, t < m ∧ ∀ j : ℕ, 0 ≤ ∑ i ∈ range j, g (t + i) := by
  let S : ℕ → ℤ := fun n => ∑ i ∈ range n, g i
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (range m) S (nonempty_range_iff.mpr hm.ne')
  have hglobal : ∀ n : ℕ, S t ≤ S n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m
      · exact hmin n (mem_range.mpr hn)
      have hrec : S n = S m + S (n - m) := by
        conv => lhs; rw [show n = m + (n - m) by omega]
        simp only [S, sum_range_add, show ∀ i, g (m + i) = g i from
          fun i => by rw [add_comm m, hp]]
      have h0 : 0 ≤ S m := hs
      have h1 := ih (n - m) (by omega)
      omega
  refine ⟨t, mem_range.mp ht, fun j => ?_⟩
  have h := hglobal (t + j)
  simp only [S, sum_range_add] at h
  omega

/-- Numerical engine. E(t,j) is the cost remaining after deleting the first j
positions of the window at t. Once that cost is at most P we stop charging.
Before that, a(t+j) positions in the suffix do not contribute to the outgoing
degree. The period can differ from the size parameter N. -/
lemma window_bound {m k N P R : ℕ} (hm : 0 < m)
    (a : ℕ → ℤ) (hp : ∀ i, a (i + m) = a i)
    (D T : ℤ) (hT : 0 < T)
    (hmean : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m)
    (hbudget : 25 * D ^ 2 + 50 * ((P : ℤ) + R) * T ^ 2 ≤ (N * T) ^ 2)
    (E : ℕ → ℕ → ℕ)
    (hend : ∀ t, E t k ≤ P)
    (hstep : ∀ t j, j < k → P < E t j →
        (E t j : ℤ) + a (t + j) + j ≤ (E t (j + 1) : ℤ) + k) :
    ∃ t, t < m ∧ 50 * (E t 0 + R) ≤ N ^ 2 := by
  let g : ℕ → ℤ := fun i => 2 * D - T * (2 * k + 1 - 2 * a i)
  have hsum : ∀ t r : ℕ, ∑ i ∈ range r, g (t + i) =
      2 * D * r - T * ((2 * (k : ℤ) + 1) * r - 2 * ∑ i ∈ range r, a (t + i)) := by
    intro t r
    simp only [g, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  have hg : 0 ≤ ∑ i ∈ range m, g i := by
    have h := hsum 0 m
    simp only [zero_add] at h
    rw [h]
    linarith only [hmean]
  obtain ⟨t, ht, hrot⟩ := rotate_prefix hm g (fun i => by simp only [g, hp]) hg
  have hstop : ∃ r : ℕ, r ≤ k ∧ E t r ≤ P := ⟨k, le_rfl, hend t⟩
  let r := Nat.find hstop
  have hr : r ≤ k ∧ E t r ≤ P := Nat.find_spec hstop
  have hcost : ∀ j, j ≤ r →
      2 * (E t 0 : ℤ) + 2 * (∑ i ∈ range j, a (t + i)) + j * ((j : ℤ) - 1)
      ≤ 2 * (E t j : ℤ) + 2 * j * k := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hmin : ¬ (j ≤ k ∧ E t j ≤ P) := Nat.find_min hstop (show j < r by omega)
      have hnext := hstep t j (by omega) (by omega)
      rw [sum_range_succ]
      push_cast
      linarith only [ih (by omega), hnext]
  have h1 := hrot r
  rw [hsum] at h1
  have h2 := mul_le_mul_of_nonneg_left (hcost r le_rfl) hT.le
  have h3 := mul_le_mul_of_nonneg_left (show (E t r : ℤ) ≤ P by exact_mod_cast hr.2) hT.le
  have h4 : 2 * T * ((E t 0 : ℤ) - P) ≤ 2 * D * r - T * r ^ 2 := by
    linarith only [h1, h2, h3]
  have h5 := mul_le_mul_of_nonneg_left h4 hT.le
  have h6 : 50 * ((E t 0 : ℤ) + R) * T ^ 2 ≤ (N : ℤ) ^ 2 * T ^ 2 := by
    linarith only [h5, sq_nonneg (D - T * r), hbudget]
  have hf := le_of_mul_le_mul_right h6 (sq_pos_of_pos hT)
  exact ⟨t, ht, by exact_mod_cast hf⟩

lemma edge_sub {V : Type} [Fintype V] (G : SimpleGraph V)
    {X Y : Finset V} (h : X ⊆ Y) :
    (G.induce (X : Set V)).edgeSet.ncard ≤ (G.induce (Y : Set V)).edgeSet.ncard := by
  classical
  have hx := two_mul_induce_edgeSet_ncard G X
  have hy := two_mul_induce_edgeSet_ncard G Y
  have hle : ∑ u ∈ X, #(X.filter (G.Adj u)) ≤ ∑ u ∈ Y, #(Y.filter (G.Adj u)) := by
    calc
      _ ≤ ∑ u ∈ X, #(Y.filter (G.Adj u)) := sum_le_sum fun u _ =>
        card_le_card (filter_subset_filter _ h)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (by intros; omega)
  omega

lemma edge_append {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (x : V) (hx : x ∉ X) :
    (G.induce (↑(insert x X) : Set V)).edgeSet.ncard =
      (G.induce (X : Set V)).edgeSet.ncard + #((insert x X).filter (G.Adj x)) := by
  have h := sum_adj_union (J := X) (S := {x}) G (by simp [hx])
  have hX := two_mul_induce_edgeSet_ncard G X
  have hY := two_mul_induce_edgeSet_ncard G (insert x X)
  rw [union_comm X, singleton_union, sum_singleton, sum_singleton] at h
  have hzero : #(({x} : Finset V).filter (G.Adj x)) = 0 := by simp
  have hf : (insert x X).filter (G.Adj x) = X.filter (G.Adj x) := by
    rw [filter_insert, if_neg (G.loopless.irrefl x)]
  rw [hf]
  omega

set_option maxHeartbeats 1200000 in
/-- Sparse prefixes suffice. Each origin s has a prefix with cost at most P,
and a score a(s) bounded by its length less the degree of the first vertex
in that prefix and the fixed reserve B. The score may be negative.
The ordering can use just a subset of the graph. -/
theorem sparse_window {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {m k P R : ℕ} (hm : 0 < m)
    (v : ℕ → V) (hv : ∀ s, v s ∉ B)
    (hi : ∀ s : ℕ, Set.InjOn (fun j => v (s + j)) (range k : Finset ℕ))
    (a : ℕ → ℤ) (hp : ∀ i, a (i + m) = a i)
    (hbase : (G.induce (B : Set V)).edgeSet.ncard ≤ P)
    (hprefix : ∀ s, ∃ l : ℕ,
      let U := B ∪ (range l).image (fun j => v (s + j))
      (G.induce (U : Set V)).edgeSet.ncard ≤ P ∧
      a s + #(U.filter (G.Adj (v s))) ≤ (l : ℤ))
    (D T : ℤ) (hT : 0 < T)
    (hmean : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m)
    (hbudget : 25 * D ^ 2 + 50 * ((P : ℤ) + R) * T ^ 2 ≤ ((Fintype.card V : ℤ) * T) ^ 2) :
    ∃ S : Finset V, (∀ x ∈ S, x ∈ Set.range v) ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  let A : ℕ → ℕ → Finset V := fun s l => B ∪ (range l).image (fun j => v (s + j))
  let E : ℕ → ℕ → ℕ := fun t j => (G.induce (A (t+j) (k-j) : Set V)).edgeSet.ncard
  have hend : ∀ t, E t k ≤ P := by
    intro t
    unfold E
    have hA : A (t+k) (k-k) = B := by simp [A]
    rw [hA]
    exact hbase
  have hmono : ∀ s l r : ℕ, l ≤ r → A s l ⊆ A s r := fun s _ _ hl =>
    union_subset_union (Finset.Subset.refl B) (image_subset_image (range_mono hl))
  have hdeg : ∀ s l r : ℕ, l ≤ r →
      #((A s r).filter (G.Adj (v s))) + l ≤ #((A s l).filter (G.Adj (v s))) + r := by
    intro s l r hl
    induction r, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have hu : A s (r + 1) = insert (v (s+r)) (A s r) := by
        simp only [A, range_add_one, image_insert, union_insert]
      rw [hu, filter_insert]
      have hh := Finset.card_insert_le (v (s+r)) ((A s r).filter (G.Adj (v s)))
      split <;> omega
  have hstep : ∀ t j, j < k → P < E t j →
        (E t j : ℤ) + a (t + j) + j ≤ (E t (j + 1) : ℤ) + k := by
    intro t j hj he
    let s := t+j
    let r := k-j
    have hr : 0 < r := by dsimp [r]; omega
    obtain ⟨l, hl, ha⟩ := hprefix s
    have hlr : l < r := by
      by_contra! h
      have hle : E t j ≤ P := (edge_sub G (hmono s r l h)).trans hl
      omega
    have hdel : A s r = insert (v s) (A (s+1) (r-1)) := by
      ext x
      simp only [A, mem_union, mem_image, mem_range, mem_insert]
      constructor
      · rintro (hx | ⟨u, hu, rfl⟩)
        · exact Or.inr (Or.inl hx)
        cases u with
        | zero => exact Or.inl (by simp)
        | succ u =>
          exact Or.inr (Or.inr ⟨u, by omega, by congr 1; omega⟩)
      · rintro (rfl | hx | ⟨u, hu, rfl⟩)
        · exact Or.inr ⟨0, hr, by simp⟩
        · exact Or.inl hx
        · exact Or.inr ⟨u+1, by omega, by congr 1; omega⟩
    have hout : v s ∉ A (s+1) (r-1) := by
      intro h
      rcases mem_union.mp h with hB | hh
      · exact hv s hB
      obtain ⟨u, hu, heq⟩ := mem_image.mp hh
      have hu' := mem_range.mp hu
      have heq' : v (s+(u+1)) = v (s+0) := by
        rw [show s+(u+1) = s+1+u by omega, heq, add_zero]
      have heq0 := hi s (x₁ := u+1) (x₂ := 0) (mem_range.mpr (by dsimp [r] at hu'; omega))
        (mem_range.mpr (by omega)) heq'
      omega
    have heq : E t j = E t (j+1) + #((A s r).filter (G.Adj (v s))) := by
      change (G.induce (A s r : Set V)).edgeSet.ncard = _ + _
      rw [hdel, edge_append G _ _ hout]
      have hs : s + 1 = t + (j+1) := by dsimp [s]; omega
      have hkr : r - 1 = k - (j+1) := by dsimp [r]; omega
      rw [hs, hkr]
    have hde := hdeg s l r hlr.le
    change a s + #((A s l).filter (G.Adj (v s))) ≤ (l : ℤ) at ha
    change (E t j : ℤ) + a s + j ≤ _
    have hjr : j + r = k := by dsimp [r]; omega
    omega
  obtain ⟨t, _, ht⟩ := window_bound (N := Fintype.card V) hm a hp D T hT hmean hbudget E hend hstep
  refine ⟨(range k).image (fun j => v (t+j)), ?_, ?_, ht⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ⟨t+j, rfl⟩
  · rw [card_image_of_injOn (hi t), card_range]

/-- Split a displacement of less than a turn at the wrap point. -/
lemma wrap_cases {m s u : ℕ} (hs : s < m) (hu : u < m) :
    (s ≤ (s+u) % m ∧ (s+u) % m = s+u) ∨
    ((s+u) % m < s ∧ (s+u) % m + m = s+u) := by
  by_cases h : s+u < m
  · rw [Nat.mod_eq_of_lt h]
    exact Or.inl ⟨by omega, rfl⟩
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ s+u), Nat.mod_eq_of_lt (by omega : s+u-m < m)]
    right
    omega

lemma wrap_inj {m : ℕ} (s : ℕ) {u v : ℕ} (hu : u < m) (hv : v < m)
    (h : (s+u) % m = (s+v) % m) : u = v := by
  have h' : (s%m+u) % m = (s%m+v) % m := by simpa only [Nat.mod_add_mod] using h
  have hs := Nat.mod_lt s (show m > 0 by omega)
  rcases wrap_cases hs hu with h1 | h1 <;> rcases wrap_cases hs hv with h2 | h2 <;> omega

lemma lift_mono {m N : ℕ} [NeZero m] (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < N) (i : Fin m) {u v : ℕ} (huv : u ≤ v) (hv : v < m) :
    let j : Fin m := ⟨(i.val+u)%m, Nat.mod_lt _ (NeZero.pos m)⟩
    let z : Fin m := ⟨(i.val+v)%m, Nat.mod_lt _ (NeZero.pos m)⟩
    p j + (if j < i then N else 0) ≤ p z + (if z < i then N else 0) := by
  intro j z
  have hj : (i ≤ j ∧ j.val = i.val + u) ∨ (j < i ∧ j.val + m = i.val + u) :=
    wrap_cases i.isLt (by omega : u < m)
  have hz : (i ≤ z ∧ z.val = i.val + v) ∨ (z < i ∧ z.val + m = i.val + v) :=
    wrap_cases i.isLt hv
  by_cases h : j ≤ z
  · have := ho h
    split_ifs <;> omega
  · have := hb j
    split_ifs <;> omega

lemma across_gap {m N d : ℕ} (p : Fin m → ℕ)
    (hb : ∀ i, p i < N) (i j z : Fin m)
    (hle : p j + (if j < i then N else 0) ≤ p z + (if z < i then N else 0))
    (h : d ≤ (p z + N - p j) % N) :
    p j + (if j < i then N else 0) + d ≤ p z + (if z < i then N else 0) := by
  have hj := hb j
  have hz := hb z
  by_cases hp : p j ≤ p z
  · rw [show p z + N - p j = p z - p j + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
    split_ifs at * <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    split_ifs at * <;> omega

/-- Every missing pair is counted by a forward independent interval.
Each loop is counted twice, giving the correction term m. -/
lemma arc_partition {m d : ℕ} (hd : 1 ≤ d) (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < 3*d-1) :
    let N := 3*d-1
    let W := fun i j : Fin m => p j + (if j < i then N else 0)
    let A := fun i : Fin m => univ.filter (fun j => W i j < p i+d)
    let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
    2 * (∑ i, #(A i)) + (∑ i, #(E i)) = m*m + m := by
  intro N W A E
  have hpair : ∀ i j : Fin m,
      (if W i j < p i+d then 1 else 0 : ℕ) + (if W j i < p j+d then 1 else 0) +
      (if d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d then 1 else 0) =
        1 + (if i = j then 1 else 0) := by
    intro i j
    have hpi : p i < N := hb i
    have hpj : p j < N := hb j
    have hN : N = 3*d-1 := rfl
    have h1 : (p j+N-p i)%N = if p i ≤ p j then p j-p i else p j+N-p i := by
      split
      · rw [show p j+N-p i = p j-p i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    rcases lt_trichotomy i j with hij|rfl|hji
    · have h := ho hij.le
      simp only [W, if_pos hij, if_neg (not_lt_of_ge hij.le), if_pos h, if_neg hij.ne]
      split_ifs <;> omega
    · simp [W, show 0 < d by omega, show d ≠ 0 by omega]
    · have h := ho hji.le
      simp only [W, if_pos hji, if_neg (not_lt_of_ge hji.le), if_neg hji.ne']
      by_cases he : p i = p j
      · rw [if_pos he.le]
        split_ifs <;> omega
      · rw [if_neg (by omega : ¬ p i ≤ p j)]
        split_ifs <;> omega
  have h := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun j _ => hpair i j))
  have hsym : (∑ i : Fin m, ∑ j : Fin m, if W j i < p j+d then 1 else 0 : ℕ) =
      ∑ i : Fin m, ∑ j : Fin m, if W i j < p i+d then 1 else 0 := sum_comm
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, sum_ite_eq, mem_univ, if_true] at h
  simp only [A, E, card_filter]
  omega

lemma cheap_arc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type} (B : Finset V) (v : ι → V)
    (hv : Function.Injective v) (hout : ∀ i, v i ∉ B) (A : Finset ι)
    (hfree : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj (v i) (v j)) :
    (G.induce (↑(B ∪ A.image v) : Set V)).edgeSet.ncard =
      (G.induce (B : Set V)).edgeSet.ncard + ∑ j ∈ A, #(B.filter (G.Adj (v j))) := by
  have hd : Disjoint B (A.image v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact hout _ hx
  have hz : (∑ u ∈ A.image v, #((A.image v).filter (G.Adj u))) = 0 := by
    apply sum_eq_zero
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact hfree i hi j hj
  have h := sum_adj_union G hd
  rw [hz, sum_image hv.injOn] at h
  have hu := two_mul_induce_edgeSet_ncard G (B ∪ A.image v)
  have hb := two_mul_induce_edgeSet_ncard G B
  omega

set_option maxHeartbeats 700000 in
lemma arc_run {m d : ℕ} [NeZero m] (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < 3*d-1) (s : ℕ) :
    let next : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let i := next s
    let W := fun j : Fin m => p j + (if j < i then 3*d-1 else 0)
    let A := univ.filter (fun j => W j < p i+d)
    ∀ u : ℕ, u < #A → next (s+u) ∈ A := by
  intro next i W A u hu
  have him : (range m).image (fun j => next (s+j)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_range, Fintype.card_fin]
    intro a ha b hb' h
    exact wrap_inj s (mem_range.mp ha) (mem_range.mp hb') (congrArg Fin.val h)
  by_contra hn
  have hsub : A ⊆ (range u).image (fun j => next (s+j)) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp (show x ∈ (range m).image (fun j => next (s+j)) by
      rw [him]; exact mem_univ x)
    refine mem_image.mpr ⟨r, mem_range.mpr ?_, rfl⟩
    by_contra! hru
    have hrot : ∀ y : ℕ, next (s+y) = ⟨(i.val+y)%m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
      intro y
      apply Fin.ext
      simp only [i, next, Nat.mod_add_mod]
    have hle : W (next (s+u)) ≤ W (next (s+r)) := by
      rw [hrot u, hrot r]
      exact lift_mono p ho hb i hru (mem_range.mp hr)
    exact hn (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hle (mem_filter.mp hx).2⟩)
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_range] at hcard
  omega

lemma arc_independent {V : Type} {m d : ℕ} (G : SimpleGraph V) (v : Fin m → V)
    (p : Fin m → ℕ) (ho : Monotone p) (hb : ∀ i, p i < 3*d-1)
    (hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (p j+(3*d-1)-p i)%(3*d-1))
    (i : Fin m) :
    let W := fun j : Fin m => p j + (if j < i then 3*d-1 else 0)
    let A := univ.filter (fun j => W j < p i+d)
    ∀ j ∈ A, ∀ z ∈ A, ¬ G.Adj (v j) (v z) := by
  intro W A j hj z hz h
  have hlow : ∀ r, p i ≤ W r := by
    intro r
    dsimp [W]
    split
    · have := hb i; omega
    · exact (ho (show i ≤ r by omega)).trans (by omega)
  have hj' : W j < p i + d := (mem_filter.mp hj).2
  have hz' : W z < p i + d := (mem_filter.mp hz).2
  rcases le_total (W j) (W z) with hle | hle
  · have h1 : W j + d ≤ W z := across_gap p hb i j z hle (hgap j z h)
    have := hlow j
    omega
  · have h1 : W z + d ≤ W j := across_gap p hb i z j hle (hgap z j h.symm)
    have := hlow z
    omega

set_option maxHeartbeats 1600000 in
/-- Given a sorted Andrásfai-labelled subset and a disjoint reserve, it is
enough to pay P for the reserve and each independent arc. The remaining
budget depends only on the number of allowed core pairs, cross edges and
the size of the core. Missing graph edges are allowed. -/
theorem circle_sparse {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) {m d k P R : ℕ}
    (hm : 0 < m) (hd : 1 ≤ d) (hk : k ≤ m)
    (v : Fin m → V) (hv : Function.Injective v) (hout : ∀ i, v i ∉ B)
    (p : Fin m → ℕ) (ho : Monotone p) (hb : ∀ i, p i < 3*d-1)
    (hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (p j+(3*d-1)-p i)%(3*d-1))
    (hP : ∀ i : Fin m, (G.induce (B : Set V)).edgeSet.ncard +
      (∑ j ∈ univ.filter (fun j => p j + (if j < i then 3*d-1 else 0) < p i+d),
        #(B.filter (G.Adj (v j)))) ≤ P)
    (D T : ℤ) (hT : 0 < T)
    (hmean :
      let N := 3*d-1
      let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
      T * ((2 * (k : ℤ) - m)*m + ∑ i, (#(E i) : ℤ) +
        2 * (∑ i, (#(B.filter (G.Adj (v i))) : ℤ))) ≤ 2*D*m)
    (hbudget : 25 * D^2 + 50 * ((P : ℤ) + R) * T^2 ≤ ((Fintype.card V : ℤ) * T)^2) :
    ∃ S : Finset V, (∀ x ∈ S, x ∈ Set.range v) ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let next : ℕ → Fin m := fun t => ⟨t%m, Nat.mod_lt _ hm⟩
  let N := 3*d-1
  let W := fun i j : Fin m => p j + (if j < i then N else 0)
  let A := fun i : Fin m => univ.filter (fun j => W i j < p i+d)
  let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
  let c := fun i => #(B.filter (G.Adj (v i)))
  let a := fun s : ℕ => (#(A (next s)) : ℤ) - c (next s)
  let u := fun s => v (next s)
  have hu : ∀ s, u s ∉ B := fun _ => hout _
  have hi : ∀ s : ℕ, Set.InjOn (fun j => u (s+j)) (range k : Finset ℕ) := by
    intro s x hx y hy heq
    exact wrap_inj s (lt_of_lt_of_le (mem_range.mp hx) hk) (lt_of_lt_of_le (mem_range.mp hy) hk)
      (congrArg Fin.val (hv heq))
  have hp : ∀ s, a (s+m) = a s := by
    intro s
    have hnext : next (s+m) = next s := Fin.ext (Nat.add_mod_right s m)
    simp only [a, hnext]
  have hbase : (G.induce (B : Set V)).edgeSet.ncard ≤ P := by
    have := hP (next 0)
    omega
  have hprefix : ∀ s, ∃ l : ℕ,
      let U := B ∪ (range l).image (fun j => u (s+j))
      (G.induce (U : Set V)).edgeSet.ncard ≤ P ∧
      a s + #(U.filter (G.Adj (u s))) ≤ (l : ℤ) := by
    intro s
    let i := next s
    let U := B ∪ (range #(A i)).image (fun j => u (s+j))
    have hsub : U ⊆ B ∪ (A i).image v := by
      apply union_subset_union (Finset.Subset.refl B)
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem v (arc_run p ho hb s t (mem_range.mp ht))
    have hfree : ∀ j ∈ A i, ∀ z ∈ A i, ¬ G.Adj (v j) (v z) :=
      arc_independent G v p ho hb hgap i
    have hhead : i ∈ A i := mem_filter.mpr ⟨mem_univ i, by simp [W, show 0 < d by omega]⟩
    refine ⟨#(A i), ?_, ?_⟩
    · refine (edge_sub G hsub).trans ?_
      rw [cheap_arc G B v hv hout (A i) hfree]
      exact hP i
    · have hdeg : U.filter (G.Adj (u s)) ⊆ B.filter (G.Adj (v i)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        rcases mem_union.mp (hsub hx1) with hB | hC
        · exact mem_filter.mpr ⟨hB, hx2⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hC
        exact (hfree i hhead t ht hx2).elim
      have hdc : #(U.filter (G.Adj (u s))) ≤ c i := card_le_card hdeg
      change (#(A i) : ℤ) - c i + #(U.filter (G.Adj (u s))) ≤ (#(A i) : ℤ)
      omega
  have hcount : 2 * (∑ i, (#(A i) : ℤ)) + (∑ i, (#(E i) : ℤ)) = (m : ℤ)*m + m := by
    have hc : 2 * (∑ i, #(A i)) + (∑ i, #(E i)) = m*m + m := arc_partition hd p ho hb
    exact_mod_cast hc
  have heq : ∑ i ∈ range m, a i =
      (∑ i, (#(A i) : ℤ)) - ∑ i, (c i : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range a, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi' : next i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [a, hi']
  have hmean' : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m := by
    rw [heq]
    change T * ((2 * (k : ℤ) - m)*m + ∑ i, (#(E i) : ℤ) +
        2 * (∑ i, (c i : ℤ))) ≤ 2*D*m at hmean
    linarith only [hmean, congrArg (fun x : ℤ => T*x) hcount]
  obtain ⟨S, hS, hcard, hcost⟩ :=
    sparse_window G B (k := k) hm u hu hi a hp hbase hprefix D T hT hmean' hbudget
  refine ⟨S, ?_, hcard, hcost⟩
  intro x hx
  obtain ⟨t, rfl⟩ := hS x hx
  exact ⟨next t, rfl⟩

lemma inside_union {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V} (hd : Disjoint B S) :
    (G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard =
    (G.induce (B : Set V)).edgeSet.ncard + ∑ w ∈ S, #(B.filter (G.Adj w)) +
      (G.induce (S : Set V)).edgeSet.ncard := by
  have h := sum_adj_union G hd
  have h1 := two_mul_induce_edgeSet_ncard G (B ∪ S)
  have h2 := two_mul_induce_edgeSet_ncard G B
  have h3 := two_mul_induce_edgeSet_ncard G S
  omega

lemma enumerate_sorted {V : Type} [DecidableEq V] (C : Finset V) (p : V → ℕ) :
    ∃ v : Fin #C → V, Function.Injective v ∧ univ.image v = C ∧ Monotone (p ∘ v) := by
  obtain ⟨e, he⟩ := exists_sorted_equiv (fun x : C => p x.val)
  let f : Fin #C ≃ Fin (Fintype.card C) := finCongr (Fintype.card_coe C).symm
  let v := fun i => (e (f i)).val
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j h
    exact f.injective (e.injective (Subtype.ext h))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e (f i)).property
    · intro hx
      refine mem_image.mpr ⟨f.symm (e.symm ⟨x,hx⟩), mem_univ _, ?_⟩
      simp only [v, Equiv.apply_symm_apply]
  · intro i j hij
    exact he (f i) (f j) hij

set_option maxHeartbeats 1200000 in
/-- The subset C may have any finite size m. Its labels must give exactly the
core edges. The external graph and its cross edges can be arbitrary. -/
theorem core_select {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B : Finset V) {d k P R : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C) (hdis : Disjoint C B)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hP : ∀ A : Finset V, A ⊆ C → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
        2 * (∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ)))
      25 * D^2 + 50 * ((P : ℤ) + R) * (2*m)^2 ≤ ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ S : Finset V, S ⊆ C ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  obtain ⟨v, hv, him, ho⟩ := enumerate_sorted C p
  have hmem : ∀ i, v i ∈ C := by
    intro i
    exact him ▸ mem_image_of_mem v (mem_univ i)
  have hout : ∀ i, v i ∉ B := fun i => disjoint_left.mp hdis (hmem i)
  let q := p ∘ v
  let N := 3*d-1
  have hb' : ∀ i, q i < 3*d-1 := fun i => hb _ (hmem i)
  have hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (q j+N-q i)%N :=
    fun i j h => ((hG _ (hmem i) _ (hmem j)).mp h).1
  let E := fun i : Fin #C => univ.filter (fun j => d ≤ (q j+N-q i)%N ∧ (q j+N-q i)%N < 2*d)
  have heach : ∀ i, #(E i) = #(C.filter (G.Adj (v i))) := by
    intro i
    have hEq : (E i).image v = C.filter (G.Adj (v i)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨hmem j, (hG _ (hmem i) _ (hmem j)).mpr (mem_filter.mp hj).2⟩
      · intro hy
        obtain ⟨hyC,hiy⟩ := mem_filter.mp hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp (show y ∈ univ.image v by rw [him]; exact hyC)
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (hG _ (hmem i) _ (hmem j)).mp hiy⟩, rfl⟩
    rw [← hEq, card_image_of_injOn hv.injOn]
  have hsum : ∑ i, (#(E i) : ℤ) = 2*(G.induce (C : Set V)).edgeSet.ncard := by
    have h1 : ∑ i, #(E i) = 2*(G.induce (C : Set V)).edgeSet.ncard := by
      rw [two_mul_induce_edgeSet_ncard]
      calc
        _ = ∑ i, #(C.filter (G.Adj (v i))) := sum_congr rfl (fun i _ => heach i)
        _ = ∑ x ∈ univ.image v, #(C.filter (G.Adj x)) := by rw [sum_image hv.injOn]
        _ = _ := by rw [him]
    exact_mod_cast h1
  have hcross : (∑ i, (#(B.filter (G.Adj (v i))) : ℤ)) =
      ∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ) := by
    calc
      _ = ∑ j ∈ univ.image v, (#(B.filter (G.Adj j)) : ℤ) := by rw [sum_image hv.injOn]
      _ = _ := by rw [him]
  let m := (#C : ℤ)
  let Q := (2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
      2*(∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ))
  let D := max 0 Q
  have hm' : 0 < m := by unfold m; exact_mod_cast hm
  have hm2 : 0 < 2*m := by omega
  have hmean : 2*m * ((2*(k : ℤ)-m)*m + ∑ i, (#(E i) : ℤ) +
      2*(∑ i, (#(B.filter (G.Adj (v i))) : ℤ))) ≤ 2*D*m := by
    rw [hsum, hcross]
    calc
      _ = 2*m*Q := rfl
      _ ≤ 2*m*D := mul_le_mul_of_nonneg_left (le_max_right _ _) hm2.le
      _ = _ := by ring
  have hP' : ∀ i : Fin #C, (G.induce (B : Set V)).edgeSet.ncard +
      (∑ j ∈ univ.filter (fun j => q j + (if j < i then 3*d-1 else 0) < q i+d),
        #(B.filter (G.Adj (v j)))) ≤ P := by
    intro i
    let A := univ.filter (fun j => q j + (if j < i then 3*d-1 else 0) < q i+d)
    have hs : A.image v ⊆ C := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hmem j
    have hf : ∀ x ∈ A.image v, ∀ y ∈ A.image v, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb'',rfl⟩ := mem_image.mp hy
      exact arc_independent G v q ho hb' hgap i a ha b hb''
    have h := hP (A.image v) hs hf
    rw [sum_image hv.injOn] at h
    exact h
  obtain ⟨S,hS,hk',he⟩ := circle_sparse (P := P) (R := R) G B hm hd hk v hv hout
    q ho hb' hgap hP' D (2*m) hm2 hmean hbudget
  refine ⟨S, ?_, hk', he⟩
  intro x hx
  obtain ⟨i,rfl⟩ := hS x hx
  exact hmem i

set_option maxHeartbeats 1400000 in
/-- A reserve is split into B, paid during the sweep, and J, paid after
choosing the core window. P may charge only independent subsets of C.
R needs a bound on k-subsets of C, but it ignores all edges inside C. -/
theorem half_from_reserves {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B J : Finset V) {d k P R : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C)
    (hhalf : Fintype.card V ≤ 2*(#B+#J+k)+1)
    (hc : Disjoint C (B ∪ J)) (hj : Disjoint B J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hP : ∀ A : Finset V, A ⊆ C → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P)
    (hR : ∀ S : Finset V, S ⊆ C → #S = k →
      (G.induce (J : Set V)).edgeSet.ncard + (∑ j ∈ B, #(J.filter (G.Adj j))) +
        (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ R)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
        2 * (∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ)))
      25 * D^2 + 50 * ((P : ℤ) + R) * (2*m)^2 ≤ ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hcb : Disjoint C B := hc.mono_right subset_union_left
  have hcj : Disjoint C J := hc.mono_right subset_union_right
  obtain ⟨S, hs, hsk, hcost⟩ := core_select (R := R) G C B hm hd hk hcb p hb hG hP hbudget
  have hbs : Disjoint B S := hcb.symm.mono_right hs
  have hdj : Disjoint J (B ∪ S) := disjoint_union_right.mpr ⟨hj.symm,hcj.symm.mono_right hs⟩
  refine ⟨(↑(J ∪ (B ∪ S)) : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, card_union_of_disjoint hdj, card_union_of_disjoint hbs, hsk]
    omega
  · rw [inside_union G hdj, sum_union hbs]
    have hr := hR S hs hsk
    omega

lemma edge_empty {V : Type} [Fintype V] (G : SimpleGraph V) :
    (G.induce (↑(∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
  classical
  have h := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
  rw [sum_empty] at h
  omega

/-- Closed form when the k most expensive contacts with J have a known
total upper bound. No condition on the edges within J is imposed. -/
theorem half_from_contacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C J : Finset V) {d k L : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C)
    (hhalf : Fintype.card V ≤ 2*(#J+k)+1) (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hL : ∀ S : Finset V, S ⊆ C → #S = k → (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ L)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard)
      25 * D^2 + 50 * (((G.induce (J : Set V)).edgeSet.ncard : ℤ) + L) * (2*m)^2 ≤
        ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine half_from_reserves (P := 0) (R := (G.induce (J : Set V)).edgeSet.ncard + L)
    G C ∅ J hm hd hk (by simpa using hhalf) (by simpa using hc) (by simp) p hb hG ?_ ?_ ?_
  · intro A _ _
    rw [edge_empty]
    simp
  · intro S hS hk'
    rw [sum_empty, add_zero]
    exact Nat.add_le_add_left (hL S hS hk') _
  · simpa only [filter_empty, card_empty, Nat.cast_zero, sum_const_zero, mul_zero,
      add_zero, zero_add, Nat.cast_add] using hbudget

lemma independent_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (J : Finset V) (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    (G.induce (J : Set V)).edgeSet.ncard = 0 := by
  classical
  have h := two_mul_induce_edgeSet_ncard G J
  have h0 : (∑ x ∈ J, #(J.filter (G.Adj x))) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [card_eq_zero, filter_eq_empty_iff]
    exact hf x hx
  omega

set_option maxHeartbeats 1000000 in
/-- An independent reserve anticomplete to C forces a lower bound on the
number of edges of C. The estimate uses the order of C only. -/
lemma core_density {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C J : Finset V) {d : ℕ} (hm : 0 < #C) (hd : 1 ≤ d)
    (hsize : Fintype.card V ≤ 2*(#C+#J)+1)
    (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hsep : ∀ x ∈ C, ∀ y ∈ J, ¬ G.Adj x y) :
    5*(#C+2*#J)*#C < 10*(G.induce (C : Set V)).edgeSet.ncard + 3*Fintype.card V*#C := by
  have h0 := independent_zero G J hf
  have hsmall : 2*#J+1 < Fintype.card V := by
    by_contra! h
    have ht := hH (J : Set V) (by rw [Set.ncard_coe_finset]; omega)
    omega
  let k := Fintype.card V / 2 - #J
  have hk : k ≤ #C := by dsimp [k]; omega
  have hhalf : Fintype.card V ≤ 2*(#J+k)+1 := by dsimp [k]; omega
  have hL : ∀ S : Finset V, S ⊆ C → #S = k → (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ 0 := by
    intro S hs _
    exact le_of_eq (sum_eq_zero fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr
      (hsep x (hs hx))))
  by_contra! h
  have hnat : 5*(2*k*#C + 2*(G.induce (C : Set V)).edgeSet.ncard) ≤
      2*Fintype.card V*#C + 5*#C*#C := by
    have hkc := Nat.mul_le_mul_right (#C) (show 2*k+2*#J ≤ Fintype.card V by dsimp [k]; omega)
    linarith only [h,hkc]
  have hz : 5*(2*(k : ℤ)*#C + 2*(G.induce (C : Set V)).edgeSet.ncard) ≤
      2*(Fintype.card V : ℤ)*#C + 5*(#C : ℤ)*#C := by exact_mod_cast hnat
  let D := max 0 ((2*(k : ℤ)-#C)*#C + 2*(G.induce (C : Set V)).edgeSet.ncard)
  have hD : 5 * D ≤ (Fintype.card V : ℤ) * (2 * #C) := by
    dsimp only [D]
    rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 5)]
    apply max_le
    · rw [mul_zero]; positivity
    · linarith only [hz]
  have hD0 : 0 ≤ D := le_max_left _ _
  have hsq := pow_le_pow_left₀ (show 0 ≤ 5*D by positivity) hD 2
  obtain ⟨W, hw, he⟩ := half_from_contacts G C J hm hd hk hhalf hc p hb hG hL (by
    change 25 * D^2 + 50 * (((G.induce (J : Set V)).edgeSet.ncard : ℤ) + (0:ℕ)) *
      (2*(#C : ℤ))^2 ≤ _
    rw [h0]
    push_cast
    linarith only [hsq])
  exact (not_le_of_gt (hH W hw)) he

lemma edge_sub_total {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  have hsum : 2*G.edgeSet.ncard = ∑ v : V, #(univ.filter (G.Adj v)) := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro v _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext w
    simp
  have hU := two_mul_induce_edgeSet_ncard G univ
  have hc := edge_sub G (subset_univ C)
  omega

lemma edge_mono {V : Type} [Fintype V] (G H : SimpleGraph V)
    (h : ∀ x y, G.Adj x y → H.Adj x y) (U : Set V) :
    (G.induce U).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard := by
  classical
  have hG := two_mul_induce_edgeSet_ncard G U.toFinset
  have hH := two_mul_induce_edgeSet_ncard H U.toFinset
  rw [Set.coe_toFinset] at hG hH
  have hle : ∑ u ∈ U.toFinset, #(U.toFinset.filter (G.Adj u)) ≤
      ∑ u ∈ U.toFinset, #(U.toFinset.filter (H.Adj u)) := by
    apply sum_le_sum
    intro u _
    apply card_le_card
    intro v hv
    have hv' := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv'.1, h _ _ hv'.2⟩
  omega

end GammaWindowJan2
end

section
namespace GammaStabilityJan2
open Finset SimpleGraph GammaWindowJan2
open scoped Classical
private def Close {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃T:Set V,2*T.ncard+1≥ Fintype.card V ∧ 50*(G.induce T).edgeSet.ncard≤(Fintype.card V)^2

/-- All true edges are retained in a triangle-free completion; attachments away from the core
are otherwise unconstrained and need not form a Vega gadget. -/
private def Compatible {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃(H:SimpleGraph V)(C:Finset V)(d:ℕ)(p:V→ℕ),H.CliqueFree 3 ∧ (∀u v,G.Adj u v → H.Adj u v) ∧
 358*Fintype.card V≤359*C.card ∧ 1≤ d ∧ (∀u∈C,p u<3*d-1) ∧
 (∀u∈C,∀v∈C,H.Adj u v ↔ d≤(p v+(3*d-1)-p u)%(3*d-1) ∧ (p v+(3*d-1)-p u)%(3*d-1)<2*d)

/-- Exact integral square-completion budget. The excess at x=358/359 over 3961/10000
is 10359/1288810000. -/
theorem budget {n c e:ℕ}(hn:358*n≤359*c)(h:5*c*c<10*e+3*n*c):3961*n^2≤20000*e:=by
 have a:358*(n:ℤ)≤359*(c:ℤ):=by exact_mod_cast hn
 have b:5*(c:ℤ)*c<10*(e:ℤ)+3*n*c:=by exact_mod_cast h
 have A:0≤359*(c:ℤ)-358*(n:ℤ):=by linarith
 have B:0≤1795*(c:ℤ)+713*(n:ℤ):=by positivity
 have C:=mul_nonneg A B
 have nn:=sq_nonneg (n:ℤ)
 have claim:3961*(n:ℤ)^2≤20000*(e:ℤ):=by nlinarith only[b,C,nn]
 exact_mod_cast claim

theorem actual {V:Type}[Fintype V](G:SimpleGraph V)
 (dense:∀H:SimpleGraph V,H.CliqueFree 3 →3961*(Fintype.card V)^2≤20000*H.edgeSet.ncard →Close H)
 (witness:Compatible G):Close G:=by
 classical
 obtain ⟨H,C,d,p,tf,inc,frac,hd,hb,hm⟩:=witness
 obtain z|nz:=Nat.eq_zero_or_pos (Fintype.card V)
 · rcases dense H tf (by simp[z]) with ⟨U,sz,he⟩
   exact ⟨U,sz,(Nat.mul_le_mul_left 50 (edge_mono G H inc U)).trans he⟩
 have cp:0< C.card:=by omega
 have half:Fintype.card V≤2*(C.card+(∅:Finset V).card)+1:=by simp only[card_empty,add_zero];omega
 by_contra ng
 have nh:∀U:Set V,2*U.ncard+1≥ Fintype.card V→
     50*(H.induce U).edgeSet.ncard>(Fintype.card V)^2:=by
   intro U sz;by_contra! h
   exact ng ⟨U,sz,(Nat.mul_le_mul_left 50 (edge_mono G H inc U)).trans h⟩
 have h:=core_density H nh C ∅ cp hd half (by simp) p hb hm (by simp) (by simp)
 simp only[card_empty,mul_zero,add_zero]at h
 have he:=budget frac h
 have hg:=he.trans (Nat.mul_le_mul_left 20000 (edge_sub_total H C))
 obtain ⟨U,sz,good⟩:=dense H tf hg
 exact (not_le_of_gt (nh U sz)) good
end GammaStabilityJan2
end

section
namespace GammaReserveJan2
open Finset SimpleGraph GammaWindowJan2 GammaStabilityJan2
open scoped Classical
/-- A circular completed core, and an independent reserve isolated from it.
The variable complement edges on the right of the core are genuine graph edges. -/
private def certificate {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃(H:SimpleGraph V)(C J:Finset V)(d:ℕ)(p:V→ℕ),H.CliqueFree 3 ∧ (∀u v,G.Adj u v → H.Adj u v) ∧
 0< C.card ∧ 1≤ d ∧ Fintype.card V≤2*(C.card+J.card)+1 ∧ Disjoint C J ∧
 (∀u∈C,p u < 3*d-1) ∧ (∀u∈C,∀v∈C,H.Adj u v ↔ d≤(p v+(3*d-1)-p u)%(3*d-1) ∧ (p v+(3*d-1)-p u)%(3*d-1)<2*d) ∧
 (∀u∈J,∀v∈J,¬H.Adj u v) ∧ (∀u∈C,∀v∈J,¬H.Adj u v) ∧
 3961*(Fintype.card V)^2+6000*(Fintype.card V)*C.card ≤
 10000*(C.card+2*J.card)*C.card + 20000*(H.edgeSet.ncard-(H.induce (C:Set V)).edgeSet.ncard)

theorem reserve {V:Type}[Fintype V](G:SimpleGraph V)
 (dense:∀H:SimpleGraph V,H.CliqueFree 3 →3961*(Fintype.card V)^2≤20000*H.edgeSet.ncard →Close H)
 (wit:certificate G):Close G:=by
 classical
 obtain ⟨H,C,J,d,p,tf,inc,cp,hd,hs,dj,hb,hm,js,cs,bd⟩:=wit
 by_contra ng
 have nh:∀U:Set V,2*U.ncard+1≥ Fintype.card V →
   50*(H.induce U).edgeSet.ncard>(Fintype.card V)^2:=by
   intro U sz;by_contra! h
   exact ng ⟨U,sz,(Nat.mul_le_mul_left 50 (edge_mono G H inc U)).trans h⟩
 have h:=core_density H nh C J cp hd hs dj p hb hm js cs
 have dif:=Nat.sub_add_cancel (edge_sub_total H C)
 have hg:3961*(Fintype.card V)^2≤20000*H.edgeSet.ncard:=by
   nlinarith only[h,bd,dif]
 obtain ⟨U,sz,good⟩:=dense H tf hg
 exact (not_le_of_gt (nh U sz)) good
end GammaReserveJan2
end
open Finset SimpleGraph
private def LargeCircularMap {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃(C:Finset V)(d:ℕ)(p:V→ℕ),358*Fintype.card V≤359*C.card ∧ 1≤d ∧
 (∀u∈C,p u < 3*d-1) ∧ (∀u∈C,∀v∈C,G.Adj u v →
 d≤(p v+(3*d-1)-p u)%(3*d-1) ∧ (p v+(3*d-1)-p u)%(3*d-1) < 2*d)
/-- Large circular image exists, but neither a compatible completion nor a separated-reserve certificate is available. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    20000 * G.edgeSet.ncard < 3961 * (Fintype.card V)^2 →
    (Fintype.card V)^2 < 10 * G.edgeSet.ncard →
    ¬ GammaStabilityJan2.Compatible G → ¬ GammaReserveJan2.certificate G →
    LargeCircularMap G →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- There is not even a large circular image, and there is no separated-reserve certificate. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    20000 * G.edgeSet.ncard < 3961 * (Fintype.card V)^2 →
    (Fintype.card V)^2 < 10 * G.edgeSet.ncard →
    ¬ GammaStabilityJan2.Compatible G → ¬ GammaReserveJan2.certificate G →
    ¬ LargeCircularMap G →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5.H2 :=by
  intro small other V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den mid
  have hd:∀H:SimpleGraph V,H.CliqueFree 3 →3961*(Fintype.card V)^2≤20000*H.edgeSet.ncard → GammaStabilityJan2.Close H:=by
    intro H tf h
    obtain ⟨S,sz,se⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5.HighCap46.actual46 H tf h
    refine ⟨(S:Set V),?_,se⟩
    rw[Set.ncard_coe_finset,sz];omega
  by_cases ca:GammaStabilityJan2.Compatible G
  · exact GammaStabilityJan2.actual G hd ca
  by_cases cb:GammaReserveJan2.certificate G
  · exact GammaReserveJan2.reserve G hd cb
  by_cases hi:LargeCircularMap G
  · exact small V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den mid ca cb hi
  · exact other V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den mid ca cb hi

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R1
