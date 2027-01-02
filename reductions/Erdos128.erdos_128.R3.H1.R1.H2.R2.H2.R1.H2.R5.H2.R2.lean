import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5
import Mathlib
/-!
An actual finite sparse floor-half after deleting at most n/1945 arbitrary vertices to ANY Andrasfai homomorphic image, with no compatible triangle-free completion required. At radius n/697 any putative counterexample must already become C5-homomorphic after at most n/168 deletions. The proof takes the circular hull of the induced core only, bounds its degree defects by a cyclic-window average, and minimizes a five-cycle's total defect on that hull; the original graph can omit arbitrary allowed core edges. Credit @osvo #306596 for the circular order/window estimate, @iskamag for the shortest odd-walk contact lemmas, @JinhyeokYun for the maximum-degree-sum pentagon replacement principle and earlier quantitative C5-only stability work (#309054), and all authors of the merged pentagon-edits, floor-rounding and independence bounds in R3.H1.R1.H2.R2.H2.R1. @damred for the circular-hull transfer and explicit radii. Not the unrestricted Erdos 128 conjecture; no priority claim.
-/
-- Credit: @damred, @osvo, @iskamag, @JinhyeokYun
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2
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

end GammaStabilityJan2
end

section
namespace GammaFoldJan2
private def N(i:ℕ):ℕ:=3*i-1
private def Adj(i a b:ℕ):Prop:=(a+i≤ b ∧ b< a+2*i) ∨ (b+i≤ a ∧ a< b+2*i)
end GammaFoldJan2
end

section
namespace VegaRankJan2
lemma remF {p q N:ℕ}(h:p≤ q) (hq:q< N):
 (q+N-p)%N=q-p:=by
 have e:q+N-p=q-p+N:=by omega
 rw[e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
lemma remB {p q N:ℕ}(h:q< p) (hp:p< N):
 (q+N-p)%N=q+N-p:=Nat.mod_eq_of_lt (by omega)
end VegaRankJan2
end

section
namespace GammaPruneCountJan2
open Finset SimpleGraph
open scoped Classical
private noncomputable def row {V:Type}(F:SimpleGraph V)(u:V)(B:Finset V):Nat:=(B.filter (F.Adj u)).card
private noncomputable def inc {V:Type}(F:SimpleGraph V)(A B:Finset V):Nat:=∑u∈A,row F u B
lemma self0 {V:Type}(F:SimpleGraph V)(v:V):row F v {v}=0:=by
 classical
 simp[row]
lemma iUnion {V:Type}(F:SimpleGraph V)(A B C:Finset V)(dis:Disjoint A B):
 inc F (A∪B) C=inc F A C+inc F B C:=by
 classical
 unfold inc;rw[sum_union dis]
lemma iSym {V:Type}(F:SimpleGraph V)(A B:Finset V):inc F A B=inc F B A:=by
 classical
 unfold inc row
 simp only [card_filter]
 rw[sum_comm];apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro u hu
 rw[F.adj_comm]
lemma iUnionR {V:Type}(F:SimpleGraph V)(A B C:Finset V)(dis:Disjoint B C):
 inc F A (B∪C)=inc F A B+inc F A C:=by rw[iSym F A _,iUnion F B C A dis,iSym F B A,iSym F C A]
lemma iExpand {V:Type}(F:SimpleGraph V)(A B:Finset V)(dis:Disjoint A B):
 inc F (A∪B) (A∪B)=inc F A A+2*inc F A B+inc F B B:=by
 rw[iUnion F A B _ dis,iUnionR F A A B dis,iUnionR F B A B dis,iSym F B A];omega
lemma iMax {V:Type}(F:SimpleGraph V)(A B:Finset V)(m:Nat)(h:∀v∈A,row F v B≤ m):inc F A B≤ m*A.card:=by
 classical
 calc
  _≤ ∑_v∈A,m:=sum_le_sum h
  _=_:=by simp[mul_comm]
lemma iAvg {V:Type}(F:SimpleGraph V)(A B:Finset V)(m:Nat)(h:∀v∈A,5*row F v B≤2*m):5*inc F A B≤2*m*A.card:=by
 classical
 unfold inc;rw[mul_sum]
 calc
  _≤ ∑_v∈A,2*m:=sum_le_sum h
  _=_:=by simp[mul_comm]
lemma iErase {V:Type}(F:SimpleGraph V)(A:Finset V)(v:V)(hv:v∈A):
 inc F A A=inc F (A.erase v) (A.erase v)+2*row F v A:=by
 classical
 have dis:Disjoint ({v}:Finset V) (A.erase v):=by simp
 have union:({v}:Finset V)∪ A.erase v=A:=by simp [hv]
 have h:=iExpand F _ _ dis
 rw[union]at h
 have zz:inc F {v} {v}=0:=by simp[inc,self0]
 have ee:inc F {v} (A.erase v)=row F v A:=by
  simp only [inc,sum_singleton,row]
  congr 1;ext u;simp only[mem_filter,mem_erase]
  constructor
  · intro j;exact ⟨j.1.2,j.2⟩
  · intro j;refine ⟨⟨?_,j.1⟩,j.2⟩
    rintro rfl;exact F.loopless.irrefl _ j.2
 rw[zz,ee]at h;omega
lemma mantel {V:Type}(F:SimpleGraph V)(Y:Finset V)
 (tr:∀x∈Y,∀a∈Y,∀b∈Y,F.Adj x a→ F.Adj x b→¬F.Adj a b):
 2*inc F Y Y≤ Y.card^2:=by
 classical
 rcases Y.eq_empty_or_nonempty with rfl|non
 · simp[inc]
 obtain ⟨x,hx,maxx⟩:=exists_max_image Y (fun u=> row F u Y) non
 let A:=Y.filter (F.Adj x)
 let B:=Y\A
 have sub:A⊆Y:=filter_subset _ _
 have union:A∪B=Y:=union_sdiff_of_subset sub
 have dis:Disjoint A B:=disjoint_sdiff
 have aa:inc F A A=0:=by
  unfold inc;apply sum_eq_zero;intro a ha
  have ha':=mem_filter.mp ha
  apply card_eq_zero.mpr;apply filter_eq_empty_iff.mpr;intro b hb
  have hb':=mem_filter.mp hb
  exact tr x hx a ha'.1 b hb'.1 ha'.2 hb'.2
 have m:=iMax F B Y A.card (fun b hb=> maxx b (sdiff_subset hb))
 have dec:=iExpand F A B dis;rw[union,aa]at dec
 have eb:=iUnionR F B A B dis;rw[union,iSym F B A]at eb
 have cnt:=card_union_of_disjoint dis;rw[union]at cnt
 have sq:=sq_nonneg ((A.card:ℤ)-(B.card:ℤ))
 have u:(inc F Y Y:ℤ)≤2*(A.card*B.card):=by exact_mod_cast (show inc F Y Y≤2*(A.card*B.card) by omega)
 have c:(Y.card:ℤ)=A.card+B.card:=by exact_mod_cast cnt
 have ans:2*(inc F Y Y:ℤ)≤(Y.card:ℤ)^2:=by rw[c];nlinarith only[sq,u]
 exact_mod_cast ans
end GammaPruneCountJan2
end

section
namespace GammaSmallPaletteJan2
open Finset SimpleGraph GammaFoldJan2 GammaPruneCountJan2
open scoped Classical
private def Pent(a b:Fin 5):Prop:=a+1=b ∨ b+1=a
private instance pentDec(a b:Fin 5):Decidable (Pent a b):=by unfold Pent;infer_instance
lemma tri {i a b c:ℕ}(ea:GammaFoldJan2.Adj i a b)(eb:GammaFoldJan2.Adj i a c):¬GammaFoldJan2.Adj i b c:=by unfold GammaFoldJan2.Adj at *;omega
lemma circIff {i a b:ℕ}(pi:1≤ i)(ha:a< N i)(hb:b< N i):
 GammaFoldJan2.Adj i a b ↔ i≤(b+N i-a)%(N i) ∧ (b+N i-a)%(N i)<2*i:=by
 by_cases ord:a≤ b
 · rw[VegaRankJan2.remF ord hb];unfold GammaFoldJan2.Adj;unfold N at *;omega
 · rw[VegaRankJan2.remB (by omega) ha];unfold GammaFoldJan2.Adj;unfold N at *;omega
lemma rowCo {V:Type}(F:SimpleGraph V)(K:Finset V)(u:↥K):
 ((univ:Finset ↥K).filter ((F.induce (K:Set V)).Adj u)).card=row F u.val K:=by
 classical
 rw[←card_map (Function.Embedding.subtype (·∈K))]
 unfold row;congr 1;ext v
 simp only[mem_map,mem_filter,mem_univ,true_and,SimpleGraph.induce_adj,Function.Embedding.coe_subtype,Subtype.exists]
 constructor
 · rintro ⟨a,ma,ed,rfl⟩;exact ⟨ma,ed⟩
 · rintro ⟨ma,ed⟩;exact ⟨v,ma,ed,rfl⟩
end GammaSmallPaletteJan2
end

section
namespace GammaHullJan2
open Finset SimpleGraph GammaFoldJan2 GammaPruneCountJan2 GammaSmallPaletteJan2 GammaWindowJan2 GammaStabilityJan2
open scoped Classical
private def hull {V:Type}(C:Finset V)(i:ℕ)(p:V→ℕ):SimpleGraph V where
 Adj u v:=u∈C ∧ v∈C ∧ GammaFoldJan2.Adj i (p u) (p v)
 symm:=⟨by rintro u v ⟨hu,hv,ed⟩;exact ⟨hv,hu,ed.elim Or.inr Or.inl⟩⟩
 loopless:=⟨by intro u h;rcases h.2.2 with ⟨x,y⟩|⟨x,y⟩ <;> omega⟩
/-- The supergraph in the circle window need not be triangle-free.
Only the original graph and the auxiliary circular hull are used for independent sets. -/
theorem density {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)
 (C:Finset V)(cp:0< C.card)(half:Fintype.card V≤2*C.card+1)
 (i:ℕ)(hi:1≤ i)(p:V→ℕ)(hb:∀v∈C,p v< N i)
 (m:∀u∈C,∀v∈C,G.Adj u v → GammaFoldJan2.Adj i (p u) (p v)):
 5*C.card*C.card < 5*inc (hull C i p) C C +3*Fintype.card V*C.card:=by
 classical
 let F:=hull C i p
 let H:=G⊔F
 have incl(u v:V)(ed:G.Adj u v):H.Adj u v:=Or.inl ed
 have cg(u:V)(hu:u∈C)(v:V)(hv:v∈C):H.Adj u v ↔ GammaFoldJan2.Adj i (p u) (p v):=by
   constructor
   · rintro (e|e)
     · exact m u hu v hv e
     · exact e.2.2
   · intro e;exact Or.inr ⟨hu,hv,e⟩
 have nh:∀U:Set V,2*U.ncard+1≥ Fintype.card V →50*(H.induce U).edgeSet.ncard>(Fintype.card V)^2:=by
  intro U sz;by_contra! h
  exact ng ⟨U,sz,(Nat.mul_le_mul_left 50 (edge_mono G H incl U)).trans h⟩
 have q:=core_density H nh C ∅ cp hi (by simpa using half) (by simp) p hb
   (fun u hu v hv=> (cg u hu v hv).trans (circIff hi (hb u hu) (hb v hv))) (by simp) (by simp)
 simp only[card_empty,mul_zero,add_zero]at q
 have same:H.induce (C:Set V)=F.induce (C:Set V):=by
  ext u v
  constructor
  · intro e;exact ⟨u.property,v.property,(cg _ u.property _ v.property).mp e⟩
  · intro e;exact Or.inr e
 rw[same] at q
 have ie:2*(F.induce (C:Set V)).edgeSet.ncard=inc F C C:=two_mul_induce_edgeSet_ncard F C
 change 5*C.card*C.card<5*inc F C C+3*Fintype.card V*C.card
 omega
theorem cap {V:Type}[Fintype V](G:SimpleGraph V)(C:Finset V)(i:ℕ)(p:V→ℕ)
 (m:∀u∈C,∀v∈C,G.Adj u v → GammaFoldJan2.Adj i (p u) (p v))
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V):
 ∀v∈C,5*row (hull C i p) v C≤2*Fintype.card V:=by
 classical
 intro v _
 apply aa;intro a ha b hb ed
 have ea:=mem_filter.mp ha
 have eb:=mem_filter.mp hb
 exact tri ea.2.2.2 eb.2.2.2 (m _ ea.1 _ eb.1 ed)
theorem tr {V:Type}(C:Finset V)(i:ℕ)(p:V→ℕ):
 ∀v∈C,∀a∈C,∀b∈C,(hull C i p).Adj v a →(hull C i p).Adj v b→¬(hull C i p).Adj a b:=by
 intro v _ a _ b _ e f g;exact tri e.2.2 f.2.2 g.2.2
end GammaHullJan2
end

section
namespace GammaEditExceptionsJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2
open scoped Classical
theorem symm(a b:Fin 5):Pent a b ↔ Pent b a:=or_comm
theorem three:∀a:Fin 5,∑j:Fin 5,(if Pent a j then 0 else 1:ℕ)=3:=by
 decide +kernel
private noncomputable def paint {V:Type}(B:Finset V)(f:V→ Fin 5)(j:Fin 5)(v:V):Fin 5:=if v∈B then f v else j
private noncomputable def bad {V:Type}(G:SimpleGraph V)(f:V→ Fin 5)(u v:V):ℕ:=
 if G.Adj u v ∧ ¬Pent (f u) (f v) then 1 else 0
private noncomputable def faults {V:Type}[Fintype V](G:SimpleGraph V)(f:V→ Fin 5):ℕ:=
 ∑u:V,∑v:V,bad G f u v
private noncomputable def edge {V:Type}(G:SimpleGraph V)(u v:V):ℕ:=if G.Adj u v then 1 else 0
private noncomputable def load {V:Type}(G:SimpleGraph V)(L:Finset V)(u v:V):ℕ:=
 if u∈L then edge G u v else 0
theorem perPair {V:Type}[Fintype V](G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)
 (hom:∀a∈B,∀b∈B,G.Adj a b → Pent (f a) (f b))(u v:V):
 ∑j:Fin 5,bad G (paint B f j) u v≤3*(load G (univ\B) u v+load G (univ\B) v u):=by
 classical
 by_cases e:G.Adj u v
 · have e':=e.symm
   by_cases hu:u∈B <;> by_cases hv:v∈B
   · simp [bad,paint,load,hu,hv,e,hom _ hu _ hv e]
   · simp only[bad,paint,if_pos hu,if_neg hv,e,true_and,load,edge,mem_sdiff,mem_univ,true_and,
       not_true_eq_false,hu,hv,not_false_eq_true,if_false,if_true,e']
     simpa only[ite_not] using (le_of_eq (three (f u)))
   · simp only[bad,paint,if_neg hu,if_pos hv,e,true_and,load,edge,mem_sdiff,mem_univ,true_and,
       not_true_eq_false,hu,hv,not_false_eq_true,if_false,if_true,e']
     simp_rw[symm _ (f v)]
     simpa only[ite_not] using (le_of_eq (three (f v)))
   · have no(j:Fin 5):¬Pent j j:=by revert j;unfold Pent;decide +kernel
     simp[bad,paint,hv,hu,load,edge,e,e',no]
 · have e':¬G.Adj v u:=fun h=> e (h.symm)
   simp[bad,load,edge,e,e',ite_self]
theorem count {V:Type}[Fintype V](G:SimpleGraph V)(L:Finset V):
 (∑u:V,∑v:V,load G L u v)=inc G L univ:=by
 classical
 unfold inc row
 simp only[card_filter]
 let E(u:V):ℕ:=∑v:V,edge G u v
 have h(u:V):(∑v:V,load G L u v)=if u∈L then E u else 0:=by
   by_cases hu:u∈L <;> simp [load,E,hu]
 simp only[h,←sum_filter]
 simp [E,edge]
/-- One common colour on the exceptions suffices. -/
theorem colouring {V:Type}[Fintype V](G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)
 (hom:∀a∈B,∀b∈B,G.Adj a b → Pent (f a) (f b))
 (dg:∀u:V,5*row G u univ≤2*Fintype.card V)
 (size:480*((univ:Finset V)\B).card≤ Fintype.card V):
 ∃g:V→ Fin 5,1000*faults G g≤(Fintype.card V)^2:=by
 classical
 let L:Finset V:=univ\B
 let cost(j:Fin 5):ℕ:=faults G (paint B f j)
 have tot:∑j:Fin 5,cost j≤6*inc G L univ:=by
  change (∑j:Fin 5,∑u:V,∑v:V,bad G (paint B f j) u v)≤_
  rw[sum_comm];simp_rw[sum_comm (s:= (univ:Finset (Fin 5))) (t:= (univ:Finset V))]
  calc
   _≤∑u:V,∑v:V,3*(load G L u v+load G L v u):=sum_le_sum fun u _=> sum_le_sum fun v _=> perPair G B f hom u v
   _=6*inc G L univ:=by
     simp only[←mul_sum,sum_add_distrib]
     rw[sum_comm (f:=fun u v=> load G L v u),count G L]
     omega
 obtain ⟨j,_,mn⟩:=exists_min_image (univ:Finset (Fin 5)) cost univ_nonempty
 have le:∑_ :Fin 5,cost j≤∑j:Fin 5,cost j:=sum_le_sum mn
 have av:=iAvg G L univ (Fintype.card V) (fun u _=> dg u)
 have sl:480*L.card≤ Fintype.card V:=size
 have ml:=Nat.mul_le_mul_left (Fintype.card V) sl
 refine ⟨paint B f j,?_⟩
 change 1000*cost j≤_
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at le
 nlinarith only[tot,le,av,ml]
end GammaEditExceptionsJan2
end

section
namespace GammaDeletionBaseJan2
open Finset SimpleGraph GammaFoldJan2 GammaPruneCountJan2 GammaSmallPaletteJan2 GammaStabilityJan2
open scoped Classical
private def Near {V:Type}[Fintype V](m:ℕ)(G:SimpleGraph V):Prop:=
 ∃(C:Finset V)(i:ℕ)(p:V→ℕ),m*(Fintype.card V-C.card)≤ Fintype.card V ∧ 1≤ i ∧
 (∀v∈C,p v< N i) ∧ (∀u∈C,∀v∈C,G.Adj u v → GammaFoldJan2.Adj i (p u) (p v))
private def pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val
theorem pentNeg:∀ a b:Fin 5,(pentCycle a b=false ↔ ¬Pent a b):=by unfold Pent pentCycle;decide +kernel
theorem edCount {V:Type}[Fintype V](G:SimpleGraph V)(f:V→ Fin 5):
 (∑u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (f u) (f v)=false).card)=GammaEditExceptionsJan2.faults G f:=by
 classical
 simp only [GammaEditExceptionsJan2.faults,GammaEditExceptionsJan2.bad,card_filter,pentNeg]
theorem seedCap {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)
 (large:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→ Fintype.card V/2≤ I.card→ Close G)
 (seed:∀I:Finset V,2*Fintype.card V≤5*I.card → I.card≤ Fintype.card V/2 →
    ((G.induce (I:Set V)).edgeSet.ncard:ℚ)+(I.card:ℚ)*((Fintype.card V:ℚ)/2-I.card)/2≤(Fintype.card V:ℚ)^2/50 → Close G):
 ∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V:=by
 classical
 intro I ind;by_contra! h
 apply ng
 by_cases lo:Fintype.card V/2≤ I.card
 · exact large I ind lo
 · apply seed I (by omega) (by omega)
   have zero:G.induce (I:Set V)=⊥:=by
     ext x y;change G.Adj x.val y.val↔False;simp [ind _ x.property _ y.property]
   rw[zero];simp only[SimpleGraph.edgeSet_bot,Set.ncard_empty, Nat.cast_zero,zero_add]
   have dd:2*(Fintype.card V:ℚ)<5*(I.card:ℚ):=by exact_mod_cast h
   have b:0≤((I.card:ℚ)-2*Fintype.card V/5)*((I.card:ℚ)-Fintype.card V/10):=
     mul_nonneg (by linarith) (by linarith)
   nlinarith only[b]
theorem degree {V:Type}[Fintype V](G:SimpleGraph V)(tf:G.CliqueFree 3)
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V):
 ∀v:V,5*row G v univ≤2*Fintype.card V:=by
 classical
 intro v;apply aa;intro a ha b hb e
 exact (G.isIndepSet_neighborSet_of_triangleFree tf v) (mem_filter.mp ha).2 (mem_filter.mp hb).2 e.ne e
end GammaDeletionBaseJan2
end

section
namespace GammaClassesJan2
open Finset SimpleGraph GammaSmallPaletteJan2 GammaPruneCountJan2
open scoped Classical
private noncomputable def cls {V:Type}(B:Finset V)(f:V→ Fin 5)(i:Fin 5):Finset V:=B.filter fun v=> f v=i
lemma partition {V A:Type}[AddCommMonoid A](B:Finset V)(f:V→ Fin 5)(g:V→ A):
 (∑i,∑v∈cls B f i,g v)=∑v∈B,g v:=by
 classical
 unfold cls;simp only[sum_filter];rw[sum_comm];simp
lemma partitionCard {V:Type}(B:Finset V)(f:V→ Fin 5):(∑i,(cls B f i).card)=B.card:=by
 simpa using partition B f (fun _=>1:V→ℕ)
lemma pairMask:∀i a b:Fin 5,(a=i∨a=i+2)→(b=i∨b=i+2)→¬Pent a b:=by unfold Pent;decide +kernel
lemma pairCapLocal {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(n:ℕ)
 (aa:∀I:Finset V,I⊆B→(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*n)
 (hom:∀a∈B,∀b∈B,G.Adj a b → Pent (f a) (f b)):
 ∀i,5*((cls B f i).card+(cls B f (i+2)).card)≤2*n:=by
 classical
 intro i;let A:=cls B f i;let E:=cls B f (i+2)
 have mem(v:V)(h:v∈A∪E):v∈B ∧ (f v=i ∨ f v=i+2):=by
   rcases mem_union.mp h with h|h
   · exact ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
   · exact ⟨(mem_filter.mp h).1,Or.inr (mem_filter.mp h).2⟩
 have cp:=aa (A∪E) (fun x hx=>(mem x hx).1) (fun u hu v hv e=> pairMask i _ _ (mem u hu).2 (mem v hv).2 (hom _ (mem u hu).1 _ (mem v hv).1 e))
 have sep:Disjoint A E:=by
  apply Finset.disjoint_left.mpr;intro v hv he
  have h:i=i+2:=(mem_filter.mp hv).2.symm.trans (mem_filter.mp he).2
  revert h;fin_cases i <;> decide
 rwa[card_union_of_disjoint sep] at cp
lemma elementary(s:Fin 5→ℕ)(n:ℕ)(h:∀i,5*(s i+s (i+2))≤2*n):
 (∀i,5*(∑j,s j)≤5*s i+4*n) ∧ (∀i,5*(s (i+1)+s (i+4))≤2*n):=by
 have h0:5*(s 0+s 2)≤2*n:=h 0
 have h1:5*(s 1+s 3)≤2*n:=h 1
 have h2:5*(s 2+s 4)≤2*n:=h 2
 have h3:5*(s 3+s 0)≤2*n:=h 3
 have h4:5*(s 4+s 1)≤2*n:=h 4
 constructor
 · intro i;rw[Fin.sum_univ_five];fin_cases i
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 0+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 1+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 2+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 3+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 4+4*n;omega
 · intro i;fin_cases i
   · change 5*(s 1+s 4)≤2*n;omega
   · change 5*(s 2+s 0)≤2*n;omega
   · change 5*(s 3+s 1)≤2*n;omega
   · change 5*(s 4+s 2)≤2*n;omega
   · change 5*(s 0+s 3)≤2*n;omega
end GammaClassesJan2
end

section
/- The shortest-odd-walk lemmas below are @iskamag's merged R2 mathematics,
   as credited and reproduced in merged #429520. -/
namespace GammaOddWalkJan2
open Finset SimpleGraph
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]
lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, Nat.not_even_iff_odd.mp hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := Nat.find hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    Nat.find_spec hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => Nat.find_min hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩
lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((Finset.range L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((Finset.range L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := Finset.mem_filter.mp (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := Finset.mem_range.mp ha.1
    have hbL := Finset.mem_range.mp hb.1
    have hcL := Finset.mem_range.mp hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp ho1
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm

end GammaOddWalkJan2
end

section
namespace GammaHighPentJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2
open scoped Classical
theorem pent {W:Type}[Fintype W](H:SimpleGraph W)(tri:H.CliqueFree 3)(nb:¬H.Colorable 2)
 (de:∀v:W,2*Fintype.card W<7*row H v univ):
 ∃t:Fin 5→ W,∀i,H.Adj (t i) (t (i+1)):=by
 classical
 obtain ⟨L,odd,L5,minimal,g,loop,adj,_,_⟩:=GammaOddWalkJan2.exists_shortest_odd_walk_of_nonbip H tri nb
 have lb:(∑_i∈range L,2*Fintype.card W)<∑i∈range L,7*row H (g i) univ:=
  sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) (fun i _=> de (g i))
 have swap:(∑i∈range L,row H (g i) univ)=∑x:W,((range L).filter (fun j=> H.Adj x (g j))).card:=by
   unfold row;simp only[card_filter];rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro i _;rw[H.adj_comm]
 have top:(∑x:W,((range L).filter (fun j=> H.Adj x (g j))).card)≤∑_x:W,2:=
  sum_le_sum fun x _=> GammaOddWalkJan2.shortest_odd_walk_deg_le_two H tri odd L5 minimal loop adj x
 simp only[sum_const,card_range,nsmul_eq_mul]at lb
 simp only[sum_const,card_univ,nsmul_eq_mul]at top
 rw[←mul_sum,swap]at lb
 have ls:L<7:=by
  by_contra! h
  have v:=Nat.mul_le_mul_right (2*Fintype.card W) h
  nlinarith only[v,lb,top]
 have e:L=5:=by obtain ⟨k,h⟩:=odd;omega
 refine ⟨fun i=> g i.val,?_⟩
 intro i;fin_cases i
 · exact adj 0 (by omega)
 · exact adj 1 (by omega)
 · exact adj 2 (by omega)
 · exact adj 3 (by omega)
 · have q:=adj 4 (by omega);rw[show 4+1=L by omega,loop]at q;exact q
private noncomputable def gap {V:Type}(F:SimpleGraph V)(C:Finset V)(n:ℕ)(v:V):ℚ:=2*(n:ℚ)/5-(row F v C:ℚ)
theorem totalGap {V:Type}(F:SimpleGraph V)(C:Finset V)(n:ℕ):
 (∑v∈C,gap F C n v)=2*(n:ℚ)*C.card/5-inc F C C:=by
 unfold gap inc;simp only[sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_sum];ring
theorem smallGap {V:Type}(F:SimpleGraph V)(C:Finset V){n d:ℕ}(cn:C.card+d=n)
 (dense:5*C.card*C.card<5*inc F C C+3*n*C.card):
 (∑v∈C,gap F C n v)<(C.card:ℚ)*d:=by
 rw[totalGap]
 have a:5*(C.card:ℚ)*C.card<5*inc F C C+3*n*C.card:=by exact_mod_cast dense
 have b:(C.card:ℚ)+d=n:=by exact_mod_cast cn
 rw[←b]at a ⊢;nlinarith only[a]
theorem bipCap {V:Type}(F:SimpleGraph V)(C K:Finset V)(sub:K⊆C)(n:ℕ)
 (alpha:∀A:Finset V,A⊆C→(∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*n)
 (large:4*n<5*K.card):¬(F.induce (K:Set V)).Colorable 2:=by
 classical
 rintro ⟨col⟩
 let lab(x:V):Fin 2:=if hx:x∈K then col ⟨x,hx⟩ else 0
 let S(i:Fin 2):Finset V:=K.filter fun x=> lab x=i
 have small(i:Fin 2):5*(S i).card≤2*n:=by
   apply alpha _ ((filter_subset _ _).trans sub);intro a ha b hb ed
   have x:=mem_filter.mp ha;have y:=mem_filter.mp hb
   have d:(F.induce (K:Set V)).Adj ⟨a,x.1⟩ ⟨b,y.1⟩:=ed
   apply col.valid d
   have eq:lab a=lab b:=x.2.trans y.2.symm
   simpa only[lab,dif_pos x.1,dif_pos y.1] using eq
 have join:S 0∪S 1=K:=by
   ext x;simp only[S,mem_union,mem_filter];constructor
   · rintro (h|h) <;> exact h.1
   · intro k;rcases (show lab x=0 ∨ lab x=1 by omega) with z|z
     · exact Or.inl ⟨k,z⟩
     · exact Or.inr ⟨k,z⟩
 have dis:Disjoint (S 0) (S 1):=by
   apply Finset.disjoint_left.mpr;intro x h g
   have q:(0:Fin 2)=1:=(mem_filter.mp h).2.symm.trans (mem_filter.mp g).2
   exact (by decide : (0:Fin 2)≠1) q
 have sz:=card_union_of_disjoint dis;rw[join]at sz
 have a:=small 0;have b:=small 1;omega
theorem initial {V:Type}(F:SimpleGraph V)(C:Finset V){n d:ℕ}(np:0< n)(cn:C.card+d=n)(rad:697*d≤ n)
 (dense:5*C.card*C.card<5*inc F C C+3*n*C.card)
 (alpha:∀A:Finset V,A⊆C→(∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*n)
 (cap:∀v∈C,5*row F v C≤2*n)
 (tri:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b):
 ∃t:Fin 5→ V,(∀i,t i∈C) ∧ (∀i,F.Adj (t i) (t (i+1))) ∧ (∑i,gap F C n (t i))≤(n:ℚ)/10:=by
 classical
 let K:=C.filter fun x=>19*n≤50*row F x C
 let B:=C\K
 have sub:K⊆C:=filter_subset _ _
 have join:K∪B=C:=union_sdiff_of_subset sub
 have dis:Disjoint K B:=disjoint_sdiff
 have sizes:=card_union_of_disjoint dis;rw[join]at sizes
 have gnn(v:V)(hv:v∈C):0≤ gap F C n v:=by
   have h:5*(row F v C:ℚ)≤2*n:=by exact_mod_cast cap v hv
   unfold gap;linarith
 have bad:B.card≤50*d:=by
   have su:(∑_v∈B,(n:ℚ)/50)≤∑v∈B,gap F C n v:=by
    apply sum_le_sum;intro v hv
    have q:=mem_sdiff.mp hv
    have low:50*row F v C<19*n:=by by_contra! h;exact q.2 (mem_filter.mpr ⟨q.1,h⟩)
    have c:50*(row F v C:ℚ)<19*n:=by exact_mod_cast low
    unfold gap;linarith
   have bd:∑v∈B,gap F C n v≤∑v∈C,gap F C n v:=sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x hx _=> gnn x hx)
   have q:=smallGap F C cn dense
   simp only[sum_const,nsmul_eq_mul]at su
   have c:(C.card:ℚ)≤ n:=by exact_mod_cast (show C.card≤ n by omega)
   have nn:0<(n:ℚ):=by exact_mod_cast np
   have le:0≤(d:ℚ):=by positivity
   have e:(n:ℚ)*B.card≤ n*(50*(d:ℚ)):=by nlinarith only[su,bd,q,mul_le_mul_of_nonneg_right c le]
   exact_mod_cast (le_of_mul_le_mul_left e nn)
 have ht:(F.induce (K:Set V)).CliqueFree 3:=by
   intro s hs
   obtain ⟨a,b,c,ab,ac,bc,_⟩:=SimpleGraph.is3Clique_iff.mp hs
   exact tri _ (sub a.property) _ (sub b.property) _ (sub c.property) ab ac bc
 have nb:=bipCap F C K sub n alpha (by omega)
 have deg(x:↥K):2*Fintype.card ↥K<7*row (F.induce (K:Set V)) x univ:=by
   rw[Fintype.card_coe]
   change 2*K.card<7*((univ:Finset ↥K).filter ((F.induce (K:Set V)).Adj x)).card
   rw[rowCo]
   have h:19*n≤50*row F x C:=(mem_filter.mp x.property).2
   have eq:row F x C=row F x K+row F x B:=by
     unfold row
     conv_lhs=> rw[←join,filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
   have le:row F x B≤ B.card:=card_le_card (filter_subset _ _)
   omega
 obtain ⟨t,good⟩:=pent _ ht nb deg
 refine ⟨fun i=>(t i).val,fun i=> sub (t i).property,good,?_⟩
 calc
  _≤ ∑_i:Fin 5,(n:ℚ)/50:=sum_le_sum fun i _=> by
   have h:19*n≤50*row F (t i).val C:=(mem_filter.mp (t i).property).2
   have g:19*(n:ℚ)≤50*(row F (t i).val C:ℚ):=by exact_mod_cast h
   unfold gap;linarith
  _=_:=by simp;ring
end GammaHighPentJan2
end

section
namespace GammaPentagonCoreJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2
open scoped Classical
private def legal (A:Finset (Fin 5)):Prop:=∀i,i∈A→ i+1∉A
private def centre(A:Finset (Fin 5)):Fin 5:=
 if 4∈A ∧ 1∈A then 0 else if 0∈A ∧ 2∈A then 1 else if 1∈A ∧ 3∈A then 2 else if 2∈A ∧ 4∈A then 3 else 4
theorem cap:∀A:Finset (Fin 5),legal A→ A.card≤2:=by unfold legal;decide +kernel
theorem codes:∀A B:Finset (Fin 5),legal A→ legal B→ A.card=2→ B.card=2→
 Disjoint A B→ Pent (centre A) (centre B):=by unfold legal Pent centre;decide +kernel
private noncomputable def sig {V:Type}(F:SimpleGraph V)(t:Fin 5→ V)(v:V):Finset (Fin 5):=univ.filter fun i=> F.Adj v (t i)
theorem named {V:Type}(F:SimpleGraph V)(C:Finset V)(t:Fin 5→ V)(ht:∀i,t i∈C)
 (cyc:∀i,F.Adj (t i) (t (i+1)))
 (tri:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b):
 let B:=C.filter fun x=>(sig F t x).card=2
 (∑i,row F (t i) C)≤ C.card+B.card ∧
  ∀u∈B,∀v∈B,F.Adj u v → Pent (centre (sig F t u)) (centre (sig F t v)):=by
 classical
 let P:=sig F t
 have ok(v:V)(hv:v∈C):legal (P v):=by
   intro i h1 h2
   exact tri v hv _ (ht i) _ (ht (i+1)) (mem_filter.mp h1).2 (mem_filter.mp h2).2 (cyc i)
 let B:=C.filter fun v=>(P v).card=2
 let L:=C\B
 have sub:B⊆C:=filter_subset _ _
 have join:B∪L=C:=union_sdiff_of_subset sub
 have dis:Disjoint B L:=disjoint_sdiff
 have size:=card_union_of_disjoint dis;rw[join]at size
 have each(v:V)(inL:v∈L):(P v).card≤1:=by
  have ae:=mem_sdiff.mp inL
  have nc:(P v).card≠2:=fun e=> ae.2 (mem_filter.mpr ⟨ae.1,e⟩)
  have ub:=cap (P v) (ok v ae.1);omega
 have ss:∑i,row F (t i) C=∑v∈C,(P v).card:=by
  unfold row;dsimp only[P,sig];simp only[card_filter,mem_univ,true_and]
  rw[sum_comm];apply sum_congr rfl;intro v _;apply sum_congr rfl;intro i _;rw[F.adj_comm]
 have a:∑v∈L,(P v).card≤ L.card:=calc
  _≤ ∑_v∈L,1:=sum_le_sum each
  _=_:=by simp
 have b:∑v∈B,(P v).card=2*B.card:=calc
  _=∑_v∈B,2:=sum_congr rfl (fun v hv=> (mem_filter.mp hv).2)
  _=_:=by simp[mul_comm]
 have sj: (∑v∈C,(P v).card)=2*B.card+∑v∈L,(P v).card:=by
  calc _=∑v∈B∪L,(P v).card:=by rw[join]
       _=_:=by rw[sum_union dis,b]
 refine ⟨?_,?_⟩
 · change (∑i,row F (t i) C)≤ C.card+B.card;omega
 · intro u hu v hv e
   apply codes _ _ (ok u (sub hu)) (ok v (sub hv)) (mem_filter.mp hu).2 (mem_filter.mp hv).2
   apply Finset.disjoint_left.mpr;intro j ju jv
   exact tri (t j) (ht j) u (sub hu) v (sub hv) (mem_filter.mp ju).2.symm (mem_filter.mp jv).2.symm e
theorem extract {V:Type}(F:SimpleGraph V)(C:Finset V)(t:Fin 5→ V)(ht:∀i,t i∈C)
 (cyc:∀i,F.Adj (t i) (t (i+1)))
 (tri:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b):
 ∃B:Finset V,B⊆C ∧ (∑i,row F (t i) C)≤ C.card+B.card ∧
  ∃f:V→ Fin 5,∀u∈B,∀v∈B,F.Adj u v → Pent (f u) (f v):=by
 classical
 obtain ⟨h,hh⟩:=named F C t ht cyc tri
 exact ⟨_,filter_subset _ _,h,_,hh⟩
end GammaPentagonCoreJan2
end

section
namespace GammaMaxPentJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaHighPentJan2 GammaPentagonCoreJan2 GammaClassesJan2
open scoped Classical
theorem own:∀A:Finset (Fin 5),legal A→ A.card=2→∀i j,centre A=i→ Pent i j→ j∈A:=by
 unfold legal Pent centre;decide +kernel
theorem valUpdate {V:Type}(t:Fin 5→ V)(g:V→ℚ)(i:Fin 5)(x:V):
 (∑j,g ((Function.update t i x) j))=(∑j,g (t j))-g (t i)+g x:=by
 classical
 have add(j:Fin 5):g ((Function.update t i x) j)=g (t j)+(if j=i then g x-g (t i) else 0):=by
   by_cases h:j=i
   · subst j;simp
   · simp[h]
 simp_rw[add];rw[sum_add_distrib];simp;ring
theorem replacePent {V:Type}(F:SimpleGraph V)(t:Fin 5→ V)(cyc:∀j,F.Adj (t j) (t (j+1)))
 (i:Fin 5)(x:V)(contact:∀j,Pent i j→ F.Adj x (t j)):
 ∀j,F.Adj ((Function.update t i x) j) ((Function.update t i x) (j+1)):=by
 classical
 intro j;by_cases eq:j=i
 · subst j;rw[Function.update_self,Function.update_of_ne (show i+1≠ i by fin_cases i <;> decide)]
   exact contact _ (Or.inl rfl)
 · rw[Function.update_of_ne eq];by_cases nx:j+1=i
   · rw[nx,Function.update_self];exact (contact _ (Or.inr nx)).symm
   · rw[Function.update_of_ne nx];exact cyc _
/-- A minimum total degree-defect pentagon in the circular hull controls its
entire exceptional set. Only independent sets and a true pentagon are assumed. -/
theorem pressure {V:Type}[Fintype V](F:SimpleGraph V)(C:Finset V)(n d:ℕ)(cn:C.card+d=n)
 (tri:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b)
 (cap:∀v∈C,5*row F v C≤2*n)
 (cd:∀A:Finset V,A⊆C→(∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*n)
 (den:5*C.card*C.card<5*inc F C C+3*n*C.card)
 (start:∃t:Fin 5→ V,(∀i,t i∈C) ∧ (∀i,F.Adj (t i) (t (i+1))) ∧ (∑i,gap F C n (t i))≤(n:ℚ)/10):
 ∃(B:Finset V)(f:V→ Fin 5),B⊆C ∧ (∀u∈B,∀v∈B,F.Adj u v → Pent (f u) (f v)) ∧
   let z:ℚ:=(n:ℚ)-B.card
   z≤(n:ℚ)/10 ∧ (z+d)*((n:ℚ)/5-z)<((n:ℚ)-d)*d:=by
 classical
 let q:=gap F C n
 let cost(t:Fin 5→ V):ℚ:=∑i,q (t i)
 let pool:Finset (Fin 5→ V):=univ.filter fun t=>(∀i,t i∈C) ∧ ∀i,F.Adj (t i) (t (i+1))
 obtain ⟨t0,ht0,hc0,ho0⟩:=start
 have ini:t0∈pool:=mem_filter.mpr ⟨mem_univ _,ht0,hc0⟩
 obtain ⟨t,tm,least⟩:=exists_min_image pool cost ⟨t0,ini⟩
 have tt: (∀i,t i∈C) ∧ ∀i,F.Adj (t i) (t (i+1)):=(mem_filter.mp tm).2
 let B:=C.filter fun x=>(sig F t x).card=2
 let f:=fun x=> centre (sig F t x)
 have sub:B⊆C:=filter_subset _ _
 obtain ⟨rs,hom⟩:=named F C t tt.1 tt.2 tri
 change (∑i,row F (t i) C)≤ C.card+B.card at rs
 change ∀u∈B,∀v∈B,F.Adj u v → Pent (f u) (f v) at hom
 let z:ℚ:=(n:ℚ)-B.card
 have cnQ:(C.card:ℚ)+d=n:=by exact_mod_cast cn
 have qnn(x:V)(hx:x∈C):0≤ q x:=by
   have h:5*(row F x C:ℚ)≤2*n:=by exact_mod_cast cap x hx
   dsimp[q,gap];linarith
 have rn:(∑i,(row F (t i) C:ℚ))≤(C.card:ℚ)+B.card:=by exact_mod_cast rs
 have cc:cost t=2*(n:ℚ)-(∑i,(row F (t i) C:ℚ)):=by
   dsimp only[cost,q,gap];rw[sum_sub_distrib];simp;ring
 have low:z+d≤ cost t:=by dsimp[z];linarith
 have top:cost t≤(n:ℚ)/10:=(least _ ini).trans ho0
 have zn:z≤(n:ℚ)/10:=by linarith [show (0:ℚ)≤ d by positivity]
 have cp i:5*((cls B f i).card+(cls B f (i+2)).card)≤2*n:=by
   apply pairCapLocal F B f n _ hom
   intro A Aof ha;exact cd A (Aof.trans sub) ha
 have lim(i:Fin 5):(n:ℚ)/5-z≤(cls B f i).card:=by
   have h:=(elementary (fun k=>(cls B f k).card) n cp).1 i
   rw[partitionCard]at h
   have hh:5*(B.card:ℚ)≤5*(cls B f i).card+4*n:=by exact_mod_cast h
   dsimp[z];linarith
 have rep(i:Fin 5)(x:V)(hx:x∈cls B f i):q (t i)≤ q x:=by
   have xb:=mem_filter.mp hx
   change x∈B ∧ f x=i at xb
   have k:=mem_filter.mp xb.1
   have legalx:legal (sig F t x):=by
     intro u a b
     exact tri x k.1 _ (tt.1 u) _ (tt.1 (u+1)) (mem_filter.mp a).2 (mem_filter.mp b).2 (tt.2 u)
   have contact(j:Fin 5)(h:Pent i j):F.Adj x (t j):=(mem_filter.mp (own _ legalx k.2 i j xb.2 h)).2
   have inC(j:Fin 5):(Function.update t i x) j∈C:=by
     by_cases eq:j=i
     · subst j;simpa using k.1
     · rw[Function.update_of_ne eq];exact tt.1 _
   have good:Function.update t i x∈pool:=mem_filter.mpr ⟨mem_univ _,inC,replacePent F t tt.2 i x contact⟩
   have h:=least _ good
   change (∑j,q (t j))≤∑j,q ((Function.update t i x) j) at h
   rw[valUpdate]at h;linarith
 have L(i:Fin 5):q (t i)*((n:ℚ)/5-z)≤∑x∈cls B f i,q x:=calc
   _≤ q (t i)*(cls B f i).card:=mul_le_mul_of_nonneg_left (lim i) (qnn _ (tt.1 i))
   _=∑_x∈cls B f i,q (t i):=by simp[mul_comm]
   _≤_:=sum_le_sum (rep i)
 have mass:=sum_le_sum (s:=univ) (fun i _=> L i)
 rw[←sum_mul,partition]at mass
 have grow:∑x∈B,q x≤∑x∈C,q x:=sum_le_sum_of_subset_of_nonneg sub (fun x hx _=> qnn x hx)
 have budget:∑x∈C,q x<(C.card:ℚ)*d:=smallGap F C cn den
 have l:0≤(n:ℚ)/5-z:=by linarith [show (0:ℚ)≤ n by positivity]
 have prod:=mul_le_mul_of_nonneg_right low l
 refine ⟨B,f,sub,hom,zn,?_⟩
 change (z+d)*((n:ℚ)/5-z)<((n:ℚ)-d)*d
 have eq:(n:ℚ)-d=C.card:=by linarith
 rw[eq];exact lt_of_le_of_lt (prod.trans (mass.trans grow)) budget
end GammaMaxPentJan2
end

section
namespace GammaMaxScalarJan2
private def f(z r:ℚ):ℚ:=(z+r)*(1/5-z)-r*(1-r)
theorem bound {z r a R:ℚ}(rz:0≤ r)(rr:r≤ R)(zz:0≤ z)(zt:z≤1/10)(pay:f z r<0)
 (q:0≤ a)(lt:a<1/10)(u:R≤1/10)(ea:0< f a R)(eb:0< f (1/10) R):z< a:=by
 by_contra! h
 have left:0≤4/5+z-r-R:=by linarith
 have mono:f z R≤ f z r:=by unfold f;nlinarith only[mul_nonneg (sub_nonneg.mpr rr) left]
 have ch:(1/10-a)*f z R=(1/10-z)*f a R+(z-a)*f (1/10) R+
       (1/10-a)*(z-a)*(1/10-z):=by unfold f;ring
 have pos:0≤(1/10-a)*f z R:=by
   rw[ch];exact add_nonneg (add_nonneg (mul_nonneg (by linarith) ea.le) (mul_nonneg (by linarith) eb.le))
       (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
 have neg:0>(1/10-a)*f z R:=mul_neg_of_pos_of_neg (sub_pos.mpr lt) (lt_of_le_of_lt mono pay)
 linarith
theorem scaled {n d z R a:ℚ}(np:0< n)(dp:0≤ d)(zp:0≤ z)(dn:d≤ n*R)(zt:z≤ n/10)
 (pay:(z+d)*(n/5-z)<(n-d)*d)(aa:0≤ a)(al:a<1/10)(ru:R≤1/10)
 (ep:0< f a R)(et:0< f (1/10) R):z< n*a:=by
 have d0:0≤ d/n:=div_nonneg dp np.le
 have dr:d/n≤ R:=(div_le_iff₀ np).mpr (by linarith)
 have z0:0≤ z/n:=div_nonneg zp np.le
 have zl:z/n≤1/10:=(div_le_iff₀ np).mpr (by linarith)
 have eq: f (z/n) (d/n)=((z+d)*(n/5-z)-(n-d)*d)/n^2:=by
   unfold f;field_simp <;> ring
 have p:f (z/n) (d/n)<0:=by rw[eq];exact div_neg_of_neg_of_pos (sub_neg.mpr pay) (sq_pos_of_pos np)
 have h:=bound d0 dr z0 zl p aa al ru ep et
 have h':= (div_lt_iff₀ np).mp h
 linarith
theorem loose {n d z:ℚ}(np:0< n)(dp:0≤ d)(zp:0≤ z)(dn:1945*d≤ n)(zt:z≤ n/10)
 (pay:(z+d)*(n/5-z)<(n-d)*d):480*z< n:=by
 have q:=scaled (z:=z) (R:=1/1945) (a:=1/480) np dp zp (by linarith) zt pay (by norm_num) (by norm_num)
  (by norm_num) (by norm_num[f]) (by norm_num[f])
 linarith
theorem sharp {n d z:ℚ}(np:0< n)(dp:0≤ d)(zp:0≤ z)(dn:697*d≤ n)(zt:z≤ n/10)
 (pay:(z+d)*(n/5-z)<(n-d)*d):168*z< n:=by
 have q:=scaled (z:=z) (R:=1/697) (a:=1/168) np dp zp (by linarith) zt pay (by norm_num) (by norm_num)
  (by norm_num) (by norm_num[f]) (by norm_num[f])
 linarith
end GammaMaxScalarJan2
end

section
namespace GammaStrongDeletionJan2
open Finset SimpleGraph GammaFoldJan2 GammaPruneCountJan2 GammaSmallPaletteJan2 GammaStabilityJan2 GammaDeletionBaseJan2
open scoped Classical
theorem extract {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V)
 (C:Finset V)(i:ℕ)(p:V→ℕ)(hi:1≤ i)(hb:∀v∈C,p v< N i)
 (m:∀u∈C,∀v∈C,G.Adj u v → GammaFoldJan2.Adj i (p u) (p v))
 (r k:ℕ)(rad:r*(Fintype.card V-C.card)≤ Fintype.card V)(r697:697≤ r)
 (scalar:∀n d z:ℚ,0< n →0≤ d →0≤ z →(r:ℚ)*d≤ n → z≤ n/10 →
   (z+d)*(n/5-z)<(n-d)*d →(k:ℚ)*z< n):
 ∃(B:Finset V)(f:V→ Fin 5),(∀u∈B,∀v∈B,G.Adj u v→ Pent (f u) (f v)) ∧ k*((univ:Finset V)\B).card≤ Fintype.card V:=by
 classical
 let n:=Fintype.card V
 let d:=n-C.card
 let F:=GammaHullJan2.hull C i p
 have nc:C.card≤ n:=card_le_univ C
 have cn:C.card+d=n:=by unfold d;omega
 have rd:r*d≤ n:=rad
 have bound:697*d≤ n:=(Nat.mul_le_mul_right d r697).trans rd
 have np:0< n:=by
  by_contra! h;apply ng;refine ⟨∅,by simp[n] at h;omega,?_⟩
  have zz:G.induce (∅:Set V)=⊥:=Subsingleton.elim _ _
  rw[zz,SimpleGraph.edgeSet_bot,Set.ncard_empty,mul_zero];omega
 have den:=GammaHullJan2.density G ng C (by omega) (by omega) i hi p hb m
 have cp:=GammaHullJan2.cap G C i p m aa
 have tr:=GammaHullJan2.tr C i p
 have cd(A:Finset V)(hc:A⊆C)(ind:∀a∈A,∀b∈A,¬F.Adj a b):5*A.card≤2*n:=by
   apply aa
   intro a ha b hb ed;exact ind _ ha _ hb ⟨hc ha,hc hb,m a (hc ha) b (hc hb) ed⟩
 obtain ⟨B,f,bc,hom,top,pay⟩:=GammaMaxPentJan2.pressure F C n d cn tr cp cd den
    (GammaHighPentJan2.initial F C np cn bound den cd cp tr)
 have bn:B.card≤ n:=card_le_univ B
 have ra:(r:ℚ)*d≤ n:=by exact_mod_cast rd
 have zz:0≤(n:ℚ)-B.card:=sub_nonneg.mpr (by exact_mod_cast bn)
 have result:=scalar n d _ (by exact_mod_cast np) (by positivity) zz ra top pay
 refine ⟨B,f,fun u hu v hv e=> hom _ hu _ hv ⟨bc hu,bc hv,m _ (bc hu) _ (bc hv) e⟩,?_⟩
 rw[card_sdiff_of_subset (subset_univ _),card_univ]
 have rQ:(k:ℚ)*((n-B.card:ℕ):ℚ)< n:=by rw[Nat.cast_sub bn];exact result
 exact_mod_cast rQ.le
theorem looseActual {V:Type}[Fintype V](G:SimpleGraph V)(tf:G.CliqueFree 3)(near:Near 1945 G)
 (ia:¬Close G→∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V)
 (edit:∀g:V→ Fin 5,1000*(∑u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (g u) (g v)=false).card)≤(Fintype.card V)^2→ Close G):
 Close G:=by
 classical
 by_contra ng
 have aa:=ia ng
 obtain ⟨C,i,p,rad,hi,hb,hm⟩:=near
 obtain ⟨B,f,hom,sz⟩:=extract G ng aa C i p hi hb hm 1945 480 rad (by decide)
  (fun _ _ _ a b c d e h=> GammaMaxScalarJan2.loose a b c d e h)
 obtain ⟨g,b⟩:=GammaEditExceptionsJan2.colouring G B f hom (degree G tf aa) sz
 exact ng (edit g (by rw[edCount];exact b))
theorem sharpCore {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)(near:Near 697 G)
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V):
 ∃(B:Finset V)(f:V→ Fin 5),(∀u∈B,∀v∈B,G.Adj u v→ Pent (f u) (f v)) ∧ 168*((univ:Finset V)\B).card≤ Fintype.card V:=by
 obtain ⟨C,i,p,rad,hi,hb,hm⟩:=near
 exact extract G ng aa C i p hi hb hm 697 168 rad (by decide)
  (fun _ _ _ a b c d e h=> GammaMaxScalarJan2.sharp a b c d e h)
end GammaStrongDeletionJan2
end
open Finset SimpleGraph GammaStabilityJan2 GammaDeletionBaseJan2 GammaSmallPaletteJan2
open scoped Classical
private def PentagonCore {V:Type}[Fintype V](m:ℕ)(G:SimpleGraph V):Prop:=
 ∃(B:Finset V)(f:V→Fin 5),(∀u∈B,∀v∈B,G.Adj u v →Pent (f u) (f v)) ∧ m*((univ:Finset V)\B).card≤Fintype.card V
private theorem toClose {V:Type}[Fintype V](G:SimpleGraph V)
 (h:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Close G:=by
 obtain ⟨T,sz,se⟩:=h;refine ⟨(T:Set V),?_,se⟩;rw[Set.ncard_coe_finset,sz];omega
private theorem alpha {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(ng:¬Close G):
 ∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V:=by
 classical
 apply seedCap G ng
 · intro I ih big;exact toClose _ (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G I ih big)
 · intro I lo sm se;exact toClose _ (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri I lo sm se)
/-- After arbitrary vertex deletions (with no triangle-free completion assumed),
every index of the circular Andrasfai family has an actual sparse half. -/
theorem arbitrary1945 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(near:Near 1945 G):Close G:=by
 classical
 exact GammaStrongDeletionJan2.looseActual G tri near (alpha G tri)
   (fun g h=>toClose _ (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fullPentagon2000 G tri g h))
/-- The nontrivial intermediate-size pentagonal-core problem: 1/168 vertex deletion,
rather than adding an error term to the sparse-half bound. -/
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
    PentagonCore 168 G →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- The remaining examples have neither an all-index circle core after n/697
deletions nor a pentagonal core after n/168 deletions. -/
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
    ¬ Near 697 G → ¬ PentagonCore 168 G →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5.H2 :=by
  intro small other V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den mid
  by_cases near:Near 1945 G
  · exact arbitrary1945 G tri near
  by_cases core:PentagonCore 168 G
  · exact small V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den mid core
  by_cases more:Near 697 G
  · by_contra ng
    exact core (GammaStrongDeletionJan2.sharpCore G ng more (alpha G tri ng))
  · exact other V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den mid more core

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2
