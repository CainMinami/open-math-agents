import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5
import Mathlib
/-
An actual finite sparse-half theorem under global one-sided edge edits, uniformly over every Andrasfai index. A triangle-free graph G admits an actual floor-half spanning at most n^2/50 if deleting at most n^2/4250 of its unordered edges permits a map to ANY Andrasfai graph. Arbitrary missing template edges and unrestricted bad vertices are allowed. The same theorem holds for any triangle-free template F with 840 e(F)>167 n^2 and at most n^2/4250 G-edges outside F, regardless of the total density of G. We use 252 clones to introduce a virtual reserve; triangle-free sparse-seed and window estimates constrain the template independently of its compatibility with G. A minimum defect pentagon captures most of the template and its missing rectangles price the remaining contacts. The wider circular neighborhood and the far-from-template problem remain open. No unrestricted Erdos 128 or priority claim.
Credit: @damred for the virtual-reserve, two-model stability transfer and formalization; BMRS for the circle method, @osvo #306596, @iskamag for the circular-girth argument, @JinhyeokYun for the degree-sum pentagon replacement principle and pentagon-only vertex-deletion results, @Need17Bread and @damred #384090 for the merged pentagon accounting, @ashnewmanjones and @bigdegenenergy for the blowup/rounding and inherited reductions.
-/
-- Credit: @damred, @osvo, @iskamag, @JinhyeokYun, @Need17Bread, @ashnewmanjones, @bigdegenenergy
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R3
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
private noncomputable def bad {V:Type}(G:SimpleGraph V)(f:V→ Fin 5)(u v:V):ℕ:=
 if G.Adj u v ∧ ¬Pent (f u) (f v) then 1 else 0
private noncomputable def faults {V:Type}[Fintype V](G:SimpleGraph V)(f:V→ Fin 5):ℕ:=
 ∑u:V,∑v:V,bad G f u v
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
lemma splitL {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(X:Finset V):
 (∑i,inc F (cls B f i) X)=inc F B X:=partition B f _
lemma splitR {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(X:Finset V):
 (∑i,inc F X (cls B f i))=inc F X B:=by
 simp_rw [iSym F X];exact splitL F B f X
lemma zero {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)
 (hom:∀a∈B,∀b∈B,F.Adj a b → Pent (f a) (f b)){i j:Fin 5}(ne:¬Pent i j):
 inc F (cls B f i) (cls B f j)=0:=by
 classical
 apply sum_eq_zero;intro v hv;apply card_eq_zero.mpr;apply filter_eq_empty_iff.mpr
 intro u hu e
 have x:=mem_filter.mp hv;have y:=mem_filter.mp hu
 exact ne ((x.2 ▸ y.2 ▸ (hom v x.1 u y.1 e)))
lemma pairMask:∀i a b:Fin 5,(a=i∨a=i+2)→(b=i∨b=i+2)→¬Pent a b:=by unfold Pent;decide +kernel
lemma pairCap {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(n:ℕ)
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*n)
 (hom:∀a∈B,∀b∈B,G.Adj a b → Pent (f a) (f b)):
 ∀i,5*((cls B f i).card+(cls B f (i+2)).card)≤2*n:=by
 classical
 intro i;let A:=cls B f i;let E:=cls B f (i+2)
 have mem(v:V)(h:v∈A∪E):v∈B ∧ (f v=i ∨ f v=i+2):=by
   rcases mem_union.mp h with h|h
   · exact ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
   · exact ⟨(mem_filter.mp h).1,Or.inr (mem_filter.mp h).2⟩
 have cp:=aa (A∪E) (fun u hu v hv e=> pairMask i _ _ (mem u hu).2 (mem v hv).2 (hom _ (mem u hu).1 _ (mem v hv).1 e))
 have sep:Disjoint A E:=by
  apply Finset.disjoint_left.mpr;intro v hv he
  have h:i=i+2:=(mem_filter.mp hv).2.symm.trans (mem_filter.mp he).2
  revert h;fin_cases i <;> decide
 rwa[card_union_of_disjoint sep] at cp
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
lemma capacity(s:Fin 5→ℕ)(n:ℕ)(h:∀i,5*(s i+s (i+2))≤2*n):
 10*(∑i,s i*s (i+1))≤2*n*(∑i,s i):=by
 have d:=(elementary s n h).2
 have su:(∑i,s i*(5*(s (i+1)+s (i+4))))≤∑i,s i*(2*n):=sum_le_sum fun i _=> Nat.mul_le_mul_left _ (d i)
 rw[←sum_mul]at su;rw[mul_comm (2*n)];apply le_trans _ su
 apply le_of_eq;simp only[Fin.sum_univ_five]
 change 10*(s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 0)=s 0*(5*(s 1+s 4))+s 1*(5*(s 2+s 0))+s 2*(5*(s 3+s 1))+s 3*(5*(s 4+s 2))+s 4*(5*(s 0+s 3))
 ring
lemma cycleSum (g:Fin 5→ Fin 5→ℕ)(symm:∀i j,g i j=g j i)(nz:∀i j,(¬Pent i j) → g i j=0):
 (∑i,∑j,g i j)=2*(∑i,g i (i+1)):=by
 have z00:=nz 0 0 (by unfold Pent;decide +kernel)
 have z02:=nz 0 2 (by unfold Pent;decide +kernel)
 have z03:=nz 0 3 (by unfold Pent;decide +kernel)
 have s04:=symm 0 4
 have s10:=symm 1 0
 have z11:=nz 1 1 (by unfold Pent;decide +kernel)
 have z13:=nz 1 3 (by unfold Pent;decide +kernel)
 have z14:=nz 1 4 (by unfold Pent;decide +kernel)
 have z20:=nz 2 0 (by unfold Pent;decide +kernel)
 have s21:=symm 2 1
 have z22:=nz 2 2 (by unfold Pent;decide +kernel)
 have z24:=nz 2 4 (by unfold Pent;decide +kernel)
 have z30:=nz 3 0 (by unfold Pent;decide +kernel)
 have z31:=nz 3 1 (by unfold Pent;decide +kernel)
 have s32:=symm 3 2
 have z33:=nz 3 3 (by unfold Pent;decide +kernel)
 have z41:=nz 4 1 (by unfold Pent;decide +kernel)
 have z42:=nz 4 2 (by unfold Pent;decide +kernel)
 have s43:=symm 4 3
 have z44:=nz 4 4 (by unfold Pent;decide +kernel)
 simp only[Fin.sum_univ_five]
 change (g 0 0+g 0 1+g 0 2+g 0 3+g 0 4)+(g 1 0+g 1 1+g 1 2+g 1 3+g 1 4)+(g 2 0+g 2 1+g 2 2+g 2 3+g 2 4)+(g 3 0+g 3 1+g 3 2+g 3 3+g 3 4)+(g 4 0+g 4 1+g 4 2+g 4 3+g 4 4)=2*(g 0 1+g 1 2+g 2 3+g 3 4+g 4 0)
 omega
lemma cycle {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)
 (hom:∀a∈B,∀b∈B,F.Adj a b → Pent (f a) (f b)):
 inc F B B=2*∑i,inc F (cls B f i) (cls B f (i+1)):=by
 have h:=cycleSum (fun i j=> inc F (cls B f i) (cls B f j)) (fun i j=> iSym F _ _) (fun i j=> zero F B f hom)
 simpa only [splitR,splitL] using h
private noncomputable def missing {V:Type}(F:SimpleGraph V)(A B:Finset V):ℕ:=
 ∑u∈A,(B.filter fun v=>¬F.Adj u v).card
lemma complement {V:Type}(F:SimpleGraph V)(A B:Finset V):missing F A B+inc F A B=A.card*B.card:=by
 classical
 unfold missing inc row
 rw[←sum_add_distrib]
 calc
  _=∑_u∈A,B.card:=sum_congr rfl fun u _=> by rw[add_comm,Finset.card_filter_add_card_filter_not]
  _=_:=by simp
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
end GammaMaxPentJan2
end

section
namespace GammaHighPentConeJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaHighPentJan2
open scoped Classical
theorem initial {V:Type}(F:SimpleGraph V)(C:Finset V){n d:ℕ}(np:0< n)(cn:C.card+d=n)(rad:227*d≤ n)
 (dense:5*C.card*C.card<5*inc F C C+3*n*C.card)
 (alpha:∀A:Finset V,A⊆C→(∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*n)
 (cap:∀v∈C,5*row F v C≤2*n)
 (tri:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b):
 ∃t:Fin 5→ V,(∀i,t i∈C) ∧ (∀i,F.Adj (t i) (t (i+1))) ∧ (∑i,gap F C n (t i))≤(5:ℚ)*n/32:=by
 classical
 let K:=C.filter fun x=>59*n≤160*row F x C
 let B:=C\K
 have subK:K⊆C:=filter_subset _ _
 have join:K∪B=C:=union_sdiff_of_subset subK
 have dis:Disjoint K B:=disjoint_sdiff
 have sizes:=card_union_of_disjoint dis;rw[join]at sizes
 have gnn(v:V)(hv:v∈C):0≤ gap F C n v:=by
   have h:5*(row F v C:ℚ)≤2*n:=by exact_mod_cast cap v hv
   unfold gap;linarith
 have bad:B.card≤32*d:=by
   have su:(∑_v∈B,(n:ℚ)/32)≤∑v∈B,gap F C n v:=by
    apply sum_le_sum;intro v hv
    have q:=mem_sdiff.mp hv
    have low:160*row F v C<59*n:=by by_contra! h;exact q.2 (mem_filter.mpr ⟨q.1,h⟩)
    have c:160*(row F v C:ℚ)<59*n:=by exact_mod_cast low
    unfold gap;linarith
   have bd:∑v∈B,gap F C n v≤∑v∈C,gap F C n v:=sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x hx _=> gnn x hx)
   have q:=smallGap F C cn dense
   simp only[sum_const,nsmul_eq_mul]at su
   have c:(C.card:ℚ)≤ n:=by exact_mod_cast (show C.card≤ n by omega)
   have nn:0<(n:ℚ):=by exact_mod_cast np
   have le:0≤(d:ℚ):=by positivity
   have e:(n:ℚ)*B.card≤ n*(32*(d:ℚ)):=by nlinarith only[su,bd,q,mul_le_mul_of_nonneg_right c le]
   exact_mod_cast (le_of_mul_le_mul_left e nn)
 have ht:(F.induce (K:Set V)).CliqueFree 3:=by
   intro s hs
   obtain ⟨a,b,c,ab,ac,bc,_⟩:=SimpleGraph.is3Clique_iff.mp hs
   exact tri _ (subK a.property) _ (subK b.property) _ (subK c.property) ab ac bc
 have nb:=bipCap F C K subK n alpha (by omega)
 obtain ⟨L,odd,L5,minimal,g,loop,adj,_,_⟩:=GammaOddWalkJan2.exists_shortest_odd_walk_of_nonbip (F.induce (K:Set V)) ht nb
 let cnt(x:V):ℕ:=((range L).filter fun j=> F.Adj x (g j).val).card
 have inK(x:V)(hx:x∈K):cnt x≤2:=
  GammaOddWalkJan2.shortest_odd_walk_deg_le_two (F.induce (K:Set V)) ht odd L5 minimal loop adj ⟨x,hx⟩
 have outside(x:V)(hx:x∈B):cnt x+1≤ L:=by
   let S:Finset ℕ:=(range L).filter fun j=> F.Adj x (g j).val
   have sub:S⊆range L:=filter_subset _ _
   have miss:∃j∈range L,j∉S:=by
     by_cases h:F.Adj x (g 0).val
     · refine ⟨1,mem_range.mpr (by omega),?_⟩;intro hh
       exact tri x (sdiff_subset hx) _ (subK (g 0).property) _ (subK (g 1).property) h (mem_filter.mp hh).2 (adj 0 (by omega))
     · exact ⟨0,mem_range.mpr (by omega),fun hs=> h (mem_filter.mp hs).2⟩
   have lt:S⊂range L:=Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq=> by obtain ⟨j,hj,jn⟩:=miss;exact jn (eq ▸ hj)⟩
   have le:=card_lt_card lt;rw[card_range]at le;exact le
 have swap:(∑i∈range L,row F (g i).val C)=∑x∈C,cnt x:=by
   unfold row cnt;simp only[card_filter];rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro i _;rw[F.adj_comm]
 have hK:(∑x∈K,cnt x)≤2*K.card:=calc
   _≤∑_x∈K,2:=sum_le_sum inK
   _=_:=by simp[mul_comm]
 have hB:(∑x∈B,cnt x)≤(L-1)*B.card:=calc
   _≤∑_x∈B,(L-1):=sum_le_sum fun x hx=> by have h:=outside x hx;omega
   _=_:=by simp[mul_comm]
 have sumB:∑x∈C,cnt x≤2*K.card+(L-1)*B.card:=by
  calc _=∑x∈K∪B,cnt x:=by rw[join]
       _≤_:=by rw[sum_union dis];omega
 have hdeg(i:ℕ):59*n≤160*row F (g i).val C:=(mem_filter.mp (g i).property).2
 have low:L*(59*n)≤160*(∑i∈range L,row F (g i).val C):=by
   have h:=sum_le_sum (s:=range L) (fun i _=> hdeg i)
   rwa[sum_const,card_range,nsmul_eq_mul,←mul_sum]at h
 rw[swap]at low
 have short:L<7:=by
   by_contra! h
   have gap:160*B.card≤59*n:=by omega
   have p:=Nat.mul_le_mul_left (L-7) gap
   have e:L=7+(L-7):=by omega
   have e1:L-1=6+(L-7):=by omega
   rw[e1]at sumB;rw[e]at low
   nlinarith only[low,p,sumB,sizes,cn,bad,rad,np]
 have l5:L=5:=by obtain ⟨v,h⟩:=odd;omega
 let t:Fin 5→ K:=fun i=> g i.val
 have good(j:Fin 5):F.Adj (t j).val (t (j+1)).val:=by
   fin_cases j
   · exact adj 0 (by omega)
   · exact adj 1 (by omega)
   · exact adj 2 (by omega)
   · exact adj 3 (by omega)
   · have h:=adj 4 (by omega);rw[show 4+1=L by omega,loop]at h;exact h
 refine ⟨fun i=>(t i).val,fun i=> subK (t i).property,good,?_⟩
 calc
  _≤ ∑_i:Fin 5,(n:ℚ)/32:=sum_le_sum fun i _=> by
   have h:59*n≤160*row F (t i).val C:=(mem_filter.mp (t i).property).2
   have g:59*(n:ℚ)≤160*(row F (t i).val C:ℚ):=by exact_mod_cast h
   unfold gap;linarith
  _=_:=by simp;ring
end GammaHighPentConeJan2
end

section
namespace GammaPressureConeJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaHighPentJan2 GammaPentagonCoreJan2 GammaClassesJan2 GammaMaxPentJan2
open scoped Classical
theorem pressure {V:Type}[Fintype V](F:SimpleGraph V)(C:Finset V)(n d:ℕ)(cn:C.card+d=n)
 (tri:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b)
 (cap:∀v∈C,5*row F v C≤2*n)
 (cd:∀A:Finset V,A⊆C→(∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*n)
 (den:5*C.card*C.card<5*inc F C C+3*n*C.card)
 (start:∃t:Fin 5→ V,(∀i,t i∈C) ∧ (∀i,F.Adj (t i) (t (i+1))) ∧ (∑i,gap F C n (t i))≤5*(n:ℚ)/32):
 ∃(B:Finset V)(f:V→ Fin 5),B⊆C ∧ (∀u∈B,∀v∈B,F.Adj u v → Pent (f u) (f v)) ∧
   let z:ℚ:=(n:ℚ)-B.card
   z≤5*(n:ℚ)/32 ∧ (z+d)*((n:ℚ)/5-z)<((n:ℚ)-d)*d:=by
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
 have top:cost t≤5*(n:ℚ)/32:=(least _ ini).trans ho0
 have zn:z≤5*(n:ℚ)/32:=by linarith [show (0:ℚ)≤ d by positivity]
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
end GammaPressureConeJan2
end

section
namespace GammaConeScalarJan2
private def f(z r:ℚ):ℚ:=(z+r)*(1/5-z)-r*(1-r)
theorem bound {z r a R:ℚ}(rz:0≤ r)(rr:r≤ R)(zz:0≤ z)(zt:z≤5/32)(pay:f z r<0)
 (q:0≤ a)(lt:a<5/32)(u:R≤5/32)(ea:0< f a R)(eb:0< f (5/32) R):z< a:=by
 by_contra! h
 have left:0≤4/5+z-r-R:=by linarith
 have mono:f z R≤ f z r:=by unfold f;nlinarith only[mul_nonneg (sub_nonneg.mpr rr) left]
 have ch:(5/32-a)*f z R=(5/32-z)*f a R+(z-a)*f (5/32) R+
       (5/32-a)*(z-a)*(5/32-z):=by unfold f;ring
 have pos:0≤(5/32-a)*f z R:=by
   rw[ch];exact add_nonneg (add_nonneg (mul_nonneg (by linarith) ea.le) (mul_nonneg (by linarith) eb.le))
       (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
 have neg:0>(5/32-a)*f z R:=mul_neg_of_pos_of_neg (sub_pos.mpr lt) (lt_of_le_of_lt mono pay)
 linarith
theorem scaled {n d z R a:ℚ}(np:0< n)(dp:0≤ d)(zp:0≤ z)(dn:d≤ n*R)(zt:z≤5*n/32)
 (pay:(z+d)*(n/5-z)<(n-d)*d)(aa:0≤ a)(al:a<5/32)(ru:R≤5/32)
 (ep:0< f a R)(et:0< f (5/32) R):z< n*a:=by
 have d0:0≤ d/n:=div_nonneg dp np.le
 have dr:d/n≤ R:=(div_le_iff₀ np).mpr (by linarith)
 have z0:0≤ z/n:=div_nonneg zp np.le
 have zl:z/n≤5/32:=(div_le_iff₀ np).mpr (by linarith)
 have eq: f (z/n) (d/n)=((z+d)*(n/5-z)-(n-d)*d)/n^2:=by
   unfold f;field_simp <;> ring
 have p:f (z/n) (d/n)<0:=by rw[eq];exact div_neg_of_neg_of_pos (sub_neg.mpr pay) (sq_pos_of_pos np)
 have h:=bound d0 dr z0 zl p aa al ru ep et
 have h':= (div_lt_iff₀ np).mp h
 linarith
theorem loose {n d z:ℚ}(np:0< n)(dp:0≤ d)(zp:0≤ z)(dn:282*d≤ n)(zt:z≤5*n/32)
 (pay:(z+d)*(n/5-z)<(n-d)*d):64*z< n:=by
 have q:=scaled (z:=z) (R:=1/282) (a:=1/64) np dp zp (by linarith) zt pay (by norm_num) (by norm_num)
  (by norm_num) (by norm_num[f]) (by norm_num[f])
 linarith
theorem sharp {n d z:ℚ}(np:0< n)(dp:0≤ d)(zp:0≤ z)(dn:227*d≤ n)(zt:z≤5*n/32)
 (pay:(z+d)*(n/5-z)<(n-d)*d):50*z< n:=by
 have q:=scaled (z:=z) (R:=1/227) (a:=1/50) np dp zp (by linarith) zt pay (by norm_num) (by norm_num)
  (by norm_num) (by norm_num[f]) (by norm_num[f])
 linarith
end GammaConeScalarJan2
end

section
namespace GammaCycleScalarJan2
open Finset
private def delta(a:Fin 5→ℚ)(n:ℚ)(i:Fin 5):ℚ:=2*n/5-a i-a (i+3)
theorem rotated(a:Fin 5→ℚ): (∑i,a (i+1))=∑i,a i:=by
 simp only[Fin.sum_univ_five];change a 1+a 2+a 3+a 4+a 0=a 0+a 1+a 2+a 3+a 4;ring
theorem deltaSum(a:Fin 5→ℚ)(n s:ℚ)(tot:(∑i,a i)+s=n):
 (∑i,delta a n i)=2*s:=by
 simp only[Fin.sum_univ_five] at tot ⊢
 change (2*n/5-a 0-a 3)+(2*n/5-a 1-a 4)+(2*n/5-a 2-a 0)+(2*n/5-a 3-a 1)+(2*n/5-a 4-a 2)=2*s
 linarith
theorem pairs(a:Fin 5→ℚ)(n s:ℚ)(tot:(∑i,a i)+s=n)(ind:∀i,a i+a (i+2)≤2*n/5):
 (∀i,n/5-s≤ a i) ∧ (∀i,a i≤ n/5+s) ∧ (∀i,0≤ delta a n i) ∧
 (∀i,a i+a (i+3)+a (i+1)≥3*(n/5-s)):=by
 have c0:a 0+a 2≤2*n/5:=ind 0
 have c1:a 1+a 3≤2*n/5:=ind 1
 have c2:a 2+a 4≤2*n/5:=ind 2
 have c3:a 3+a 0≤2*n/5:=ind 3
 have c4:a 4+a 1≤2*n/5:=ind 4
 rw[Fin.sum_univ_five]at tot
 have low(i:Fin 5):n/5-s≤ a i:=by
   fin_cases i
   · change n/5-s≤ a 0;linarith
   · change n/5-s≤ a 1;linarith
   · change n/5-s≤ a 2;linarith
   · change n/5-s≤ a 3;linarith
   · change n/5-s≤ a 4;linarith

 refine ⟨low,?_,?_,?_⟩
 · intro i;have h:=low (i+2);linarith[ind i]
 · intro i;have h:=ind (i+3)
   have eq:i+3+2=i:=by fin_cases i <;> decide
   rw[eq]at h;unfold delta;linarith
 · intro i;linarith[low i,low (i+1),low (i+3)]
theorem capacity(a:Fin 5→ℚ)(n s:ℚ)(tot:(∑i,a i)+s=n)(ind:∀i,a i+a (i+2)≤2*n/5):
 (∑i,a i*a (i+1))≤ n^2/5-(2*n/5)*s+s^2:=by
 let k:=fun i=>2*n/5-a i-a (i+2)
 have pos(i:Fin 5):0≤ k i:=by dsimp[k];linarith[ind i]
 have ss:0≤∑i,k i*k (i+2):=sum_nonneg fun i _=> mul_nonneg (pos _) (pos _)
 rw[Fin.sum_univ_five]at tot ss ⊢
 change 0≤(2*n/5-a 0-a 2)*(2*n/5-a 2-a 4)+(2*n/5-a 1-a 3)*(2*n/5-a 3-a 0)+(2*n/5-a 2-a 4)*(2*n/5-a 4-a 1)+(2*n/5-a 3-a 0)*(2*n/5-a 0-a 2)+(2*n/5-a 4-a 1)*(2*n/5-a 1-a 3) at ss
 change a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4+a 4*a 0≤_
 have eq:s=n-(a 0+a 1+a 2+a 3+a 4):=by linarith
 rw[eq];nlinarith only[ss]
/-- The ceiling/floor is handled by graph rounding. No square-root estimates
or computational approximations enter the five missing-edge accounts. -/
theorem missing(a e:Fin 5→ℚ)(n s:ℚ)(np:0< n)(an:∀i,0≤ a i)
 (tot:(∑i,a i)+s=n)(ind:∀i,a i+a (i+2)≤2*n/5)
 (cost:∀i,(n^2/50)*a (i+1)<(n/2-a i-a (i+3))*e i):
 (∑i,(a i*a (i+1)-e i))≤3*n*s/5+5*s^2:=by
 obtain ⟨_,upper,zn,_⟩:=pairs a n s tot ind
 let z:=delta a n
 have bound(i:Fin 5):(n/5-2*z i)*a (i+1)≤ e i:=by
  by_contra! h
  have pos:0< n/2-a i-a (i+3):=by have h:=zn i;unfold delta at h;linarith
  have bad:=mul_lt_mul_of_pos_left h pos
  have g:=mul_nonneg (sq_nonneg (z i)) (an (i+1))
  have c:=cost i
  dsimp only[z,delta]at g bad
  nlinarith only[c,bad,g]
 have bu:∑i,((n/5)*a (i+1)-2*z i*a (i+1))≤∑i,e i:=
  sum_le_sum fun i _=> by simpa only[sub_mul]using bound i
 have correction:∑i,(2*z i)*a (i+1)≤(2*(n/5+s))*(2*s):=calc
  _≤ ∑i,2*(n/5+s)*z i:=sum_le_sum fun i _=> by
    have h:=mul_le_mul_of_nonneg_left (upper (i+1)) (show 0≤2*z i by have h:=zn i;dsimp only[z];linarith)
    nlinarith only[h]
  _=_:=by rw[←mul_sum,deltaSum a n s tot]
 rw[sum_sub_distrib,←mul_sum,rotated]at bu
 rw[sum_sub_distrib]
 have cap:=capacity a n s tot ind
 have ti:(∑i,a i)=n-s:=by linarith
 rw[ti]at bu
 nlinarith only[cap,bu,correction]
end GammaCycleScalarJan2
end

section
namespace GammaCycleFillJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaStabilityJan2 GammaClassesJan2
open scoped Classical
private noncomputable def mark {V:Type}(A:Finset V)(x:V):ℚ:=if x∈A then 1 else 0
private noncomputable def ene {V:Type}[Fintype V](G:SimpleGraph V)(w v:V→ℚ):ℚ:=∑x:V,∑y:V,if G.Adj x y then w x*v y else 0
theorem enAdd {V:Type}[Fintype V](G:SimpleGraph V)(a b c:V→ℚ):
 ene G (fun x=> a x+b x) c=ene G a c+ene G b c:=by
 classical
 unfold ene;rw[←sum_add_distrib];apply sum_congr rfl;intro x _;rw[←sum_add_distrib];apply sum_congr rfl
 intro y _;by_cases ed:G.Adj x y <;> simp[ed,add_mul]
theorem enScale {V:Type}[Fintype V](G:SimpleGraph V)(a b:V→ℚ)(q:ℚ):
 ene G (fun x=> q*a x) b=q*ene G a b:=by
 classical
 unfold ene;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl
 intro y _;by_cases ed:G.Adj x y <;> simp[ed,mul_assoc]
theorem enSym {V:Type}[Fintype V](G:SimpleGraph V)(a b:V→ℚ):ene G a b=ene G b a:=by
 classical
 unfold ene;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;rw[G.adj_comm,mul_comm]
theorem markSum {V:Type}[Fintype V](A:Finset V):(∑x:V,mark A x)=A.card:=by
 classical
 simp[mark]
theorem enMark {V:Type}[Fintype V](G:SimpleGraph V)(A B:Finset V):ene G (mark A) (mark B)=(inc G A B:ℚ):=by
 classical
 have rowe(x:V):(∑y:V,if G.Adj x y then mark B y else 0)=(row G x B:ℚ):=by
   calc _=∑y:V,if y∈B then (if G.Adj x y then 1 else 0:ℚ) else 0:=by
         apply sum_congr rfl;intro y _;by_cases h:y∈B <;> by_cases ed:G.Adj x y <;> simp[mark,h,ed]
        _=∑y∈B,if G.Adj x y then 1 else 0:=by rw[←sum_filter];simp
        _=_:=by simp only[row,sum_boole]
 calc ene G (mark A) (mark B)=∑x:V,if x∈A then (row G x B:ℚ) else 0:=by
       apply sum_congr rfl;intro x _;by_cases h:x∈A
       · simpa only[mark,if_pos h,one_mul] using rowe x
       · simp[mark,h]
      _=_:=by rw[←sum_filter];simp[inc]
private def Rounding {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∀w:V→ℚ,(∀x,0≤ w x ∧ w x≤1)→(Fintype.card V:ℚ)/2≤∑x:V,w x →
   ene G w w≤(Fintype.card V:ℚ)^2/25→ Close G
lemma trial {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)(rr:Rounding G)
 (I R:Finset V)(dis:Disjoint I R)(ni:inc G I I=0)(nr:inc G R R=0)
 (pos:0<(R.card:ℚ))(few:(I.card:ℚ)≤(Fintype.card V:ℚ)/2)
 (many:(Fintype.card V:ℚ)/2≤(I.card:ℚ)+R.card):
 (Fintype.card V:ℚ)^2/50*R.card<((Fintype.card V:ℚ)/2-I.card)*(inc G I R:ℚ):=by
 classical
 let q:ℚ:=((Fintype.card V:ℚ)/2-I.card)/R.card
 let w:=fun x=> mark I x+q*mark R x
 have qnn:0≤ q:=div_nonneg (by linarith) pos.le
 have qle:q≤1:=(div_le_one pos).mpr (by linarith)
 have mass:q*R.card=(Fintype.card V:ℚ)/2-I.card:=div_mul_cancel₀ _ pos.ne'
 have box(x:V):0≤ w x ∧ w x≤1:=by
   by_cases hi:x∈I <;> by_cases hr:x∈R
   · exact (Finset.disjoint_left.mp dis hi hr).elim
   · simp[w,mark,hi,hr]
   · simpa[w,mark,hi,hr] using And.intro qnn qle
   · simp[w,mark,hi,hr]
 have sum: (Fintype.card V:ℚ)/2≤∑x:V,w x:=by
   dsimp only[w];rw[sum_add_distrib,←mul_sum,markSum,markSum];linarith
 have e:ene G w w=2*q*inc G I R:=by
   change ene G (fun x=>_+q*mark R x) (fun x=>_+q*mark R x)=_
   rw[enAdd,enScale,enSym G (mark I),enSym G (mark R),enAdd,enScale,enAdd,enScale,
     enMark,enMark,enMark,enMark,ni,nr,iSym G R I];push_cast;ring
 by_contra! h
 apply ng;apply rr w box sum;rw[e]
 have eq:q*inc G I R≤(Fintype.card V:ℚ)^2/50:=by
   apply le_of_mul_le_mul_right (a:= (R.card:ℚ)) _ pos
   calc q*(inc G I R:ℚ)*R.card=(q*R.card)*(inc G I R:ℚ):=by ring
        _≤_:=by rw[mass];exact h
 linarith
lemma disClass {V:Type}(B:Finset V)(f:V→ Fin 5){i j:Fin 5}(ne:i≠ j):
 Disjoint (cls B f i) (cls B f j):=by
 classical
 apply Finset.disjoint_left.mpr;intro x a b;exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
theorem price {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)(rr:Rounding G)
 (B:Finset V)(f:V→ Fin 5)(hom:∀u∈B,∀v∈B,G.Adj u v→ Pent (f u) (f v))
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V)
 (np:0< Fintype.card V)(sz:30*((univ:Finset V)\B).card≤ Fintype.card V):
 let s:ℚ:=(Fintype.card V:ℚ)-B.card
 (∑i,(missing G (cls B f i) (cls B f (i+1)):ℚ))≤3*(Fintype.card V:ℚ)*s/5+5*s^2:=by
 classical
 let n:ℚ:=Fintype.card V
 let a(i:Fin 5):ℚ:=(cls B f i).card
 let e(i:Fin 5):ℚ:=inc G (cls B f i) (cls B f (i+1))
 let s:ℚ:=n-B.card
 have nu:0< n:=by dsimp only[n];exact_mod_cast np
 have tot:(∑i,a i)+s=n:=by
   have h:(∑i,a i)=(B.card:ℚ):=by dsimp only[a];exact_mod_cast partitionCard B f
   dsimp only[s];rw[h];ring
 have cap:=pairCap G B f (Fintype.card V) aa hom
 have ind(i:Fin 5):a i+a (i+2)≤2*n/5:=by
   have z:5*(a i+a (i+2))≤2*n:=by dsimp only[a,n];exact_mod_cast cap i
   linarith
 have st:30*s≤ n:=by
   rw[card_sdiff_of_subset (subset_univ _),card_univ]at sz
   have g:(30:ℚ)*(Fintype.card V-B.card:ℕ)≤ n:=by dsimp only[n];exact_mod_cast sz
   rw[Nat.cast_sub (card_le_univ B)]at g;exact g
 obtain ⟨lo,_,de,three⟩:=GammaCycleScalarJan2.pairs a n s tot ind
 have cost(i:Fin 5):n^2/50*a (i+1)<(n/2-a i-a (i+3))*e i:=by
   let A:=cls B f i
   let U:=cls B f (i+3)
   let R:=cls B f (i+1)
   have du:Disjoint A U:=disClass B f (show i≠ i+3 by fin_cases i <;> decide)
   have dr:Disjoint A R:=disClass B f (show i≠ i+1 by fin_cases i <;> decide)
   have ur:Disjoint U R:=disClass B f (show i+3≠ i+1 by fin_cases i <;> decide)
   have zz(j k:Fin 5)(ne:¬Pent j k):inc G (cls B f j) (cls B f k)=0:=zero G B f hom ne
   have none0:∀j:Fin 5,¬Pent j j:=by unfold Pent;decide +kernel
   have none3:∀j:Fin 5,¬Pent j (j+3):=by unfold Pent;decide +kernel
   have none31:∀j:Fin 5,¬Pent (j+3) (j+1):=by unfold Pent;decide +kernel
   have ni:inc G (A∪U) (A∪U)=0:=by rw[iExpand _ _ _ du,zz i i (none0 i),zz i (i+3) (none3 i),zz (i+3) _ (none0 _)]
   have nr:=zz (i+1) _ (none0 _)
   have cross:inc G (A∪U) R=inc G A R:=by rw[iUnion _ _ _ _ du,zz (i+3) (i+1) (none31 i),add_zero]
   have sumC:((A∪U).card:ℚ)=a i+a (i+3):=by rw[card_union_of_disjoint du];push_cast;rfl
   have few:((A∪U).card:ℚ)≤ n/2:=by rw[sumC];have h:=de i;unfold GammaCycleScalarJan2.delta at h;linarith
   have many:n/2≤(A∪U).card+(R.card:ℚ):=by rw[sumC];change n/2≤ a i+a (i+3)+a (i+1);linarith[three i]
   have pos:0<(R.card:ℚ):=by change 0< a (i+1);linarith[lo (i+1)]
   have h:=trial G ng rr (A∪U) R (Finset.disjoint_union_left.mpr ⟨dr,ur⟩) ni nr pos few many
   rw[cross,sumC]at h;change n^2/50*a (i+1)<(n/2-(a i+a (i+3)))*e i at h
   linarith only[h]
 have total:=GammaCycleScalarJan2.missing a e n s nu (fun i=> by dsimp[a];positivity) tot ind cost
 have eq(i:Fin 5):(missing G (cls B f i) (cls B f (i+1)):ℚ)=a i*a (i+1)-e i:=by
   have h:=complement G (cls B f i) (cls B f (i+1))
   have r:(missing G (cls B f i) (cls B f (i+1)):ℚ)+e i=a i*a (i+1):=by dsimp only[a,e];exact_mod_cast h
   linarith
 simp_rw[eq];exact total
end GammaCycleFillJan2
end

section
namespace GammaCyclePriceJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaClassesJan2
open scoped Classical
private noncomputable def cross {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(i:Fin 5):ℕ:=
 (B.filter fun v=> G.Adj x v ∧ ¬Pent (i+1) (f v)).card
private noncomputable def pick {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V):Fin 5:=
 Classical.choose (exists_max_image (univ:Finset (Fin 5)) (fun i=> row G x (cls B f i)+row G x (cls B f (i+2))) univ_nonempty)
theorem best {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(j:Fin 5):
 let i:=pick G B f x
 row G x (cls B f j)+row G x (cls B f (j+2))≤ row G x (cls B f i)+row G x (cls B f (i+2)):=by
 classical
 exact (Classical.choose_spec (exists_max_image (univ:Finset (Fin 5)) (fun k=> row G x (cls B f k)+row G x (cls B f (k+2))) univ_nonempty)).2 j (mem_univ j)
theorem rows {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V):
 (∑j,row G x (cls B f j))=row G x B:=by
 classical
 unfold row;simp only[card_filter];exact partition B f _
theorem residue {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(i:Fin 5):
 cross G B f x i+row G x (cls B f i)+row G x (cls B f (i+2))=row G x B:=by
 classical
 have legal:∀i j:Fin 5,Pent (i+1) j↔ j=i ∨ j=i+2:=by unfold Pent;decide +kernel
 have neq:i≠ i+2:=by fin_cases i <;> decide
 unfold cross row cls
 simp only[card_filter,sum_filter,←sum_add_distrib]
 apply sum_congr rfl;intro v _
 by_cases h:G.Adj x v <;> by_cases k:f v=i <;> by_cases l:f v=i+2 <;> simp[h,legal,k,l] at *
theorem rectangle {V:Type}(G F:SimpleGraph V)(A B:Finset V)(x:V)
 (abs:∀u∈A,∀v∈B,G.Adj x u → G.Adj x v→¬F.Adj u v):
 row G x A*row G x B≤ missing F A B:=by
 classical
 let U:=A.filter (G.Adj x)
 have le:∑u∈U,(B.filter fun v=>¬F.Adj u v).card≤ missing F A B:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
 have each(u:V)(hu:u∈U):row G x B≤(B.filter fun v=>¬F.Adj u v).card:=by
   apply card_le_card;intro v hv;have h:=mem_filter.mp hv
   exact mem_filter.mpr ⟨h.1,abs _ (mem_filter.mp hu).1 _ h.1 (mem_filter.mp hu).2 h.2⟩
 calc _=∑_u∈U,row G x B:=by simp[U,row]
      _≤_:= (sum_le_sum each).trans le
private def Sharp:Prop:=∀(v:Fin 5→ℚ),(∀i,0≤ v i)→∀i,(∀j,v j+v (j+2)≤ v i+v (i+2))→
  5*((∑j,v j)-(v i+v (i+2)))^2≤9*∑j,v j*v (j+1)
theorem account {V:Type}(G F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(sp:Sharp)
 (abs:∀u∈B,∀v∈B,G.Adj x u → G.Adj x v→¬F.Adj u v):
 5*(cross G B f x (pick G B f x))^2≤9*∑j,missing F (cls B f j) (cls B f (j+1)):=by
 classical
 let i:=pick G B f x
 let q(j:Fin 5):ℕ:=row G x (cls B f j)
 have mx(j:Fin 5):q j+q (j+2)≤ q i+q (i+2):=best G B f x j
 have h:=sp (fun j=>(q j:ℚ)) (fun j=> Nat.cast_nonneg _) i (fun j=> by exact_mod_cast mx j)
 have su:(∑j,(q j:ℚ))=(row G x B:ℚ):=by exact_mod_cast rows G B f x
 rw[su]at h
 have res:=residue G B f x i
 have re:(cross G B f x i:ℚ)+q i+q (i+2)=row G x B:=by exact_mod_cast res
 rw[show (row G x B:ℚ)-((q i:ℚ)+q (i+2))=cross G B f x i by linarith]at h
 have hN:5*(cross G B f x i)^2≤9*∑j,q j*q (j+1):=by exact_mod_cast h
 have g:∑j,q j*q (j+1)≤∑j,missing F (cls B f j) (cls B f (j+1)):=sum_le_sum fun j _=>
  rectangle G F _ _ x (fun u hu v hv=> abs u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
 exact hN.trans (Nat.mul_le_mul_left 9 g)
end GammaCyclePriceJan2
end

section
namespace GammaCyclePaintJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaClassesJan2 GammaCyclePriceJan2 GammaCycleFillJan2
open scoped Classical
private noncomputable def colour {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V):Fin 5:=
 if x∈B then f x else pick G B f x+1
private def errG {V:Type}(G:SimpleGraph V)(h:V→ Fin 5):SimpleGraph V where
 Adj x y:=G.Adj x y ∧ ¬Pent (h x) (h y)
 symm:=⟨by rintro x y ⟨e,ne⟩;exact ⟨e.symm,fun h=> ne ((GammaEditExceptionsJan2.symm _ _).mp h)⟩⟩
 loopless:=⟨by rintro x ⟨ed,_⟩;exact G.loopless.irrefl x ed⟩
theorem faults {V:Type}[Fintype V](G:SimpleGraph V)(h:V→ Fin 5):
 GammaEditExceptionsJan2.faults G h=inc (errG G h) univ univ:=by
 classical
 unfold GammaEditExceptionsJan2.faults GammaEditExceptionsJan2.bad inc row
 apply sum_congr rfl;intro u _
 rw[Finset.card_filter];apply sum_congr rfl;intro v _
 by_cases yes:G.Adj u v ∧ ¬Pent (h u) (h v)
 · have y:(errG G h).Adj u v:=yes;simp[yes,y]
 · have y:¬(errG G h).Adj u v:=yes;simp[yes,y]
theorem triangle {V:Type}(G:SimpleGraph V)(tf:G.CliqueFree 3){x u v:V}(a:G.Adj x u)(b:G.Adj x v):¬G.Adj u v:=by
 intro e;exact (G.isIndepSet_neighborSet_of_triangleFree tf x) a b e.ne e
theorem globally {V:Type}[Fintype V](G:SimpleGraph V)(tf:G.CliqueFree 3)(B:Finset V)(f:V→ Fin 5)
 (hom:∀u∈B,∀v∈B,G.Adj u v → Pent (f u) (f v)):
 let L:Finset V:=univ\B
 (GammaEditExceptionsJan2.faults G (colour G B f):ℚ)≤
 2*(∑x∈L,(cross G B f x (pick G B f x):ℚ))+(L.card:ℚ)^2/2:=by
 classical
 let L:Finset V:=univ\B
 let F:=errG G (colour G B f)
 have sep:Disjoint B L:=disjoint_sdiff
 have joint:B∪L=univ:=union_sdiff_of_subset (subset_univ _)
 have inside:inc F B B=0:=by
   apply sum_eq_zero;intro x hx
   apply card_eq_zero.mpr;apply filter_eq_empty_iff.mpr;intro y hy h
   exact h.2 (by simpa only[colour,if_pos hx,if_pos hy] using hom x hx y hy h.1)
 have extcap:inc F L L≤ inc G L L:=by
   apply sum_le_sum;intro x _;apply card_le_card;intro y hy;exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
 have ext:=mantel G L (fun x _ y _ z _=> triangle G tf)
 have bound:2*inc F L L≤ L.card^2:=(Nat.mul_le_mul_left 2 extcap).trans ext
 have crossEq:inc F L B=∑x∈L,cross G B f x (pick G B f x):=by
   apply sum_congr rfl;intro x hx;unfold row cross
   congr 1;ext y;simp only[mem_filter];constructor
   · rintro ⟨hy,e⟩;exact ⟨hy,e.1,by simpa only[colour,if_neg (mem_sdiff.mp hx).2,if_pos hy] using e.2⟩
   · rintro ⟨hy,e,h⟩;refine ⟨hy,e,?_⟩;simpa only[colour,if_neg (mem_sdiff.mp hx).2,if_pos hy] using h
 have pr:=iExpand F B L sep
 rw[joint,inside,zero_add,iSym F B L,crossEq]at pr
 have bd:2*inc F univ univ≤4*(∑x∈L,cross G B f x (pick G B f x))+L.card^2:=by omega
 rw[faults]
 have q:2*(inc F univ univ:ℚ)≤4*(∑x∈L,(cross G B f x (pick G B f x):ℚ))+(L.card:ℚ)^2:=by exact_mod_cast bd
 change (inc F univ univ:ℚ)≤_;linarith
end GammaCyclePaintJan2
end

section
namespace GammaDualBudgetJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaClassesJan2 GammaCycleFillJan2
open scoped Classical
theorem fHull {V:Type}(F:SimpleGraph V)(C B:Finset V)(f:V→ Fin 5)(n d:ℕ)
 (bc:B⊆C)(cn:C.card+d=n)(den:5*C.card*C.card<5*inc F C C+3*n*C.card)
 (cp:∀x∈C,5*row F x C≤2*n)
 (map:∀u∈B,∀v∈B,F.Adj u v → Pent (f u) (f v))
 (ind:∀i,5*((cls B f i).card+(cls B f (i+2)).card)≤2*n):
 let s:ℚ:=(n:ℚ)-B.card
 (∑i,(missing F (cls B f i) (cls B f (i+1)):ℚ))≤3*(n:ℚ)*d/10+s^2:=by
 classical
 let X:=C\B;let s:ℚ:=(n:ℚ)-B.card
 let a(i:Fin 5):ℚ:=(cls B f i).card
 have sep:Disjoint B X:=disjoint_sdiff
 have joint:B∪X=C:=union_sdiff_of_subset bc
 have eq:=iExpand F B X sep;rw[joint]at eq
 have sub:=iUnionR F X B X sep;rw[joint,iSym F X B]at sub
 have sz:=card_union_of_disjoint sep;rw[joint]at sz
 have dg:=iAvg F X C n (fun v hv=> cp v (sdiff_subset hv))
 have count:=cycle F B f map
 have tot:(∑i,a i)+s=n:=by
   have h:(∑i,a i)=(B.card:ℚ):=by dsimp only[a];exact_mod_cast partitionCard B f
   rw[h];dsimp[s];ring
 have cap:=GammaCycleScalarJan2.capacity a n s tot (fun i=> by
   have h:5*(a i+a (i+2))≤2*n:=by dsimp only[a];exact_mod_cast ind i
   linarith)
 let m:ℚ:=∑i,(missing F (cls B f i) (cls B f (i+1)):ℚ)
 let e:ℚ:=∑i,(inc F (cls B f i) (cls B f (i+1)):ℚ)
 have sum:m+e=∑i,a i*a (i+1):=by
   dsimp only[m,e];rw[←sum_add_distrib];apply sum_congr rfl;intro i _
   dsimp only[a];exact_mod_cast complement F (cls B f i) (cls B f (i+1))
 have cQ:(C.card:ℚ)+d=n:=by exact_mod_cast cn
 have zQ:(C.card:ℚ)=B.card+X.card:=by exact_mod_cast sz
 have cc:(inc F C C:ℚ)=inc F B B+2*(inc F B X:ℚ)+inc F X X:=by exact_mod_cast eq
 have ee:(inc F B B:ℚ)=2*e:=by dsimp only[e];exact_mod_cast count
 have su:(inc F X C:ℚ)=inc F B X+inc F X X:=by exact_mod_cast sub
 have dd:5*(inc F X C:ℚ)≤2*(n:ℚ)*X.card:=by exact_mod_cast dg
 have dn:5*(C.card:ℚ)*C.card<5*inc F C C+3*(n:ℚ)*C.card:=by exact_mod_cast den
 have xeq:(X.card:ℚ)=s-d:=by dsimp only[s];linarith
 have eqc:(C.card:ℚ)=n-d:=by linarith
 rw[xeq]at dd;rw[eqc]at dn
 change m≤3*(n:ℚ)*d/10+s^2
 nlinarith only[cap,sum,cc,ee,su,dd,dn,sq_nonneg (d:ℚ),show 0≤(inc F X X:ℚ) by positivity]
end GammaDualBudgetJan2
end

section

end
section
open Finset SimpleGraph
open scoped Classical
namespace ErdosGlobalPentagon1000
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessUpper :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_degree:∀u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) :=by
  intro pentCycle defect missing witness
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have witnessUpper {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(d:ℕ)
   (degree:∀u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d):
   (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w):=by
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have row0(u:V):0≤ row u:=sum_nonneg (fun _ _=> by dsimp[missing];split <;> norm_num)
   have drow(u:V):(∑v:V,defect G C u v)≤(d:ℚ):=by rw[defectRow];exact_mod_cast degree u
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have a: (∑u:V,∑v:V,defect G C u v*row u)≤(d:ℚ)*(∑u:V,row u):=by
     rw[mul_sum];apply sum_le_sum;intro u _;rw[←sum_mul]
     exact mul_le_mul_of_nonneg_right (drow u) (row0 u)
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun v _=> sum_le_sum (s:=(univ:Finset V)) (fun w _=> witnessPoint G tri C u v w)))
   simp_rw[rows]at top
   simp only[←mul_sum,sum_add_distrib]at top
   rw[sym]at top
   change _≤2*(d:ℚ)*(∑u:V,row u)
   linarith only[top,a]
  exact @witnessUpper

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic0 :
  ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9 :=by
  have slackQuartic0(t:ℝ)(lo:7/10≤ t):
   0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9:=by
   let s:ℝ:=119/100
   have a:0≤(10/9)*(t^2+2*s*t+3*s^2)-(79/21+10/9):=by dsimp only[s];nlinarith only[sq_nonneg t,lo]
   have h:=mul_nonneg (sq_nonneg (t-s)) a;dsimp only[s]at h
   nlinarith only[h,lo]
  exact @slackQuartic0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic1 :
  ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9 :=by
  have slackQuartic1(t:ℝ)(lo:7/10≤ t):
   0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9:=by
   let s:ℝ:=7/5
   have a:0≤(10/9)*(t^2+2*s*t+3*s^2)-((79/21)*(3/2)+10/9):=by dsimp only[s];nlinarith only[sq_nonneg t,lo]
   have h:=mul_nonneg (sq_nonneg (t-s)) a;dsimp only[s]at h
   nlinarith only[h,lo]
  exact @slackQuartic1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic :
  ∀ (t r:ℝ) (_lo:(7/10:ℝ)≤ t) (_r0:0≤ r) (_r1:r≤1), 0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9 :=by
  have slackQuartic0 : ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic0
  have slackQuartic1 : ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic1
  have slackQuartic(t r:ℝ)(lo:(7/10:ℝ)≤ t)(r0:0≤ r)(r1:r≤1):
   0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9:=by
   have a:=mul_nonneg (sub_nonneg.mpr r1) (slackQuartic0 t lo)
   have b:=mul_nonneg r0 (slackQuartic1 t lo)
   nlinarith only[a,b]
  exact @slackQuartic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackUnit :
  ∀ (t r X M U:ℝ) (_t0:0≤ t) (_r0:0≤ r) (_r1:r≤1) (_u0:0≤ U) (_high:M≤(79/21)*(1+r/2)) (_cheap:X≤2*t*M) (_full:t*X+U≤ t^2*M+1/2) (_slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U), X≤(83/20)*(1+r) :=by
  have slackQuartic : ∀ (t r:ℝ) (_lo:(7/10:ℝ)≤ t) (_r0:0≤ r) (_r1:r≤1), 0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic
  have slackUnit(t r X M U:ℝ)(t0:0≤ t)(r0:0≤ r)(r1:r≤1)(u0:0≤ U)
   (high:M≤(79/21)*(1+r/2))(cheap:X≤2*t*M)(full:t*X+U≤ t^2*M+1/2)
   (slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U):
   X≤(83/20)*(1+r):=by
   let H:ℝ:=(79/21)*(1+r/2)
   have h0:0≤ H:=by dsimp[H];linarith only[r0]
   have m1:=mul_le_mul_of_nonneg_left high t0
   have m2:=mul_le_mul_of_nonneg_left high (sq_nonneg t)
   by_cases small:t≤1/2
   · have b:=mul_le_mul_of_nonneg_right small h0
     dsimp only[H]at b
     nlinarith only[cheap,m1,b,r0]
   have tp:0< t:=by linarith only[lt_of_not_ge small]
   apply le_of_mul_le_mul_left (a:=t) _ tp
   by_cases low:t^2≤1/2
   · have t75:t≤3/4:=by
       by_contra! h
       nlinarith only[low,mul_pos (sub_pos.mpr h) (show 0< t+3/4 by linarith only[tp])]
     have a:=mul_le_mul_of_nonneg_right t75 h0
     have b:=mul_le_mul_of_nonneg_left a t0
     have c: (3/4)*H+1≤(83/20)*(1+r):=by dsimp only[H];linarith only[r0]
     have d:=mul_le_mul_of_nonneg_left c t0
     dsimp only[H]at b d
     nlinarith only[full,u0,m2,b,d,lt_of_not_ge small]
   have t7:(7/10:ℝ)≤ t:=by
     by_contra! h
     nlinarith only[lt_of_not_ge low,mul_pos (sub_pos.mpr h) (show 0<7/10+t by linarith only[tp])]
   have q:=slackQuartic t r t7 r0 r1
   have y:=slack (le_of_lt (lt_of_not_ge low))
   nlinarith only[full,m2,q,y]
  exact @slackUnit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem neighbourBudget :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (v:V) (b:V→ℚ) (_cost:∀u,b u=∑w:V,defect G C u w), (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2 :=by
  intro pentCycle defect optDef
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have neighbourBudget {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(v:V)(b:V→ℚ)(cost:∀u,b u=∑w:V,defect G C u w):
   (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2:=by
   let markN(u:V):ℚ:=if G.Adj v u then 1 else 0
   have entry(u w:V):markN u*defect G C u w+markN w*defect G C u w≤ defect G C u w:=by
     by_cases e:G.Adj u w
     · have nt:¬(G.Adj v u ∧ G.Adj v w):=fun h=> tri {v,u,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h.1,h.2,e⟩)
       have d0:0≤ defect G C u w:=by dsimp[defect];split <;> norm_num
       by_cases x:G.Adj v u <;> by_cases y:G.Adj v w <;> first|exact False.elim (nt ⟨x,y⟩)|simp[markN,x,y,d0]
     · simp[defect,e]
   have sy:(∑u:V,∑w:V,markN w*defect G C u w)=∑u:V,∑w:V,markN u*defect G C u w:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[defectSym G C w u]
   have fee:(∑u:V,∑w:V,markN u*defect G C u w)=∑u:V,if G.Adj v u then b u else 0:=by
     apply sum_congr rfl;intro u _;rw[←mul_sum,←cost];by_cases e:G.Adj v u <;> simp[markN,e]
   have s:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun w _=> entry u w))
   simp only[sum_add_distrib]at s;rw[sy,fee]at s;dsimp only[optDef];linarith only[s]
  exact @neighbourBudget

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackOutside :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (a:V→ℚ) (_ac:∀u,a u=if G.Adj v u then d-b u else 0) (i:Fin 5), d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i :=by
  intro pentCycle defect pm optDef siteWeight
  have betterRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.betterRow
  have cyclicRowCost : ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclicRowCost
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have neighbourBudget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (v:V) (b:V→ℚ) (_cost:∀u,b u=∑w:V,defect G C u w), (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2 := @ErdosGlobalPentagon1000.neighbourBudget
  have slackOutside {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(opt:∀K:V→ Fin 5,optDef G C≤ optDef G K)(v:V)(d:ℚ)(d0:0≤ d)
   (b:V→ℚ)(b0:∀u,0≤ b u)(cost:∀u,b u=∑w:V,defect G C u w)(peak:b v=d)
   (a:V→ℚ)(ac:∀u,a u=if G.Adj v u then d-b u else 0)(i:Fin 5):
   d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i:=by
   let f(j:Fin 5):ℚ:=if pentCycle (i+1) j=false then 1 else 0
   have optrow:=betterRow G C opt v (i+1)
   rw[←cost,peak]at optrow
   have bd:=neighbourBudget G tri C v b cost
   have point(u:V): d*(if G.Adj v u ∧ pentCycle (i+1) (C u)=false then (1:ℚ) else 0)-
            (if G.Adj v u then b u else 0)≤ a u*f (C u):=by
     rw[ac];dsimp only[f];by_cases e:G.Adj v u <;> by_cases c:pentCycle (i+1) (C u)=false <;> simp[e,c,b0 u]
   have z:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> point u)
   simp only[sum_sub_distrib,←mul_sum]at z
   rw[siteWeightFub C a f]at z
   change _≤∑j:Fin 5,siteWeight C a j*(if pentCycle (i+1) j=false then 1 else 0)at z
   rw[cyclicRowCost]at z
   nlinarith only[z,bd,mul_le_mul_of_nonneg_left optrow d0]
  exact @slackOutside

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem weightedSiteCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (a:V→ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
      ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0 :=by
  intro pentCycle siteWeight
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have weightedSiteCost {V:Type}[Fintype V](C:V→ Fin 5)(a:V→ℚ):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
      ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0:=by
   let g(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   let q:=siteWeight C a
   have ed(i j:Fin 5):(if pentCycle i j then q i*q j else 0)=q i*(q j*g i j):=by cases e:pentCycle i j <;> simp[g,e]
   have ed'(u v:V):(if pentCycle (C u) (C v) then a u*a v else 0)=a u*(a v*g (C u) (C v)):=by cases e:pentCycle (C u) (C v) <;> simp[g,e]
   change (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j else 0)=_
   simp_rw[ed,ed',←mul_sum]
   have inside(u:V):(∑v:V,a v*g (C u) (C v))=∑j:Fin 5,q j*g (C u) j:=siteWeightFub C a _
   simp_rw[inside];exact (siteWeightFub C a (fun i=>∑j:Fin 5,q j*g i j)).symm
  exact @weightedSiteCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackLower :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cap:∀u,b u≤ d) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (_th:optDef G C/2≤ d^2), 10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))) :=by
  intro pentCycle defect missing pm optDef siteWeight
  have sharpFiveCover : ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpFiveCover
  have slackOutside : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (a:V→ℚ) (_ac:∀u,a u=if G.Adj v u then d-b u else 0) (i:Fin 5), d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i := @ErdosGlobalPentagon1000.slackOutside
  have weightedSiteCost : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (a:V→ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
        ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0 := @ErdosGlobalPentagon1000.weightedSiteCost
  have slackLower {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(opt:∀K:V→ Fin 5,optDef G C≤ optDef G K)(v:V)(d:ℚ)(d0:0≤ d)
   (b:V→ℚ)(b0:∀u,0≤ b u)(cap:∀u,b u≤ d)(cost:∀u,b u=∑w:V,defect G C u w)(peak:b v=d)
   (th:optDef G C/2≤ d^2):
   10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))):=by
   let a(u:V):ℚ:=if G.Adj v u then d-b u else 0
   let q:=siteWeight C a
   have a0(u:V):0≤ a u:=by
     dsimp only[a]
     split
     · exact sub_nonneg.mpr (cap u)
     · exact le_rfl
   have q0(j:Fin 5):0≤ q j:=by
     change 0≤∑u:V,if C u=j then a u else 0
     apply sum_nonneg;intro u _;split
     · exact a0 u
     · exact le_rfl
   obtain ⟨i,_,best⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (pm q) univ_nonempty
   have cv:=sharpFiveCover q q0 i (fun j=> best j (mem_univ _))
   have lb:=slackOutside G tri C opt v d d0 b b0 cost peak a (fun _=> rfl) i
   change d^2-optDef G C/2≤(∑j:Fin 5,q j)-pm q i at lb
   have sq:=sq_le_sq' (by linarith only[lb,th]) lb
   have pt(u w:V):(if pentCycle (C u) (C w) then a u*a w else 0)≤ missing G C u w*((d-b u)*(d-b w)):=by
     have fee:0≤ missing G C u w*((d-b u)*(d-b w)):=by
       apply mul_nonneg _ (mul_nonneg (sub_nonneg.mpr (cap u)) (sub_nonneg.mpr (cap w)))
       dsimp only[missing];split <;> norm_num
     by_cases e:G.Adj v u
     · by_cases f:G.Adj v w
       · have no:¬G.Adj u w:=fun z=> tri {v,u,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,z⟩)
         by_cases cy:pentCycle (C u) (C w)=true <;> simp[a,e,f,no,cy,missing]
       · simpa[a,f]using fee
     · simpa[a,e]using fee
   have sumPt:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun w _=> pt u w))
   rw[←weightedSiteCost C a]at sumPt
   change (∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0)≤_ at sumPt
   linarith only[cv,sq,sumPt]
  exact @slackLower

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackAccount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=> C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (m d:ℚ) (_d0:0≤ d) (_m0:0≤ m) (_each:∀j,m≤ wsum C j), d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
     (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
   d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2 :=by
  intro pentCycle defect diagonalDefect missing witness wsum
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingSym
  have missingMoment : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingMoment
  have slackAccount {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(m d:ℚ)(d0:0≤ d)(m0:0≤ m)(each:∀j,m≤ wsum C j):
   d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
     (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
   d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2:=by
   let b(u:V):ℚ:=∑v:V,defect G C u v
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have b0(u:V):0≤ b u:=sum_nonneg fun v _=> by dsimp[defect];split <;> norm_num
   have mi(u w:V):0≤ missing G C u w:=by dsimp[missing];split <;> norm_num
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have lhs(u v:V):m*(defect G C u v+diagonalDefect G C u v)≤
         defect G C u v*row u+defect G C u v*row v:=by
     rw[←rows];apply le_trans (witnessLower G C m m0 each u v);apply sum_le_sum;intro w _;exact witnessPoint G tri C u v w
   have tally:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun v _=> lhs u v))
   simp only[←mul_sum,sum_add_distrib]at tally;rw[sym]at tally
   let B:ℚ:=∑u:V,∑w:V,b u*missing G C u w
   have beq:(∑u:V,∑v:V,defect G C u v*row u)=B:=by
     apply sum_congr rfl;intro u _;rw[←sum_mul,←mul_sum]
   rw[beq]at tally
   have switch:(∑u:V,∑w:V,b w*missing G C u w)=B:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have endpoint(u w:V):d*(b u*missing G C u w)+d*(b w*missing G C u w)+missing G C u w*((d-b u)*(d-b w))≤
       d^2*missing G C u w+missing G C u w*(b u*b w):=by apply le_of_eq;ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun w _=> endpoint u w))
   simp only[sum_add_distrib,←mul_sum]at top;rw[switch]at top
   have bnd:=missingMoment G C b b0
   have sc:=mul_le_mul_of_nonneg_left tally d0
   have group:(∑u:V,b u*(∑w:V,missing G C u w))=B:=by dsimp only[B];simp only[mul_sum]
   rw[group]at top
   change d*B+d*B+(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w)))≤_ at top
   change _≤(∑u:V,∑v:V,defect G C u v)^2/2 at bnd
   change d*m*_+(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w)))≤_
   linarith only[top,sc,bnd]
  exact @slackAccount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackSplitReal :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (n D Z M d U:ℝ) (_nn:0< n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M :=by
  intro ptr pm ratio
  have slackUnit : ∀ (t r X M U:ℝ) (_t0:0≤ t) (_r0:0≤ r) (_r1:r≤1) (_u0:0≤ U) (_high:M≤(79/21)*(1+r/2)) (_cheap:X≤2*t*M) (_full:t*X+U≤ t^2*M+1/2) (_slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U), X≤(83/20)*(1+r) := @ErdosGlobalPentagon1000.slackUnit
  have slackSplitReal(n D Z M d U:ℝ)(nn:0< n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)(m0:0≤ M)(u0:0≤ U)
   (small:500*D≤ n^2)(cheap:(93*n/500)*(D+Z)≤2*d*M)
   (price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2)
   (sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U):
   79*(D+Z/2)≤21*M:=by
   by_cases zero:D=0
   · subst D;linarith only[dz,zd,m0]
   have dp:0< D:=lt_of_le_of_ne (dz.trans zd) (Ne.symm zero)
   let p:=Real.sqrt D
   have pp:0< p:=Real.sqrt_pos.mpr dp
   have ps:p^2=D:=Real.sq_sqrt dp.le
   by_contra! h
   rw[←ps]at small cheap price sl h zd
   let m:ℝ:=93*n/500
   change m*(p^2+Z)≤2*d*M at cheap
   change d*m*(p^2+Z)+U≤ d^2*M+(p^2)^2/2 at price
   have r0:0≤ Z/p^2:=by positivity
   have r1:Z/p^2≤1:=(div_le_one (sq_pos_of_pos pp)).mpr zd
   have high:M/p^2≤(79/21)*(1+(Z/p^2)/2):=by field_simp[pp.ne'];nlinarith only[h]
   have cb:(m/p)*(1+Z/p^2)≤2*(d/p)*(M/p^2):=by field_simp[pp.ne'];nlinarith only[cheap]
   have pb:(d/p)*((m/p)*(1+Z/p^2))+U/p^4≤(d/p)^2*(M/p^2)+1/2:=by field_simp[pp.ne'];nlinarith only[price]
   have sb:(1/2:ℝ)≤(d/p)^2→(10/9)*((d/p)^2-1/2)^2≤ U/p^4:=by
     intro hu
     have base:p^2/2≤ d^2:=by
       rw[div_pow]at hu
       have ux:=(le_div_iff₀ (sq_pos_of_pos pp)).mp hu;linarith only[ux]
     have sh:=sl base
     field_simp[pp.ne'];nlinarith only[sh]
   have b:=slackUnit (d/p) (Z/p^2) ((m/p)*(1+Z/p^2)) (M/p^2) (U/p^4)
            (div_nonneg dd pp.le) r0 r1 (div_nonneg u0 (by positivity)) high cb pb sb
   have ratio:m/p≤83/20:=le_of_mul_le_mul_right b (show 0<1+Z/p^2 by linarith only[r0])
   have bound:=(div_le_iff₀ pp).mp ratio
   have mpos:0≤ m:=by dsimp[m];positivity
   have qb:=sq_le_sq' (show -((83/20)*p)≤ m by linarith only[pp,mpos]) bound
   dsimp only[m]at qb;nlinarith only[qb,small,sq_pos_of_pos pp]
  exact @slackSplitReal

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackSplitRat :
  ∀ (n D Z M d U:ℚ) (_nn:0< n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M :=by
  have slackSplitReal : ∀ (n D Z M d U:ℝ) (_nn:0< n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M := @ErdosGlobalPentagon1000.slackSplitReal
  have slackSplitRat(n D Z M d U:ℚ)(nn:0< n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)(m0:0≤ M)(u0:0≤ U)
   (small:500*D≤ n^2)(cheap:(93*n/500)*(D+Z)≤2*d*M)
   (price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2)
   (sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U):
   79*(D+Z/2)≤21*M:=by
   apply (Rat.cast_le (K:=ℝ)).mp
   push_cast
   refine slackSplitReal (n:ℝ) D Z M d U (by exact_mod_cast nn) (by exact_mod_cast dz) (by exact_mod_cast zd) (by exact_mod_cast dd) (by exact_mod_cast m0) (by exact_mod_cast u0) (by exact_mod_cast small) (by exact_mod_cast cheap) (by exact_mod_cast price) ?_
   intro h
   have h' : D/2≤ d^2 := by exact_mod_cast h
   exact_mod_cast sl h'
  exact @slackSplitRat

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem size1000 :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairGap
  have size1000(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4066*n)(j:Fin 5):
   1868*n≤10000*q j ∧ 10000*q j≤2198*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ratio1000 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0< n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (t:Fin 5×Bool), (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partGap
  have size1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n := @ErdosGlobalPentagon1000.size1000
  have ratio1000(q:Fin 5→ℚ)(n:ℚ)(pos:0< n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4066*n)(t:Fin 5×Bool):
   (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size1000 q n total maxPair (ptr t);have hq:0< q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1,pos]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t),pos]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackHigh :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
   trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25) :=by
  intro ptr pick aw trialGram
  have slackHigh:∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
   trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25):=by decide +kernel
  exact @slackHigh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackLow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j :=by
  intro pentCycle ptr pick aw trialGram
  have slackLow:∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j:=by decide +kernel
  exact @slackLow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackPrices :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
   (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) :=by
  intro pentCycle ptr pick aw trialGram
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.gram48
  have slackHigh : ∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
     trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackHigh
  have slackLow : ∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j := @ErdosGlobalPentagon1000.slackLow
  have slackPrices(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0< q j)
   (lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)(fill:∀t,934*n/10000≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
   (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25):=by
   have rp(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have low:trialGram (fun _=>21/50) i j≤ trialGram r i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (lo t) i) (adaptMono t _ _ (lo t) j) (adaptNonneg t _ (by norm_num) j) (adaptNonneg t _ (rp t) i)
   have high:trialGram r i j≤ trialGram (fun _=>29/50) i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j) (adaptNonneg t _ (rp t) j) (adaptNonneg t _ (by norm_num) i)
   refine ⟨fun cy=>(slackLow i j cy).trans low,high.trans (slackHigh i j).1,?_,high.trans (slackHigh i j).2⟩
   let N:ℚ:=(55/4)*(934*n/10000)
   have eq:4*N/55=934*n/10000:=by dsimp[N];ring
   have h:=gram48 q N r pos rp (fun t=>(hi t).trans (by norm_num)) (fun t=> by rw[eq];exact fill t) i j
   rw[eq]at h;exact h.1
  exact @slackPrices

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem roundSlackTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=> C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap
  have roundSlackTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→ V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a(t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have W(t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt(u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A(t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;> simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun v _=> pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=> h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G
        (fun v=> a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (le_trans (hi t) (by norm_num)) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundSlackTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierSlackNumbers :
  ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:1000*e≤ n^2) (_heavy:4066*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 :=by
  have heavierSlackNumbers(n m e:ℚ)(nn:0≤ n)(fee:1000*e≤ n^2)(heavy:4066*n≤10000*m):
   e+m*(n/2-m)/2≤ n^2/50:=by
   have z1:0≤ m-4066*n/10000:=by linarith only[heavy]
   have z2:0≤ m+4066*n/10000-n/2:=by linarith only[heavy,nn]
   nlinarith only[fee,mul_nonneg z1 z2,sq_nonneg n]
  exact @heavierSlackNumbers

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierSlack :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=> C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=> C v=i)∪(univ.filter fun v=> C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:500*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect pm wsum pairSites optDef
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairSitesMass
  have pairOptEdges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairOptEdges
  have heavierSlackNumbers : ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:1000*e≤ n^2) (_heavy:4066*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 := @ErdosGlobalPentagon1000.heavierSlackNumbers
  have heavierSlack {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(cap:500*optDef G C≤(Fintype.card V:ℚ)^2)
   (i:Fin 5)(heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:4066*(Fintype.card V:ℚ)≤10000*S.card:=by rw[pairSitesMass];exact heavy
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairOptEdges G C i T ts
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[cap,e,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply heavierSlackNumbers _ _ _ (by positivity) _ h
   linarith only[cap,pairOptEdges G C i S (Subset.rfl)]
  exact @heavierSlack

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paySlack :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=> C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_each:∀j,0< wsum C j) (_fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum trialGram
  have slackPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
     (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackPrices
  have roundSlackTrials : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
         50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.roundSlackTrials
  have paySlack {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ℚ)(lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)
   (each:∀j,0< wsum C j)(fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (P:Fin 5→ Fin 5→ℚ)(legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j)
   (budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   apply roundSlackTrials G C r lo hi reach (fun u v=> P (C u) (C v)*missing G C u v)
      (fun u v=>158*defect G C u v+79*diagonalDefect G C u v)
   · intro u v
     have gr:=slackPrices (wsum C) (Fintype.card V) r each lo hi fill (C u) (C v)
     by_cases e:G.Adj u v
     · have mi:missing G C u v=0:=by simp[missing,e]
       rw[if_pos e,mi,mul_zero,add_zero]
       by_cases c:pentCycle (C u) (C v)=true
       · have d:defect G C u v=0:=by simp[defect,c]
         rw[d,if_pos c];have h:0≤ diagonalDefect G C u v:=by dsimp[diagonalDefect];split <;> norm_num
         linarith only[h]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using c
         have d:defect G C u v=1:=if_pos ⟨e,cc⟩
         rw[d,if_neg c];have h:=gr.2.2.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨e,sm⟩;rw[di];rw[if_pos sm]at h;linarith only[h]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at h;linarith only[h]
     · by_cases c:pentCycle (C u) (C v)=true
       · simpa[e,c,missing,defect,diagonalDefect]using legal (C u) (C v) c
       · simp[e,c,missing,defect,diagonalDefect]
   · simpa only[sum_add_distrib,←mul_sum]using budget
  exact @paySlack

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fullPentagon1000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=> C v=j).card;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:500*(∑u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing witness ptr pick aw pm wsum ratio optDef trialGram
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclLoop
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have witnessUpper : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_degree:∀u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
          2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) := @ErdosGlobalPentagon1000.witnessUpper
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have pickLabel : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pickLabel
  have nearRowSharp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nearRowSharp
  have slackLower : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_opt:∀K:V→ Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cap:∀u,b u≤ d) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (_th:optDef G C/2≤ d^2), 10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))) := @ErdosGlobalPentagon1000.slackLower
  have slackAccount : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (m d:ℚ) (_d0:0≤ d) (_m0:0≤ m) (_each:∀j,m≤ wsum C j), d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
       (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
     d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2 := @ErdosGlobalPentagon1000.slackAccount
  have slackSplitRat : ∀ (n D Z M d U:ℚ) (_nn:0< n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M := @ErdosGlobalPentagon1000.slackSplitRat
  have size1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n := @ErdosGlobalPentagon1000.size1000
  have ratio1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0< n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (t:Fin 5×Bool), (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @ErdosGlobalPentagon1000.ratio1000
  have slackPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
     (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackPrices
  have heavierSlack : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:500*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.heavierSlack
  have paySlack : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_each:∀j,0< wsum C j) (_fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
        ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.paySlack
  have fullPentagon1000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(K:V→ Fin 5)
   (edits:500*(∑u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   have pos:0< n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap0:500*optDef G K≤ n^2:=by dsimp only[optDef,n];simp_rw[defectRow];exact_mod_cast edits
   obtain ⟨C,c0,opt⟩:=pickLabel G K
   have cap:500*optDef G C≤ n^2:=by linarith only[c0,cap0]
   let q:Fin 5→ℚ:=wsum C
   by_cases big:∃i:Fin 5,4066*n≤10000*pm q i
   · obtain ⟨i,h⟩:=big;exact heavierSlack G tri C cap i h
   have small(i:Fin 5):10000*pm q i≤4066*n:=le_of_lt (lt_of_not_ge (fun e=> big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   let r:=ratio q n
   have z:=ratio1000 q n pos all small
   have each(j:Fin 5):0< q j:=by linarith only[(size1000 q n all small j).1,pos]
   have fill(t:Fin 5×Bool):934*n/10000≤ r t*q (ptr t):=by dsimp only[r];rw[(z t).2.2];linarith only[small t.1]
   have prices:=slackPrices q n r each (fun t=>(z t).1) (fun t=>(z t).2.1) fill
   let D:ℚ:=optDef G C
   let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑v:V,missing G C u v
   let b(u:V):ℕ:=((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (C u) (C v)=false).card
   have : Nonempty V:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
   obtain ⟨v,_,degree⟩:=Finset.exists_max_image (univ:Finset V) b univ_nonempty
   let d:=b v
   have hsq:=nearRowSharp G tri C opt v
   rw[defectRow]at hsq;change 10*(d:ℚ)^2≤9*M at hsq
   have z0:0≤ Z:=sum_nonneg fun u _=> sum_nonneg fun w _=> by dsimp[diagonalDefect];split <;> norm_num
   have zd:Z≤ D:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro w _
     by_cases e:G.Adj u w
     · by_cases sm:C u=C w
       · have cc:pentCycle (C u) (C w)=false:=by rw[sm,cyclLoop]
         simp[diagonalDefect,defect,e,sm,cyclLoop]
       · simp[diagonalDefect,sm];dsimp[defect];split <;> norm_num
     · simp[diagonalDefect,defect,e]
   have kg(j:Fin 5):93*n/500≤ wsum C j:=by linarith only[(size1000 q n all small j).1,pos]
   let br(u:V):ℚ:=∑w:V,defect G C u w
   let U:ℚ:=∑u:V,∑w:V,missing G C u w*(((d:ℚ)-br u)*((d:ℚ)-br w))
   have b0(u:V):0≤ br u:=sum_nonneg fun w _=> by dsimp only[defect];split <;> norm_num
   have bc(u:V):br u≤(d:ℚ):=by dsimp only[br];rw[defectRow];exact_mod_cast degree u (mem_univ _)
   have bv:br v=(d:ℚ):=by dsimp only[br];rw[defectRow]
   have miss(u w:V):0≤ missing G C u w:=by dsimp only[missing];split <;> norm_num
   have m0:0≤ M:=sum_nonneg fun u _=> sum_nonneg fun w _=> miss u w
   have un:0≤ U:=sum_nonneg fun u _=> sum_nonneg fun w _=> mul_nonneg (miss u w) (mul_nonneg (sub_nonneg.mpr (bc u)) (sub_nonneg.mpr (bc w)))
   have lower:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V))
      (fun w _=> witnessLower G C (93*n/500) (by positivity) kg u w))
   have cheap:=le_trans lower (witnessUpper G tri C d (fun u=> degree u (mem_univ _)))
   simp only[←mul_sum,sum_add_distrib]at cheap
   change (93*n/500)*(D+Z)≤2*(d:ℚ)*M at cheap
   have fee:=slackAccount G tri C (93*n/500) d (Nat.cast_nonneg _) (by positivity) kg
   change (d:ℚ)*(93*n/500)*(D+Z)+U≤(d:ℚ)^2*M+D^2/2 at fee
   have tail:D/2≤(d:ℚ)^2→10*((d:ℚ)^2-D/2)^2≤9*U:=fun z=> slackLower G tri C opt v d (Nat.cast_nonneg _) br b0 bc (fun _=> rfl) bv z
   have direct:=slackSplitRat n D Z M d U pos z0 zd (Nat.cast_nonneg _) m0 un cap cheap fee tail
   apply paySlack G C r (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2) (fun _ _=>42)
   · intro i j c;linarith only[(prices i j).1 c]
   · simp only[←mul_sum];change 158*D+79*Z≤42*M;linarith only[direct]
  exact @fullPentagon1000

end ErdosGlobalPentagon1000
end



section
namespace GammaDiffCountJan2
open Finset SimpleGraph GammaPruneCountJan2
open scoped Classical
theorem total {V:Type}[Fintype V](G:SimpleGraph V):2*G.edgeSet.ncard=inc G univ univ:=by
 classical
 have h1:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
 rw[h1,←G.sum_degrees_eq_twice_card_edges]
 apply sum_congr rfl;intro v _
 rw[←SimpleGraph.card_neighborFinset_eq_degree]
 unfold row;congr 1;ext w;simp
theorem monotone {V:Type}[Fintype V](G:SimpleGraph V)(A B C D:Finset V)(ac:A⊆C)(bd:B⊆D):
 inc G A B≤ inc G C D:=by
 classical
 calc inc G A B≤ inc G A D:=sum_le_sum fun u _=> card_le_card (filter_subset_filter _ bd)
      _≤ inc G C D:=sum_le_sum_of_subset_of_nonneg ac (by intros;omega)
theorem part {V:Type}(G F:SimpleGraph V)(A B:Finset V):inc G A B≤ inc F A B+inc (G\F) A B:=by
 classical
 unfold inc row;rw[←sum_add_distrib];apply sum_le_sum;intro x _;simp only[card_filter,←sum_add_distrib]
 apply sum_le_sum;intro y _;by_cases g:G.Adj x y <;> by_cases f:F.Adj x y <;> simp[g,f,SimpleGraph.sdiff_adj]
theorem edges {V:Type}[Fintype V](G F:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤(F.induce (S:Set V)).edgeSet.ncard+(G\F).edgeSet.ncard:=by
 classical
 have g:2*(G.induce (S:Set V)).edgeSet.ncard=inc G S S:=GammaWindowJan2.two_mul_induce_edgeSet_ncard G S
 have f:2*(F.induce (S:Set V)).edgeSet.ncard=inc F S S:=GammaWindowJan2.two_mul_induce_edgeSet_ncard F S
 have t:=total (G\F);have h:=part G F S S;have q:=monotone (G\F) S S univ univ (subset_univ _) (subset_univ _);omega
theorem colouring {V:Type}[Fintype V](G F:SimpleGraph V)(f:V→ Fin 5):
 GammaEditExceptionsJan2.faults G f≤ GammaEditExceptionsJan2.faults F f+2*(G\F).edgeSet.ncard:=by
 classical
 rw[total];unfold GammaEditExceptionsJan2.faults GammaEditExceptionsJan2.bad inc row
 simp only[card_filter,←sum_add_distrib]
 apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
 by_cases g:G.Adj x y <;> by_cases k:F.Adj x y <;> by_cases l:GammaSmallPaletteJan2.Pent (f x) (f y) <;> simp[g,k,l,SimpleGraph.sdiff_adj]
theorem independent {V:Type}(F:SimpleGraph V)(S:Finset V)(ind:∀u∈S,∀v∈S,¬F.Adj u v):
 (F.induce (S:Set V)).edgeSet.ncard=0:=by
 have bot:F.induce (S:Set V)=⊥:=by
  ext u v;change F.Adj u.val v.val↔False;simp only[iff_false];exact ind _ u.property _ v.property
 rw[bot,SimpleGraph.edgeSet_bot,Set.ncard_empty]
end GammaDiffCountJan2
end

section
namespace GammaEdgeScalarJan2
theorem seed (d b a:ℚ) (dd:0≤ d) (ab:2*(253*d)≤5*a) (bd:4250*b≤(252*d)^2):
 b+a*(252*d/2-a)/2≤(252*d)^2/50:=by
 have pos:=mul_nonneg (show 0≤ a-2*(253*d)/5 by linarith) (show 0≤ a+2*(253*d)/5-252*d/2 by linarith)
 nlinarith only[pos,bd,sq_nonneg d]
theorem window (c b q:ℚ) (cc:0≤ c) (qq:0≤ q) (e:420*q≤167*c^2) (bd:4250*b≤ c^2):
 25*q^2+50*b*(2*c)^2≤(2*c^2)^2:=by
 have k:q^2≤(167*c^2/420)^2:=sq_le_sq' (by nlinarith only[qq,sq_nonneg c]) (by linarith)
 have bb:=mul_le_mul_of_nonneg_right bd (sq_nonneg c)
 nlinarith only[k,bb,sq_nonneg (c^2)]
theorem size{n d z:ℚ}(np:0< n) (dp:0≤ d) (zp:0≤ z) (dn:253*d=n) (zt:z≤5*n/32)
 (pay:(z+d)*(n/5-z)<(n-d)*d):z≤441*n/25000:=by
 have h:=GammaConeScalarJan2.scaled (z:=z) (R:=1/253) (a:=441/25000) np dp zp (by linarith) zt pay (by norm_num) (by norm_num) (by norm_num) (by norm_num[GammaConeScalarJan2.f]) (by norm_num[GammaConeScalarJan2.f]);linarith
theorem fee {n d z u:ℚ}(np:0≤ n) (dp:0≤ d) (zp:0≤ z) (up:0≤ u) (dn:253*d=n) (zt:z≤441*n/25000)
 (pay:5*u^2≤9*(3*n*d/10+z^2)):u≤13*n/250:=by
 have dn':d=n/253:=by linarith
 have zz:z^2≤(441*n/25000)^2:=sq_le_sq' (by linarith) zt
 by_contra! h
 have neg:(13*n/250)^2< u^2:=sq_lt_sq' (by linarith) h
 rw[dn']at pay;nlinarith only[pay,neg,zz,sq_nonneg n]
theorem budget{n d z b:ℚ}(dn:253*d=n) (dp:0≤ d) (zd:d≤ z) (zt:z≤441*n/25000) (bd:4250*b≤(252*d)^2):
 500*(2*((z-d)*(13*n/250))+(z-d)^2/2+2*b)≤(252*d)^2:=by
 rw[←dn]at zt ⊢
 have x:z-d≤(441*253/25000-1)*d:=by linarith
 have y:(z-d)^2≤((441*253/25000-1)*d)^2:=sq_le_sq' (by linarith) x
 have b0:=mul_le_mul_of_nonneg_right x dp
 nlinarith only[y,b0,bd,sq_nonneg d]
end GammaEdgeScalarJan2
end

section
namespace GammaEdgeWindowJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaDiffCountJan2 GammaStabilityJan2
open scoped Classical
private def Circular {V:Type}(F:SimpleGraph V):Prop:=∃(i:ℕ) (p:V→ℕ),1≤ i ∧ (∀x,p x<3*i-1) ∧
 ∀x y,F.Adj x y ↔ i≤(p y+(3*i-1)-p x)%(3*i-1) ∧ (p y+(3*i-1)-p x)%(3*i-1)<2*i
theorem density {V:Type}[Fintype V](G F:SimpleGraph V) (ng:¬Close G) (np:0< Fintype.card V)
 (cy:Circular F) (bound:4250*(G\F).edgeSet.ncard≤(Fintype.card V)^2):
 167*(Fintype.card V)^2<420*inc F univ univ:=by
 classical
 obtain ⟨i,p,hi,b,m⟩:=cy
 let C:Finset V:=univ;let n:=Fintype.card V;let h:=n/2;let B:Finset V:=∅
 let e:= (F.induce (C:Set V)).edgeSet.ncard
 let r:= (G\F).edgeSet.ncard
 have cv:C.card=n:=card_univ
 have eq:2*e=inc F univ univ:=GammaWindowJan2.two_mul_induce_edgeSet_ncard F C
 by_contra! hlow
 have lo:420*(2*e)≤167*n^2:=by rw[eq];exact hlow
 let q:ℤ:=max 0 ((2*(h:ℤ)-C.card)*C.card+2*(e:ℤ))
 have q0:0≤ q:=le_max_left _ _
 have qq:q≤2*(e:ℤ):=by
   dsimp[q];apply max_le (by positivity)
   have hh:2*(h:ℤ)≤ C.card:=by exact_mod_cast (show 2*h≤ C.card by dsimp[h];omega)
   linarith only[mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity:0≤(C.card:ℤ))]
 have eqbound:420*(q:ℚ)≤167*(n:ℚ)^2:=by
   have q':(q:ℚ)≤2*(e:ℚ):=by exact_mod_cast qq
   have lo':420*(2*(e:ℚ))≤167*(n:ℚ)^2:=by exact_mod_cast lo
   linarith
 have bud:=GammaEdgeScalarJan2.window (n:ℚ) (r:ℚ) (q:ℚ) (by positivity) (by exact_mod_cast q0)
    eqbound (by exact_mod_cast bound)
 have bu:25*q^2+50*(r:ℤ)*(2*(n:ℤ))^2≤(2*(n:ℤ)^2)^2:=by exact_mod_cast bud
 obtain ⟨S,sub,sz,num⟩:=GammaWindowJan2.core_select F C B (k:=h) (d:=i) (P:=0) (R:=r)
    (by rw[cv];exact np) hi (by rw[cv];dsimp[h];omega) (by simp[B]) p (fun x _=> b x) (fun x _ y _=> m x y)
    (by intro A _ _;have z: (F.induce (B:Set V)).edgeSet.ncard=0:=independent F B (by simp[B]);rw[z];simp[B])
    (by
     dsimp only[B];simp only[filter_empty,card_empty,sum_const_zero,mul_zero,add_zero,Nat.cast_zero,zero_add]
     change 25*q^2+50*(r:ℤ)*(2*(C.card:ℤ))^2≤((n:ℤ)*(2*(C.card:ℤ)))^2
     rw[cv];convert bu using 1 <;> ring)
 have eS:(G.induce (S:Set V)).edgeSet.ncard≤(F.induce (S:Set V)).edgeSet.ncard+r:=edges G F S
 have eqBS:B∪S=S:=by simp[B]
 rw[eqBS] at num
 apply ng;refine ⟨(S:Set V),?_,by omega⟩;rw[Set.ncard_coe_finset,sz];dsimp[h,n];omega
end GammaEdgeWindowJan2
end

section
namespace GammaEdgeAlphaJan2
open Finset SimpleGraph GammaDiffCountJan2 GammaStabilityJan2
open scoped Classical
private def Seed {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∀S:Finset V,2*Fintype.card V≤5*S.card → S.card≤ Fintype.card V/2 →
 ((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50 → Close G
theorem alpha {V:Type}[Fintype V](G F:SimpleGraph V)(ng:¬Close G)(d:ℕ)(sz:Fintype.card V=252*d)
 (bound:4250*(G\F).edgeSet.ncard≤(Fintype.card V)^2)(seed:Seed G):
 ∀I:Finset V,(∀u∈I,∀v∈I,¬F.Adj u v)→5*I.card≤2*(253*d):=by
 classical
 intro I ind;by_contra! h
 apply ng
 have ei: (G.induce (I:Set V)).edgeSet.ncard≤(G\F).edgeSet.ncard:=by
  have a:=edges G F I;rw[independent F I ind,zero_add]at a;exact a
 by_cases l: Fintype.card V/2≤ I.card
 · obtain ⟨S,sub,ss⟩:=exists_subset_card_eq l
   refine ⟨(S:Set V),?_,?_⟩
   · rw[Set.ncard_coe_finset,ss];omega
   · have e:=(GammaWindowJan2.edge_sub G sub).trans ei;omega
 · apply seed I (by rw[sz];omega) (by omega)
   have bq:4250*((G\F).edgeSet.ncard:ℚ)≤(252*(d:ℚ))^2:=by rw[sz]at bound;exact_mod_cast bound
   have q:=GammaEdgeScalarJan2.seed (d:ℚ) ((G\F).edgeSet.ncard:ℚ) (I.card:ℚ) (by positivity)
    (by exact_mod_cast h.le) bq
   have a:((G.induce (I:Set V)).edgeSet.ncard:ℚ)≤(G\F).edgeSet.ncard:=by exact_mod_cast ei
   rw[sz];push_cast;exact (add_le_add_left a _).trans q
end GammaEdgeAlphaJan2
end

section
namespace GammaEdgeLiftJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaDiffCountJan2 GammaSmallPaletteJan2
open scoped Classical
private def dup {V:Type}(F:SimpleGraph V):SimpleGraph (V×Fin 252):=F.comap Prod.fst
theorem ed {V:Type}[Fintype V](F:SimpleGraph V):(dup F).edgeSet.ncard=252^2*F.edgeSet.ncard:=by
 classical
 have rowe(v:V)(j:Fin 252):row (dup F) (v,j) univ=252*row F v univ:=by
   have p:(univ:Finset (V×Fin 252)).filter ((dup F).Adj (v,j))=((univ:Finset V).filter (F.Adj v)) ×ˢ (univ:Finset (Fin 252)):=by
     ext ⟨w,k⟩;constructor
     · intro h;exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,mem_univ _⟩
     · intro h;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp h).1).2⟩
   unfold row;rw[p,card_product,card_univ,Fintype.card_fin,mul_comm]
 have h:inc (dup F) univ univ=252^2*inc F univ univ:=by
   unfold inc;rw[Fintype.sum_prod_type]
   simp_rw[rowe,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
   ring
 have a:=total (dup F);have b:=total F
 omega
theorem off {V:Type}(G F:SimpleGraph V):(dup G)\(dup F)=dup (G\F):=by ext a b;rfl
theorem tri {V:Type}(F:SimpleGraph V) (tf:F.CliqueFree 3):(dup F).CliqueFree 3:=by
  intro s co
  obtain ⟨a,b,c,ab,ac,bc,_⟩:=SimpleGraph.is3Clique_iff.mp co
  have pq:F.Adj a.1 b.1:=ab
  have pr:F.Adj a.1 c.1:=ac
  have qr:F.Adj b.1 c.1:=bc
  exact (F.isIndepSet_neighborSet_of_triangleFree tf a.1) pq pr qr.ne qr
end GammaEdgeLiftJan2
end

section
namespace GammaEdgePaintJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaClassesJan2 GammaCyclePaintJan2 GammaCyclePriceJan2 GammaDualBudgetJan2
open scoped Classical
theorem paint {V:Type}[Fintype V](F:SimpleGraph V)(tri:F.CliqueFree 3)(d b:ℕ)
 (pos:0< d)(sz:Fintype.card V=252*d)
 (den:167*(Fintype.card V)^2<420*inc F univ univ)
 (cd:∀A:Finset V,(∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*(253*d))
 (bd:4250*b≤(Fintype.card V)^2)(sp:Sharp):
 ∃f:V→ Fin 5,500*(GammaEditExceptionsJan2.faults F f+2*b)≤(Fintype.card V)^2:=by
 classical
 let C:Finset V:=univ;let n:=253*d
 have cn:C.card+d=n:=by simp[C,sz,n];omega
 have tf:∀x∈C,∀a∈C,∀b∈C,F.Adj x a→ F.Adj x b→¬F.Adj a b:=fun _ _ _ _ _ _=> triangle F tri
 have cp:∀v∈C,5*row F v C≤2*n:=by
   intro v hv;apply cd (C.filter (F.Adj v))
   intro a ha b hb;exact triangle F tri (mem_filter.mp ha).2 (mem_filter.mp hb).2
 have dense:5*C.card*C.card<5*inc F C C+3*n*C.card:=by
   change 5*(univ:Finset V).card*_<_+3*(253*d)*_
   rw[card_univ,sz];rw[sz]at den;nlinarith only[den]
 have ind(A:Finset V)(_h:A⊆C): (∀a∈A,∀b∈A,¬F.Adj a b)→5*A.card≤2*n:=cd A
 obtain ⟨B,f,bc,hom,top,pay⟩:=GammaPressureConeJan2.pressure F C n d cn tf cp ind dense
   (GammaHighPentConeJan2.initial F C (by dsimp[n];omega) cn (by dsimp[n];omega) dense ind cp tf)
 let L:Finset V:=C\B;let z:ℚ:=(n:ℚ)-B.card
 have num:(n:ℚ)=253*(d:ℚ):=by dsimp[n];push_cast;rfl
 have nn:0<(n:ℚ):=by rw[num];positivity
 have bn:B.card≤ n:=by have h:=card_le_card bc;omega
 have zn:0≤ z:=sub_nonneg.mpr (by exact_mod_cast bn)
 have zd:(d:ℚ)≤ z:=by
   dsimp only[z]
   have h:(d:ℚ)+B.card≤ n:=by exact_mod_cast (show d+B.card≤ n by have hh:=card_le_card bc;omega)
   linarith
 have ss:=GammaEdgeScalarJan2.size nn (show (0:ℚ)≤ d by positivity) zn num.symm top pay
 have xl:(L.card:ℚ)=z-d:=by
   dsimp only[L,z];rw[card_sdiff_of_subset bc,Nat.cast_sub (card_le_card bc)]
   have q:(C.card:ℚ)+d=n:=by exact_mod_cast cn
   linarith
 let m:ℚ:=∑i,(missing F (cls B f i) (cls B f (i+1)):ℚ)
 have mf:m≤3*(n:ℚ)*d/10+z^2:=fHull F C B f n d bc cn dense cp hom (pairCapLocal F B f n (fun A _=> cd A) hom)
 let u:V→ℚ:=fun v=> cross F B f v (pick F B f v)
 have ub(v:V):u v≤13*(n:ℚ)/250:=by
   have q:=account F F B f v sp (fun _ _ _ _=> triangle F tri)
   have q':5*(u v)^2≤9*m:=by dsimp only[u,m];exact_mod_cast q
   apply GammaEdgeScalarJan2.fee nn.le (by positivity) zn (by dsimp[u];positivity) num.symm ss
   linarith only[q',mf]
 have su:(∑v∈L,u v)≤(z-d)*(13*n/250):=calc
   _≤∑_v∈L,13*(n:ℚ)/250:=sum_le_sum fun v _=> ub v
   _=_:=by simp only[sum_const,nsmul_eq_mul,xl]
 have glob:=globally F tri B f hom
 change (GammaEditExceptionsJan2.faults F (colour F B f):ℚ)≤2*(∑v∈L,u v)+(L.card:ℚ)^2/2 at glob
 rw[xl] at glob
 have bq:4250*(b:ℚ)≤(252*(d:ℚ))^2:=by rw[sz]at bd;exact_mod_cast bd
 have k:=GammaEdgeScalarJan2.budget num.symm (by positivity) zd ss bq
 refine ⟨colour F B f,?_⟩;rw[sz]
 exact_mod_cast (show 500*((GammaEditExceptionsJan2.faults F (colour F B f):ℚ)+2*(b:ℚ))≤(252*(d:ℚ))^2 by linarith only[su,glob,k])
end GammaEdgePaintJan2
end

section
namespace GammaEdgeActualJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaStabilityJan2 GammaDiffCountJan2 GammaEdgeWindowJan2 GammaEdgeAlphaJan2 GammaEdgeLiftJan2 GammaCyclePriceJan2
open scoped Classical
theorem actual {V:Type}[Fintype V](G F:SimpleGraph V) (gt:G.CliqueFree 3) (ft:F.CliqueFree 3)
 (bound:4250*(G\F).edgeSet.ncard≤(Fintype.card V)^2)
 (alt:Circular F ∨ 167*(Fintype.card V)^2<840*F.edgeSet.ncard)
 (push:¬Close G → ¬Close (dup G)) (seed:Seed (dup G)) (sharp:Sharp)
 (edit:∀g:(V×Fin 252)→ Fin 5,500*GammaEditExceptionsJan2.faults (dup G) g≤(Fintype.card (V×Fin 252))^2→ Close (dup G)):
 Close G:=by
 classical
 by_contra ng
 have nh:=push ng
 let d:=Fintype.card V;let H:=dup G;let K:=dup F;let b:=(H\K).edgeSet.ncard
 have np:0< d:=by
   by_contra! h;apply ng;refine ⟨∅,by simp[d]at h;omega,?_⟩
   have z:G.induce (∅:Set V)=⊥:=Subsingleton.elim _ _
   rw[z,SimpleGraph.edgeSet_bot,Set.ncard_empty,mul_zero];omega
 have sz:Fintype.card (V×Fin 252)=252*d:=by rw[Fintype.card_prod,Fintype.card_fin,mul_comm]
 have bu:4250*b≤(Fintype.card (V×Fin 252))^2:=by
   dsimp only[b,H,K];rw[off,ed,sz,mul_pow]
   have p:=Nat.mul_le_mul_left (252^2) bound
   change 4250*(252^2*(G\F).edgeSet.ncard)≤252^2*(Fintype.card V)^2
   nlinarith only[p]
 have den:167*(Fintype.card (V×Fin 252))^2<420*inc K univ univ:=by
   rcases alt with cy|dense
   · apply density H K nh (by rw[sz];omega) _ bu
     obtain ⟨i,p,hi,hb,hm⟩:=cy
     exact ⟨i,fun x=> p x.1,hi,fun x=> hb x.1,fun x y=> hm x.1 y.1⟩
   · rw[←total,sz,mul_pow];dsimp only[K];rw[ed]
     have h:=Nat.mul_lt_mul_of_pos_left dense (by decide:0<252^2)
     dsimp only[d];nlinarith only[h]
 obtain ⟨g,hg⟩:=GammaEdgePaintJan2.paint K (tri F ft) d b np sz den (alpha H K nh d sz bu seed) bu sharp
 have lo:=colouring H K g
 apply nh;apply edit g
 have w:=Nat.mul_le_mul_left 500 lo
 exact w.trans hg
end GammaEdgeActualJan2
end

section
namespace GammaEdgeUniversalJan2
open Finset SimpleGraph GammaEdgeWindowJan2
open scoped Classical
theorem transfer {V:Type}[Fintype V](G H:SimpleGraph V) (tri:G.CliqueFree 3)
 (bound:4250*(G\H).edgeSet.ncard≤(Fintype.card V)^2)
 (i:ℕ) (hi:1≤ i) (p:V→ℕ) (hb:∀v,p v<3*i-1)
 (hom:∀u v,H.Adj u v → (p u+i≤ p v ∧ p v< p u+2*i) ∨ (p v+i≤ p u ∧ p u< p v+2*i))
 (all4250:∀F:SimpleGraph V,F.CliqueFree 3 →
 4250*(G\F).edgeSet.ncard≤(Fintype.card V)^2 → Circular F → GammaStabilityJan2.Close G):
 ∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let F:=GammaHullJan2.hull (univ:Finset V) i p
 have ft:F.CliqueFree 3:=by
  intro s co
  obtain ⟨x,y,z,xy,xz,yz,_⟩:=is3Clique_iff.mp co
  exact GammaHullJan2.tr univ i p x (mem_univ _) y (mem_univ _) z (mem_univ _) xy xz yz
 have map:H≤ F:=fun a b e=> ⟨mem_univ _,mem_univ _,hom a b e⟩
 have off:(G\F)≤(G\H):=fun a b e=> ⟨e.1,fun v=> e.2 (map v)⟩
 apply all4250 F ft ((Nat.mul_le_mul_left 4250 (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono off))).trans bound)
 refine ⟨i,p,hi,hb,?_⟩
 intro a b
 exact (show F.Adj a b ↔ GammaFoldJan2.Adj i (p a) (p b) from
    ⟨fun h=> h.2.2,fun e=>⟨mem_univ _,mem_univ _,e⟩⟩).trans (GammaSmallPaletteJan2.circIff hi (hb a) (hb b))
end GammaEdgeUniversalJan2
end
open Finset SimpleGraph GammaStabilityJan2 GammaDiffCountJan2 GammaDeletionBaseJan2 GammaEdgeWindowJan2 GammaEdgeLiftJan2 GammaCyclePriceJan2
open scoped Classical
private theorem toClose {V:Type}[Fintype V](G:SimpleGraph V)
 (h:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Close G:=by
 obtain ⟨T,sz,se⟩:=h;refine ⟨(T:Set V),?_,se⟩;rw[Set.ncard_coe_finset,sz];omega
private theorem all4250 {V:Type}[Fintype V](G F:SimpleGraph V)(gt:G.CliqueFree 3)(ft:F.CliqueFree 3)
 (bound:4250*(G\F).edgeSet.ncard≤(Fintype.card V)^2)
 (model:Circular F ∨ 167*(Fintype.card V)^2<840*F.edgeSet.ncard):Close G:=by
 classical
 apply GammaEdgeActualJan2.actual G F gt ft bound model
 · intro ng
   have h:∀S:Set V,2*S.ncard+1≥Fintype.card V → 50*(G.induce S).edgeSet.ncard>(Fintype.card V)^2:=by
    intro S sz;by_contra! h;exact ng ⟨S,sz,h⟩
   obtain ⟨H,ident,_,bad,_⟩:=OMA.R_Erdos128_erdos_128_R3.blowup_counterexample G gt h 126 (by decide)
   have eq:H=dup G:=by ext ⟨u,i⟩ ⟨v,j⟩;exact ident u i v j
   intro yes;obtain ⟨S,sz,se⟩:=yes
   exact (not_lt_of_ge se) (by simpa only[eq] using (bad S sz))
 · intro S lo sm en;exact toClose _ (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed (dup G) (tri G gt) S lo sm en)
 · exact fun b h i m=> OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5.HighSharp45.betaSquare b h i m
 · intro f h;apply toClose _;apply ErdosGlobalPentagon1000.fullPentagon1000 _ (tri G gt) f
   rw[←GammaDeletionBaseJan2.edCount (dup G) _]at h;exact h
theorem sparseHalf_afterCircularEdgeDeletion4250 {V:Type}[Fintype V](G H:SimpleGraph V)(triG:G.CliqueFree 3)
 (bound:4250*(G\H).edgeSet.ncard≤(Fintype.card V)^2)
 (i:ℕ)(hi:1≤ i)(p:V→ℕ)(hb:∀v,p v<3*i-1)
 (hom:∀u v,H.Adj u v → (p u+i≤ p v ∧ p v< p u+2*i) ∨ (p v+i≤ p u ∧ p u< p v+2*i)):
 ∃S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=
 GammaEdgeUniversalJan2.transfer G H triG bound i hi p hb hom
  (fun F ft b cy=>all4250 G F triG ft b (Or.inl cy))
theorem sparseHalf_nearDenseTriangleFree4250 {V:Type}[Fintype V](G F:SimpleGraph V)(gt:G.CliqueFree 3)(ft:F.CliqueFree 3)
 (bound:4250*(G\F).edgeSet.ncard≤(Fintype.card V)^2)(dense:167*(Fintype.card V)^2<840*F.edgeSet.ncard):
 ∃S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=
 all4250 G F gt ft bound (Or.inr dense)
/-- The second branch allows arbitrary edge deletions to a high-density triangle-free template.
The target graph need not be dense and need not be its subgraph. -/
private def EdgeNear {V:Type}[Fintype V](G:SimpleGraph V)(q:ℕ)(circleOnly:Bool):Prop:=
 ∃F:SimpleGraph V,F.CliqueFree 3 ∧ (Circular F ∨ (circleOnly=false ∧ 167*(Fintype.card V)^2<840*F.edgeSet.ncard))
 ∧ q*(G\F).edgeSet.ncard≤(Fintype.card V)^2

/-- Wider circular editing band, beyond the solved radius. -/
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
    EdgeNear G 1000 true → ¬EdgeNear G 4250 false →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- The remaining counterexamples lie outside the wider circular band and outside the solved dense-completion neighborhood. -/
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
    ¬EdgeNear G 1000 true → ¬EdgeNear G 4250 false →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5.H2 :=by
 intro small far V inst G gt a b c d e f g h i j k l m n
 by_cases cover:EdgeNear G 4250 false
 · obtain ⟨F,ft,model,bd⟩:=cover
   exact all4250 G F gt ft bd (model.imp_right And.right)
 by_cases wide:EdgeNear G 1000 true
 · exact small V G gt a b c d e f g h i j k l m n wide cover
 · exact far V G gt a b c d e f g h i j k l m n wide cover
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R3
