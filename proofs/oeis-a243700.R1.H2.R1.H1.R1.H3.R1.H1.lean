import OMAReductions.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1

/-!
Count the tail by comparing occupied indices on two nested intervals.
This adapts the greedy extension and stock argument from the accepted
reduction oeis-a243700.R2, based on @perturbedmuffin's desk note 596848.
The original sequence formalization is due to @Dugongue.
-/
open OMA.S_oeis_a243700 Filter Finset

namespace A243700Greedy

open OMA.S_oeis_a243700

/-- At an index not already used as a value, every fresh larger value is
an admissible competitor for the lexicographically least valid sequence. -/
lemma le_of_fresh_large {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hnfree : ∀ k, 1 ≤ k → k < n → a k ≠ n)
    (ht : n < t)
    (htfree : ∀ k, 1 ≤ k → k < n → a k ≠ t) :
    a n ≤ t := by
  classical
  rcases ha.1 with ⟨ha0, ha1, hapos, hainj, hadiv⟩
  let c : ℕ → ℕ := fun k => if k < n then a k else t
  let S : ℕ := ∑ k ∈ Finset.Icc 1 n, c k
  let D : ℕ := S + 1
  let b : ℕ → ℕ := fun k =>
    if k ≤ n then c k else
    if k = n + 1 then n * D + 1 else (2 * k - n - 1) * D
  have hD : D = S + 1 := rfl
  have hDpos : 0 < D := by omega
  have hcpos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ c k := by
    dsimp [c]
    split
    · exact hapos k hk
    · omega
  have hcS {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : c k ≤ S := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  have htS : t ≤ S := by
    simpa [c] using hcS (k := n) (by omega) le_rfl
  have hnS : n < S := ht.trans_le htS
  have hbsmall {k : ℕ} (hk : k ≤ n) : b k = c k := by simp [b, hk]
  have hback {k : ℕ} (hk : k < n) : b k = a k := by
    simp [b, hk.le, c, hk]
  have hbnt : b n = t := by simp [b, c]
  have hbfirst : b (n + 1) = n * D + 1 := by simp [b]
  have hbnext {k : ℕ} (hk : n + 1 < k) : b k = (2 * k - n - 1) * D := by
    simp [b, show ¬k ≤ n by omega, show k ≠ n + 1 by omega]
  have hblarge {k : ℕ} (hk : n < k) : S < b k := by
    by_cases hfirst : k = n + 1
    · rw [hfirst, hbfirst]
      have hmul := Nat.mul_le_mul_right D (show 1 ≤ n by omega)
      simp only [one_mul] at hmul
      omega
    · rw [hbnext (by omega)]
      have hcoeff : 1 ≤ 2 * k - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      simp only [one_mul] at hmul
      omega
  have hbtail {i j : ℕ} (hi : n < i) (hij : i < j) : b i < b j := by
    by_cases hfirst : i = n + 1
    · rw [hfirst, hbfirst, hbnext (by omega)]
      have hcoeff : n + 3 ≤ 2 * j - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      nlinarith
    · rw [hbnext (by omega), hbnext (by omega)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDpos
  have hcinj {i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (hi : i ≤ n) (hj : j ≤ n) (heq : c i = c j) : i = j := by
    by_cases hil : i < n
    · by_cases hjl : j < n
      · exact hainj i j hi1 hj1 (by simpa [c, hil, hjl] using heq)
      · have hjn : j = n := by omega
        subst j
        exact False.elim (htfree i hi1 hil (by simpa [c, hil] using heq))
    · have hin : i = n := by omega
      subst i
      by_cases hjl : j < n
      · exact False.elim (htfree j hj1 hjl (by simpa [c, hjl] using heq.symm))
      · omega
  have hbpos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ b k := by
    by_cases hkn : k ≤ n
    · rw [hbsmall hkn]
      exact hcpos hk
    · have := hblarge (show n < k by omega)
      omega
  have hbinj (i j : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (heq : b i = b j) : i = j := by
    by_cases hi : i ≤ n
    · by_cases hj : j ≤ n
      · exact hcinj hi1 hj1 hi hj (by simpa only [hbsmall hi, hbsmall hj] using heq)
      · have his := hcS hi1 hi
        have hjs := hblarge (show n < j by omega)
        rw [hbsmall hi] at heq
        omega
    · by_cases hj : j ≤ n
      · have hjs := hcS hj1 hj
        have his := hblarge (show n < i by omega)
        rw [hbsmall hj] at heq
        omega
      · rcases lt_trichotomy i j with hij | hij | hij
        · have := hbtail (show n < i by omega) hij
          omega
        · exact hij
        · have := hbtail (show n < j by omega) hij
          omega
  have hprefix : (∑ k ∈ Finset.Icc 1 n, b k) = S := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hbsmall (Finset.mem_Icc.mp hk).2
  have hsum : ∀ j, n + 1 ≤ j →
      (∑ k ∈ Finset.Icc 1 j, b k) = j * (j - n) * D := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hprefix, hbfirst]
        rw [show n + 1 - n = 1 by omega]
        dsimp [D]
        ring
    | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, hbnext (by omega)]
        rw [show j + 1 - n = (j - n) + 1 by omega,
          show 2 * (j + 1) - n - 1 = j + (j - n) + 1 by omega]
        ring
  have hdivtail (j : ℕ) (hj : n < j) : j ∣ ∑ k ∈ Finset.Icc 1 j, b k := by
    rw [hsum j (by omega)]
    exact ⟨(j - n) * D, by ring⟩
  have hbvalid : IsValidA243700 b := by
    refine ⟨?_, ?_, hbpos, hbinj, ?_⟩
    · rw [hback (by omega : 0 < n)]
      exact ha0
    · rw [hback (by omega : 1 < n)]
      exact ha1
    · intro k hk
      by_cases hlarge : n < b k
      · exact hdivtail (b k) hlarge
      · have hkn : k ≤ n := by
          by_contra h
          have := hblarge (show n < k by omega)
          omega
        have hklt : k < n := by
          by_contra h
          have he : k = n := by omega
          rw [he, hbnt] at hlarge
          exact hlarge ht
        have haklt : a k < n := by
          rw [hback hklt] at hlarge
          have := hnfree k hk hklt
          omega
        have heq : (∑ j ∈ Finset.Icc 1 (a k), b j) =
            ∑ j ∈ Finset.Icc 1 (a k), a j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hback (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 haklt)
        rw [hback hklt, heq]
        exact hadiv k hk
  by_contra hnot
  have hta : t < a n := by omega
  rcases ha.2 b hbvalid with heq | ⟨m, hm, hprev, hlt⟩
  · have := congrFun heq n
    rw [hbnt] at this
    omega
  · by_cases hmn : m < n
    · rw [hback hmn] at hlt
      exact (lt_irrefl _ hlt)
    · by_cases he : m = n
      · subst m
        rw [hbnt] at hlt
        omega
      · have heq := hprev n (by omega) (by omega)
        rw [hbnt] at heq
        omega

end A243700Greedy


namespace Crossings

def exits (a : ℕ → ℕ) (m n : ℕ) := (Icc 1 m).filter (fun i => n < a i)
def inside (a : ℕ → ℕ) (n : ℕ) := (Icc 1 n).image a ∩ Icc 1 n

lemma occupancy (a : ℕ → ℕ) (ha : IsA243700 a) (n : ℕ) :
    (inside a n).card + (exits a n n).card = n := by
  have hi : Set.InjOn a (Icc 1 n : Finset ℕ) := by
    intro i hi j hj eq
    exact ha.1.2.2.2.1 i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 eq
  have h : inside a n = ((Icc 1 n).filter (fun i => ¬ n < a i)).image a := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,hx⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,not_lt_of_ge (mem_Icc.mp hx).2⟩,rfl⟩
    · intro hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hle⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,
        mem_Icc.mpr ⟨ha.1.2.2.1 i (mem_Icc.mp hi).1,le_of_not_gt hle⟩⟩
  rw [h,card_image_of_injOn (hi.mono (filter_subset _ _)),add_comm]
  unfold exits
  rw [← card_union_of_disjoint (by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2)]
  rw [show ((Icc 1 n).filter fun i => n < a i) ∪
      ((Icc 1 n).filter fun i => ¬ n < a i) = Icc 1 n by ext; simp; omega]
  simp

lemma lone (a : ℕ → ℕ) (ha : IsA243700 a) (n : ℕ) :
    (exits a n n \ inside a n).card ≤ 1 := by
  have aux (i j : ℕ) (hi : i ∈ exits a n n \ inside a n)
      (hj : j ∈ exits a n n \ inside a n) (hij : i < j) : False := by
    obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
    obtain ⟨hj,hv⟩ := mem_sdiff.mp hj
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨hj,_⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    have h3 := (mem_Icc.mp hj).2
    have hi2 : 2 ≤ i := by
      by_contra! h
      have := ha.1.2.1
      rw [show i = 1 by omega,this] at ht
      omega
    have hf {k : ℕ} (hk : 1 ≤ k) (hki : k < i) : a k ≠ i ∧ a k ≠ j := by
      have him : a k ∈ (Icc 1 n).image a :=
        mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,rfl⟩
      exact ⟨fun e => hu (mem_inter.mpr ⟨e ▸ him,hi⟩),fun e => hv (mem_inter.mpr ⟨e ▸ him,hj⟩)⟩
    have := A243700Greedy.le_of_fresh_large ha hi2 (fun _ hk hki => (hf hk hki).1)
      hij (fun _ hk hki => (hf hk hki).2)
    omega
  apply card_le_one.mpr
  intro i hi j hj
  exact le_antisymm (le_of_not_gt (aux j i hj hi)) (le_of_not_gt (aux i j hi hj))

lemma two_scales (a : ℕ → ℕ) (ha : IsA243700 a) (m n : ℕ) (hm : m ≤ n) :
    2*(exits a n n).card + m ≤ n + (exits a m m).card + (exits a m n).card + 1 := by
  let early := inside a m
  let late := (exits a n n ∩ inside a n) \ Icc 1 m
  have hdis : Disjoint early late := by
    rw [disjoint_left]
    exact fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  have hsub : early ∪ late ⊆ inside a n := by
    intro i hi
    rcases mem_union.mp hi with hl|hr
    · obtain ⟨hd,hi⟩ := mem_inter.mp hl
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
      exact mem_inter.mpr ⟨mem_image.mpr ⟨k,Icc_subset_Icc le_rfl hm hk,rfl⟩,
        Icc_subset_Icc le_rfl hm hi⟩
    · exact (mem_inter.mp (mem_sdiff.mp hr).1).2
  have hupper := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hupper
  have hlower : exits a n n ⊆ late ∪ exits a m n ∪ (exits a n n \ inside a n) := by
    intro i hi
    by_cases h : i ∈ inside a n
    · apply mem_union_left
      by_cases h' : i ∈ Icc 1 m
      · exact mem_union_right _ (mem_filter.mpr ⟨h',(mem_filter.mp hi).2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,h⟩,h'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hc := (card_le_card hlower).trans (card_union_le _ _)
  have hd := card_union_le late (exits a m n)
  have hs := lone a ha n
  have he := occupancy a ha m
  have hu := occupancy a ha n
  unfold early at hupper
  omega

end Crossings

theorem OMA.solution : OMA.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro a ha
  dsimp only
  intro m n h
  have sub : Crossings.exits a m n ⊆ Crossings.exits a m (2*m) := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,h.trans_lt hu⟩
  exact (Crossings.two_scales a ha m n (by omega)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (card_le_card sub) _) _)
