import OMAReductions.R_oeis_a257340_R2_H2_R1_H2_R1

open Finset OMA.S_oeis_a257340 OMA.R_oeis_a257340_R2_H2_R1
open scoped Classical
private theorem sparse_prime {a : ℕ → ℕ} (a0 : a 0 = 1)
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (N t p : ℕ) (ht : 4*(1+64*⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊) ≤ t)
    (hp : 64*t^7 ≤ p) :
    t * ((range N).filter fun i => p ∣ a i).card ≤ 2*N := by
  classical
  let X := 64*t^6*N
  let L := (range N).filter fun i => a i ≤ X ∧ p ∣ a i
  let B := (range N).filter fun i => X < a i
  have tp : 0 < t := by omega
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp
  have large : t*B.card ≤ N := (tails _ (Nat.le_ceil _) a a0 g N t ht).1
  have low : L.card ≤ X/p := mult_count (s := L) (OMA.R_oeis_a257340_R2.greedy_injective a g) X p
    (fun i hi => ⟨positive a0 g i,(mem_filter.mp hi).2⟩)
  have bd : t * L.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*t^6 by positivity)
    calc
      _ = L.card * (64*t^7) := by ring
      _ ≤ L.card*p := Nat.mul_le_mul_left _ hp
      _ ≤ X := (Nat.le_div_iff_mul_le pp).mp low
  have sub : ((range N).filter fun i => p ∣ a i) ⊆ L ∪ B := by
    intro i hi
    obtain ⟨loc,d⟩ := mem_filter.mp hi
    rcases le_or_gt (a i) X with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨loc,h,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨loc,h⟩)
  refine (Nat.mul_le_mul_left t ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add]
  omega

private theorem bound_clear {a : ℕ → ℕ} (a0 : a 0 = 1)
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (m p N : ℕ) (hm : 0 < m) (miss : ∀ i < N, a i ≠ m) :
    ((range N).filter fun i => ∀ j < i, Adjacent (position j) (position i) →
      ∀ q ∈ m.primeFactors.erase p, ¬ q ∣ a j).card ≤
      m + 3*((range N).filter fun i => p ∣ a i).card := by
  classical
  let F := (range N).filter fun i => ∀ j < i, Adjacent (position j) (position i) →
      ∀ q ∈ m.primeFactors.erase p, ¬ q ∣ a j
  let L := F.filter fun i => a i ≤ m
  have little : L.card ≤ m := by
    simpa using mult_count (s := L) (OMA.R_oeis_a257340_R2.greedy_injective a g) m 1
      (fun i hi => ⟨positive a0 g i,(mem_filter.mp hi).2,one_dvd _⟩)
  have blocked : (F \ L).card ≤ 3*((range N).filter fun i => p ∣ a i).card := by
    apply blocks
    intro i hi
    obtain ⟨fi,li⟩ := mem_sdiff.mp hi
    obtain ⟨loc,clear⟩ := mem_filter.mp fi
    have high : m < a i := lt_of_not_ge fun le => li (mem_filter.mpr ⟨fi,le⟩)
    have ip : 0 < i := by
      by_contra! bad
      rw [show i = 0 by omega,a0] at high
      omega
    have no : ¬(∀ j < i, Adjacent (position j) (position i) → m.Coprime (a j)) := by
      intro cop
      exact high.not_ge ((g i ip).2 ⟨hm,fun j lt => miss j (lt.trans (mem_range.mp loc)),cop⟩)
    push Not at no
    obtain ⟨j,lt,adj,bad⟩ := no
    obtain ⟨q,pr,dm,dj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have eq : q = p := by
      by_contra ne
      exact clear j lt adj q (mem_erase.mpr ⟨ne,pr.mem_primeFactors dm hm.ne'⟩) dj
    subst q
    have jp : 0 < j := by
      by_contra! badj
      rw [show j = 0 by omega,a0] at dj
      exact pr.ne_one (Nat.eq_one_of_dvd_one dj)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt.trans (mem_range.mp loc)),dj⟩,jp,lt,adj⟩
  have e := card_sdiff_add_card_eq_card (show L ⊆ F from filter_subset _ _)
  change F.card ≤ _
  omega

theorem OMA.solution : OMA.R_oeis_a257340_R2_H2_R1_H2_R1.H1 := by
  intro a ha g m p N t hm miss ht hp
  have sparse := sparse_prime ha g N t p ht hp
  refine (Nat.mul_le_mul_left t (bound_clear ha g m p N hm miss)).trans ?_
  rw [Nat.mul_add,mul_left_comm t 3]
  omega

