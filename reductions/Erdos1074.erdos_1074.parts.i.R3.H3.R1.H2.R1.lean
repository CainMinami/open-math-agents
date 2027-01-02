import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R3_H3_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/1074
/-!
We can drop both size restrictions at bounded average cost, even
counting every excluded prime separately. Use the Wilson tail estimate
of @Ethant35 in the R3 ancestor, summing the incidence matrix by columns.
The two remaining questions involve unrestricted prime factors only.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R3_H3_R1_H2_R1

open Nat Finset Filter
open scoped BigOperators Nat Topology Classical

/-- The extra primes at a positive displacement cost at most N in total.
Row m and column j correspond to the prime m+j+2. -/
theorem short_incidence (N : ℕ) :
    (∑ m ∈ range N, ((m ! + 1).primeFactors.filter (fun p =>
      m + 1 < p ∧ (p - 1 - m)^2 ≤ m)).card) ≤ N := by
  let T := N.sqrt
  let R (m j : ℕ) := (m + (j+1) + 1).Prime ∧ m + (j+1) + 1 ∣ m ! + 1 ∧ (j+1)^2 ≤ m
  have col (j : ℕ) (hj : j ∈ range T) : ((range N).filter (fun m => R m j)).card ≤ T := by
    have h := OMA.R_Erdos1074_erdos_1074_parts_i_R3.tail_card (Nat.succ_pos j)
      ((range N).filter (fun m => R m j)) (fun _ hm => (mem_filter.mp hm).2)
    have := mem_range.mp hj
    omega
  calc
    _ ≤ ∑ m ∈ range N, ∑ j ∈ range T, if R m j then (1 : ℕ) else 0 := by
      apply sum_le_sum
      intro m hm
      rw [Finset.sum_boole (R m) (range T), Nat.cast_id]
      apply card_le_card_of_injOn (fun p => p - 2 - m)
      · intro p hp
        obtain ⟨hp', hgt, hsq⟩ := mem_filter.mp hp
        have hle : p - 1 - m ≤ T := by
          apply Nat.le_sqrt.mpr
          rw [← sq]
          exact hsq.trans (mem_range.mp hm).le
        change p - 2 - m ∈ (range T).filter (R m)
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        dsimp only [R]
        rw [show m + (p - 2 - m + 1) + 1 = p by omega,
          show p - 2 - m + 1 = p - 1 - m by omega]
        exact ⟨Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', hsq⟩
      · intro p hp q hq he
        have := (mem_filter.mp hp).2.1
        have := (mem_filter.mp hq).2.1
        dsimp at he
        omega
    _ = ∑ j ∈ range T, ∑ m ∈ range N, if R m j then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ range T, T := by
      apply sum_le_sum
      intro j hj
      rw [Finset.sum_boole (fun m => R m j) (range N), Nat.cast_id]
      exact col j hj
    _ ≤ N := by simpa [T] using Nat.sqrt_le N

theorem large_card (n : ℕ) :
    (n.primeFactors.filter (fun p => n < p^2)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp', h₁⟩ := mem_filter.mp hp
  obtain ⟨hq', h₂⟩ := mem_filter.mp hq
  obtain ⟨pp, dp, hn⟩ := Nat.mem_primeFactors.mp hp'
  obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq'
  by_contra ne
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (((Nat.coprime_primes pp pq).2 ne).mul_dvd_of_dvd_of_dvd dp dq)
  rcases le_total p q with l | l
  · exact h₁.not_ge ((show p^2 ≤ p*q by rw [sq]; exact Nat.mul_le_mul_left _ l).trans h)
  · exact h₂.not_ge ((show q^2 ≤ p*q by rw [sq]; exact Nat.mul_le_mul_right _ l).trans h)

theorem loss (m : ℕ) :
    let P := (m ! + 1).primeFactors
    let B := P.filter (fun p => ∃ q ∈ P, q < p ∧ m ∣ p - q)
    let S := P.filter (fun p => m + 1 < p ∧ (p - 1 - m)^2 ≤ m)
    let Q := P.filter (fun p => p^2 ≤ m ! + 1 ∧ m < (p - 1 - m)^2)
    P.card ≤ (Q.image (fun p => p % m)).card + B.card + S.card + 2 := by
  intro P B S Q
  let L := P.filter (fun p => m ! + 1 < p^2)
  have hl : L.card ≤ 1 := large_card _
  have unique (p q : ℕ) (hp : p ∈ Q \ B) (hq : q ∈ Q \ B)
      (lt : q < p) (e : q % m = p % m) : False := by
    obtain ⟨hpQ, hn⟩ := mem_sdiff.mp hp
    exact hn (mem_filter.mpr ⟨(mem_filter.mp hpQ).1, q,
      (mem_filter.mp (mem_sdiff.mp hq).1).1, lt, (Nat.modEq_iff_dvd' lt.le).mp e⟩)
  have hinj : (Q \ B).card ≤ (Q.image (fun p => p % m)).card := by
    apply card_le_card_of_injOn (fun p => p % m)
    · exact fun p hp => mem_image_of_mem _ (mem_sdiff.mp hp).1
    · intro p hp q hq he
      rcases lt_trichotomy p q with lt | eq | gt
      · exact (unique q p hq hp lt he).elim
      · exact eq
      · exact (unique p q hp hq gt he.symm).elim
  have sub : P ⊆ (((Q \ B) ∪ B) ∪ S) ∪ (L ∪ {m + 1}) := by
    intro p hp
    have gt : m < p := by
      obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra! h
      have hh := Nat.dvd_sub hd (Nat.dvd_factorial pp.pos h)
      exact pp.ne_one (Nat.dvd_one.mp (by simpa using hh))
    by_cases h : m ! + 1 < p^2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, h⟩))
    by_cases he : p = m + 1
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr he))
    apply mem_union_left
    by_cases hs : (p - 1 - m)^2 ≤ m
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega, hs⟩)
    apply mem_union_left
    by_cases hb : p ∈ B
    · exact mem_union_right _ hb
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hp, le_of_not_gt h, lt_of_not_ge hs⟩, hb⟩)
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_union_le ((Q \ B) ∪ B) S
  have h₃ := card_union_le (Q \ B) B
  have h₄ := card_union_le L {m + 1}
  rw [card_singleton] at h₄
  omega

theorem transfer (a b w : ℕ → ℕ) (C : ℕ)
    (grow : ∀ t : ℕ, Tendsto (fun N : ℕ =>
      (((range N).filter (fun m => a m < t)).card : ℝ) / N) atTop (𝓝 0))
    (cost : ∀ N, ∑ m ∈ range N, w m ≤ C * N)
    (bound : ∀ m, a m ≤ b m + w m) (d : ℕ) :
    Tendsto (fun N : ℕ => (((range N).filter (fun m => b m < d)).card : ℝ) / N)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  have ep : 0 < ε / 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  have hk' : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have ck : (C : ℝ) < k * (ε / 2) := (div_lt_iff₀ ep).mp hk
  filter_upwards [Metric.tendsto_nhds.mp (grow (d+k)) (ε / 2) ep,
    eventually_gt_atTop (0 : ℕ)] with N hN hn
  let X := (range N).filter (fun m => b m < d)
  let Y := (range N).filter (fun m => a m < d+k)
  have sum : k * (X \ Y).card ≤ C * N := by
    calc
      _ = ∑ _ ∈ X \ Y, k := by simp [mul_comm]
      _ ≤ ∑ m ∈ X \ Y, w m := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hx, hy⟩ := mem_sdiff.mp hm
        obtain ⟨hmn, hmd⟩ := mem_filter.mp hx
        have h : ¬ a m < d+k := fun u => hy (mem_filter.mpr ⟨hmn, u⟩)
        have := bound m
        omega
      _ ≤ ∑ m ∈ range N, w m := sum_le_sum_of_subset_of_nonneg
        (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).1) (by intros; omega)
      _ ≤ _ := cost N
  have hp : (0 : ℝ) < N := by positivity
  have hcast : (k : ℝ) * (X \ Y).card ≤ C * (N : ℝ) := by exact_mod_cast sum
  have hxy : ((X \ Y).card : ℝ) < ε / 2 * N := by
    apply lt_of_mul_lt_mul_left _ hk'.le
    rw [← mul_assoc]
    exact hcast.trans_lt (mul_lt_mul_of_pos_right ck hp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN ⊢
  have hy : (Y.card : ℝ) < ε / 2 * N := (div_lt_iff₀ hp).mp hN
  have hx : (X.card : ℝ) ≤ (X \ Y).card + (Y.card : ℝ) := by
    exact_mod_cast (show X.card ≤ (X \ Y).card + Y.card by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left)
  change (X.card : ℝ) / N < ε
  apply (div_lt_iff₀ hp).mpr
  linarith

-- Unrestricted distinct prime factor counts grow in density.
def H1 : Prop :=
  ∀ t : ℕ, Tendsto (fun N : ℕ =>
    (((range N).filter (fun m => (m ! + 1).primeFactors.card < t)).card : ℝ)
      / N) atTop (𝓝 0)

-- Bound the average number of primes with a smaller partner at a
-- positive multiple of m. Count each larger endpoint only once.
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, (∑ m ∈ range N,
    let P := (m ! + 1).primeFactors
    (P.filter (fun p => ∃ q ∈ P, q < p ∧ m ∣ p - q)).card) ≤ C * N

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_i_R3_H3_R1.H2 := by
  rintro h ⟨C, hc⟩ d
  let P (m : ℕ) := (m ! + 1).primeFactors
  let B (m : ℕ) := ((P m).filter (fun p => ∃ q ∈ P m, q < p ∧ m ∣ p - q)).card
  let S (m : ℕ) := ((P m).filter (fun p => m + 1 < p ∧ (p - 1 - m)^2 ≤ m)).card
  let b (m : ℕ) := (((P m).filter (fun p =>
    p^2 ≤ m ! + 1 ∧ m < (p - 1 - m)^2)).image (fun p => p % m)).card
  refine transfer (fun m => (P m).card) b (fun m => B m + S m + 2)
    (C + 3) h ?_ ?_ d
  · intro N
    have h₁ : ∑ m ∈ range N, B m ≤ C * N := hc N
    have h₂ : ∑ m ∈ range N, S m ≤ N := short_incidence N
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, add_mul]
    omega
  · intro m
    simpa only [← Nat.add_assoc] using loss m

end OMA.R_Erdos1074_erdos_1074_parts_i_R3_H3_R1_H2_R1
