import FormalConjectures.ErdosProblems.«354»

/-!
Simplified derivative of the Lean proof by Kenta Kitamura (Apache-2.0):
https://github.com/KitaKen1/erdos-354-part-ii/blob/5536b1874d734cfaac522a379722b8cd828dd343/lean/Erdos354PartIIFC.lean
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Changes: replaced set-based `Rep`/`extend_interval` with a direct `Finset` range-extension
argument, combined the even/odd subsequences directly via disjoint `4*i` / `4*(K+j)+2` indices,
and simplified the bounded-Fibonacci and tail-growth lemmas.
-/

open Finset Filter
open scoped goldenRatio

private lemma fib_bounded_one_eq_zero (g : ℕ → ℝ) (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n < 1)
    (hr : ∀ n, g (n + 2) = g n + g (n + 1)) : g 1 = 0 := by
  have hge : ∀ n, g 1 ≤ g (n + 1) := fun n => by
    induction n with | zero => exact le_rfl | succ n ih => linarith [hr n, h0 n]
  have hmul : ∀ n : ℕ, (n : ℝ) * g 1 ≤ g (n + 2) := fun n => by
    induction n with
    | zero => simpa using h0 2
    | succ n ih => push_cast; linarith [hr (n + 1), hge n]
  by_contra h
  obtain ⟨n, hn⟩ := Archimedean.arch (1 : ℝ) (lt_of_le_of_ne (h0 1) (Ne.symm h))
  rw [nsmul_eq_mul] at hn; linarith [hmul n, h1 (n + 2)]

private lemma late_carries (u : ℝ) (hu : 0 < u) (N : ℕ) :
    ∃ n ≥ N, ⌊u * φ ^ (n + 2)⌋ = ⌊u * φ ^ n⌋ + ⌊u * φ ^ (n + 1)⌋ + 1 := by
  have hrec (n : ℕ) : u * φ ^ (n + 2) = u * φ ^ n + u * φ ^ (n + 1) := by
    rw [pow_add, Real.goldenRatio_sq, pow_succ]; ring
  by_contra! h
  have hr (n : ℕ) (hn : N ≤ n) : ⌊u * φ ^ (n + 2)⌋ = ⌊u * φ ^ n⌋ + ⌊u * φ ^ (n + 1)⌋ := by
    have h1 : (⌊u * φ ^ n⌋ + ⌊u * φ ^ (n + 1)⌋ : ℝ) < ⌊u * φ ^ (n + 2)⌋ + 1 := by
      linarith [hrec n, Int.floor_le (u * φ ^ n), Int.floor_le (u * φ ^ (n + 1)),
        Int.lt_floor_add_one (u * φ ^ (n + 2))]
    have h2 : (⌊u * φ ^ (n + 2)⌋ : ℝ) < ⌊u * φ ^ n⌋ + ⌊u * φ ^ (n + 1)⌋ + 2 := by
      linarith [hrec n, Int.lt_floor_add_one (u * φ ^ n), Int.lt_floor_add_one (u * φ ^ (n + 1)),
        Int.floor_le (u * φ ^ (n + 2))]
    have : ⌊u * φ ^ n⌋ + ⌊u * φ ^ (n + 1)⌋ < ⌊u * φ ^ (n + 2)⌋ + 1 := by exact_mod_cast h1
    have : ⌊u * φ ^ (n + 2)⌋ < ⌊u * φ ^ n⌋ + ⌊u * φ ^ (n + 1)⌋ + 2 := by exact_mod_cast h2
    have := h n hn; omega
  let f (j : ℕ) : ℝ := u * φ ^ (N + j) - ⌊u * φ ^ (N + j)⌋
  have hf0 (j : ℕ) : 0 ≤ f j := sub_nonneg.2 (Int.floor_le _)
  have hf1 (j : ℕ) : f j < 1 := Int.fract_lt_one _
  have hfr (j : ℕ) : f (j + 2) = f j + f (j + 1) := by
    have hc : (⌊u * φ ^ (N + j + 2)⌋ : ℝ) = ⌊u * φ ^ (N + j)⌋ + ⌊u * φ ^ (N + j + 1)⌋ := by
      exact_mod_cast hr (N + j) (by omega)
    show u * φ ^ (N + (j + 2)) - ⌊u * φ ^ (N + (j + 2))⌋ =
      (u * φ ^ (N + j) - ⌊u * φ ^ (N + j)⌋) + (u * φ ^ (N + (j + 1)) - ⌊u * φ ^ (N + (j + 1))⌋)
    simp only [← Nat.add_assoc]; linarith [hrec (N + j)]
  have hz1 : f 1 = 0 := fib_bounded_one_eq_zero f hf0 hf1 hfr
  have hz2 : f 2 = 0 := fib_bounded_one_eq_zero (fun j => f (j + 1)) (fun _ => hf0 _)
    (fun _ => hf1 _) (fun j => hfr (j + 1))
  have h0 : u * φ ^ N = ⌊u * φ ^ N⌋ := sub_eq_zero.1 (by simpa [f] using (show f 0 = 0 by linarith [hfr 0, hz1, hz2]))
  have h1 : u * φ ^ (N + 1) = ⌊u * φ ^ (N + 1)⌋ := sub_eq_zero.1 hz1
  refine Real.goldenRatio_irrational.ne_rational ⌊u * φ ^ (N + 1)⌋ ⌊u * φ ^ N⌋
    ((eq_div_iff (by rw [← h0]; positivity)).2 ?_)
  rw [← h0, ← h1, pow_succ]; ring

private lemma intervals_of_carries (a : ℕ → ℤ)
    (h : ∀ N, ∃ n ≥ N, a (n + 2) = a n + a (n + 1) + 1) :
    ∀ D : ℕ, ∃ K L, ∀ z : ℤ, L ≤ z → z ≤ L + D → ∃ t ⊆ range K, ∑ i ∈ t, a i = z := by
  classical
  intro D; induction D with
  | zero => exact ⟨0, 0, fun z h1 h2 => ⟨∅, by simp, by simp; omega⟩⟩
  | succ D ih =>
    obtain ⟨K, L, ih⟩ := ih; obtain ⟨n, hn, heq⟩ := h K
    refine ⟨n + 3, L + a n + a (n + 1), fun z h1 h2 => ?_⟩
    by_cases hle : z ≤ L + a n + a (n + 1) + D
    · obtain ⟨t, ht, hs⟩ := ih (z - a n - a (n + 1)) (by omega) (by omega)
      have hnt (m : ℕ) (hm : K ≤ m) : m ∉ t := fun h => by have := mem_range.1 (ht h); omega
      refine ⟨insert n (insert (n + 1) t),
        insert_subset (mem_range.2 (by omega))
          (insert_subset (mem_range.2 (by omega)) (ht.trans (range_mono (by omega)))), ?_⟩
      rw [sum_insert (by simp [hnt n hn]), sum_insert (hnt (n + 1) (by omega)), hs]; omega
    · obtain ⟨t, ht, hs⟩ := ih (z - a (n + 2)) (by omega) (by omega)
      have hnt : n + 2 ∉ t := fun h => by have := mem_range.1 (ht h); omega
      refine ⟨insert (n + 2) t,
        insert_subset (mem_range.2 (by omega)) (ht.trans (range_mono (by omega))), ?_⟩
      rw [sum_insert hnt, hs]; omega

theorem OMA.solution : type_of% @Erdos354.erdos_354.parts.ii := by
  classical
  let γ : ℝ := Real.sqrt φ
  have hγsq : γ ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le
  have hγ : γ ∈ Set.Ioo (1 : ℝ) 2 :=
    ⟨(Real.lt_sqrt (by norm_num)).2 (by simpa using Real.one_lt_goldenRatio),
     (Real.sqrt_lt' (by norm_num)).2 (by linarith [Real.goldenRatio_lt_two])⟩
  refine ⟨γ, hγ, fun u hu β _ _ => ?_⟩
  let v : ℝ := u * γ
  have hv : 0 < v := mul_pos hu (zero_lt_one.trans hγ.1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 <|
    ((tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).const_mul_atTop hv).eventually_ge_atTop
      (2 / (2 - φ))
  have hK' (n : ℕ) (hn : K ≤ n) : 1 ≤ ⌊v * φ ^ n⌋ ∧ ⌊v * φ ^ (n + 1)⌋ ≤ 2 * ⌊v * φ ^ n⌋ := by
    have hmul : 2 ≤ v * φ ^ n * (2 - φ) := (div_le_iff₀ (sub_pos.2 Real.goldenRatio_lt_two)).1 (hK n hn)
    have h1 : (1 : ℝ) ≤ v * φ ^ n := by nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
    refine ⟨Int.le_floor.2 (by exact_mod_cast h1), ?_⟩
    have : (⌊v * φ ^ (n + 1)⌋ : ℝ) ≤ 2 * ⌊v * φ ^ n⌋ := by
      have := Int.floor_le (v * φ ^ (n + 1)); have := Int.lt_floor_add_one (v * φ ^ n)
      rw [pow_succ] at *; nlinarith
    exact_mod_cast this
  let y (j : ℕ) : ℤ := ⌊v * φ ^ (K + j)⌋
  have hy1 (j : ℕ) : 1 ≤ y j := (hK' (K + j) (by omega)).1
  have hgap : ∀ n, y n ≤ y 0 + ∑ j ∈ range n, y j := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have := (hK' (K + n) (by omega)).2
      dsimp [y] at *; rw [Nat.add_assoc] at this; omega
  let D : ℕ := (y 0).toNat
  have hD : (D : ℤ) = y 0 := Int.toNat_of_nonneg (by linarith [hy1 0])
  obtain ⟨_, L, hL⟩ := intervals_of_carries (fun n => ⌊u * φ ^ n⌋) (late_carries u hu) D
  have hext : ∀ n z, L ≤ z → z ≤ L + D + ∑ j ∈ range n, y j →
      ∃ s ⊆ range n, L ≤ z - ∑ j ∈ s, y j ∧ z - ∑ j ∈ s, y j ≤ L + D := fun n => by
    induction n with
    | zero => intro z h1 h2; exact ⟨∅, by simp, by simpa using h1, by simpa using h2⟩
    | succ n ih =>
      intro z h1 h2
      by_cases hle : z ≤ L + D + ∑ j ∈ range n, y j
      · obtain ⟨s, hs, h3, h4⟩ := ih z h1 hle
        exact ⟨s, hs.trans (range_mono (Nat.le_succ n)), h3, h4⟩
      · rw [sum_range_succ] at h2
        obtain ⟨s, hs, h3, h4⟩ := ih (z - y n) (by have := hgap n; omega) (by omega)
        refine ⟨insert n s,
          insert_subset (mem_range.2 (Nat.lt_succ_self n)) (hs.trans (range_mono (Nat.le_succ n))), ?_, ?_⟩
        all_goals rw [sum_insert (fun hn => (mem_range.1 (hs hn)).ne rfl)]; omega
  rw [IsAddCompleteNatSeq', eventually_atTop]
  refine ⟨L, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (z - L)
  have hsum : (n : ℤ) ≤ ∑ j ∈ range n, y j := by simpa using sum_le_sum fun j (_ : j ∈ range n) => hy1 j
  obtain ⟨s, _, h3, h4⟩ := hext n z hz (by omega)
  obtain ⟨t, _, ht⟩ := hL (z - ∑ j ∈ s, y j) h3 h4
  refine ⟨t.image (4 * ·) ∪ s.image (fun j => 4 * (K + j) + 2), ?_⟩
  have hdisj : Disjoint (t.image (4 * ·)) (s.image (fun j => 4 * (K + j) + 2)) :=
    disjoint_left.2 fun x hx hy => by
      obtain ⟨_, _, rfl⟩ := mem_image.1 hx; obtain ⟨_, _, h⟩ := mem_image.1 hy; omega
  rw [sum_union hdisj, sum_image (fun _ _ _ _ h => by omega), sum_image (fun _ _ _ _ h => by omega)]
  have hfe (i : ℕ) : Erdos354.FloorMultiples.interleave u β γ (4 * i) = ⌊u * φ ^ i⌋ := by
    simp only [Erdos354.FloorMultiples.interleave, Erdos354.FloorMultiples,
      show 4 * i % 2 = 0 by omega, ↓reduceIte, show 4 * i / 2 = 2 * i by omega]
    rw [pow_mul, hγsq, mul_comm]
  have hfo (j : ℕ) : Erdos354.FloorMultiples.interleave u β γ (4 * (K + j) + 2) = y j := by
    simp only [Erdos354.FloorMultiples.interleave, Erdos354.FloorMultiples,
      show (4 * (K + j) + 2) % 2 = 0 by omega, ↓reduceIte,
      show (4 * (K + j) + 2) / 2 = 2 * (K + j) + 1 by omega, y, v]
    congr 1; rw [pow_add, pow_mul, hγsq, pow_one]; ring
  simp_rw [hfe, hfo]; omega
