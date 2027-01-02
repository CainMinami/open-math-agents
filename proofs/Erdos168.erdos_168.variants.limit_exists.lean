import FormalConjectures.ErdosProblems.«168»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @amp2600)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos168.erdos_168.variants.limit_exists.lean

/-!
Shorter proof by another argument. The accepted proof goes through the numbers prime to `6`; here the increments of `F` are compared.

Let `s n` be the part of `n` made of the primes `2` and `3`. If `s n = s m`, the elements `x` of a set without `{x, 2x, 3x}` that have
the form `n * s x / s n` can be replaced by the matching elements of a second such set (`U`). Exchanging these parts between
a largest set for `n + 1` and a largest set for `m`, and the other way round, gives
`F (n + 1) + F m ≤ F (m + 1) + F n`, so `F (n + 1) - F n` depends only on `s (n + 1)` (`E`).

For `r` divisible neither by `2 ^ k` nor by `3 ^ k` the numbers `6 ^ k * t + r` and `r` have the same `s`. Hence `F (6 ^ k * t + r)` and
`F (6 ^ k * t) + F r` differ by at most `r / 2 ^ k + r / 3 ^ k` (`G`), and `F N / N` is a Cauchy sequence.
-/

open Finset Erdos168

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @Erdos168.erdos_168.variants.limit_exists := by
  let s (n : ℕ) := 2 ^ n.factorization 2 * 3 ^ n.factorization 3
  have s0 n : 0 < s n := by positivity
  have M {a b} (h : a ≠ 0) (i : b ≠ 0) : s (a * b) = s a * s b := by
    simp only [s, Nat.factorization_mul h i, Finsupp.add_apply, pow_add]
    ring
  have s2 : s 2 = 2 := by simp [s, Nat.prime_two.factorization, Finsupp.single_apply]
  have s3 : s 3 = 3 := by simp [s, Nat.prime_three.factorization, Finsupp.single_apply]
  have L {N S} (h : S ⊆ Icc 1 N) (i : NonTernary S) : #S ≤ F N :=
    le_sup (f := card) ((mem_IntervalNonTernarySets_iff N S).2 ⟨i, h⟩)
  have X N : ∃ S ⊆ Icc 1 N, NonTernary S ∧ #S = F N := by
    obtain ⟨S, h, i⟩ := exists_mem_eq_sup (IntervalNonTernarySets N)
      ⟨∅, (mem_IntervalNonTernarySets_iff N ∅).2 (by simp [NonTernary])⟩ card
    have h := (mem_IntervalNonTernarySets_iff N S).1 h
    exact ⟨S, h.2, h.1, i.symm⟩
  have U {n m A B} (hn : n ≠ 0) (hm : m ≠ 0) (h : s n = s m) (a : NonTernary A) (b : NonTernary B) :
      ∃ W, NonTernary W ∧ #W = #{x ∈ A | ¬x * s n = n * s x} + #{x ∈ B | x * s m = m * s x} ∧
        ∀ x ∈ W, x ≠ 0 ∧ (x ∈ A ∧ ¬x * s n = n * s x ∨ x * s n = n * s x ∧ ∃ y ∈ B, x * m = y * n) := by
    have a0 : 0 ∉ A := by simpa using a 0
    have b0 : 0 ∉ B := by simpa using b 0
    obtain ⟨k, e⟩ : s n ∣ n := (Nat.Coprime.pow _ _ (by norm_num)).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd n 2) (Nat.ordProj_dvd n 3)
    have k0 : k ≠ 0 := by
      rintro rfl
      exact hn e
    have q {y} (i : y ∈ B) (j : y * s m = m * s y) : s y * k * m = y * n ∧ s (s y * k) = s y := by
      have g : s y * k * m = y * n := by
        rw [e, h]
        linear_combination k * j.symm
      refine ⟨g, ?_⟩
      have := congrArg s g
      rw [M (mul_ne_zero (s0 y).ne' k0) hm, M (ne_of_mem_of_not_mem i b0) hn, h] at this
      exact Nat.eq_of_mul_eq_mul_right (s0 m) this
    have j x (hx : x ∈ {x ∈ A | ¬x * s n = n * s x} ∪ image (s · * k) {x ∈ B | x * s m = m * s x}) :
        x ≠ 0 ∧ (x ∈ A ∧ ¬x * s n = n * s x ∨ x * s n = n * s x ∧ ∃ y ∈ B, x * m = y * n) := by
      simp only [mem_union, mem_image, mem_filter] at hx
      obtain hx | ⟨y, ⟨i, j⟩, rfl⟩ := hx
      · exact ⟨ne_of_mem_of_not_mem hx.1 a0, .inl hx⟩
      · refine ⟨mul_ne_zero (s0 y).ne' k0, .inr ⟨?_, y, i, (q i j).1⟩⟩
        rw [(q i j).2]
        linear_combination s y * e.symm
    refine ⟨_, fun p => ?_, ?_, j⟩
    · by_contra! c
      obtain ⟨p0, c1⟩ := j _ c.1
      have c2 := (j _ c.2.1).2
      have c3 := (j _ c.2.2).2
      rw [M two_ne_zero p0, s2, mul_assoc, mul_left_comm n, mul_right_inj' two_ne_zero] at c2
      rw [M three_ne_zero p0, s3, mul_assoc, mul_left_comm n, mul_right_inj' three_ne_zero] at c3
      obtain c1 | ⟨f, y, i, u⟩ := c1
      · have := a p
        tauto
      · obtain ⟨z, j, v⟩ := (c2.resolve_left fun c => c.2 f).2
        obtain ⟨w, l, t⟩ := (c3.resolve_left fun c => c.2 f).2
        rw [mul_assoc, u, ← mul_assoc, mul_left_inj' hn] at v t
        subst v t
        have := b y
        tauto
    · refine (card_union_of_disjoint (disjoint_left.2 fun x hx hy => ?_)).trans
        (congrArg (_ + ·) (card_image_of_injOn fun x hx y hy c => ?_))
      · refine (mem_filter.1 hx).2 ?_
        obtain ⟨y, i, rfl⟩ := mem_image.1 hy
        have i := mem_filter.1 i
        change s y * k * s n = n * s (s y * k)
        rw [(q i.1 i.2).2]
        linear_combination s y * e.symm
      · have hx := (mem_filter.1 hx).2
        have hy := (mem_filter.1 hy).2
        rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero k0) c, ← hy] at hx
        exact Nat.eq_of_mul_eq_mul_right (s0 m) hx
  have E {n m} (h : s (n + 1) = s (m + 1)) : F (n + 1) + F m ≤ F (m + 1) + F n := by
    obtain ⟨S, a, b, c⟩ := X (n + 1)
    obtain ⟨T, d, e, f⟩ := X m
    obtain ⟨W, g, i, j⟩ := U (n := n + 1) (m := m + 1) (by omega) (by omega) h b e
    obtain ⟨V, g', i', j'⟩ := U (n := m + 1) (m := n + 1) (by omega) (by omega) h.symm e b
    have := L (N := n) (fun x hx => by
      obtain ⟨x0, ⟨u, v⟩ | ⟨_, y, u, v⟩⟩ := j x hx
      · have := mem_Icc.1 (a u)
        have : x ≠ n + 1 := fun h => v (by rw [h])
        exact mem_Icc.2 (by omega)
      · have := mem_Icc.1 (d u)
        exact mem_Icc.2 ⟨by omega, by by_contra!; nlinarith⟩) g
    have := L (N := m + 1) (fun x hx => by
      obtain ⟨x0, ⟨u, v⟩ | ⟨_, y, u, v⟩⟩ := j' x hx
      · have := mem_Icc.1 (d u)
        exact mem_Icc.2 (by omega)
      · have := mem_Icc.1 (a u)
        exact mem_Icc.2 ⟨by omega, by by_contra!; nlinarith⟩) g'
    have := card_filter_add_card_filter_not (s := S) fun x => x * s (n + 1) = (n + 1) * s x
    have := card_filter_add_card_filter_not (s := T) fun x => x * s (m + 1) = (m + 1) * s x
    omega
  have O := F_0
  have D N : F N ≤ F (N + 1) ∧ F (N + 1) ≤ F N + 1 := by
    obtain ⟨S, a, b, c⟩ := X N
    obtain ⟨T, d, e, f⟩ := X (N + 1)
    have := L (N := N + 1) (a.trans (Icc_subset_Icc_right N.le_succ)) b
    have := L (N := N) (S := T.erase (N + 1)) (fun x h => by
      have := mem_Icc.1 (d (mem_of_mem_erase h))
      have := ne_of_mem_erase h
      exact mem_Icc.2 (by omega)) fun x => by
        have := e x
        simp only [mem_erase]
        tauto
    have := pred_card_le_card_erase (s := T) (a := N + 1)
    omega
  have l N : F N ≤ N := by
    induction N with
    | zero => exact O.le
    | succ N i => exact (D N).2.trans (Nat.succ_le_succ i)
  have V {k t r p} (hp : p.Prime) (h : p ∣ 6) (i : ¬p ^ k ∣ r + 1) :
      (6 ^ k * t + (r + 1)).factorization p = (r + 1).factorization p := by
    refine eq_of_forall_le_iff fun j => (hp.pow_dvd_iff_le_factorization (by omega)).symm.trans
      (.trans ?_ (hp.pow_dvd_iff_le_factorization (by omega)))
    have a : p ^ k ∣ 6 ^ k * t := (pow_dvd_pow_of_dvd h k).mul_right t
    rcases le_total j k with b | b
    · exact Nat.dvd_add_right ((pow_dvd_pow p b).trans a)
    · exact iff_of_false (fun c => i ((Nat.dvd_add_right a).1 ((pow_dvd_pow p b).trans c)))
        fun c => i ((pow_dvd_pow p b).trans c)
  have G k t r : F (6 ^ k * t + r) ≤ F (6 ^ k * t) + F r + (r / 2 ^ k + r / 3 ^ k) ∧
      F (6 ^ k * t) + F r ≤ F (6 ^ k * t + r) + (r / 2 ^ k + r / 3 ^ k) := by
    induction r with
    | zero =>
      simp only [add_zero, Nat.zero_div]
      omega
    | succ r i =>
      have a := D r
      have b := D (6 ^ k * t + r)
      rw [Nat.succ_div, Nat.succ_div, ← add_assoc]
      by_cases c : 2 ^ k ∣ r + 1 <;> by_cases d : 3 ^ k ∣ r + 1 <;> simp only [c, d, if_true, if_false]
      iterate 3 omega
      have e : s (6 ^ k * t + r + 1) = s (r + 1) := by
        simp only [s, add_assoc, V Nat.prime_two (by norm_num) c, V Nat.prime_three (by norm_num) d]
      have := E e
      have := E e.symm
      omega
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε h => ?_)
  obtain ⟨k, i⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 8 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨M, j⟩ := exists_nat_gt (16 * 6 ^ k / ε)
  have q : 6 ^ k / 2 ^ k + 6 ^ k / 3 ^ k ≤ 2 * 3 ^ k := by
    rw [show 6 ^ k = 2 ^ k * 3 ^ k from mul_pow 2 3 k, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel _ (by positivity)]
    have := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) k
    omega
  have H t : F (6 ^ k * t) ≤ t * F (6 ^ k) + t * (2 * 3 ^ k) ∧ t * F (6 ^ k) ≤ F (6 ^ k * t) + t * (2 * 3 ^ k) := by
    induction t with
    | zero =>
      simp only [mul_zero, zero_mul]
      omega
    | succ t i =>
      have := G k t (6 ^ k)
      rw [mul_add_one, add_one_mul, add_one_mul]
      omega
  have K N (n : M ≤ N) : dist (F N / N : ℝ) (F (6 ^ k) / 6 ^ k) < ε / 2 := by
    have Q : (0 : ℝ) < 6 ^ k := by positivity
    have n := j.trans_le (Nat.cast_le.2 n)
    have n0 := (by positivity : 0 < 16 * 6 ^ k / ε).trans n
    rw [div_lt_iff₀ h] at n
    have w : (3 : ℝ) ^ k ≤ 6 ^ k * (ε / 8) := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left i.le Q.le)
      rw [← mul_pow]
      norm_num
    obtain ⟨t, r, u, v⟩ : ∃ t r, r < 6 ^ k ∧ 6 ^ k * t + r = N := ⟨_, _, Nat.mod_lt _ (by positivity), Nat.div_add_mod ..⟩
    have a := G k t r
    rw [v] at a
    have b := H t
    have c := l r
    have d := r.div_le_self (2 ^ k)
    have e := r.div_le_self (3 ^ k)
    have A : (F N : ℝ) ≤ t * F (6 ^ k) + t * (2 * 3 ^ k) + 3 * 6 ^ k := by exact_mod_cast (by omega)
    have B : (t * F (6 ^ k) : ℝ) ≤ F N + t * (2 * 3 ^ k) + 2 * 6 ^ k := by exact_mod_cast (by omega)
    have g : (F (6 ^ k) : ℝ) ≤ 6 ^ k := by exact_mod_cast l _
    have u : (r : ℝ) ≤ 6 ^ k := by exact_mod_cast u.le
    have v : (6 ^ k * t + r : ℝ) = N := by exact_mod_cast v
    have f : (0 : ℝ) ≤ r * F (6 ^ k) := by positivity
    have o : (6 ^ k * t + r) * (F (6 ^ k) : ℝ) = N * F (6 ^ k) := by rw [v]
    have g := mul_le_mul u g (by positivity) Q.le
    have A := mul_le_mul_of_nonneg_left A Q.le
    have B := mul_le_mul_of_nonneg_left B Q.le
    have n := mul_lt_mul_of_pos_left n Q
    have w := mul_le_mul (by linarith [r.cast_nonneg (α := ℝ)] : (6 ^ k * t : ℝ) ≤ N) w (by positivity) n0.le
    have Z := mul_pos Q Q
    rw [Real.dist_eq, div_sub_div _ _ n0.ne' Q.ne', abs_div, abs_of_pos (mul_pos n0 Q), div_lt_iff₀ (mul_pos n0 Q),
      abs_lt]
    generalize (6 : ℝ) ^ k = q at *
    constructor <;> nlinarith
  exact ⟨M, fun a b c d => (dist_triangle_right _ _ _).trans_lt (by linarith [K a b, K c d])⟩
