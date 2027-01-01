import OMAReductions.R_oeis_a338985_R1

/-!
# Symmetric powers of two for the oblong prime sum

We use opposite offsets of equal size to preserve the required mean.
An odd centre divisible by all small odd primes ensures that no marked
entry has a prime divisor as small as the diameter of the interval.
A sufficiently large power of two also rules out a square discriminant:
one of two consecutive integers would absorb the full power of two.

Source: https://oeis.org/A338985
Reduction by @bravehon8690:
https://github.com/lefttosolve2/open-math-agents/blob/322657970efadbab7c8c6f68d8b9d156aa86ad31/reductions/oeis-a338985.R1.lean
-/

open Finset in
theorem OMA.solution : OMA.R_oeis_a338985_R1.H1 := by
  intro n hn
  let D (i : ℕ) : ℕ := 2^(4*n+i)
  let W := D n
  have mono : StrictMono D := fun i j h => Nat.pow_lt_pow_right one_lt_two (by omega)
  have offsets (i : ℕ) (hi : i < n) : 4*n+i < D i ∧ D i < W := ⟨Nat.lt_two_pow_self, mono hi⟩
  have width : 4*n+n < W := Nat.lt_two_pow_self
  let t := ∏ i ∈ range (2*W+1), (2*i+1)
  have ht : Odd t := prod_induction _ _ (fun _ _ => Odd.mul) odd_one fun i _ => ⟨i, rfl⟩
  let C := t*(2*n*t+1)
  have oddC : Odd C := ht.mul ((even_two_mul n).mul_right t).add_one
  have cover (p : ℕ) (hp : Odd p) (small : p ≤ 2*W+1) : p ∣ C := by
    obtain ⟨i, rfl⟩ := hp
    exact (dvd_prod_of_mem (fun i => 2*i+1) (mem_range.2 (show i < 2*W+1 by omega))).mul_right _
  have hC : 2*W+1 ≤ C := Nat.le_of_dvd oddC.pos (cover _ ⟨W, rfl⟩ le_rfl)
  let S := (range n).biUnion fun i => {C - D i, C + D i}
  let U := Icc (C-W) (C+W)
  let M := ∏ j ∈ U \ S, j
  have pd : (range n : Set ℕ).PairwiseDisjoint fun i => ({C - D i, C + D i} : Finset ℕ) :=
    fun i hi j hj h => by
      have := offsets i (mem_range.1 hi)
      have := offsets j (mem_range.1 hj)
      have := mono.injective.ne h
      simp [Function.onFun]
      omega
  have side (s : ℕ) (hs : s ∈ S) : ∃ i < n, s + D i = C ∨ C + D i = s := by
    obtain ⟨i, hi, e⟩ := mem_biUnion.1 hs
    rw [mem_range] at hi
    have := offsets i hi
    simp at e
    exact ⟨i, hi, by omega⟩
  have sub : S ⊆ U := fun s hs => by
    obtain ⟨i, hi, h⟩ := side s hs
    have := offsets i hi
    exact mem_Icc.2 (by omega)
  have hM : 0 < M := prod_pos fun j hj => by
    have := mem_Icc.1 (mem_sdiff.1 hj).1
    omega
  refine ⟨t, C-W, C+W, M, S, by omega, hM, sub, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_biUnion pd, sum_const_nat (m := 2) fun i hi => ?_, card_range, mul_comm]
    have := offsets i (mem_range.1 hi)
    exact card_pair (by omega)
  · rw [sum_biUnion pd, sum_const_nat (m := 2*C) fun i hi => ?_, card_range]
    · unfold C
      ring
    · have := offsets i (mem_range.1 hi)
      rw [sum_pair (by omega : C - D i ≠ C + D i)]
      omega
  · exact fun j hj nj => dvd_prod_of_mem id (mem_sdiff.2 ⟨hj, nj⟩)
  · intro s hs
    obtain ⟨i, hi, h⟩ := side s hs
    have := offsets i hi
    have h2 : 2 ∣ D i := dvd_pow_self 2 (by omega)
    have rp (p : ℕ) (hp : p.Prime) (hps : p ∣ s) : 2*W < p := by
      by_contra! small
      rcases hp.eq_two_or_odd' with rfl | hodd
      · have := Nat.odd_iff.1 oddC
        omega
      · have d := cover p hodd (by omega)
        have : p ∣ D i := by
          rcases h with h | h
          exacts [(Nat.dvd_add_right hps).1 (h ▸ d), (Nat.dvd_add_right d).1 (h ▸ hps)]
        exact hp.ne_one (((Nat.coprime_two_right.2 hodd).pow_right _).eq_one_of_dvd this)
    have hf : Nat.Coprime s (4*n).factorial := Nat.coprime_of_dvd fun p hp dv df => by
      have := hp.dvd_factorial.1 df
      have := rp p hp dv
      omega
    refine ((hf.coprime_dvd_right (Nat.dvd_factorial (by omega) (by omega))).mul_right
      (Nat.Coprime.prod_right fun j hj => ?_)).mul_right hf
    obtain ⟨h1, h3⟩ := mem_sdiff.1 hj
    refine Nat.coprime_of_dvd fun p hp dv dj => h3 ?_
    have := rp p hp dv
    have := mem_Icc.1 h1
    have := mem_Icc.1 (sub hs)
    have e : j = s :=
      (dj.modEq_zero_nat.trans dv.zero_modEq_nat).eq_of_abs_lt (by rw [abs_lt]; omega)
    exact e ▸ hs
  · intro s hs z eq
    rw [show (4*n*t+1)^2 = 8*n*C + 1 by unfold C; ring] at eq
    obtain ⟨i, hi, h | h⟩ := side s hs
    all_goals
      have := offsets i hi
      rw [← h] at eq
    · obtain ⟨w, rfl⟩ : Odd z := (Nat.odd_pow_iff two_ne_zero).1 ⟨4*n*D i, by linarith⟩
      have E : w*(w+1) = 2*n*D i := by linarith
      have pos : 0 < w := Nat.pos_of_ne_zero fun h => by
        simp [h] at E
        omega
      have bound : D i ≤ w+1 := by
        rcases ((show w.Coprime (w+1) by simp).isPrimePow_dvd_mul
          (Nat.prime_two.isPrimePow.pow (show 4*n+i ≠ 0 by omega))).1 (Dvd.intro_left _ E.symm)
          with h | h
        · exact (Nat.le_of_dvd pos h).trans (Nat.le_succ w)
        · exact Nat.le_of_dvd (by omega) h
      have : w ≤ 2*n := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left w bound).trans_eq E)
        (by omega : 0 < D i)
      omega
    · nlinarith
