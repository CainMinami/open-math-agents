import OMAStatements.S_oeis_a308758_c2

namespace OMA.P_oeis_a308758_c2

open OMA.S_oeis_a308758_c2
open scoped BigOperators

private lemma coeff_X_pow_mul (k m : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff m (PowerSeries.X ^ k * f) =
      if k ≤ m then PowerSeries.coeff (m - k) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkm : k ≤ m
  · rw [if_pos hkm]
    rw [Finset.sum_eq_single (k, m - k)]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
    · intro b hb hne
      rw [PowerSeries.coeff_X_pow]
      by_cases hbk : b.1 = k
      · exfalso
        have hsum : b.1 + b.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
        exact hne (Prod.ext hbk (by omega))
      · simp [hbk]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  · rw [if_neg hkm]
    apply Finset.sum_eq_zero
    intro b hb
    rw [PowerSeries.coeff_X_pow]
    have hsum : b.1 + b.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    have hne : b.1 ≠ k := by omega
    simp [hne]

private def mkStep (d : ℕ) (f : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then f (n / d) else 0

private def G (d : ℕ) : PowerSeries ℤ := mkStep d (fun _ => 1)
private def H (d : ℕ) : PowerSeries ℤ := mkStep d (fun k => (k : ℤ))

private lemma dvd_iff_dvd_sub {d m : ℕ} (hdm : d ≤ m) : d ∣ m ↔ d ∣ (m - d) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact ⟨0, by simp at hk; omega⟩
    | succ k' =>
      rw [Nat.mul_succ] at hk
      exact ⟨k', by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [Nat.mul_succ]; omega

private lemma one_sub_X_pow_mul_G (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * G d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul]
  simp only [G, mkStep, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst hm
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · rw [if_neg hm]
    by_cases hdm : d ≤ m
    · rw [if_pos hdm]
      have hiff := dvd_iff_dvd_sub hdm
      by_cases hdiv : d ∣ m
      · simp [hdiv, hiff.mp hdiv]
      · simp [hdiv, mt hiff.mpr hdiv]
    · rw [if_neg hdm]
      have hndiv : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (by omega) h)
      simp [hndiv]

private lemma one_sub_X_pow_mul_H (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * H d = PowerSeries.X ^ d * G d := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, coeff_X_pow_mul]
  simp only [G, H, mkStep, PowerSeries.coeff_mk]
  by_cases hdm : d ≤ m
  · rw [if_pos hdm, if_pos hdm]
    have hiff := dvd_iff_dvd_sub hdm
    by_cases hdiv : d ∣ m
    · rw [if_pos hdiv, if_pos (hiff.mp hdiv), if_pos (hiff.mp hdiv)]
      have hq : m / d = (m - d) / d + 1 := by
        rcases hdiv with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by nlinarith
        have h1 : m / d = k := by rw [hk, Nat.mul_div_right k hd]
        have h2 : (m - d) / d = k - 1 := by
          have : m - d = d * (k - 1) := by
            rw [hk, Nat.mul_sub_left_distrib, mul_one]
          rw [this, Nat.mul_div_right (k - 1) hd]
        omega
      push_cast [hq]
      ring
    · simp [hdiv, mt hiff.mpr hdiv]
  · rw [if_neg hdm, if_neg hdm, sub_zero]
    by_cases hm : m = 0
    · subst hm; simp
    · have hndiv : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (by omega) h)
      simp [hndiv]

private lemma coeff_mkStep_mul (d : ℕ) (hd : 0 < d) (f : ℕ → ℤ) (g : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff m (mkStep d f * g) =
      ∑ i ∈ Finset.range (m / d + 1), f i * PowerSeries.coeff (m - d * i) g := by
  rw [PowerSeries.coeff_mul]
  have hfilt :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff x.1 (mkStep d f) * PowerSeries.coeff x.2 g =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => d ∣ x.1),
        PowerSeries.coeff x.1 (mkStep d f) * PowerSeries.coeff x.2 g := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    simp only [Finset.mem_filter] at hnot
    have hndiv : ¬ d ∣ x.1 := fun h => hnot ⟨hx, h⟩
    simp [mkStep, hndiv]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun i => (d * i, m - d * i)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    have hle : d * i ≤ m := by
      have h1 : i ≤ m / d := Nat.lt_succ_iff.mp hi
      exact le_trans (Nat.mul_le_mul_left d h1) (Nat.mul_div_le m d)
    exact ⟨by omega, dvd_mul_right d i⟩
  · intro i₁ _ i₂ _ h
    have h1 : d * i₁ = d * i₂ := congrArg Prod.fst h
    exact Nat.eq_of_mul_eq_mul_left hd h1
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb
    rcases hb with ⟨hsum, ⟨i, hi⟩⟩
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      have : i ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      omega
    · exact Prod.ext hi.symm (by dsimp only; omega)
  · intro i _
    simp only [mkStep, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte,
      Nat.mul_div_right i hd]

private def gaps (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.filter fun u =>
    4 * u.1.val + 3 * u.2.1.val + 2 * u.2.2.1.val + u.2.2.2.val = m

private lemma a_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) : a n = 0 := by
  unfold a
  apply Finset.sum_eq_zero
  intro t ht
  simp only [partitions4, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  omega

private lemma a_eq_gaps_sum {n : ℕ} (hn : 4 ≤ n) :
    (a n : ℤ) = ∑ u ∈ gaps (n - 4), (1 + (u.1.val : ℤ) + (u.2.1.val : ℤ)) := by
  unfold a
  push_cast
  refine Finset.sum_bij
    (fun t ht => by
      simp only [partitions4, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact (⟨t.1.val - 1, by omega⟩, ⟨t.2.1.val - t.1.val, by omega⟩,
        ⟨t.2.2.1.val - t.2.1.val, by omega⟩, ⟨t.2.2.2.val - t.2.2.1.val, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro t ht
    simp only [partitions4, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [gaps, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro t₁ ht₁ t₂ ht₂ h
    simp only [partitions4, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have h1 := congrArg (fun x => x.1.val) h
    have h2 := congrArg (fun x => x.2.1.val) h
    have h3 := congrArg (fun x => x.2.2.1.val) h
    have h4 := congrArg (fun x => x.2.2.2.val) h
    dsimp only at h1 h2 h3 h4
    refine Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · intro u hu
    simp only [gaps, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hmem : (⟨1 + u.1.val, by omega⟩, ⟨1 + u.1.val + u.2.1.val, by omega⟩,
        ⟨1 + u.1.val + u.2.1.val + u.2.2.1.val, by omega⟩,
        ⟨1 + u.1.val + u.2.1.val + u.2.2.1.val + u.2.2.2.val, by omega⟩) ∈ partitions4 n := by
      simp only [partitions4, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    refine ⟨_, hmem, ?_⟩
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      dsimp only <;> omega
  · intro t ht
    simp only [partitions4, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    dsimp only
    omega

private lemma gaps_sum_eq_coeff (f4 f3 : ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ gaps m, f4 u.1.val * f3 u.2.1.val) =
      PowerSeries.coeff m (mkStep 4 f4 * (mkStep 3 f3 * (G 2 * G 1))) := by
  symm
  rw [coeff_mkStep_mul 4 (by omega)]
  have hinner : ∀ p ∈ Finset.range (m / 4 + 1),
      PowerSeries.coeff (m - 4 * p) (mkStep 3 f3 * (G 2 * G 1)) =
        ∑ q ∈ Finset.range ((m - 4 * p) / 3 + 1),
          ∑ r ∈ Finset.range ((m - 4 * p - 3 * q) / 2 + 1), f3 q := by
    intro p _
    rw [coeff_mkStep_mul 3 (by omega)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [G, coeff_mkStep_mul 2 (by omega)]
    simp only [G, mkStep, PowerSeries.coeff_mk, one_dvd, ↓reduceIte, mul_one, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p hp => by rw [hinner p hp, Finset.mul_sum]]
  simp_rw [Finset.mul_sum]
  set S := ((Finset.range (m / 4 + 1)).sigma fun p => Finset.range ((m - 4 * p) / 3 + 1)).sigma
    fun pq => Finset.range ((m - 4 * pq.1 - 3 * pq.2) / 2 + 1)
  have hsig : (∑ x ∈ S, f4 x.1.1 * f3 x.1.2) =
      ∑ p ∈ Finset.range (m / 4 + 1),
        ∑ q ∈ Finset.range ((m - 4 * p) / 3 + 1),
          ∑ _r ∈ Finset.range ((m - 4 * p - 3 * q) / 2 + 1), f4 p * f3 q := by
    simp only [S, Finset.sum_sigma]
  rw [← hsig]
  refine Finset.sum_bij
    (fun x hx => by
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hx
      exact (⟨x.1.1, by omega⟩, ⟨x.1.2, by omega⟩, ⟨x.2, by omega⟩,
        ⟨m - 4 * x.1.1 - 3 * x.1.2 - 2 * x.2, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hx
    rcases hx with ⟨⟨hp, hq⟩, hr⟩
    simp only [gaps, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : 4 * x.1.1 ≤ m := by
      have : x.1.1 ≤ m / 4 := Nat.lt_succ_iff.mp hp
      exact le_trans (Nat.mul_le_mul_left 4 this) (Nat.mul_div_le m 4)
    have h2 : 3 * x.1.2 ≤ m - 4 * x.1.1 := by
      have : x.1.2 ≤ (m - 4 * x.1.1) / 3 := Nat.lt_succ_iff.mp hq
      exact le_trans (Nat.mul_le_mul_left 3 this) (Nat.mul_div_le (m - 4 * x.1.1) 3)
    have h3 : 2 * x.2 ≤ m - 4 * x.1.1 - 3 * x.1.2 := by
      have : x.2 ≤ (m - 4 * x.1.1 - 3 * x.1.2) / 2 := Nat.lt_succ_iff.mp hr
      exact le_trans (Nat.mul_le_mul_left 2 this) (Nat.mul_div_le _ 2)
    omega
  · intro x₁ _ x₂ _ h
    have h1 : x₁.1.1 = x₂.1.1 := congrArg (fun u => u.1.val) h
    have h2 : x₁.1.2 = x₂.1.2 := congrArg (fun u => u.2.1.val) h
    have h3 : x₁.2 = x₂.2 := congrArg (fun u => u.2.2.1.val) h
    rcases x₁ with ⟨⟨p1, q1⟩, r1⟩
    rcases x₂ with ⟨⟨p2, q2⟩, r2⟩
    dsimp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  · intro u hu
    simp only [gaps, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hmem : (⟨⟨u.1.val, u.2.1.val⟩, u.2.2.1.val⟩) ∈ S := by
      simp only [S, Finset.mem_sigma, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : u.1.val ≤ m / 4 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      · have : u.2.1.val ≤ (m - 4 * u.1.val) / 3 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      · have : u.2.2.1.val ≤ (m - 4 * u.1.val - 3 * u.2.1.val) / 2 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
    refine ⟨_, hmem, ?_⟩
    refine Prod.ext (Fin.ext rfl)
      (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))))
  · intro x _
    rfl

private lemma powerSeries_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X ^ 4 * ((G 4 + H 4) * (G 3 * (G 2 * G 1)) + G 4 * (H 3 * (G 2 * G 1))) := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_X_pow_mul]
  by_cases hn : 4 ≤ n
  · rw [if_pos hn, a_eq_gaps_sum hn]
    have hsplit : (∑ u ∈ gaps (n - 4), (1 + (u.1.val : ℤ) + (u.2.1.val : ℤ))) =
        (∑ u ∈ gaps (n - 4), (1 : ℤ) * 1) +
        (∑ u ∈ gaps (n - 4), (u.1.val : ℤ) * 1) +
        (∑ u ∈ gaps (n - 4), (1 : ℤ) * (u.2.1.val : ℤ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit,
      gaps_sum_eq_coeff (fun _ => 1) (fun _ => 1),
      gaps_sum_eq_coeff (fun k => (k : ℤ)) (fun _ => 1),
      gaps_sum_eq_coeff (fun _ => 1) (fun k => (k : ℤ))]
    have h1 : (G 4 + H 4) * (G 3 * (G 2 * G 1)) + G 4 * (H 3 * (G 2 * G 1)) =
        G 4 * (G 3 * (G 2 * G 1)) + H 4 * (G 3 * (G 2 * G 1)) + G 4 * (H 3 * (G 2 * G 1)) := by
      ring
    rw [h1, map_add, map_add]
    rfl
  · rw [if_neg hn, a_eq_zero_of_lt_four (by omega)]
    rfl

private lemma gf_identity :
    let x := (PowerSeries.X : PowerSeries ℤ)
    ((1 - x) ^ 5 * (1 + x) ^ 3 * (1 + x ^ 2) ^ 2 * (1 + x + x ^ 2) ^ 2) *
      PowerSeries.mk (fun n => (a n : ℤ)) =
      x ^ 4 * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6) := by
  dsimp only
  set x := (PowerSeries.X : PowerSeries ℤ)
  have hG1 : (1 - x) * G 1 = 1 := by simpa [x] using one_sub_X_pow_mul_G 1 (by omega)
  have hG2 : (1 - x ^ 2) * G 2 = 1 := one_sub_X_pow_mul_G 2 (by omega)
  have hG3 : (1 - x ^ 3) * G 3 = 1 := one_sub_X_pow_mul_G 3 (by omega)
  have hG4 : (1 - x ^ 4) * G 4 = 1 := one_sub_X_pow_mul_G 4 (by omega)
  have hH3 : (1 - x ^ 3) ^ 2 * H 3 = x ^ 3 := by
    calc (1 - x ^ 3) ^ 2 * H 3 = (1 - x ^ 3) * ((1 - x ^ 3) * H 3) := by ring
      _ = (1 - x ^ 3) * (x ^ 3 * G 3) := by rw [one_sub_X_pow_mul_H 3 (by omega)]
      _ = x ^ 3 * ((1 - x ^ 3) * G 3) := by ring
      _ = x ^ 3 := by rw [hG3, mul_one]
  have hH4 : (1 - x ^ 4) ^ 2 * H 4 = x ^ 4 := by
    calc (1 - x ^ 4) ^ 2 * H 4 = (1 - x ^ 4) * ((1 - x ^ 4) * H 4) := by ring
      _ = (1 - x ^ 4) * (x ^ 4 * G 4) := by rw [one_sub_X_pow_mul_H 4 (by omega)]
      _ = x ^ 4 * ((1 - x ^ 4) * G 4) := by ring
      _ = x ^ 4 := by rw [hG4, mul_one]
  have h1x_ne : (1 - x : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [x] at this
  apply mul_left_cancel₀ h1x_ne
  have hfac : (1 - x) * ((1 - x) ^ 5 * (1 + x) ^ 3 * (1 + x ^ 2) ^ 2 * (1 + x + x ^ 2) ^ 2) =
      (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) := by ring
  rw [← mul_assoc, hfac, powerSeries_eq]
  have hterm1 : (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
      (G 4 * (G 3 * (G 2 * G 1))) = (1 - x ^ 4) * (1 - x ^ 3) := by
    calc (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
          (G 4 * (G 3 * (G 2 * G 1)))
        = (1 - x ^ 4) * (1 - x ^ 3) * ((1 - x ^ 4) * G 4) * ((1 - x ^ 3) * G 3) *
            ((1 - x ^ 2) * G 2) * ((1 - x) * G 1) := by ring
      _ = (1 - x ^ 4) * (1 - x ^ 3) := by rw [hG4, hG3, hG2, hG1]; ring
  have hterm2 : (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
      (H 4 * (G 3 * (G 2 * G 1))) = x ^ 4 * (1 - x ^ 3) := by
    calc (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
          (H 4 * (G 3 * (G 2 * G 1)))
        = ((1 - x ^ 4) ^ 2 * H 4) * (1 - x ^ 3) * ((1 - x ^ 3) * G 3) *
            ((1 - x ^ 2) * G 2) * ((1 - x) * G 1) := by ring
      _ = x ^ 4 * (1 - x ^ 3) := by rw [hH4, hG3, hG2, hG1]; ring
  have hterm3 : (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
      (G 4 * (H 3 * (G 2 * G 1))) = (1 - x ^ 4) * x ^ 3 := by
    calc (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
          (G 4 * (H 3 * (G 2 * G 1)))
        = (1 - x ^ 4) * ((1 - x ^ 4) * G 4) * ((1 - x ^ 3) ^ 2 * H 3) *
            ((1 - x ^ 2) * G 2) * ((1 - x) * G 1) := by ring
      _ = (1 - x ^ 4) * x ^ 3 := by rw [hG4, hH3, hG2, hG1]; ring
  calc (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
        (x ^ 4 * ((G 4 + H 4) * (G 3 * (G 2 * G 1)) + G 4 * (H 3 * (G 2 * G 1))))
      = x ^ 4 * ((1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
          (G 4 * (G 3 * (G 2 * G 1))) +
          (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
          (H 4 * (G 3 * (G 2 * G 1))) +
          (1 - x ^ 4) ^ 2 * (1 - x ^ 3) ^ 2 * (1 - x ^ 2) * (1 - x) *
          (G 4 * (H 3 * (G 2 * G 1)))) := by ring
    _ = x ^ 4 * ((1 - x ^ 4) * (1 - x ^ 3) + x ^ 4 * (1 - x ^ 3) + (1 - x ^ 4) * x ^ 3) := by
          rw [hterm1, hterm2, hterm3]
    _ = (1 - x) * (x ^ 4 * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) := by ring

private lemma recurrence :
    ∀ n : ℕ, 15 < n →
      (a n : ℤ) = (a (n - 2) : ℤ) + 2 * (a (n - 3) : ℤ) + 2 * (a (n - 4) : ℤ)
        - 2 * (a (n - 5) : ℤ) - 3 * (a (n - 6) : ℤ) - 4 * (a (n - 7) : ℤ)
        + 4 * (a (n - 9) : ℤ) + 3 * (a (n - 10) : ℤ) + 2 * (a (n - 11) : ℤ)
        - 2 * (a (n - 12) : ℤ) - 2 * (a (n - 13) : ℤ) - (a (n - 14) : ℤ)
        + (a (n - 16) : ℤ) := by
  intro n hn
  have hgf := gf_identity
  set x := (PowerSeries.X : PowerSeries ℤ)
  set A := PowerSeries.mk (fun k => (a k : ℤ))
  have hexp : (1 - x) ^ 5 * (1 + x) ^ 3 * (1 + x ^ 2) ^ 2 * (1 + x + x ^ 2) ^ 2 =
      1 - x ^ 2 - 2 * x ^ 3 - 2 * x ^ 4 + 2 * x ^ 5 + 3 * x ^ 6 + 4 * x ^ 7
        - 4 * x ^ 9 - 3 * x ^ 10 - 2 * x ^ 11 + 2 * x ^ 12 + 2 * x ^ 13
        + x ^ 14 - x ^ 16 := by ring
  have hrhs_exp : x ^ 4 * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6) =
      x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 := by ring
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [hexp, hrhs_exp] at hcoeff
  have hrhs : PowerSeries.coeff n
      (x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10) = 0 := by
    simp [x, PowerSeries.coeff_X_pow, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega,
      show n ≠ 9 by omega, show n ≠ 10 by omega]
  rw [hrhs] at hcoeff
  have hlhs :
      (1 - x ^ 2 - 2 * x ^ 3 - 2 * x ^ 4 + 2 * x ^ 5 + 3 * x ^ 6 + 4 * x ^ 7
        - 4 * x ^ 9 - 3 * x ^ 10 - 2 * x ^ 11 + 2 * x ^ 12 + 2 * x ^ 13
        + x ^ 14 - x ^ 16) * A =
      A - x ^ 2 * A - (2 : ℤ) • (x ^ 3 * A) - (2 : ℤ) • (x ^ 4 * A) + (2 : ℤ) • (x ^ 5 * A)
        + (3 : ℤ) • (x ^ 6 * A) + (4 : ℤ) • (x ^ 7 * A) - (4 : ℤ) • (x ^ 9 * A)
        - (3 : ℤ) • (x ^ 10 * A) - (2 : ℤ) • (x ^ 11 * A) + (2 : ℤ) • (x ^ 12 * A)
        + (2 : ℤ) • (x ^ 13 * A) + x ^ 14 * A - x ^ 16 * A := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hlhs] at hcoeff
  simp only [map_sub, map_add, map_zsmul, x, coeff_X_pow_mul] at hcoeff
  simp only [zsmul_eq_mul, show (2 : ℕ) ≤ n by omega, show (3 : ℕ) ≤ n by omega,
    show (4 : ℕ) ≤ n by omega, show (5 : ℕ) ≤ n by omega,
    show (6 : ℕ) ≤ n by omega, show (7 : ℕ) ≤ n by omega,
    show (9 : ℕ) ≤ n by omega, show (10 : ℕ) ≤ n by omega,
    show (11 : ℕ) ≤ n by omega, show (12 : ℕ) ≤ n by omega,
    show (13 : ℕ) ≤ n by omega, show (14 : ℕ) ≤ n by omega,
    show (16 : ℕ) ≤ n by omega, ↓reduceIte, A, PowerSeries.coeff_mk] at hcoeff
  norm_num at hcoeff
  linarith

end OMA.P_oeis_a308758_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a308758_c2.main :=
  ⟨OMA.P_oeis_a308758_c2.gf_identity, OMA.P_oeis_a308758_c2.recurrence⟩
