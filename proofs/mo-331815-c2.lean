import OMAStatements.S_mo_331815_c2
import Mathlib

namespace MoM331815

open Finset

lemma filt_le (d N : ℕ) (hd : 0 < d) :
    (Ioc 0 N).filter (fun t => d * t ≤ N) = Ioc 0 (N / d) := by
  ext t
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    exact ⟨h0, (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact h)⟩
  · rintro ⟨h0, h⟩
    have := (Nat.le_div_iff_mul_le hd).1 h
    refine ⟨⟨h0, ?_⟩, by rw [mul_comm]; exact this⟩
    exact le_trans h (Nat.div_le_self _ _)

lemma divsum (f : ℕ → ℤ) (N : ℕ) :
    ∑ k ∈ Ioc 0 N, ∑ d ∈ k.divisors, f d = ∑ d ∈ Ioc 0 N, f d * ((N / d : ℕ) : ℤ) := by
  let F : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum F N
  have e1 : ∀ n ∈ Ioc 0 N, (F * ArithmeticFunction.zeta) n = ∑ d ∈ n.divisors, f d := by
    intro n _
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [F, this]
  have e2 : ∀ n ∈ Ioc 0 N, F n * ((N / n : ℕ) : ℤ) = f n * ((N / n : ℕ) : ℤ) := by
    intro n hn
    have : n ≠ 0 := by simp at hn; omega
    simp [F, this]
  rw [sum_congr rfl e1] at h
  rw [h]
  exact sum_congr rfl e2

lemma inner (f : ℕ → ℤ) (N d : ℕ) (hd0 : 0 < d) :
    (∑ t ∈ Ioc 0 N, if d * t ≤ N then f d else 0) = f d * ((N / d : ℕ) : ℤ) := by
  rw [← sum_filter, filt_le d N hd0, sum_const, Nat.card_Ioc]
  simp [mul_comm]

lemma inner' (f : ℕ → ℤ) (N t : ℕ) (ht0 : 0 < t) :
    (∑ d ∈ Ioc 0 N, if d * t ≤ N then f d else 0) = ∑ d ∈ Ioc 0 (N / t), f d := by
  rw [← sum_filter, ← filt_le t N ht0]
  congr 1
  ext d; simp [mul_comm]

lemma pairs (f : ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, f d * ((N / d : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 N, ∑ t ∈ Ioc 0 N, if d * t ≤ N then f d else 0 := by
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := by simp at hd; omega
  rw [inner f N d hd0]

lemma G4_spec (x : ℕ) : 2 * ∑ d ∈ Ioc 0 x, OMA.S_mo_331815_c2.g4 d =
    (x : ℤ) * (x + 1) - 4 * ((x / 4 : ℕ) : ℤ) * ((x / 4 : ℕ) + 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), mul_add, ih]
    unfold OMA.S_mo_331815_c2.g4
    by_cases h4 : 4 ∣ x + 1
    · have hq : (x + 1) / 4 = x / 4 + 1 := by omega
      have hx : (x : ℤ) + 1 = 4 * ((x / 4 : ℕ) + 1) := by
        have : x + 1 = 4 * (x / 4 + 1) := by omega
        exact_mod_cast this
      rw [if_pos h4, hq]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination (-2 : ℤ) * hx
    · have hq : (x + 1) / 4 = x / 4 := by omega
      rw [if_neg h4, hq]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

lemma G4_spec' (x : ℕ) : ∑ d ∈ Ioc 0 x, OMA.S_mo_331815_c2.g4 d = OMA.S_mo_331815_c2.G4 x := by
  unfold OMA.S_mo_331815_c2.G4
  rw [← G4_spec x]
  simp

end MoM331815

open MoM331815 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_331815_c2.main := by
  have hyp : ∀ (f : ℕ → ℤ) (N : ℕ), ∑ k ∈ Ioc 0 N, ∑ d ∈ k.divisors, f d =
      ∑ d ∈ Ioc 0 N.sqrt, f d * ((N / d : ℕ) : ℤ) + ∑ t ∈ Ioc 0 N.sqrt, ∑ d ∈ Ioc 0 (N / t), f d
        - (N.sqrt : ℤ) * ∑ d ∈ Ioc 0 N.sqrt, f d := by
    intro f N
    set s := N.sqrt with hs
    have hsN : s ≤ N := Nat.sqrt_le_self N
    have hss : s * s ≤ N := Nat.sqrt_le N
    have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    rw [divsum, pairs]
    -- pointwise split of the indicator
    have split : ∀ d ∈ Ioc 0 N, ∀ t ∈ Ioc 0 N, (if d * t ≤ N then f d else 0) =
        (if d ≤ s ∧ d * t ≤ N then f d else 0) + (if t ≤ s ∧ d * t ≤ N then f d else 0)
          - (if d ≤ s ∧ t ≤ s then f d else 0) := by
      intro d _ t _
      by_cases h : d * t ≤ N
      · by_cases h1 : d ≤ s
        · by_cases h2 : t ≤ s
          · simp [h, h1, h2]
          · simp [h, h1, h2]
        · have h2 : t ≤ s := by
            by_contra h2
            have : (s + 1) * (s + 1) ≤ d * t :=
              Nat.mul_le_mul (by omega) (by omega)
            omega
          simp [h, h1, h2]
      · have hn : ¬ (d ≤ s ∧ t ≤ s) := by
          rintro ⟨h1, h2⟩
          exact h (le_trans (Nat.mul_le_mul h1 h2) hss)
        simp only [h, if_false, and_false, hn]
        simp
    rw [sum_congr rfl fun d hd => sum_congr rfl fun t ht => split d hd t ht]
    simp only [sum_sub_distrib, sum_add_distrib]
    have hIs : (Ioc 0 N).filter (fun d => d ≤ s) = Ioc 0 s := by
      ext d; simp only [mem_filter, mem_Ioc]; omega
    have hA : ∑ d ∈ Ioc 0 N, ∑ t ∈ Ioc 0 N, (if d ≤ s ∧ d * t ≤ N then f d else 0) =
        ∑ d ∈ Ioc 0 s, f d * ((N / d : ℕ) : ℤ) := by
      have : ∀ d ∈ Ioc 0 N, ∑ t ∈ Ioc 0 N, (if d ≤ s ∧ d * t ≤ N then f d else 0) =
          if d ≤ s then f d * ((N / d : ℕ) : ℤ) else 0 := by
        intro d hd
        have hd0 : 0 < d := by simp at hd; omega
        by_cases h1 : d ≤ s
        · simp only [h1, true_and, if_true]
          exact inner f N d hd0
        · simp [h1]
      rw [sum_congr rfl this, ← sum_filter, hIs]
    have hB : ∑ d ∈ Ioc 0 N, ∑ t ∈ Ioc 0 N, (if t ≤ s ∧ d * t ≤ N then f d else 0) =
        ∑ t ∈ Ioc 0 s, ∑ d ∈ Ioc 0 (N / t), f d := by
      rw [sum_comm]
      have : ∀ t ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, (if t ≤ s ∧ d * t ≤ N then f d else 0) =
          if t ≤ s then ∑ d ∈ Ioc 0 (N / t), f d else 0 := by
        intro t ht
        have ht0 : 0 < t := by simp at ht; omega
        by_cases h1 : t ≤ s
        · simp only [h1, true_and, if_true]
          exact inner' f N t ht0
        · simp [h1]
      rw [sum_congr rfl this, ← sum_filter, hIs]
    have hC : ∑ d ∈ Ioc 0 N, ∑ t ∈ Ioc 0 N, (if d ≤ s ∧ t ≤ s then f d else 0) =
        (s : ℤ) * ∑ d ∈ Ioc 0 s, f d := by
      have : ∀ d ∈ Ioc 0 N, ∑ t ∈ Ioc 0 N, (if d ≤ s ∧ t ≤ s then f d else 0) =
          if d ≤ s then (s : ℤ) * f d else 0 := by
        intro d _
        by_cases h1 : d ≤ s
        · simp only [h1, true_and, if_true]
          rw [← sum_filter, hIs, sum_const, Nat.card_Ioc]
          simp
        · simp [h1]
      rw [sum_congr rfl this, ← sum_filter, hIs, mul_sum]
    rw [hA, hB, hC]
  refine ⟨hyp, ?_, ?_⟩
  · intro x
    unfold OMA.S_mo_331815_c2.G4
    rw [← G4_spec x]
    simp
  · intro N
    unfold OMA.S_mo_331815_c2.S4formula OMA.S_mo_331815_c2.fast4
    rw [hyp]
    simp only [G4_spec']
