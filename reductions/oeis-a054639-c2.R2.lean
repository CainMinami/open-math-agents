import OMAStatements.S_oeis_a054639_c2
import Mathlib

/-!
# Queneau numbers via the multiplicative order of four

Squaring removes the sign ambiguity in the doubling map. This gives
one counting problem that incorporates both possible orders of two.
The upper counting bound follows from Chebyshev's estimate alone.
-/

namespace OMA.R_oeis_a054639_c2_R2
open OMA.S_oeis_a054639_c2 Filter Finset

/-- Characterize the permutation order using the subgroup of squares. -/
def H1 : Prop := ∀ m : ℕ, IsQueneau m ↔
    (2*m+1).Prime ∧ orderOf (4 : ZMod (2*m+1)) = m

/-- A positive lower density of primes for which four generates the squares. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
    (X : ℝ) ≤ B * (Nat.count (fun m : ℕ =>
      (2*m+1).Prime ∧ orderOf (4 : ZMod (2*m+1)) = m) (X+1) : ℝ) * Real.log X

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054639_c2.main := by
  classical
  rintro h1 ⟨B,hB,h2⟩
  have low : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ≤ B * (Nat.count IsQueneau (X+1) : ℝ) * Real.log X := by
    filter_upwards [h2] with X hX
    have e : Nat.count IsQueneau (X+1) = Nat.count (fun m : ℕ =>
        (2*m+1).Prime ∧ orderOf (4 : ZMod (2*m+1)) = m) (X+1) := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      exact filter_congr (fun i _ => h1 i)
    rw [e]
    exact hX
  have high (X : ℕ) : Nat.count IsQueneau (X+1) ≤ Nat.primeCounting (2*X+1) := by
    change _ ≤ Nat.count Nat.Prime (2*X+1+1)
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine card_le_card_of_injOn (fun i => 2*i+1) ?_ ?_
    · intro i hi
      simp only [mem_coe,mem_filter,mem_range] at hi ⊢
      exact ⟨by omega, (h1 i |>.mp hi.2).1⟩
    · intro i _ j _ h
      dsimp at h
      omega
  let K := 4*B+1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 low
  have cheb := Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 cheb
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨1/12,K, by norm_num, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2,
    tn.eventually (eventually_ge_atTop K), tn.eventually (eventually_ge_atTop Y),
    (Real.tendsto_log_atTop.comp tn).eventually (eventually_ge_atTop 1)]
    with n hn hn2 hnk hny hlog
  change 1 ≤ Real.log (n : ℝ) at hlog
  change K ≤ (n : ℝ) at hnk
  change Y ≤ (n : ℝ) at hny
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hK0 : 0 < K := by linarith
  have hlog0 : 0 < Real.log n := by linarith
  let X := ⌊K * ((n : ℝ)*Real.log n)⌋₊
  have hxl : (n : ℝ) ≤ X := by
    norm_cast
    apply Nat.le_floor
    calc
      (n : ℝ) = 1 * ((n : ℝ)*1) := by ring
      _ ≤ _ := by gcongr
  have hx : n ≤ X := by exact_mod_cast hxl
  have hxu := Nat.floor_le (show 0 ≤ K * ((n : ℝ)*Real.log n) by positivity)
  change (X : ℝ) ≤ _ at hxu
  have hlogX : Real.log (X : ℝ) ≤ 3 * Real.log n := by
    have e : (X : ℝ) ≤ (n : ℝ)^3 := by
      apply hxu.trans
      rw [show (n : ℝ)^3 = (n : ℝ)*(n*n) by ring]
      have hln : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
      gcongr
    have hh := Real.log_le_log (by linarith : (0 : ℝ) < X) e
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hcount : n ≤ Nat.count IsQueneau (X+1) := by
    have lo := hN X (hn.trans hx)
    by_contra! hc
    have hcr : (Nat.count IsQueneau (X+1) : ℝ) ≤ n := by exact_mod_cast hc.le
    have le : (X : ℝ) ≤ B * n * (3 * Real.log n) := by
      apply lo.trans
      have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
      gcongr
    have he : K * ((n : ℝ)*Real.log n) < X + (1 : ℝ) := Nat.lt_floor_add_one _
    have hprod : 2 ≤ (n : ℝ)*Real.log n := by nlinarith
    dsimp [K] at he
    nlinarith [mul_nonneg hB.le (show 0 ≤ (n : ℝ)*Real.log n by linarith)]
  have hc : n-1 < Nat.count IsQueneau (X+1) := by omega
  have ha : a n ≤ X := Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hc)
  have hca : Nat.count IsQueneau (a n+1) = n := by
    have e := Nat.count_nth_succ (p := IsQueneau) (n := n-1)
      (fun hf => hc.trans_le (Nat.count_le_card hf _))
    change Nat.count IsQueneau (a n+1) = n-1+1 at e
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  refine ⟨?_, (show (a n : ℝ) ≤ X by exact_mod_cast ha).trans hxu⟩
  have hnle := Nat.count_le IsQueneau (n := a n+1)
  rw [hca] at hnle
  let p := 2*a n+1
  have hnp : n ≤ p := by dsimp [p]; omega
  have hnpr : (n : ℝ) ≤ p := by exact_mod_cast hnp
  have hp := hY (p : ℝ) (hny.trans hnpr)
  rw [Nat.floor_natCast] at hp
  have hc' := high (a n)
  rw [hca] at hc'
  have hpr : (n : ℝ) ≤ Nat.primeCounting p := by exact_mod_cast hc'
  have hpl : Real.log n ≤ Real.log p := Real.log_le_log (by linarith) hnpr
  have hu := (le_div_iff₀ (show 0 < Real.log p by linarith)).mp (hpr.trans hp)
  have hp3 : (p : ℝ) ≤ 3 * a n := by exact_mod_cast (show p ≤ 3 * a n by dsimp [p]; omega)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hfinal : (n : ℝ) * Real.log n ≤ 4 * p := calc
    _ ≤ (n : ℝ) * Real.log p := by gcongr
    _ ≤ _ := hu.trans (by gcongr; linarith)
  linarith

end OMA.R_oeis_a054639_c2_R2

