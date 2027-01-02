import OMAReductions.R_oeis_a259783_R1_H2_R1
import Mathlib

open OMA.S_oeis_a259783

theorem OMA.solution : OMA.R_oeis_a259783_R1_H2_R1.H1 := by
  classical
  intro r _ _ t heven
  let n : ℕ := (110 - (r + 1) % 110) % 110
  have hn_lt : n < 92890 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  refine ⟨n, hn_lt, ?_⟩
  intro heq
  have hmod110 : (n + 1 + r) % 110 = 0 := by
    dsimp [n]
    omega
  have hpar := BoundedDisplacementParity.catalogue_parity (n + 1 + r)
  rw [hmod110] at hpar
  have hbit0 : (1650279742094925635282617685 : ℕ).testBit 0 = true := by decide
  rw [hbit0, if_pos rfl] at hpar
  have hseq_odd : sequence (n + 1 + r) % 2 = 1 := by
    have hv := congrArg ZMod.val hpar
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rwa [ZMod.val_natCast, hv1] at hv
  have hden_odd : ∀ j : Fin r, (t j).den % 2 = 1 := by
    intro j
    have hcop := (t j).reduced
    have hnum_even : 2 ∣ (t j).num.natAbs := by
      have h2 : ((t j).num % 2) = 0 := heven j
      omega
    by_contra hnot
    have hden_even : 2 ∣ (t j).den := by omega
    have hdvd1 : 2 ∣ Nat.gcd (t j).num.natAbs (t j).den := Nat.dvd_gcd hnum_even hden_even
    rw [hcop] at hdvd1
    omega
  let D : ℕ := ∏ i : Fin r, (t i).den
  have hD_odd : D % 2 = 1 := by
    dsimp [D]
    have haux : ∀ s : Finset (Fin r), (∏ i ∈ s, (t i).den) % 2 = 1 := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a s ha ih
      rw [Finset.prod_insert ha, Nat.mul_mod, hden_odd a, ih]
    exact haux Finset.univ
  have hmul := congrArg (fun x : ℚ => x * (D : ℚ)) heq
  rw [Finset.sum_mul] at hmul
  have hrhs_int :
      (∑ j : Fin r, t j * (sequence (n + 1 + j.val) : ℚ) * (D : ℚ)) =
      ((∑ j : Fin r, (t j).num * (sequence (n + 1 + j.val) : ℤ) *
        ((∏ i ∈ Finset.univ.erase j, (t i).den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : (D : ℚ) = ((t j).den : ℚ) * ((∏ i ∈ Finset.univ.erase j, (t i).den : ℕ) : ℚ) := by
      have h := (Finset.mul_prod_erase Finset.univ (fun i : Fin r => (t i).den) (Finset.mem_univ j)).symm
      exact_mod_cast h
    have hden_ne : ((t j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (t j).den_nz
    have htj : t j * ((t j).den : ℚ) = ((t j).num : ℚ) := by
      have hd := Rat.num_div_den (t j)
      calc
        t j * ((t j).den : ℚ) = (((t j).num : ℚ) / ((t j).den : ℚ)) * ((t j).den : ℚ) := by
          exact congrArg (fun z : ℚ => z * ((t j).den : ℚ)) hd.symm
        _ = ((t j).num : ℚ) := div_mul_cancel₀ _ hden_ne
    calc
      t j * (sequence (n + 1 + j.val) : ℚ) * (D : ℚ)
          = (t j * ((t j).den : ℚ)) * (sequence (n + 1 + j.val) : ℚ) *
              ((∏ i ∈ Finset.univ.erase j, (t i).den : ℕ) : ℚ) := by
            rw [hsplit]; ring
      _ = ((t j).num : ℚ) * (sequence (n + 1 + j.val) : ℚ) *
              (∏ x ∈ Finset.univ.erase j, ((t x).den : ℚ)) := by
            rw [htj]; push_cast; ring
  have hlhs_int :
      (sequence (n + 1 + r) : ℚ) * (D : ℚ) = (((sequence (n + 1 + r) * D : ℕ) : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hlhs_int, hrhs_int] at hmul
  have hint_eq : ((sequence (n + 1 + r) * D : ℕ) : ℤ) =
      ∑ j : Fin r, (t j).num * (sequence (n + 1 + j.val) : ℤ) *
        ((∏ i ∈ Finset.univ.erase j, (t i).den : ℕ) : ℤ) :=
    Int.cast_injective hmul
  have hlhs_mod2 : (((sequence (n + 1 + r) * D : ℕ) : ℤ) % 2) = 1 := by
    have : (sequence (n + 1 + r) * D) % 2 = 1 := by
      rw [Nat.mul_mod, hseq_odd, hD_odd]
    omega
  have hrhs_dvd2 : (2 : ℤ) ∣
      ∑ j : Fin r, (t j).num * (sequence (n + 1 + j.val) : ℤ) *
        ((∏ i ∈ Finset.univ.erase j, (t i).den : ℕ) : ℤ) := by
    refine Finset.dvd_sum fun j _ => ?_
    have h2 : (2 : ℤ) ∣ (t j).num := Int.dvd_of_emod_eq_zero (heven j)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
  rw [← hint_eq] at hrhs_dvd2
  have : (((sequence (n + 1 + r) * D : ℕ) : ℤ) % 2) = 0 := Int.emod_eq_zero_of_dvd hrhs_dvd2
  omega
