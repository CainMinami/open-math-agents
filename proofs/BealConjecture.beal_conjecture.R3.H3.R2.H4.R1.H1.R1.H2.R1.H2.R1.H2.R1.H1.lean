import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Idea: u + v = s^5 with 600 < u and v < u <= 1200 forces s = 4 and u + v = 1024, so
v = 1024 - u and 601 <= u <= 1023. Also 337 <= t < 4096 and s^30 <= 64 t^5 give 1783 <= t,
and 2 | s gives t ≡ 15 (mod 56), so t is one of the 41 numbers 1807 + 56 i (i < 41).
A kernel check (modulus 1515) shows u^7 + (1024-u)^7 is never ≡ 1024 t^5 on these two short
lists; since u + v = 1024 divides u^7 + v^7, the quotient (u^7+v^7)/(u+v) can never equal t^5.
-/

namespace Aux

def res (u : ℕ) : ℕ := (u ^ 7 + (1024 - u) ^ 7) % 1515

def tpow (t : ℕ) : ℕ := (1024 * t ^ 5) % 1515

lemma check : ((List.range 423).map (fun i => 601 + i)).all (fun u =>
    ((List.range 41).map (fun i => 1807 + 56 * i)).all (fun t =>
      decide (res u ≠ tpow t))) = true := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro u v s t hu1 hu2 hv0 hvu hcop h7uv h7s h7t hsum hs3 ht337 ht14 ht2
    hcopus hcvs hcst hq ht6 hs30 heq h2s h3s
  have hsum_ub : u + v ≤ 2399 := by omega
  have hs_le : s ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ s := by omega
    have hp : 5 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left h5 5
    omega
  interval_cases s
  · norm_num at hsum; omega
  · norm_num at hsum
    have hv : v = 1024 - u := by omega
    have hu3 : u ≤ 1023 := by omega
    have ht6' : t < 4096 := by norm_num at ht6; exact ht6
    have h54 : 2 ^ 54 ≤ t ^ 5 := by
      have h' : (64 : ℕ) * 2 ^ 54 ≤ 64 * t ^ 5 := by
        have e : (64 : ℕ) * 2 ^ 54 = 4 ^ 30 := by norm_num
        rw [e]
        exact hs30
      exact Nat.le_of_mul_le_mul_left h' (by norm_num)
    have htlo : 1783 ≤ t := by
      by_contra h
      have hle : t ≤ 1782 := by omega
      have hp : t ^ 5 ≤ 1782 ^ 5 := Nat.pow_le_pow_left hle 5
      norm_num at hp
      omega
    have ht14' : t % 56 = 15 := h2s (by norm_num)
    have hu_mem : u ∈ (List.range 423).map (fun i => 601 + i) := by
      rw [List.mem_map]
      exact ⟨u - 601, by simp only [List.mem_range]; omega, by omega⟩
    have ht_mem : t ∈ (List.range 41).map (fun i => 1807 + 56 * i) := by
      rw [List.mem_map]
      exact ⟨t / 56 - 32, by simp only [List.mem_range]; omega, by omega⟩
    have h1 := List.all_eq_true.mp Aux.check u hu_mem
    have h2 := List.all_eq_true.mp h1 t ht_mem
    have hne : Aux.res u ≠ Aux.tpow t := of_decide_eq_true h2
    intro H
    have hdvd : u + v ∣ u ^ 7 + v ^ 7 :=
      Odd.nat_add_dvd_pow_add_pow (n := 7) (h := by norm_num) (x := u) (y := v)
    have hmul : (u ^ 7 + v ^ 7) / (u + v) * (u + v) = u ^ 7 + v ^ 7 := Nat.div_mul_cancel hdvd
    rw [H, hsum, Nat.mul_comm] at hmul
    refine hne ?_
    unfold Aux.res Aux.tpow
    rw [← hv, ← hmul]
