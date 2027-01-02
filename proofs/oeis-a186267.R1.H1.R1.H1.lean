import OMAReductions.R_oeis_a186267_R1_H1_R1
import Mathlib

open OMA.S_oeis_a186267

private lemma u_nonneg (k : ℕ) : 0 ≤ u k := by
  cases k with
  | zero => simp [u]
  | succ m =>
    cases m with
    | zero => simp [u]
    | succ r => simp [u, abs_nonneg]

private lemma f_ge_neg_one (m : ℕ) : (-1 : ℤ) ≤ f m := by
  unfold f
  have haux : ∀ i : Fin 3, (-1 : ℤ) ≤ (![-1, 1, 5] : Fin 3 → ℤ) i := by decide
  exact haux ⟨(m + 2) % 3, Nat.mod_lt _ (by decide)⟩

private lemma u_step_lt {r : ℕ} (hpos : 0 < u (r + 1)) : u (r + 2) < u (r + 1) := by
  let M : ℤ := (r + 2 : ℤ) + f (r + 2)
  have hM : 1 ≤ M := by
    have := f_ge_neg_one (r + 2)
    dsimp [M]
    omega
  let d : ℕ := Int.gcd (u (r + 1)) M
  have hu_abs : ((u (r + 1)).natAbs : ℤ) = u (r + 1) := Int.natAbs_of_nonneg hpos.le
  have hu_nat_pos : 0 < (u (r + 1)).natAbs := by omega
  have hd_dvd : d ∣ (u (r + 1)).natAbs := Nat.gcd_dvd_left _ _
  have hd_le : d ≤ (u (r + 1)).natAbs := Nat.le_of_dvd hu_nat_pos hd_dvd
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hu_nat_pos
  have hsub_nonneg : 0 ≤ u (r + 1) - (d : ℤ) := by omega
  change |u (r + 1) - (d : ℤ)| < u (r + 1)
  rw [abs_of_nonneg hsub_nonneg]
  omega

private lemma hits_zero_from (m : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (u k).toNat ≤ m → ∃ t : ℕ, k ≤ t ∧ u t = 0 := by
  induction m with
  | zero =>
    intro k _ hle
    have hnn := u_nonneg k
    have hz : u k = 0 := by omega
    exact ⟨k, le_rfl, hz⟩
  | succ m ih =>
    intro k hk1 hle
    by_cases hz : u k = 0
    · exact ⟨k, le_rfl, hz⟩
    · have hnn := u_nonneg k
      have hpos : 0 < u k := lt_of_le_of_ne hnn (Ne.symm hz)
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      have hlt := u_step_lt hpos
      have hnn2 := u_nonneg (r + 2)
      have htoNat : (u (r + 2)).toNat ≤ m := by omega
      obtain ⟨t, hkt, ht0⟩ := ih (r + 2) (by omega) htoNat
      exact ⟨t, by omega, ht0⟩

private lemma zeros_infinite : (Set.ofPred fun k : ℕ => 1 ≤ k ∧ u k = 0).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨t, hBt, ht0⟩ := hits_zero_from (u (B + 1)).toNat (B + 1) (by omega) le_rfl
  exact ⟨t, ⟨by omega, ht0⟩, by omega⟩

private lemma nth_zero_ge (j : ℕ) :
    j + 2 ≤ Nat.nth (fun k : ℕ => 1 ≤ k ∧ u k = 0) j := by
  induction j with
  | zero =>
    have hmem := Nat.nth_mem_of_infinite zeros_infinite 0
    set k0 := Nat.nth (fun k : ℕ => 1 ≤ k ∧ u k = 0) 0
    have hk1 : 1 ≤ k0 := hmem.1
    have hk0 : u k0 = 0 := hmem.2
    have hne1 : k0 ≠ 1 := by
      intro h1
      rw [h1] at hk0
      norm_num [u] at hk0
    omega
  | succ j ih =>
    have hlt : Nat.nth (fun k : ℕ => 1 ≤ k ∧ u k = 0) j <
        Nat.nth (fun k : ℕ => 1 ≤ k ∧ u k = 0) (j + 1) :=
      Nat.nth_strictMono zeros_infinite (by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a186267_R1_H1_R1.H1 := by
  intro n hn
  have hge : n + 1 ≤ a n := by
    unfold a
    have h := nth_zero_ge (n - 1)
    omega
  have ht15 : 15 ≤ a n := by omega
  refine ⟨by omega, ?_⟩
  have hsq : Nat.sqrt (a n + 6) * Nat.sqrt (a n + 6) ≤ a n + 6 := Nat.sqrt_le (a n + 6)
  nlinarith
