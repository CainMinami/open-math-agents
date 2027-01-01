import OMAReductions.R_oeis_a079321_R1_H1_R1

open private OMA.R_oeis_a079321_R1_H1_R1.residual from OMAReductions.R_oeis_a079321_R1_H1_R1

/-!
A second trial-division pass over prime divisors above 10^7 (up to 5.4 * 10^8) eliminates
49 of the 281 residual indices in (200, 1000], leaving 232 indices.
Each newly discovered divisor is certified in-kernel via structural binary modular exponentiation
without materializing the full hyperfactorial. The remaining indices are split at n = 450 to separate
the 59 medium-sized cases (200 < n <= 450) from the 173 large cases (450 < n <= 1000).
-/

namespace OMA.R_oeis_a079321_R1_H1_R1_H2_R1

private def hyper (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ k

private theorem hyper_succ (n : ℕ) : hyper (n + 1) = hyper n * (n + 1) ^ (n + 1) :=
  Finset.prod_Icc_succ_top (by omega) _

private theorem hyper_mono : Monotone hyper := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hyper_succ]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < n + 1))

private def powMod (a d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | fuel + 1, e =>
    if e = 0 then 1 % d
    else
      let half := powMod a d fuel (e / 2)
      let sq := (half * half) % d
      if e % 2 = 0 then sq else (sq * (a % d)) % d

private theorem powMod_spec (a d : ℕ) : ∀ fuel e, e < 2 ^ fuel → powMod a d fuel e = a ^ e % d := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have h0 : e = 0 := by omega
    subst h0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      have hEq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [hEq, pow_add]
      rw [Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      have hEq : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [hEq, pow_succ, pow_add]
      simp only [← Nat.mul_mod]

private def residue (d : ℕ) : ℕ → ℕ
  | 0 => 1 % d
  | n + 1 => (residue d n * powMod (n + 1) d 10 (n + 1)) % d

private theorem residue_spec (d : ℕ) : ∀ n, n ≤ 1000 → residue d n = hyper n % d := by
  intro n
  induction n with
  | zero => intro _; simp [residue, hyper]
  | succ n ih =>
    intro hn
    rw [residue, ih (by omega), powMod_spec (n + 1) d 10 (n + 1) (by omega), hyper_succ, ← Nat.mul_mod]

private def factorTable2 : Array ℕ := #[
  0, 44459021, 0, 0, 0, 0, 194948407, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 166210333,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64425947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11623477, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25582793, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 430190237, 0, 0, 0, 0,
  0, 0, 24362711, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17584421, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 22024313, 0, 0, 0, 0, 0, 0, 0,
  27561013, 0, 0, 0, 0, 0, 0, 0, 0, 0, 308862941, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 52904587, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 343886701, 0, 0, 0, 0, 0, 0, 13104563, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 24429673, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  84817507, 0, 0, 251961287, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 87714223, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36006319, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13979503,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 33214373, 0, 0, 147114197, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23206877, 0, 0, 0, 0, 0,
  0, 13520477, 0, 0, 0, 0, 0, 0, 0, 482195213, 0, 0, 0, 0, 0, 0,
  0, 0, 75601489, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 12214409, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17163427, 0, 0, 0, 0, 0, 0, 0, 59658407, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 111055487, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 116269661, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62568293, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 536460787, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 343252907, 0, 0, 0, 21732661, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  197204069, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  31647359, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26452303, 0, 0, 0,
  0, 29302327, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53987951, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50503399, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 54770203, 0, 0, 0, 0, 20534831, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15462229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47843401,
  0, 0, 0, 0, 0, 0, 10636909, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 10060441, 0, 0, 0, 78988183, 0, 0, 0
]

private def verified (i : ℕ) : Prop :=
  let d := factorTable2[i]?.getD 0
  d = 0 ∨ (2 ≤ d ∧ d ≤ 1000000000 ∧ (residue d (i + 201) + 1) % d = 0)

private instance (i : ℕ) : Decidable (verified i) := by
  unfold verified; infer_instance

private def block (s len : ℕ) : Prop := ∀ j : Fin len, verified (s + j.val)

private instance (s len : ℕ) : Decidable (block s len) := by
  unfold block; infer_instance

private theorem joinBlocks {s a b : ℕ} (ha : block s a) (hb : block (s + a) b) :
    block s (a + b) := by
  intro ⟨j, hj⟩
  by_cases h : j < a
  · exact ha ⟨j, h⟩
  · have := hb ⟨j - a, by omega⟩
    simpa [show s + a + (j - a) = s + j by omega] using this

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block0 : block 0 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block50 : block 50 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block100 : block 100 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block150 : block 150 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block200 : block 200 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block250 : block 250 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block300 : block 300 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block350 : block 350 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block400 : block 400 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block450 : block 450 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block500 : block 500 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block550 : block 550 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block600 : block 600 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block650 : block 650 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block700 : block 700 50 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block750 : block 750 50 := by unfold block; decide +kernel

private theorem int0_100 : block 0 100 := joinBlocks block0 block50
private theorem int100_100 : block 100 100 := joinBlocks block100 block150
private theorem int200_100 : block 200 100 := joinBlocks block200 block250
private theorem int300_100 : block 300 100 := joinBlocks block300 block350
private theorem int400_100 : block 400 100 := joinBlocks block400 block450
private theorem int500_100 : block 500 100 := joinBlocks block500 block550
private theorem int600_100 : block 600 100 := joinBlocks block600 block650
private theorem int700_100 : block 700 100 := joinBlocks block700 block750
private theorem int0_200 : block 0 200 := joinBlocks int0_100 int100_100
private theorem int200_200 : block 200 200 := joinBlocks int200_100 int300_100
private theorem int400_200 : block 400 200 := joinBlocks int400_100 int500_100
private theorem int600_200 : block 600 200 := joinBlocks int600_100 int700_100
private theorem int0_400 : block 0 400 := joinBlocks int0_200 int200_200
private theorem int400_400 : block 400 400 := joinBlocks int400_200 int600_200
private theorem int0_800 : block 0 800 := joinBlocks int0_400 int400_400

private theorem factors_spec (i : Fin 800) : verified i.val := by simpa using int0_800 i

/-- Indices in (200, 1000] still unresolved after the second prime sieve pass. -/
private def residual2 (n : ℕ) : Prop := (factorTable2[n - 201]?.getD 0) = 0

/-- Medium-sized remaining residual hyperfactorials (200 < n <= 450). -/
def H1 : Prop := ∀ n : ℕ, 200 < n → n ≤ 450 →
  OMA.R_oeis_a079321_R1_H1_R1.residual n → residual2 n →
  ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime

/-- Larger remaining residual hyperfactorials (450 < n <= 1000). -/
def H2 : Prop := ∀ n : ℕ, 450 < n → n ≤ 1000 →
  OMA.R_oeis_a079321_R1_H1_R1.residual n → residual2 n →
  ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a079321_R1_H1_R1.H2 := by
  intro med large n hlo hhi hres1
  obtain h | h := factors_spec ⟨n - 201, by omega⟩
  · by_cases hmid : n ≤ 450
    · exact med n hlo hmid hres1 h
    · exact large n (by omega) hhi hres1 h
  · let d := factorTable2[n - 201]?.getD 0
    change 2 ≤ d ∧ d ≤ 1000000000 ∧ (residue d (n - 201 + 201) + 1) % d = 0 at h
    rcases h with ⟨hd, upper, test⟩
    rw [show n - 201 + 201 = n by omega, residue_spec d n hhi] at test
    have enough : 1000000000 ≤ hyper n := by
      exact (show 1000000000 ≤ hyper 10 by unfold hyper; norm_num [Finset.prod_Icc_succ_top]).trans (hyper_mono (by omega))
    apply OMA.R_oeis_a079321_R1.notp_of (p := d) hd
    · change d < hyper n + 1
      omega
    · change (hyper n + 1) % d = 0
      rwa [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]

end OMA.R_oeis_a079321_R1_H1_R1_H2_R1
