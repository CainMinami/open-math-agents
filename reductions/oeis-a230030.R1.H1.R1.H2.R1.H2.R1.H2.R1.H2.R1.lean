import OMAReductions.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# oeis-a230030: algebraic residue elimination + finite certificate up to k = 10000

1. For all `k : ℕ` with `k % 5 ∈ {1, 2, 4}` (60% of all natural numbers, to infinity),
   the units base-5 digit of `25*k^2 + 32*k + 10` is `(2*k) % 5 ∈ {2, 3, 4}`, hence `> 1`.
2. For all remaining `k` with `324 < k ≤ 10000` and `k % 5 ∈ {0, 3}`, a bounded base-5
   digit check certifies an explicit digit `> 1`, tightening the tail to `10000 < k` with
   `k % 5 = 0 ∨ k % 5 = 3`.
-/

namespace OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem mod5_elim (k : ℕ) (h : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 4) :
    ∃ d ∈ Nat.digits 5 (25 * k ^ 2 + 32 * k + 10), 1 < d := by
  have hpos : 0 < 25 * k ^ 2 + 32 * k + 10 := by omega
  rw [Nat.digits_def' (by omega) hpos]
  refine ⟨(25 * k ^ 2 + 32 * k + 10) % 5, List.mem_cons_self .., ?_⟩
  have hmod : (25 * k ^ 2 + 32 * k + 10) % 5 = (2 * (k % 5)) % 5 := by
    have : 25 * k ^ 2 + 32 * k + 10 = 5 * (5 * k ^ 2 + 6 * k + 2) + 2 * k := by ring
    rw [this]
    omega
  rw [hmod]
  rcases h with h1 | h2 | h4 <;> omega

private def hasBigDigit5 : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | fuel + 1, n =>
    if 1 < n % 5 then true
    else hasBigDigit5 fuel (n / 5)

private theorem hasBigDigit5_sound :
    ∀ fuel n, hasBigDigit5 fuel n = true → ∃ d ∈ Nat.digits 5 n, 1 < d
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | fuel + 1, n + 1, h => by
    unfold hasBigDigit5 at h
    rw [Nat.digits_def' (by omega) (Nat.succ_pos n)]
    by_cases hgt : 1 < (n + 1) % 5
    · exact ⟨(n + 1) % 5, List.mem_cons_self .., hgt⟩
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨d, hd, h1⟩ := hasBigDigit5_sound fuel ((n + 1) / 5) h
      exact ⟨d, List.mem_cons_of_mem _ hd, h1⟩

private def checkK (k : ℕ) : Bool :=
  hasBigDigit5 16 (25 * k ^ 2 + 32 * k + 10)

private def checkBlock5 (base count : ℕ) : Bool :=
  (List.range count).all (fun i => checkK (base + 5 * i))

private theorem checkBlock5_sound (base count r : ℕ) (hmod_base : base % 5 = r)
    (hchk : checkBlock5 base count = true) :
    ∀ k : ℕ, k % 5 = r → base ≤ k → k < base + 5 * count →
      ∃ d ∈ Nat.digits 5 (25 * k ^ 2 + 32 * k + 10), 1 < d := by
  intro k hmod hlo hlt
  let i := (k - base) / 5
  have hi : i ∈ List.range count := List.mem_range.mpr (by dsimp [i]; omega)
  have hk : k = base + 5 * i := by dsimp [i]; omega
  have h1 := List.all_eq_true.mp hchk i hi
  rw [← hk] at h1
  exact hasBigDigit5_sound 16 _ h1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_m0_a : checkBlock5 325 968 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_m0_b : checkBlock5 5165 968 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_m3_a : checkBlock5 328 968 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_m3_b : checkBlock5 5168 967 = true := by decide +kernel

def H1 : Prop :=
  ∀ k : ℕ, 324 < k → k ≤ 10000 → (k % 5 = 0 ∨ k % 5 = 3) →
    ∃ d ∈ Nat.digits 5 (25 * k ^ 2 + 32 * k + 10), 1 < d

def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → (k % 5 = 0 ∨ k % 5 = 3) →
    ∃ d ∈ Nat.digits 5 (25 * k ^ 2 + 32 * k + 10), 1 < d

theorem H1_holds : H1 := by
  intro k hlo hhi hmod
  rcases hmod with h0 | h3
  · rcases Nat.lt_or_ge k 5165 with h | h
    · exact checkBlock5_sound 325 968 0 (by decide) cert_m0_a k h0 (by omega) h
    · exact checkBlock5_sound 5165 968 0 (by decide) cert_m0_b k h0 h (by omega)
  · rcases Nat.lt_or_ge k 5168 with h | h
    · exact checkBlock5_sound 328 968 3 (by decide) cert_m3_a k h3 (by omega) h
    · exact checkBlock5_sound 5168 967 3 (by decide) cert_m3_b k h3 h (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB k hlo
  have h5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases h5 with h0 | h1 | h2 | h3 | h4
  · rcases le_or_gt k 10000 with hle | hgt
    · exact hA k hlo hle (.inl h0)
    · exact hB k hgt (.inl h0)
  · exact mod5_elim k (.inl h1)
  · exact mod5_elim k (.inr (.inl h2))
  · rcases le_or_gt k 10000 with hle | hgt
    · exact hA k hlo hle (.inr h3)
    · exact hB k hgt (.inr h3)
  · exact mod5_elim k (.inr (.inr h4))

end OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
