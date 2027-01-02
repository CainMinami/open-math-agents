import OMAReductions.R_oeis_a182145_c2_R1

/-!
Reduce H2 to the even values below 60.
H1 (proved): for n ≥ 1 both prime gaps gap n and gap (n+1) are even, so every term a n
with n ≥ 1 is even. Hence an odd value occurs at most once among the terms.
H2 (proved): a 1 = (5 - 3) XOR (7 - 5) = 0, so the value 0 occurs once N ≥ 2.
H3 (open core): for large N, 30 is strictly more frequent than every even value below 60
other than 30. Taking v = 0 there gives freq N 30 ≥ 2, which beats every odd value.
H3 follows from the parent, so it is not stronger. It is still open: it is a statement
about the distribution of pairs of consecutive prime gaps.
-/

namespace OMA.R_oeis_a182145_c2_R1_H2_R1
open OMA.S_oeis_a182145_c2

def H1 : Prop :=
  ∀ N v : ℕ, v % 2 = 1 → freq N v ≤ 1

def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → 1 ≤ freq N 0

def H3 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ v : ℕ, v < 60 → v ≠ 30 → v % 2 = 0 → freq N v < freq N 30

theorem main : H1 → H2 → H3 → OMA.R_oeis_a182145_c2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨N₀, hN⟩ := h3
  refine ⟨2 * N₀ + 3, by omega, fun N hN1 v hv h30 => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one v with hp | hp
  · exact hN N (by omega) v hv h30 hp
  · have a1 := h1 N v hp
    have a2 := h2 N (by omega)
    have a3 := hN N (by omega) 0 (by norm_num) (by norm_num) (by norm_num)
    omega

end OMA.R_oeis_a182145_c2_R1_H2_R1
