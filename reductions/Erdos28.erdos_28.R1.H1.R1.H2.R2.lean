import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1

/-!
# Zero/One Membership, `d = 0` Discharge, and Base Step (`5 → 7`) vs. Higher Steps (`r ≥ 3`) Split for Erdős Problem 28 (`R1.H1.R1.H2`)

Unconditionally proves that every finite additive 2-basis `T ⊆ Finset.Iic d` covering `[0, d]`
satisfies:
1. `0 ∈ T` (from representing `0 = a + b`);
2. `1 ∈ T` whenever `1 ≤ d` (from representing `1 = a + b`);
3. `T.card ≤ 1` when `d = 0` (discharging `d = 0` via `max 1 K`).

Splits the odd-cap induction `Erdos28.erdos_28.R1.H1.R1.H2` (`∀ r ≥ 2, boundedLength (2r+1) → boundedLength (2(r+1)+1)`) into:
- `H1`: the initial step `r = 2` (lifting the known cap-5 bound to cap `7` for `1 ≤ d`, `0 ∈ T`, `1 ∈ T`);
- `H2`: all higher odd-cap steps `3 ≤ r` (lifting cap `2r + 1` to `2(r + 1) + 1` for `1 ≤ d`, `0 ∈ T`, `1 ∈ T`).
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R2

open AdditiveCombinatorics

private lemma zero_mem_of_cover {d : ℕ} {T : Finset ℕ}
    (hcov : ∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) : 0 ∈ T := by
  obtain ⟨a, ha, b, _, hab⟩ := hcov 0 (Nat.zero_le d)
  have ha0 : a = 0 := by omega
  rwa [ha0] at ha

private lemma one_mem_of_cover {d : ℕ} {T : Finset ℕ} (hd : 1 ≤ d)
    (hcov : ∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) : 1 ∈ T := by
  obtain ⟨a, ha, b, hb, hab⟩ := hcov 1 hd
  rcases (by omega : a = 1 ∨ b = 1) with rfl | rfl
  · exact ha
  · exact hb

/-- First odd-cap induction step `r = 2`: bounded length at cap `5` implies bounded length at cap `7`
for positive-degree bases (`1 ≤ d`, `0 ∈ T`, `1 ∈ T`). -/
def H1 : Prop :=
  (∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
    d ∈ T → T ⊆ Finset.Iic d → (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    (∀ n, sumRep (T : Set ℕ) n ≤ 5) → T.card ≤ K) →
  (∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
    1 ≤ d → 0 ∈ T → 1 ∈ T → d ∈ T → T ⊆ Finset.Iic d →
    (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    (∀ n, sumRep (T : Set ℕ) n ≤ 7) → T.card ≤ K)

/-- Higher odd-cap induction steps `3 ≤ r`: bounded length at cap `2r + 1` implies bounded length
at cap `2(r + 1) + 1` for positive-degree bases (`1 ≤ d`, `0 ∈ T`, `1 ∈ T`). -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    (∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
      d ∈ T → T ⊆ Finset.Iic d → (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
      (∀ n, sumRep (T : Set ℕ) n ≤ 2 * r + 1) → T.card ≤ K) →
    (∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
      1 ≤ d → 0 ∈ T → 1 ∈ T → d ∈ T → T ⊆ Finset.Iic d →
      (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
      (∀ n, sumRep (T : Set ℕ) n ≤ 2 * (r + 1) + 1) → T.card ≤ K)

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R1.H2 := by
  intro h1 h2 r hr hprev
  have hpos_step : ∃ K : ℕ, ∀ (d : ℕ) (T : Finset ℕ),
      1 ≤ d → 0 ∈ T → 1 ∈ T → d ∈ T → T ⊆ Finset.Iic d →
      (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
      (∀ n, sumRep (T : Set ℕ) n ≤ 2 * (r + 1) + 1) → T.card ≤ K := by
    by_cases hr2 : r = 2
    · subst hr2
      exact h1 hprev
    · exact h2 r (by omega) hprev
  obtain ⟨K, hK⟩ := hpos_step
  refine ⟨max 1 K, fun d T hdT hTd hcov hcap => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hcard : T.card ≤ (Finset.Iic 0).card := Finset.card_le_card hTd
    rw [Nat.card_Iic] at hcard
    exact le_trans hcard (le_max_left 1 K)
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have h0 : 0 ∈ T := zero_mem_of_cover hcov
    have h1m : 1 ∈ T := one_mem_of_cover hd1 hcov
    exact le_trans (hK d T hd1 h0 h1m hdT hTd hcov hcap) (le_max_right 1 K)

end OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R2
