import OMAReductions.R_mo_388795_R1
import Mathlib

/-!
# The short-interval bound via a periodic sieve

Adapted from @xor2k's proof in #176469 for the reduction in #123646.
At index k + 1 the numerator is k(k + 1) + 4. Map each prime in an
interval starting at a ≥ 4 directly to its offset in the sieve window
starting at (a - 1) % 60. Only this pointwise comparison needs periodicity.
-/

open OMA.S_mo_388795

private def twiceValue (k : ℕ) : ℕ := k * (k + 1) + 4

private abbrev survives (k : ℕ) : Prop :=
  ¬ (4 ∣ twiceValue k) ∧ ¬ (6 ∣ twiceValue k) ∧ ¬ (10 ∣ twiceValue k)

private lemma prime_survives {n j : ℕ} (hn : 4 ≤ n) (e : j ≡ n - 1 [MOD 60])
    (hp : ((n ^ 2 - n + 4) / 2).Prime) : survives j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_two, Nat.add_mul, one_mul, Nat.add_sub_cancel] at hp
  change (twiceValue k / 2).Prime at hp
  have hq : twiceValue j ≡ twiceValue k [MOD 60] :=
    (e.mul (e.add_right 1)).add_right 4
  unfold survives
  rw [hq.dvd_iff (by decide : 4 ∣ 60), hq.dvd_iff (by decide : 6 ∣ 60),
    hq.dvd_iff (by decide : 10 ∣ 60)]
  have hnum : 2 * (twiceValue k / 2) = twiceValue k :=
    Nat.mul_div_cancel' (dvd_add (Nat.two_dvd_mul_add_one k) (by decide : 2 ∣ 4))
  have hlow : 3 * 4 + 4 ≤ twiceValue k :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 4
  have avoid {p : ℕ} (h₁ : 2 ≤ p) (h₂ : p ≤ 5) : ¬ (2 * p ∣ twiceValue k) := by
    rw [← hnum]
    intro hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide) hd) with h | h <;>
      omega
  exact ⟨avoid (p := 2) (by decide) (by decide), avoid (p := 3) (by decide) (by decide),
    avoid (p := 5) (by decide) (by decide)⟩

private def sieveCount (b L : ℕ) : ℕ :=
  ((Finset.range L).filter fun i => survives (b + i)).card

private lemma near_origin :
    ∀ a : Fin 3, ∀ L : Fin 49, C (a.val + 1) (a.val + 1 + L.val - 1) ≤ C 1 L.val := by
  decide +kernel

private lemma sieve_bounds :
    ∀ L : Fin 49, ∀ b : Fin 60, sieveCount b.val L.val ≤ C 1 L.val := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_388795_R1.H1 := by
  intro a L ha _ hL
  let l : Fin 49 := ⟨L, by omega⟩
  by_cases h : a < 4
  · let b : Fin 3 := ⟨a - 1, by omega⟩
    have hb : b.val + 1 = a := by
      dsimp [b]
      omega
    simpa only [hb] using near_origin b l
  · refine le_trans ?_ (sieve_bounds l ⟨(a - 1) % 60, Nat.mod_lt _ (by decide)⟩)
    change C a (a + L - 1) ≤ sieveCount ((a - 1) % 60) L
    unfold C sieveCount
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n - a)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      refine ⟨by omega, prime_survives (n := n) (by omega) ?_ hn.2⟩
      simpa only [show a - 1 + (n - a) = n - 1 by omega] using
        (Nat.mod_modEq (a - 1) 60).add_right (n - a)
    · intro m hm n hn he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm hn
      dsimp only at he
      omega
