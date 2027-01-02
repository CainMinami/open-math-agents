import OMAStatements.S_mo_486000_c2
import Mathlib

open OMA.S_mo_486000_c2

private lemma natcast_ne_zero_lt {p k : ℕ} (_hp : p.Prime) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk hkp

private lemma pow_pm {p n : ℕ} [Fact p.Prime] (h : p - 1 ∣ 2 * n) (a : ZMod p) (ha : a ≠ 0) :
    a ^ n = 1 ∨ a ^ n = -1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : a ^ n * a ^ n = 1 := by
    rw [← pow_add, ← two_mul, hk, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow]
  exact mul_self_eq_one_iff.mp h1

private lemma part1 (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (h : p - 1 ∣ 2 * n) : ¬ FermatMod n p := by
  have := Fact.mk hp
  rintro ⟨x, y, z, hxyz, he⟩
  have hx : x ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hy : y ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hz : z ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have h1 : ((1 : ℕ) : ZMod p) ≠ 0 := natcast_ne_zero_lt hp one_pos (by omega)
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natcast_ne_zero_lt hp (by norm_num) (by omega)
  push_cast at h1 h3
  rcases pow_pm h x hx with ex | ex <;> rcases pow_pm h y hy with ey | ey <;>
    rcases pow_pm h z hz with ez | ez <;> rw [ex, ey, ez] at he <;>
    first
    | exact h1 (by linear_combination he)
    | exact h1 (by linear_combination -he)
    | exact h3 (by linear_combination he)
    | exact h3 (by linear_combination -he)

theorem OMA.solution : type_of% @OMA.S_mo_486000_c2.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro ℓ hℓ hp hS
    exact part1 ℓ (2 * ℓ + 1) hp (by omega) (by simp) (hS _ hp (by omega))
  · intro n q hq h3 hc
    have := Fact.mk hq
    have hcard : (Nat.card (ZMod q)ˣ).Coprime n := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
      exact hc.symm
    have h2 : (2 : ZMod q) ≠ 0 := by
      have := natcast_ne_zero_lt hq (k := 2) (by norm_num) (by omega)
      exact_mod_cast this
    obtain ⟨u, hu⟩ := (powCoprime hcard).surjective (Units.mk0 2 h2)
    have hu' : (u : ZMod q) ^ n = 2 := by
      have := congrArg Units.val hu
      simpa [powCoprime] using this
    refine ⟨1, 1, u, by simp, ?_⟩
    rw [hu']
    norm_num
