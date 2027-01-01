import OMAStatements.S_mse_4969667_c2
import Mathlib

open OMA.S_mse_4969667_c2

namespace V4_mse4969667

theorem miss (s : Finset ℕ) (p : ℕ) (hp : 0 < p) (t : ℕ) (h : ∀ a ∈ s, ¬ p ∣ a + t) :
    (s.image (· % p)).card < p := by
  by_cases h0 : t % p = 0
  · have hsub : s.image (· % p) ⊆ (Finset.range p).erase 0 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_erase.mpr ⟨fun h1 => h a ha ?_, Finset.mem_range.mpr (Nat.mod_lt _ hp)⟩
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1, h0, Nat.zero_mod]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range] at this
    omega
  · have htl : t % p < p := Nat.mod_lt _ hp
    have hsub : s.image (· % p) ⊆ (Finset.range p).erase (p - t % p) := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_erase.mpr ⟨fun h1 => h a ha ?_, Finset.mem_range.mpr (Nat.mod_lt _ hp)⟩
      have hx : a % p + t % p = p := by omega
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hx, Nat.mod_self]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at this
    omega

theorem shift (s : Finset ℕ) (p : ℕ) (hp : 0 < p) (h : (s.image (· % p)).card < p) :
    ∃ t : ℕ, ∀ a ∈ s, ¬ p ∣ a + t := by
  obtain ⟨c, hc, hcn⟩ : ∃ c ∈ Finset.range p, c ∉ s.image (· % p) := by
    by_contra hne
    push Not at hne
    have := Finset.card_le_card (show Finset.range p ⊆ s.image (· % p) from hne)
    rw [Finset.card_range] at this
    omega
  have hcp := Finset.mem_range.mp hc
  refine ⟨p - c, fun a ha hd => hcn (Finset.mem_image.mpr ⟨a, ha, ?_⟩)⟩
  obtain ⟨k, hk⟩ := hd
  cases k with
  | zero => omega
  | succ j =>
    have e : a = c + p * j := by rw [Nat.mul_succ] at hk; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcp]

end V4_mse4969667

theorem OMA.solution : type_of% @OMA.S_mse_4969667_c2.main := by
  refine ⟨fun s => ⟨fun h p hp _ => ?_, fun h p hp => ?_⟩, fun a B => ?_⟩
  · obtain ⟨t, ht⟩ := h p hp
    exact V4_mse4969667.miss s p hp.pos t ht
  · apply V4_mse4969667.shift s p hp.pos
    by_cases hle : p ≤ s.card
    · exact h p hp hle
    · exact lt_of_le_of_lt Finset.card_image_le (by omega)
  · obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (a + B + 1)
    exact ⟨q - a, by omega, by rwa [show a + (q - a) = q by omega]⟩
