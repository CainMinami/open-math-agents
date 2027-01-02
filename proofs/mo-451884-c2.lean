import OMAStatements.S_mo_451884_c2
import Mathlib

namespace X6_451884

open Algebra

theorem ofeq {N : Type} [CommMonoid N] (t : N) (ht : ∀ n : N, ∃ k : ℕ, n ∣ t ^ k) (a b : N) :
    GrothendieckGroup.of a = GrothendieckGroup.of b ↔ ∃ j : ℕ, a * t ^ j = b * t ^ j := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Localization.monoidOf (⊤ : Submonoid N)).eq_iff_exists.mp h
    obtain ⟨j, d, hd⟩ := ht c
    refine ⟨j, ?_⟩
    rw [hd, ← mul_assoc, ← mul_assoc, mul_comm a, mul_comm b, hc]
  · rintro ⟨j, hj⟩
    exact (Localization.monoidOf (⊤ : Submonoid N)).eq_iff_exists.mpr
      ⟨⟨t ^ j, Submonoid.mem_top _⟩, by simpa [mul_comm] using hj⟩

theorem gen {N : Type} [CommMonoid N] (m : ℕ) (s : Fin m → N) (hs : Submonoid.closure (Set.range s) = ⊤)
    (n : N) : ∃ k : ℕ, n ∣ (∏ i, s i) ^ k := by
  have hn : n ∈ Submonoid.closure (Set.range s) := by rw [hs]; exact Submonoid.mem_top n
  induction hn using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, by rw [pow_one]; exact Finset.dvd_prod_of_mem s (Finset.mem_univ i)⟩
  | one => exact ⟨0, one_dvd _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨k + l, by rw [pow_add]; exact mul_dvd_mul hk hl⟩

end X6_451884

open X6_451884 Algebra in
theorem OMA.solution : type_of% @OMA.S_mo_451884_c2.main := by
  refine ⟨fun N _ t ht => ⟨?_, ?_⟩, fun N _ m s hs => gen m s hs⟩
  · intro x
    obtain ⟨⟨a, b⟩, hab⟩ := (Localization.monoidOf (⊤ : Submonoid N)).surj x
    obtain ⟨k, d, hd⟩ := ht b
    refine ⟨k, a * d, ?_⟩
    have hab' : x * GrothendieckGroup.of (b : N) = GrothendieckGroup.of a := hab
    rw [eq_inv_mul_iff_mul_eq, hd, map_mul, map_mul, ← hab', mul_comm x]
    exact mul_right_comm _ _ _
  · intro k k' n n'
    have e : (∃ j : ℕ, n * t ^ (k' + j) = n' * t ^ (k + j)) ↔
        ∃ j : ℕ, (n * t ^ k') * t ^ j = (n' * t ^ k) * t ^ j := by
      simp only [pow_add, mul_assoc]
    rw [e, ← ofeq t ht, inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff_mul_eq_mul, map_mul, map_mul]
