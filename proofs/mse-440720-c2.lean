import OMAStatements.S_mse_440720_c2
import Mathlib

namespace Lane2DiceC2

open OMA.S_mse_440720_c2 Finset

theorem card_sym3 (n : ℕ) : Fintype.card (Sym (Fin n) 3) = (n + 2).choose 3 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show n + 3 - 1 = n + 2 by omega]

theorem sum_bounds {n : ℕ} (f : Fin n → ℕ) (M : ℕ) (h1 : ∀ i, 1 ≤ f i) (h2 : ∀ i, f i ≤ M)
    (m : Sym (Fin n) 3) : 3 ≤ tripleSum f m ∧ tripleSum f m ≤ 3 * M := by
  have hc : Multiset.card ((m : Multiset (Fin n)).map f) = 3 := by
    rw [Multiset.card_map]; exact m.2
  constructor
  · have := Multiset.card_nsmul_le_sum (s := (m : Multiset (Fin n)).map f) (a := 1)
      (fun x hx => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
        exact h1 i)
    rw [hc, smul_eq_mul, mul_one] at this
    exact this
  · have := Multiset.sum_le_card_nsmul ((m : Multiset (Fin n)).map f) M
      (fun x hx => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
        exact h2 i)
    rw [hc, smul_eq_mul] at this
    exact this

theorem edition_thm : ∀ (n : ℕ) (f : Fin n → ℕ) (M : ℕ), 1 ≤ n → (∀ i, 1 ≤ f i) → (∀ i, f i ≤ M) →
    (Finset.univ.image (tripleSum f)).card ≤ (n + 2).choose 3 ∧
    ((Finset.univ.image (tripleSum f)).card = (n + 2).choose 3 →
      (n + 2).choose 3 + 2 ≤ 3 * M) := by
  intro n f M hn h1 h2
  refine ⟨?_, fun heq => ?_⟩
  · calc (Finset.univ.image (tripleSum f)).card ≤ (Finset.univ : Finset (Sym (Fin n) 3)).card :=
          card_image_le
      _ = (n + 2).choose 3 := by rw [card_univ, card_sym3]
  · have hsub : Finset.univ.image (tripleSum f) ⊆ Finset.Icc 3 (3 * M) := by
      intro x hx
      obtain ⟨m, _, rfl⟩ := mem_image.1 hx
      exact mem_Icc.2 (sum_bounds f M h1 h2 m)
    have := card_le_card hsub
    rw [heq, Nat.card_Icc] at this
    have hp : 1 ≤ (n + 2).choose 3 := Nat.choose_pos (by omega)
    omega

end Lane2DiceC2

theorem OMA.solution : type_of% @OMA.S_mse_440720_c2.main := Lane2DiceC2.edition_thm
