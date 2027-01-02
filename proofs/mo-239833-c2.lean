import OMAStatements.S_mo_239833_c2
import Mathlib

namespace MO239833C2

theorem fract_eq (q : ℕ) (hq : 0 < q) (m : ℤ) :
    OMA.S_mo_239833_c2.fracSquareOver q m = ((m ^ 2 % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hsplit : (m : ℝ) ^ 2 / (q : ℝ)
      = ((m ^ 2 / (q : ℤ) : ℤ) : ℝ) + ((m ^ 2 % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    have hz : (q : ℤ) * (m ^ 2 / (q : ℤ)) + m ^ 2 % (q : ℤ) = m ^ 2 := by
      rw [Int.emod_def]; ring
    have : ((m ^ 2 : ℤ) : ℝ) = ((q : ℤ) : ℝ) * ((m ^ 2 / (q : ℤ) : ℤ) : ℝ)
        + ((m ^ 2 % (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz.symm
    field_simp
    push_cast at this ⊢
    linarith [this]
  have hnn : (0 : ℤ) ≤ m ^ 2 % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hqz)
  have hlt : m ^ 2 % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqz
  have h1 : (0 : ℝ) ≤ ((m ^ 2 % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    apply div_nonneg _ hq0.le
    exact_mod_cast hnn
  have h2 : ((m ^ 2 % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one hq0]
    exact_mod_cast hlt
  unfold OMA.S_mo_239833_c2.fracSquareOver
  rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨h1, h2⟩]

end MO239833C2

theorem OMA.solution : type_of% @OMA.S_mo_239833_c2.main := by
  intro q c m hq hc
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hf := MO239833C2.fract_eq q hq m
  refine ⟨hf, ?_⟩
  rw [hf, Set.mem_Ico]
  have hnn : (0 : ℤ) ≤ m ^ 2 % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hqz)
  constructor
  · rintro ⟨hle, hlt⟩
    have h1 : (c : ℤ) ≤ m ^ 2 % (q : ℤ) := by
      have := (div_le_div_iff_of_pos_right hq0).mp hle
      exact_mod_cast this
    have h2 : m ^ 2 % (q : ℤ) < (c : ℤ) + 1 := by
      have := (div_lt_div_iff_of_pos_right hq0).mp hlt
      exact_mod_cast this
    have heq : m ^ 2 % (q : ℤ) = (c : ℤ) := le_antisymm (by omega) h1
    have : ((m ^ 2 : ℤ) : ZMod q) = ((c : ℤ) : ZMod q) := by
      rw [ZMod.intCast_eq_intCast_iff]
      show m ^ 2 % (q : ℤ) = (c : ℤ) % (q : ℤ)
      rw [heq]
      exact (Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le c) (by exact_mod_cast hc)).symm
    push_cast at this
    simpa using this
  · intro h
    have hmod : ((m ^ 2 : ℤ) : ZMod q) = ((c : ℤ) : ZMod q) := by push_cast; simpa using h
    rw [ZMod.intCast_eq_intCast_iff] at hmod
    have hcq : (c : ℤ) % (q : ℤ) = (c : ℤ) :=
      Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le c) (by exact_mod_cast hc)
    have heq : m ^ 2 % (q : ℤ) = (c : ℤ) := by
      have h' : m ^ 2 % (q : ℤ) = (c : ℤ) % (q : ℤ) := hmod
      rw [hcq] at h'
      exact h'
    rw [heq]
    constructor
    · exact le_of_eq rfl
    · rw [div_lt_div_iff_of_pos_right hq0]; push_cast; linarith
