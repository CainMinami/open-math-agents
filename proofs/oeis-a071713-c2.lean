import OMAStatements.S_oeis_a071713_c2
import Mathlib

namespace A71713
open OMA.S_oeis_a071713_c2

lemma ord {n A B C : ℕ} (h0 : 0 < A) (h1 : A < B) (h2 : B < C) :
    1 + 2 ^ n + 3 ^ n ≤ A ^ n + B ^ n + C ^ n := by
  have e1 : 1 ^ n ≤ A ^ n := Nat.pow_le_pow_left h0 n
  have e2 : 2 ^ n ≤ B ^ n := Nat.pow_le_pow_left (by omega) n
  have e3 : 3 ^ n ≤ C ^ n := Nat.pow_le_pow_left (by omega) n
  rw [one_pow] at e1
  omega

lemma ord' {n A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (h1 : A ≠ B) (h2 : B ≠ C) (h3 : A ≠ C) :
    1 + 2 ^ n + 3 ^ n ≤ A ^ n + B ^ n + C ^ n := by
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ord ha h1 h2
  · omega
  · have := ord (n := n) ha h3 h2; omega
  · have := ord (n := n) hc h3 h1; omega
  · have := ord (n := n) hb h1 h3; omega
  · have := ord (n := n) hb h2 h3; omega
  · omega
  · have := ord (n := n) hc h2 h1; omega

lemma evenc (n : ℕ) (_ : 2 ≤ n) (he : Even n) : a n = 1 + 2 ^ n + 3 ^ n := by
  have hl : IsLeast (values n) (1 + 2 ^ n + 3 ^ n) := by
    constructor
    · refine ⟨1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    · rintro N ⟨x, y, z, hx, hy, hz, h1, h2, h3, hN⟩
      have hab : ∀ t : ℤ, t ^ n = ((t.natAbs ^ n : ℕ) : ℤ) := fun t => by
        rw [Nat.cast_pow, Int.natCast_natAbs, he.pow_abs]
      rw [hab x, hab y, hab z, abs_of_nonneg (by positivity)] at hN
      have := ord' (n := n) (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy) (Int.natAbs_pos.mpr hz)
        (fun h => h1 (abs_eq_abs.mpr (Int.natAbs_eq_natAbs_iff.mp h))) (fun h => h2 (abs_eq_abs.mpr (Int.natAbs_eq_natAbs_iff.mp h)))
        (fun h => h3 (abs_eq_abs.mpr (Int.natAbs_eq_natAbs_iff.mp h)))
      have hN' : N = x.natAbs ^ n + y.natAbs ^ n + z.natAbs ^ n := by exact_mod_cast hN
      omega
  exact hl.csInf_eq

lemma one : a 1 = 0 := by
  have : 0 ∈ values 1 := ⟨1, 2, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  exact Nat.le_zero.mp (Nat.sInf_le this)

lemma three : a 3 = 1 := by
  have hl : IsLeast (values 3) 1 := by
    constructor
    · exact ⟨9, -8, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    · rintro N ⟨x, y, z, hx, hy, hz, _, _, _, hN⟩
      rw [Nat.one_le_iff_ne_zero]
      rintro rfl
      have h0 : x ^ 3 + y ^ 3 + z ^ 3 = 0 := abs_eq_zero.mp (by simpa using hN.symm)
      have := (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) x y (-z) hx hy (neg_ne_zero.mpr hz)
      exact this (by linear_combination h0)
  exact hl.csInf_eq

lemma mem12 : 12 ∈ values 5 :=
  ⟨13, 16, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma fifth : ∀ t : ZMod 11, t ^ 5 = 0 ∨ t ^ 5 = 1 ∨ t ^ 5 = -1 := by decide

lemma excl {N : ℕ} (h : N ∈ values 5) : N ≠ 4 ∧ N ≠ 5 ∧ N ≠ 6 ∧ N ≠ 7 := by
  obtain ⟨x, y, z, _, _, _, _, _, _, hN⟩ := h
  have key : ∀ s : ZMod 11, s = (x : ZMod 11) ^ 5 + (y : ZMod 11) ^ 5 + (z : ZMod 11) ^ 5 →
      s ≠ 4 ∧ s ≠ 5 ∧ s ≠ 6 ∧ s ≠ 7 := by
    rintro s rfl
    rcases fifth x with h1 | h1 | h1 <;> rcases fifth y with h2 | h2 | h2 <;>
      rcases fifth z with h3 | h3 | h3 <;> rw [h1, h2, h3] <;> decide
  have hs := key _ rfl
  have hc : ((x ^ 5 + y ^ 5 + z ^ 5 : ℤ) : ZMod 11) = (x : ZMod 11) ^ 5 + (y : ZMod 11) ^ 5 + (z : ZMod 11) ^ 5 := by
    push_cast; rfl
  rw [← hc] at hs
  have hsg : x ^ 5 + y ^ 5 + z ^ 5 = N ∨ x ^ 5 + y ^ 5 + z ^ 5 = -N := by
    rcases abs_choice (x ^ 5 + y ^ 5 + z ^ 5) with h | h <;> rw [h] at hN <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rcases hsg with h | h <;> rw [h] at hs <;>
    revert hs <;> decide

end A71713

theorem OMA.solution : type_of% @OMA.S_oeis_a071713_c2.main := by
  have h12 : OMA.S_oeis_a071713_c2.a 5 ≤ 12 := Nat.sInf_le A71713.mem12
  have hmem : OMA.S_oeis_a071713_c2.a 5 ∈ OMA.S_oeis_a071713_c2.values 5 :=
    Nat.sInf_mem ⟨12, A71713.mem12⟩
  have hx := A71713.excl hmem
  refine ⟨A71713.evenc, A71713.one, A71713.three, h12, ⟨fun h => (A71713.excl h).1 rfl,
    fun h => (A71713.excl h).2.1 rfl, fun h => (A71713.excl h).2.2.1 rfl,
    fun h => (A71713.excl h).2.2.2 rfl⟩, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega
