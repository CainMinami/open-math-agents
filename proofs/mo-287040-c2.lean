import OMAStatements.S_mo_287040_c2
import Mathlib

namespace W3eTernary

open OMA.S_mo_287040_c2

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v => (n : ℤ) ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2)

theorem box_eq (n : ℕ) : (box n : Set (ℤ × ℤ × ℤ)) = Representations n := by
  ext ⟨x, y, z⟩
  simp only [box, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
    Representations]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    have hn : (0 : ℤ) ≤ n := by positivity
    have hx := abs_le_of_sq_le_sq' (show x ^ 2 ≤ (n : ℤ) ^ 2 by nlinarith [sq_nonneg y, sq_nonneg z]) hn
    have hy := abs_le_of_sq_le_sq' (show y ^ 2 ≤ (n : ℤ) ^ 2 by nlinarith [sq_nonneg x, sq_nonneg z]) hn
    have hz := abs_le_of_sq_le_sq' (show z ^ 2 ≤ (n : ℤ) ^ 2 by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]) hn
    exact ⟨⟨hx, hy, hz⟩, h⟩

theorem no_sq_two (n : ℕ) (hn : 0 < n) (z : ℤ) : (n : ℤ) ^ 2 ≠ 2 * z ^ 2 := by
  intro h
  have hz : z ≠ 0 := by
    rintro rfl
    have : (n : ℤ) ^ 2 = 0 := by simpa using h
    have : (n : ℤ) = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
    omega
  have hzR : ((|z| : ℤ) : ℝ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hz
  have hR : (((n : ℤ) : ℝ) / ((|z| : ℤ) : ℝ)) ^ 2 = 2 := by
    rw [div_pow, Int.cast_abs, sq_abs]
    have : ((n : ℤ) : ℝ) ^ 2 = 2 * (z : ℝ) ^ 2 := by exact_mod_cast h
    rw [this]
    field_simp [show (z : ℝ) ≠ 0 by exact_mod_cast hz]
  have hnn : (0 : ℝ) ≤ ((n : ℤ) : ℝ) / ((|z| : ℤ) : ℝ) := by
    apply div_nonneg <;> exact_mod_cast (by positivity)
  have hs : Real.sqrt 2 = (((n : ℚ) / (|z| : ℚ) : ℚ) : ℝ) := by
    rw [← hR, Real.sqrt_sq hnn]; push_cast; rfl
  exact irrational_sqrt_two.ne_rat _ hs

def rot : Fin 4 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, v => v
  | 1, v => (-v.2.1, v.1, v.2.2)
  | 2, v => (-v.1, -v.2.1, v.2.2)
  | 3, v => (v.2.1, -v.1, v.2.2)

noncomputable def quad (n : ℕ) : Finset (ℤ × ℤ × ℤ) := (box n).filter (fun v => 0 < v.1 ∧ 0 ≤ v.2.1)

theorem rot_mem (n : ℕ) (k : Fin 4) (v : ℤ × ℤ × ℤ) (hv : v ∈ box n) : rot k v ∈ box n := by
  obtain ⟨x, y, z⟩ := v
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv ⊢
  fin_cases k <;> simp only [rot] <;> refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;>
    first | omega | (rw [hv.2]; ring)

theorem box_eq_image (n : ℕ) (hn : 0 < n) :
    box n = ((Finset.univ : Finset (Fin 4)) ×ˢ quad n).image (fun p => rot p.1 p.2) := by
  ext ⟨x, y, z⟩
  constructor
  · intro hv
    have hxy : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      have h := (Finset.mem_filter.mp hv).2
      exact no_sq_two n hn z (by simpa using h)
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
    · refine ⟨2, -x, -y, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨rot_mem n 2 _ hv, by omega, by omega⟩
      · simp [rot]
    · refine ⟨2, -x, -y, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨rot_mem n 2 _ hv, by omega, by omega⟩
      · simp [rot]
    · refine ⟨1, y, -x, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨rot_mem n 3 _ hv, by omega, by omega⟩
      · simp [rot]
    · refine ⟨3, -y, x, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨rot_mem n 1 _ hv, by omega, by omega⟩
      · simp [rot]
    · exact absurd ⟨hx, hy⟩ hxy
    · refine ⟨1, y, -x, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨rot_mem n 3 _ hv, by omega, by omega⟩
      · simp [rot]
    · refine ⟨3, -y, x, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨rot_mem n 1 _ hv, by omega, by omega⟩
      · simp [rot]
    · refine ⟨0, x, y, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨hv, by omega, by omega⟩
      · simp [rot]
    · refine ⟨0, x, y, z, ?_, ?_⟩
      · simp only [quad, Finset.mem_filter]
        exact ⟨hv, by omega, by omega⟩
      · simp [rot]
  · intro h
    obtain ⟨⟨k, v⟩, hp, hkv⟩ := Finset.mem_image.mp h
    rw [← hkv]
    exact rot_mem n k v (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1

theorem inj (n : ℕ) :
    Set.InjOn (fun p : Fin 4 × (ℤ × ℤ × ℤ) => rot p.1 p.2)
      (((Finset.univ : Finset (Fin 4)) ×ˢ quad n : Finset _) : Set _) := by
  rintro ⟨k, x, y, z⟩ hp ⟨k', x', y', z'⟩ hp' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, quad, Finset.mem_filter] at hp hp'
  obtain ⟨-, -, hx, hy⟩ := hp
  obtain ⟨-, -, hx', hy'⟩ := hp'
  fin_cases k <;> fin_cases k' <;> simp only [rot, Prod.mk.injEq] at he ⊢
    <;> first | (exfalso; omega) | exact ⟨trivial, by omega, by omega, by omega⟩

theorem four_dvd (n : ℕ) (hn : 0 < n) : 4 ∣ (box n).card := by
  rw [box_eq_image n hn, Finset.card_image_of_injOn (inj n), Finset.card_product]
  simp

end W3eTernary

open OMA.S_mo_287040_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_287040_c2.main := by
  have hc : ∀ n, Nat.card (Representations n) = (W3eTernary.box n).card := by
    intro n
    rw [← W3eTernary.box_eq, Finset.coe_sort_coe, Nat.card_eq_finsetCard]
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← W3eTernary.box_eq]; exact Finset.finite_toSet _
  · rw [hc]; exact W3eTernary.four_dvd n hn
  · rw [hc]
    have : W3eTernary.box 1 = {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} := by
      ext ⟨x, y, z⟩
      simp only [W3eTernary.box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, h⟩
        push_cast at hx1 hx2 hy1 hy2 hz1 hz2
        interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
    rw [this]; decide
  · simp [claimedCount]
