import OMAStatements.S_mo_407923_c2
import Mathlib

namespace MO407923

open OMA.S_mo_407923_c2 Finset
open scoped Classical

variable {X : Type} [Fintype X]

lemma SameAtom.refl' (T : Finset (Set X)) (x : X) : SameAtom T x x := fun _ _ => Iff.rfl

lemma SameAtom.symm' {T : Finset (Set X)} {x y : X} (h : SameAtom T x y) : SameAtom T y x :=
  fun A hA => (h A hA).symm

lemma SameAtom.trans' {T : Finset (Set X)} {x y z : X} (h : SameAtom T x y) (h' : SameAtom T y z) :
    SameAtom T x z := fun A hA => (h A hA).trans (h' A hA)

lemma atom_eq {T : Finset (Set X)} {x y : X} (h : SameAtom T x y) :
    univ.filter (SameAtom T x) = univ.filter (SameAtom T y) := by
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h' => SameAtom.trans' (SameAtom.symm' h) h', fun h' => SameAtom.trans' h h'⟩

lemma struc_const (f : X → ℝ) {T : Finset (Set X)} {x y : X} (h : SameAtom T x y) :
    struc f T x = struc f T y := by
  unfold struc
  rw [atom_eq h]

/-- The structured part has the same inner product as `f` with every function constant on atoms. -/
lemma sum_struc_mul (f : X → ℝ) (T : Finset (Set X)) (h : X → ℝ)
    (hh : ∀ x y, SameAtom T x y → h x = h y) : ∑ x, struc f T x * h x = ∑ x, f x * h x := by
  have h1 : ∀ x, struc f T x * h x =
      ∑ y, if SameAtom T x y then f y * h y / (univ.filter (SameAtom T y)).card else 0 := by
    intro x
    rw [struc, div_mul_eq_mul_div, sum_mul, sum_div, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : SameAtom T x y
    · rw [if_pos hxy, if_pos hxy, hh x y hxy, atom_eq hxy]
    · rw [if_neg hxy, if_neg hxy]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h2 : (univ.filter fun x => SameAtom T x y) = univ.filter (SameAtom T y) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨SameAtom.symm', SameAtom.symm'⟩
  rw [← sum_filter, h2, sum_const, nsmul_eq_mul]
  have h3 : ((univ.filter (SameAtom T y)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 ⟨y, by simpa using SameAtom.refl' T y⟩).ne'
  field_simp

lemma sum_struc_sq (f : X → ℝ) (T : Finset (Set X)) :
    ∑ x, struc f T x * struc f T x = ∑ x, f x * struc f T x :=
  sum_struc_mul f T _ fun _ _ => struc_const f

lemma orth (f : X → ℝ) (T : Finset (Set X)) :
    avg (fun x => (f x - struc f T x) * struc f T x) = 0 := by
  have := sum_struc_sq f T
  simp only [avg, sub_mul, sum_sub_distrib]
  rw [this, sub_self, zero_div]

lemma pyth (f : X → ℝ) (T : Finset (Set X)) :
    avg (fun x => f x ^ 2) = energy f T + avg (fun x => (f x - struc f T x) ^ 2) := by
  have h := sum_struc_sq f T
  simp only [energy, avg]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  have h1 : ∀ x, struc f T x ^ 2 + (f x - struc f T x) ^ 2 =
      f x ^ 2 + 2 * (struc f T x * struc f T x - f x * struc f T x) := fun x => by ring
  simp only [h1, sum_add_distrib, ← mul_sum, sum_sub_distrib, h, sub_self, mul_zero, add_zero]

lemma increment [Nonempty X] (f : X → ℝ) (T : Finset (Set X)) (A : Set X) :
    energy f T + corr (fun x => f x - struc f T x) A ^ 2 ≤ energy f (insert A T) := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  set g := struc f T with hg
  set g' := struc f (insert A T) with hg'
  set i : X → ℝ := A.indicator (fun _ => 1) with hi
  have mono : ∀ x y, SameAtom (insert A T) x y → SameAtom T x y :=
    fun x y h B hB => h B (mem_insert_of_mem hB)
  have e1 : ∑ x, g' x * g x = ∑ x, g x * g x :=
    (sum_struc_mul f _ g fun x y h => struc_const f (mono x y h)).trans (sum_struc_sq f T).symm
  have e2 : ∑ x, g' x * i x = ∑ x, f x * i x :=
    sum_struc_mul f _ i fun x y h => by
      have := h A (mem_insert_self A T)
      simp only [hi, Set.indicator_apply, this]
  have e3 : ∑ x, (g' x - g x) ^ 2 = ∑ x, g' x ^ 2 - ∑ x, g x ^ 2 := by
    have h1 : ∀ x, (g' x - g x) ^ 2 = g' x ^ 2 - 2 * (g' x * g x) + g x * g x := fun x => by ring
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1]
    simp only [pow_two]
    ring
  have e4 : ∑ x, (f x - g x) * i x = ∑ x, (g' x - g x) * i x := by
    simp only [sub_mul, sum_sub_distrib, e2]
  have e5 : ∑ x, i x ^ 2 ≤ Fintype.card X := by
    calc ∑ x, i x ^ 2 ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun x _ => by
          simp only [hi, Set.indicator_apply]; split_ifs <;> norm_num
      _ = Fintype.card X := by simp
  have e6 := sum_mul_sq_le_sq_mul_sq univ (fun x => g' x - g x) i
  have e7 : (∑ x, (g' x - g x) * i x) ^ 2 ≤ (∑ x, g' x ^ 2 - ∑ x, g x ^ 2) * Fintype.card X := by
    rw [← e3]
    exact e6.trans (mul_le_mul_of_nonneg_left e5 (sum_nonneg fun x _ => sq_nonneg _))
  simp only [energy, corr, avg]
  rw [e4, ← le_sub_iff_add_le', ← sub_div, div_pow, div_le_div_iff₀ (by positivity) hN]
  calc _ ≤ (∑ x, g' x ^ 2 - ∑ x, g x ^ 2) * Fintype.card X * Fintype.card X :=
        mul_le_mul_of_nonneg_right e7 hN.le
    _ = _ := by ring

lemma energy_le [Nonempty X] (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (T : Finset (Set X)) :
    energy f T ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h1 : 0 ≤ avg (fun x => (f x - struc f T x) ^ 2) :=
    div_nonneg (sum_nonneg fun x _ => sq_nonneg _) hN.le
  have h2 : avg (fun x => f x ^ 2) ≤ 1 := by
    rw [avg, div_le_one hN]
    calc ∑ x, f x ^ 2 ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun x _ => (sq_le_one_iff_abs_le_one _).2 (hf x)
      _ = Fintype.card X := by simp
  linarith [pyth f T]

lemma decomposition [Nonempty X] (f : X → ℝ) (F : Set (Set X)) (ε : ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hε : 0 < ε) : ∃ T : Finset (Set X), (T : Set (Set X)) ⊆ F ∧ (T.card : ℝ) ≤ 1 / ε ^ 2 ∧
      ∀ A ∈ F, |corr (fun x => f x - struc f T x) A| ≤ ε := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  let P : Set (Finset (Set X)) := {T | (T : Set (Set X)) ⊆ F ∧ T.card * ε ^ 2 ≤ energy f T}
  have hP : P.Nonempty := ⟨∅, by simp, by
    simp only [card_empty, Nat.cast_zero, zero_mul]
    exact div_nonneg (sum_nonneg fun x _ => sq_nonneg _) hN.le⟩
  obtain ⟨T, ⟨hTF, hT⟩, hmax⟩ := Set.exists_max_image P (energy f) (Set.toFinite P) hP
  refine ⟨T, hTF, ?_, fun A hA => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    exact hT.trans (energy_le f hf T)
  · by_contra! hlt
    have h1 := increment f T A
    have h2 : ε ^ 2 < corr (fun x => f x - struc f T x) A ^ 2 := by
      rw [← sq_abs (corr _ _)]
      exact pow_lt_pow_left₀ hlt hε.le two_ne_zero
    have h3 : ((insert A T).card : ℝ) ≤ T.card + 1 := by exact_mod_cast card_insert_le A T
    have h4 : insert A T ∈ P := by
      refine ⟨by rw [coe_insert]; exact Set.insert_subset hA hTF, ?_⟩
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ε)
      linarith
    have h5 := hmax _ h4
    have h6 := sq_nonneg ε
    linarith

end MO407923

open MO407923 in
theorem OMA.solution : type_of% @OMA.S_mo_407923_c2.main := by
  intro X _ _ f
  exact ⟨increment f, fun T => ⟨fun _ _ => struc_const f, orth f T, pyth f T⟩, decomposition f⟩
