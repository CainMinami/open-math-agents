import OMAStatements.S_mo_219947_c2

namespace OMA.S_mo_219947_c2
open Finset

open scoped Classical in
private noncomputable def rows (q k d t : ℕ) :=
  (Icc 1 t).filter fun n => d ∣ n ∧ ∃ a ∈ Icc 1 k, a ∣ n ∧ n ≤ a*(q-1)

private def multiples (m u : ℕ) :=
  (Icc 1 u).filter fun n => m ∣ n

private lemma mem_rows (q k d t n : ℕ) :
    n ∈ rows q k d t ↔ (1 ≤ n ∧ n ≤ t) ∧ d ∣ n ∧
      ∃ a, (1 ≤ a ∧ a ≤ k) ∧ a ∣ n ∧ n ≤ a*(q-1) := by
  simp only [rows, mem_filter, mem_Icc]

private lemma card_mult (m u : ℕ) (hm : 0 < m) :
    (multiples m u).card = u / m := by
  have h : multiples m u = (Icc 1 (u/m)).image (fun b => m*b) := by
    ext n
    simp only [multiples, mem_filter, mem_Icc, mem_image, Nat.le_div_iff_mul_le hm]
    constructor
    · rintro ⟨⟨hn, hu⟩, b, rfl⟩
      exact ⟨b, ⟨by by_contra! hb; simp [show b = 0 by omega] at hn,
        by rwa [Nat.mul_comm]⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hu⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hm hb, by rwa [Nat.mul_comm]⟩, dvd_mul_right _ _⟩
  rw [h, card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hm e),
    Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

private lemma correct (q k d t : ℕ) (hd : 0 < d) :
    (rows q k d t).card = countRows q k d t := by
  induction k generalizing d t with
  | zero => simp [rows, countRows]
  | succ k ih =>
    let m := Nat.lcm d (k+1)
    let u := min t ((k+1)*(q-1))
    have hm : 0 < m := Nat.lcm_pos hd (by omega)
    have union_eq : rows q (k+1) d t = rows q k d t ∪ multiples m u := by
      ext n
      simp only [mem_union, mem_rows, multiples, mem_filter, mem_Icc, m, u,
        le_min_iff, Nat.lcm_dvd_iff]
      constructor
      · rintro ⟨hn, hdv, a, ha, hav, he⟩
        by_cases h : a ≤ k
        · exact Or.inl ⟨hn, hdv, a, ⟨ha.1, h⟩, hav, he⟩
        · have : a = k+1 := by omega
          subst a
          exact Or.inr ⟨⟨hn.1, hn.2, he⟩, hdv, hav⟩
      · rintro (⟨hn, hdv, a, ha, hav, he⟩ | ⟨⟨hn, ht, he⟩, hdv, hav⟩)
        · exact ⟨hn, hdv, a, by omega, hav, he⟩
        · exact ⟨⟨hn, ht⟩, hdv, k+1, by omega, hav, he⟩
    have inter_eq : rows q k d t ∩ multiples m u = rows q k m u := by
      ext n
      simp only [mem_inter, mem_rows, multiples, mem_filter, mem_Icc, m, u,
        le_min_iff, Nat.lcm_dvd_iff]
      tauto
    have e := card_union_add_card_inter (rows q k d t) (multiples m u)
    rw [← union_eq, inter_eq, ih m u hm, ih d t hd, card_mult m u hm] at e
    rw [countRows]
    change _ = countRows q k d t + u / m - countRows q k m u
    rw [← e, Nat.add_sub_cancel]

private lemma distribution (p q t : ℕ) :
    ((prodSet p q).filter (· ≤ t)).card = countRows q (p-1) 1 t := by
  rw [← correct q (p-1) 1 t (by decide)]
  congr 1
  ext n
  simp only [prodSet, mem_filter, mem_image, Prod.exists, mem_product, mem_Ioo,
    mem_rows]
  constructor
  · rintro ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, ht⟩
    exact ⟨⟨Nat.mul_pos ha.1 hb.1, ht⟩, one_dvd _, a, by omega, dvd_mul_right _ _,
      Nat.mul_le_mul_left a (by omega)⟩
  · rintro ⟨⟨hn, ht⟩, _, a, ha, ⟨b, rfl⟩, he⟩
    have hb := Nat.le_of_mul_le_mul_left he ha.1
    have hpos : b ≠ 0 := by intro h; simp [h] at hn
    exact ⟨⟨a, b, by omega, rfl⟩, ht⟩

end OMA.S_mo_219947_c2

open OMA.S_mo_219947_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_219947_c2.main := by
  intro p q _ _
  refine ⟨?_, distribution p q⟩
  rw [← distribution, Finset.filter_true_of_mem]
  intro n hn
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hn
  simp only [Finset.mem_product, Finset.mem_Ioo] at hab
  exact Nat.mul_le_mul (by dsimp; omega) (by dsimp; omega)
