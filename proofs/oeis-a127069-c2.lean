import OMAStatements.S_oeis_a127069_c2

namespace OMA.S_oeis_a127069_c2
open Finset
variable {n : ℕ}

private theorem card_words (n : ℕ) : Fintype.card (Word n) = (2 ^ n) ^ 2 := by
  simp [Word, ZMod.card, sq]

private theorem self_pair (x : Word n) : pairing x x = 0 := by
  simp [pairing, mul_comm]

private theorem pair_add (x y z : Word n) :
    pairing x (y + z) = pairing x y + pairing x z := by
  unfold pairing
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

private theorem pair_sub (x y z : Word n) :
    pairing (x - y) z = pairing x z - pairing y z := by
  unfold pairing
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

private theorem nondeg {x : Word n} (hx : x ≠ 0) : ∃ y, pairing x y ≠ 0 := by
  by_contra! h
  apply hx
  ext i
  · simpa [pairing, Pi.single_apply] using h (0, Pi.single i 1)
  · simpa [pairing, Pi.single_apply] using h (Pi.single i 1, 0)

private def sign₂ (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem sign_add : ∀ b c : ZMod 2, sign₂ (b + c) = sign₂ b * sign₂ c := by
  decide

private theorem sign_sub : ∀ b c : ZMod 2, sign₂ (b - c) = sign₂ b * sign₂ c := by
  decide

private theorem orthogonal (x : Word n) :
    ∑ z : Word n, sign₂ (pairing x z) = if x = 0 then ((2 : ℤ) ^ n) ^ 2 else 0 := by
  by_cases hx : x = 0
  · subst x
    simp [pairing, sign₂, sq]
  rw [if_neg hx]
  obtain ⟨y, hy⟩ := nondeg hx
  have h := Equiv.sum_comp (Equiv.addRight y) (fun z => sign₂ (pairing x z))
  have e : sign₂ (pairing x y) = -1 := if_neg hy
  simp only [Equiv.coe_addRight, pair_add, sign_add, e, mul_neg_one, sum_neg_distrib] at h
  omega

/- 将团加上零向量。对每个团内的 z，符号和等于集合大小。
   把平方和扩到全空间，正交性使交叉项全部消失。 -/
private theorem energy (S : Finset (Word n)) :
    ∑ z : Word n, (∑ x ∈ S, sign₂ (pairing x z)) ^ 2 =
      (S.card : ℤ) * ((2 : ℤ) ^ n) ^ 2 := by
  simp only [sq, sum_mul_sum, ← sign_sub, ← pair_sub]
  rw [sum_comm]
  trans ∑ _x ∈ S, ((2 : ℤ) ^ n) ^ 2
  · refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    simp only [orthogonal, sub_eq_zero, sum_ite_eq, if_pos hx]
  · simp [sq]

private theorem isotropic_bound (S : Finset (Word n))
    (h : ∀ x ∈ S, ∀ y ∈ S, pairing x y = 0) : S.card ≤ 2 ^ n := by
  by_cases hs : S.card = 0
  · simp [hs]
  have hp : (0 : ℤ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hle : (S.card : ℤ) * (S.card : ℤ) ^ 2 ≤ (S.card : ℤ) * ((2 : ℤ) ^ n) ^ 2 := by
    rw [← energy]
    calc
      _ = ∑ z ∈ S, (∑ x ∈ S, sign₂ (pairing x z)) ^ 2 := by
        have e : ∀ z ∈ S, (∑ x ∈ S, sign₂ (pairing x z)) = (S.card : ℤ) := by
          intro z hz
          calc
            _ = ∑ _x ∈ S, (1 : ℤ) := sum_congr rfl fun x hx => by
              rw [h x hx z hz]; rfl
            _ = _ := by simp
        rw [sum_congr rfl (fun z hz => congrArg (fun t : ℤ => t ^ 2) (e z hz))]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  have hsquare := le_of_mul_le_mul_left hle hp
  have hpow : (0 : ℤ) ≤ 2 ^ n := by positivity
  have ht : (S.card : ℤ) ≤ (2 : ℤ) ^ n := by nlinarith
  exact_mod_cast ht

private theorem width_eq (n : ℕ) : width n = 2 ^ n - 1 := by
  classical
  unfold width
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr ?_
    intro C hc
    obtain ⟨hC, h⟩ := mem_filter.mp hc
    have hn : (0 : Word n) ∉ C := fun h0 => by
      have := mem_powerset.mp hC h0
      simp [points] at this
    have hb : (insert 0 C).card ≤ 2 ^ n := by
      apply isotropic_bound
      intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx
      · simp [pairing]
      rcases mem_insert.mp hy with rfl | hy
      · simp [pairing]
      exact h x hx y hy
    rw [card_insert_of_notMem hn] at hb
    omega
  · let T : Finset (Fin n → ZMod 2) := univ.erase 0
    let f : (Fin n → ZMod 2) → Word n := fun z => (0, z)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
    have hc : (T.image f).card = 2 ^ n - 1 := by
      rw [card_image_of_injective _ hf]
      simp [T, card_erase_of_mem]
    apply le_sup_of_le (b := T.image f) _ hc.ge
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun e => (mem_erase.mp hz).1 (congrArg Prod.snd e), mem_univ _⟩
    · intro x hx y hy
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hy
      simp [pairing, f]

private theorem perp_size {x : Word n} (hx : x ≠ 0) :
    2 * (univ.filter fun y => pairing x y = 0).card = (2 ^ n) ^ 2 := by
  have ho := orthogonal x
  rw [if_neg hx] at ho
  have he : ∀ b : ZMod 2, sign₂ b = 2 * (if b = 0 then (1 : ℤ) else 0) - 1 := by
    decide
  simp only [he, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, mul_one, card_words] at ho
  exact_mod_cast sub_eq_zero.mp ho

private theorem degree {x : Word n} (hx : x ≠ 0) :
    ((points n).filter fun y => x ≠ y ∧ pairing x y = 0).card =
      (2 ^ n) ^ 2 / 2 - 2 := by
  let U := univ.filter fun y => pairing x y = 0
  have hu : 2 * U.card = (2 ^ n) ^ 2 := perp_size hx
  have h0 : (0 : Word n) ∈ U := by simp [U, pairing]
  have h1 : x ∈ U.erase 0 := by simp [hx, U, self_pair]
  have e : ((points n).filter fun y => x ≠ y ∧ pairing x y = 0) = (U.erase 0).erase x := by
    ext y
    simp only [points, U, mem_filter, mem_erase, mem_univ, and_true]
    grind
  rw [e, card_erase_of_mem h1, card_erase_of_mem h0]
  omega

private theorem arcs_eq (n : ℕ) :
    (arcs n).card = ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 2 / 2 - 2) := by
  have hp : (points n).card = (2 ^ n) ^ 2 - 1 := by
    rw [points, card_erase_of_mem (mem_univ _), card_univ, card_words]
  rw [arcs, card_filter, sum_product]
  calc
    _ = ∑ _x ∈ points n, ((2 ^ n) ^ 2 / 2 - 2) := by
      refine sum_congr rfl fun x hx => ?_
      rw [← card_filter]
      exact degree (mem_erase.mp hx).1
    _ = _ := by rw [sum_const, smul_eq_mul, hp]

private theorem factor (m : ℕ) :
    (arcs (m + 2)).card =
      ((2 * 2 ^ m + 1) * (4 * 2 ^ m + 1)) *
        (width (m + 2) * (width (m + 2) - 1)) := by
  rw [arcs_eq, width_eq, pow_add]
  have h : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have e : (2 ^ m * 2 ^ 2) ^ 2 = 16 * (2 ^ m) ^ 2 := by ring
  rw [e]
  have h2 : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow _ _ h
  have hd : 16 * (2 ^ m) ^ 2 / 2 = 8 * (2 ^ m) ^ 2 := by omega
  rw [hd]
  norm_num
  zify [show 1 ≤ 16 * (2 ^ m) ^ 2 by omega, show 2 ≤ 8 * (2 ^ m) ^ 2 by omega,
    show 1 ≤ 2 ^ m * 4 by omega, show 1 ≤ 2 ^ m * 4 - 1 by omega]
  ring

private theorem size_pos (hn : 1 < n) : 0 < width n * (width n - 1) := by
  have h : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  rw [width_eq]
  exact Nat.mul_pos (by omega) (by omega)

private theorem a_shift (m : ℕ) :
    a (m + 2) = (2 * 2 ^ m + 1) * (4 * 2 ^ m + 1) := by
  rw [a, factor, Nat.mul_div_cancel _ (size_pos (by omega))]

private theorem exact_count (hn : 1 < n) :
    (arcs n).card = a n * (width n * (width n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a_shift, factor]

private theorem line_count (hn : 1 < n) (L : Finset (Finset (Word n))) (h : IsLineSystem L) :
    L.card = a n := by
  apply Nat.eq_of_mul_eq_mul_right (size_pos hn)
  rw [← exact_count hn, ← h.2.2, card_biUnion h.2.1]
  calc
    _ = ∑ _C ∈ L, (width n * (width n - 1)) := by simp
    _ = _ := sum_congr rfl fun C hc => by rw [offDiag_card, (h.1 C hc).2, Nat.mul_sub_one]

/- 两个不同非零字给出两个独立的交换条件，满足两者的字占四分之一。 -/
private theorem both_size {x y : Word n} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    4 * (univ.filter fun z => pairing x z = 0 ∧ pairing y z = 0).card = (2 ^ n) ^ 2 := by
  have e : ∀ b c : ZMod 2, 4 * (if b = 0 ∧ c = 0 then (1 : ℤ) else 0) =
      1 + sign₂ b + sign₂ c + sign₂ (b - c) := by decide
  have h := sum_congr (s₁ := (univ : Finset (Word n))) rfl
    (fun z _ => e (pairing x z) (pairing y z))
  simp only [← mul_sum, sum_boole, sum_add_distrib, ← pair_sub, orthogonal,
    if_neg hx, if_neg hy, if_neg (sub_ne_zero.mpr hne), add_zero, sum_const,
    card_univ, card_words, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private theorem pair_rev (x y : Word n) : pairing y x = -pairing x y := by
  unfold pairing
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem common {x y : Word n} (hx : x ∈ points n) (hy : y ∈ points n)
    (hne : x ≠ y) :
    (neighbors x ∩ neighbors y).card =
      if (x, y) ∈ arcs n then (2 ^ n) ^ 2 / 4 - 3 else (2 ^ n) ^ 2 / 4 - 1 := by
  have hx0 := (mem_erase.mp hx).1
  have hy0 := (mem_erase.mp hy).1
  let U := univ.filter fun z => pairing x z = 0 ∧ pairing y z = 0
  have hu : 4 * U.card = (2 ^ n) ^ 2 := both_size hx0 hy0 hne
  have h0 : (0 : Word n) ∈ U := by simp [U, pairing]
  have h : neighbors x ∩ neighbors y = ((U.erase 0).erase x).erase y := by
    ext z
    simp only [neighbors, points, U, mem_inter, mem_filter, mem_erase, mem_univ, and_true]
    grind
  rw [h]
  simp only [arcs, mem_filter, mem_product, hx, hy, true_and, and_self]
  by_cases e : pairing x y = 0
  · have h1 : x ∈ U.erase 0 := by simp [U, hx0, self_pair, pair_rev x y, e]
    have h2 : y ∈ (U.erase 0).erase x := by simp [U, hy0, self_pair, hne.symm, e]
    rw [if_pos (And.intro hne e), card_erase_of_mem h2, card_erase_of_mem h1, card_erase_of_mem h0]
    omega
  · have h1 : x ∉ U.erase 0 := by simp [U, pair_rev x y, e]
    have h2 : y ∉ U.erase 0 := by simp [U, e]
    rw [if_neg (show ¬(x ≠ y ∧ pairing x y = 0) from fun h => e h.2),
      erase_eq_of_notMem h1, erase_eq_of_notMem h2, card_erase_of_mem h0]
    omega

private theorem parameters (hn : 1 < n) :
    HasParameters n (2 * (2 ^ (n - 1) - 1)) (2 ^ (n - 1)) (2 ^ (n - 1) - 1) := by
  let b := 2 ^ (n - 1) - 2
  have ht : 2 ^ (n - 1) = b + 2 := by
    have h : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold b
    omega
  have he : (2 ^ n) ^ 2 = 4 * (b + 2) ^ 2 := by
    have hp : 2 ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hp, ht]; ring
  have ha : a n = (b + 2 + 1) * (2 * (b + 2) + 1) := by
    rw [← ht]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [a_shift, show m + 2 - 1 = m + 1 by omega, pow_succ]
    ring
  rw [ht, show b + 2 - 1 = b + 1 by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [points, card_erase_of_mem (mem_univ _), card_univ, card_words, he]
    zify [show 1 ≤ 4 * (b + 2) ^ 2 by nlinarith]
    ring
  · intro x hx
    rw [neighbors, degree (mem_erase.mp hx).1, he]
    ring_nf
    omega
  · intro x hx y hy hne
    rw [common hx hy hne, he, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      Nat.add_sub_cancel]
    split <;> ring_nf <;> omega
  · rw [ha]; ring

private theorem closed_form (hn : 1 < n) :
    a n = (2 + 3 * 2 ^ n + 4 ^ n) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a_shift, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 (m + 2),
    pow_mul, pow_add]
  have e : 2 + 3 * (2 ^ m * 2 ^ 2) + (2 ^ m * 2 ^ 2) ^ 2 =
      ((2 * 2 ^ m + 1) * (2 ^ 2 * 2 ^ m + 1)) * 2 := by ring
  rw [e, Nat.mul_div_cancel _ (by decide)]

private theorem recurrence (hn : 4 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (a (m + 3 + 2) : ℤ) =
    7 * a (m + 2 + 2) - 14 * a (m + 1 + 2) + 8 * a (m + 2)
  simp only [a_shift, pow_add]
  push_cast
  ring

open PowerSeries in
private theorem generating :
    (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) *
        ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      3 * X ^ 2 * (5 - 20 * X + 16 * X ^ 2)) := by
  let F := PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0)
  change F * _ = _
  rw [show F * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
        F - C (7 : ℤ) * (F * X ^ 1) + C (14 : ℤ) * (F * X ^ 2) -
          C (8 : ℤ) * (F * X ^ 3) by norm_num; ring,
      show (3 * X ^ 2 * (5 - 20 * X + 16 * X ^ 2) : PowerSeries ℤ) =
        C (15 : ℤ) * X ^ 2 - C (60 : ℤ) * X ^ 3 + C (48 : ℤ) * X ^ 4 by
          norm_num; ring]
  ext k
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  by_cases hk : 4 < k
  · simp only [if_pos (show 2 ≤ k by omega), if_pos (show 1 ≤ k by omega),
      if_pos (show 3 ≤ k by omega), if_pos (show 2 ≤ k - 1 by omega),
      if_pos (show 2 ≤ k - 2 by omega), if_pos (show 2 ≤ k - 3 by omega),
      if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega)]
    rw [recurrence hk]
    ring
  · have h2 : a 2 = 15 := by rw [a_shift 0]; norm_num
    have h3 : a 3 = 45 := by rw [a_shift 1]; norm_num
    have h4 : a 4 = 153 := by rw [a_shift 2]; norm_num
    interval_cases k <;> norm_num [h2, h3, h4]

end OMA.S_oeis_a127069_c2
open OMA.S_oeis_a127069_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a127069_c2.main := by
  exact ⟨fun n hn => ⟨parameters hn, width_eq n, exact_count hn, line_count hn⟩, generating,
    fun _ hn => recurrence hn, fun _ hn => closed_form hn⟩
