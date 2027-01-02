import OMAStatements.S_mo_468341_c2
import Mathlib

open OMA.S_mo_468341_c2

namespace OMA.P_mo_468341_c2

private lemma h2_eq_sq_add_e2 {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    h2 x = (∑ i : Fin n, x i ^ 2) + e2 x := by
  unfold h2 e2
  have hdiag : (∑ i : Fin n, x i ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then x i * x j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, le_of_lt hlt, ne_of_lt hlt]
  · simp
  · simp [not_le.mpr hgt, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]

private lemma e2Prod_eq {R : Type*} [CommRing R] (n m : ℕ) (x : Fin n → R) (y : Fin m → R) :
    e2Prod x y = h2 x * e2 y + e2 x * h2 y := by
  rw [h2_eq_sq_add_e2 x, h2_eq_sq_add_e2 y]
  unfold e2Prod
  have hsplit :
      (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
        if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) =
      (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
        if p.1 = q.1 ∧ p.2 < q.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) +
      (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
        if p.1 < q.1 ∧ p.2 = q.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) +
      (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
        if p.1 < q.1 ∧ p.2 < q.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) +
      (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
        if p.1 < q.1 ∧ q.2 < p.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1 <;>
      rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2 <;>
      simp [h1, h2, ne_of_lt, ne_of_gt, not_lt_of_gt]
  rw [hsplit]
  have s1 : (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
      if p.1 = q.1 ∧ p.2 < q.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) =
      (∑ i : Fin n, x i ^ 2) * e2 y := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ j : Fin m,
        (∑ i' : Fin n, ∑ j' : Fin m,
          if i = i' ∧ j < j' then (x i * y j) * (x i' * y j') else 0) =
        x i ^ 2 * ∑ j' : Fin m, if j < j' then y j * y j' else 0 := by
      intro j
      rw [Finset.sum_eq_single i]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases hjj : j < j' <;> simp [hjj] <;> ring
      · intro i' _ hi'; simp [hi'.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner, ← Finset.mul_sum]
    rfl
  have s2 : (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
      if p.1 < q.1 ∧ p.2 = q.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) =
      e2 x * (∑ j : Fin m, y j ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs with hlt
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [hlt]; ring
      · intro j' _ hj'; simp [hj'.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp [hlt]
  have s3 : (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
      if p.1 < q.1 ∧ p.2 < q.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) =
      e2 x * e2 y := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [e2, e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs with hlt
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases hjj : j < j' <;> simp [hlt, hjj] <;> ring
    · simp [hlt]
  have s4 : (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
      if p.1 < q.1 ∧ q.2 < p.2 then (x p.1 * y p.2) * (x q.1 * y q.2) else 0) =
      e2 x * e2 y := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [e2, e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs with hlt
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjj : j' < j <;> simp [hlt, hjj] <;> ring
    · simp [hlt]
  rw [s1, s2, s3, s4]
  ring

private lemma choose_two_mul (n m : ℕ) :
    (n * m).choose 2 = (n + 1).choose 2 * m.choose 2 + n.choose 2 * (m + 1).choose 2 := by
  have h1 : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := by
    intro k
    rw [Nat.choose_two_right]
    have heven : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r - 1), by ring⟩
      · exact ⟨(2 * r + 1) * r, by simp only [Nat.add_sub_cancel]; ring⟩
    omega
  have h2 : 4 * (n * m).choose 2 =
      4 * ((n + 1).choose 2 * m.choose 2 + n.choose 2 * (m + 1).choose 2) := by
    have a := h1 (n * m)
    have b := h1 (n + 1)
    have c := h1 m
    have d := h1 n
    have e := h1 (m + 1)
    cases n with
    | zero => simp
    | succ n' =>
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel] at b c d e
        have ha : 2 * ((n' + 1) * (m' + 1)).choose 2 =
            (n' + 1) * (m' + 1) * ((n' + 1) * (m' + 1) - 1) := a
        have hsub : (n' + 1) * (m' + 1) - 1 = n' * m' + n' + m' := by
          rw [show (n' + 1) * (m' + 1) = n' * m' + n' + m' + 1 by ring, Nat.add_sub_cancel]
        rw [hsub] at ha
        nlinarith
  omega

end OMA.P_mo_468341_c2

open OMA.P_mo_468341_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_468341_c2.main :=
  ⟨fun _ _ n m x y => e2Prod_eq n m x y, choose_two_mul⟩
