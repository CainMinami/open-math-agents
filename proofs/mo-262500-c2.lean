import OMAStatements.S_mo_262500_c2

open Finset OMA.S_mo_262500_c2

private theorem digit {α : Type} [Fintype α] (e : α → ℕ) (k B : ℕ)
    (h : Fintype.card α < B) :
    (∑ x, B ^ e x) / B ^ k % B = (univ.filter fun x => e x = k).card := by
  have hp : 0 < B := by omega
  let l := fun x => if e x < k then B ^ e x else 0
  let u := fun x => if k < e x then B ^ (e x - (k + 1)) else 0
  have splitPow (x : α) : B ^ e x =
      l x + B ^ k * ((if e x = k then 1 else 0) + B * u x) := by
    rcases lt_trichotomy (e x) k with a | a | a
    · simp [l, u, a, a.ne, not_lt.mpr a.le]
    · simp [l, u, a]
    · simp only [l, u, if_neg (not_lt.mpr a.le), if_neg a.ne', if_pos a,
        zero_add, ← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le a]
  have small : (∑ x, l x) < B ^ k := by
    suffices hmul : (∑ x, l x) * B < B ^ k * B from Nat.lt_of_mul_lt_mul_right hmul
    calc
      (∑ x, l x) * B = ∑ x, l x * B := sum_mul _ _ _
      _ ≤ ∑ _x : α, B ^ k := by
        apply sum_le_sum
        intro x _
        unfold l
        split
        · rw [← pow_succ]
          exact Nat.pow_le_pow_right hp (by omega)
        · simp
      _ = Fintype.card α * B ^ k := by simp
      _ < B ^ k * B := by rw [mul_comm (B ^ k)]; exact Nat.mul_lt_mul_of_pos_right h (by positivity)
  have hc : (univ.filter fun x => e x = k).card < B :=
    lt_of_le_of_lt (card_filter_le _ _) (by simpa using h)
  simp_rw [splitPow]
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt small, zero_add,
    Nat.add_mul_mod_self_left, ← sum_filter, sum_const, smul_eq_mul, mul_one,
    Nat.mod_eq_of_lt hc]

theorem OMA.solution : type_of% @OMA.S_mo_262500_c2.main := by
  intro n q b B _ _ _ hb hB
  let w := fun i : Fin n => (i.val + 1) * (n^2 + 1) + (i.val + 1).choose 2
  have expand : packed n q B = ∑ f : Fin q → Fin n, B ^ (∑ j, w (f j)) := by
    have E := prod_univ_sum (fun _ : Fin q => (univ : Finset (Fin n)))
      (fun _ i => B ^ w i)
    simpa [packed, w, prod_pow_eq_pow_sum, Fintype.piFinset_univ] using E
  rw [expand, digit (fun f : Fin q → Fin n => ∑ j, w (f j)) _ B (by simpa using hB)]
  unfold X
  apply congrArg Finset.card
  apply filter_congr
  intro f _
  dsimp [w]
  conv_rhs => rw [sum_add_distrib, ← sum_mul]
  let s := ∑ j, ((f j).val + 1)
  let t := ∑ j, ((f j).val + 1).choose 2
  change s = n ∧ t = b ↔ s * (n^2 + 1) + t = n * (n^2 + 1) + b
  have ht : t ≤ s * n := by
    unfold s t
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    exact (Nat.choose_le_pow _ 2).trans (by
      rw [sq]
      exact Nat.mul_le_mul_left _ (f j).isLt)
  have hb' := hb.trans (Nat.choose_le_pow n 2)
  constructor
  · rintro ⟨rfl', rfl''⟩
    rw [rfl', rfl'']
  intro he
  rcases lt_trichotomy s n with a | a | a
  · have h := Nat.mul_le_mul_right (n^2 + 1) (show s + 1 ≤ n from a)
    rw [Nat.add_mul, one_mul] at h
    have hs : s * n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ a.le
    omega
  · rw [a] at he
    exact ⟨a, Nat.add_left_cancel he⟩
  · have h := Nat.mul_le_mul_right (n^2 + 1) (show n + 1 ≤ s from a)
    rw [Nat.add_mul, one_mul] at h
    omega
