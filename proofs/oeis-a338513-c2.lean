import OMAStatements.S_oeis_a338513_c2
import Mathlib

open OMA.S_oeis_a338513_c2

private theorem total_const_for (f : Nat → Nat) (c k : Nat)
    (h : ∀ j, j < k → f j = c) : total f k = k * c := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih (fun j hj => h j (by omega)), h k (by omega), Nat.succ_mul]

private theorem total_le_for (f : Nat → Nat) (h : ∀ j, f j ≤ 1)
    (k : Nat) : total f k ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have hk := h k
    simp only [total]
    omega

private theorem total_lt_for (f : Nat → Nat) (h : ∀ j, f j ≤ 1)
    (p : Nat) (hz : f p = 0) (k : Nat) (hp : p < k) : total f k < k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [total]
    by_cases he : p = k
    · subst p
      have hb := total_le_for f h k
      omega
    · have hb := ih (by omega)
      have hk := h k
      omega

private theorem bool_bound_for (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a338513_c2.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    by_cases hi : i = 0 <;> by_cases hz : j = 0 <;>
      simp [degrees, hi, hz] <;> omega
  · have ht : total (fun i => degrees n (i + 1)) (n - 1) =
        (n - 1) * (n - 1) :=
      total_const_for _ _ _ (fun j _ => by simp [degrees])
    simp only [sum, degrees, if_true] at *
    rw [ht, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod (n - 1) (n - 1) 2]
    have hr : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
    rcases hr with hr | hr <;> have hs : (n - 3) % 2 = (n - 1) % 2 := by omega
    all_goals rw [hs, hr] <;> decide
  · intro i hi hn'
    right
    have hidx : n - i - 1 ≠ 0 := by omega
    simp [degrees, hidx]
    omega
  · rintro ⟨A, hd, hs, hr⟩
    have ha : ∀ i, 0 < i → i < n → A i 0 = true := by
      intro i hi hin
      by_contra hfalse
      have hz : A i 0 = false := by
        cases h : A i 0 <;> simp_all
      have hp : i - 1 < n - 1 := by omega
      have hidx : i - 1 + 1 = i := by omega
      have ht := total_lt_for (fun j => (A i (j + 1)).toNat)
        (fun j => bool_bound_for _) (i - 1) (by simp [hidx, hd i hin]) (n - 1) hp
      have he := hr i hin
      simp [sum, hz, degrees, show i ≠ 0 by omega] at he
      omega
    have ht : total (fun j => (A 0 (j + 1)).toNat) (n - 1) = (n - 1) * 1 := by
      apply total_const_for
      intro j hj
      have hjn : j + 1 < n := by omega
      rw [hs 0 (j + 1) (by omega) hjn, ha (j + 1) (by omega) hjn]
      rfl
    have he := hr 0 (by omega)
    simp [sum, hd 0 (by omega), ht, degrees] at he
    omega
