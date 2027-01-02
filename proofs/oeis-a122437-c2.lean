import OMAStatements.S_oeis_a122437_c2
import Mathlib

namespace Drop
open OMA.S_oeis_a122437_c2

lemma up (u : ℕ) : ∀ c m : ℕ, m + 1 = 2 ^ u * c →
    collatz^[2 * u] m + 1 = 3 ^ u * c ∧ ∀ j ≤ 2 * u, m ≤ collatz^[j] m := by
  induction u with
  | zero =>
    intro c m h
    refine ⟨by simpa using h, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; rfl
  | succ u ih =>
    intro c m h
    have h0 : m + 1 = 2 * (2 ^ u * c) := by rw [h, pow_succ]; ring
    have h1 : collatz m = 3 * m + 1 := by unfold collatz; rw [if_neg (by omega)]
    have h2 : collatz (collatz m) = (3 * m + 1) / 2 := by
      rw [h1]; unfold collatz; rw [if_pos (by omega)]
    have h3 : (3 * m + 1) / 2 + 1 = 2 ^ u * (3 * c) := by
      rw [show 2 ^ u * (3 * c) = 3 * (2 ^ u * c) by ring]; omega
    obtain ⟨h4, h5⟩ := ih (3 * c) _ h3
    have h6 : ∀ j, collatz^[j + 2] m = collatz^[j] ((3 * m + 1) / 2) := by
      intro j; rw [Function.iterate_add_apply]; congr 1
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show 2 * (u + 1) = 2 * u + 2 by ring, h6, h4, pow_succ]; ring
    · match j with
      | 0 => exact le_refl _
      | 1 => show m ≤ collatz m; omega
      | j + 2 =>
        rw [h6]
        have := h5 j (by omega)
        omega

lemma down (y : ℕ) (j : ℕ) : ∀ i : ℕ, collatz^[j] (2 ^ (i + j) * y) = 2 ^ i * y := by
  induction j with
  | zero => intro i; rfl
  | succ j ih =>
    intro i
    rw [Function.iterate_succ_apply]
    have e : 2 ^ (i + (j + 1)) * y = 2 * (2 ^ (i + j) * y) := by rw [← add_assoc, pow_succ]; ring
    have : collatz (2 ^ (i + (j + 1)) * y) = 2 ^ (i + j) * y := by
      rw [e]; unfold collatz; rw [if_pos (by omega)]; omega
    rw [this, ih]

lemma key (u e q y m : ℕ) (he : 1 ≤ e) (h1 : 2 ^ (e - 1 + u) ≤ 3 ^ u) (h2 : 3 ^ u < 2 ^ (e + u))
    (hq : 2 ^ e ≤ q) (hm : m + 1 = 2 ^ u * q) (hy : 2 ^ e * y + 1 = 3 ^ u * q) :
    IsDroppingTime m (e + 2 * u) := by
  obtain ⟨a1, a2⟩ := up u q m hm
  have a3 : collatz^[2 * u] m = 2 ^ e * y := by omega
  have pe : 0 < 2 ^ e := by positivity
  constructor
  · show collatz^[e + 2 * u] m < m
    rw [Function.iterate_add_apply, a3]
    have := down y e 0
    rw [zero_add] at this
    rw [this, pow_zero, one_mul]
    have b1 : (3 ^ u + 1) * q ≤ 2 ^ (e + u) * q := Nat.mul_le_mul_right _ h2
    have b2 : 2 ^ (e + u) * q = 2 ^ e * (m + 1) := by rw [hm, pow_add]; ring
    refine lt_of_mul_lt_mul_left (a := 2 ^ e) ?_ (by omega)
    nlinarith
  · intro j hj
    by_contra hc
    have hj' : collatz^[j] m < m := hj
    by_cases hj2 : j ≤ 2 * u
    · have := a2 j hj2; omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 * u := ⟨j - 2 * u, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, e = (k + 1) + i := ⟨e - i - 1, by omega⟩
      rw [Function.iterate_add_apply, a3, down y i (k + 1)] at hj'
      have c1 : 2 * y ≤ 2 ^ (k + 1) * y := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        nlinarith
      have c2 : 2 ^ (k + i + u) * q ≤ 3 ^ u * q := by
        refine Nat.mul_le_mul_right _ ?_
        rwa [show k + 1 + i - 1 + u = k + i + u by omega] at h1
      have c3 : 2 ^ (k + i + u) * q = 2 ^ (k + i) * (m + 1) := by rw [hm, pow_add]; ring
      have c4 : 2 ^ (k + 1 + i) * y = 2 ^ (k + i) * (2 * y) := by
        rw [show k + 1 + i = (k + i) + 1 by ring, pow_succ]; ring
      have c5 : 1 ≤ 2 ^ (k + i) := Nat.one_le_two_pow
      have c6 : 2 ^ (k + i) * (2 * y + 2) ≤ 2 ^ (k + i) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [c4] at hy
      rw [mul_add] at c6
      omega

lemma third (n : ℕ) (hn : 2 ≤ n) : {m : ℕ | Odd m ∧ IsDroppingTime m (a n)}.Infinite := by
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
  have hu : 1 ≤ u := by omega
  have l1 : 2 ^ Nat.log 2 (3 ^ u) ≤ 3 ^ u := Nat.pow_log_le_self 2 (by positivity)
  have l2 : 3 ^ u < 2 ^ (Nat.log 2 (3 ^ u) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have l3 : u ≤ Nat.log 2 (3 ^ u) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by positivity)).2 (Nat.pow_le_pow_left (by norm_num) u)
  obtain ⟨e, he⟩ : ∃ e, Nat.log 2 (3 ^ u) + 1 = e + u := ⟨Nat.log 2 (3 ^ u) + 1 - u, by omega⟩
  have he1 : 1 ≤ e := by omega
  have hA : a (u + 1) = e + 2 * u := by
    show Nat.log 2 (3 ^ (u + 1 - 1)) + (u + 1) = _
    rw [Nat.add_sub_cancel]; omega
  rw [hA]
  have cop : Nat.Coprime (3 ^ u) (2 ^ e) := Nat.Coprime.pow _ _ (by norm_num)
  have h2e : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
  obtain ⟨q0, _, hq0⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop h2e
  have hu2 : 0 < 2 ^ u := by positivity
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 2 ^ u * (q0 + 2 ^ e * (t + 1)) - 1) ?_ ?_
  · intro x y h
    have p1 : ∀ t, 0 < 2 ^ u * (q0 + 2 ^ e * (t + 1)) := fun t => by positivity
    have := p1 x
    have := p1 y
    have h' : 2 ^ u * (q0 + 2 ^ e * (x + 1)) = 2 ^ u * (q0 + 2 ^ e * (y + 1)) := by
      simp only at h; omega
    have h3 := Nat.eq_of_mul_eq_mul_left hu2 h'
    have h4 : 2 ^ e * (x + 1) = 2 ^ e * (y + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega) h4
    omega
  · intro t
    have p1 : 0 < 2 ^ u * (q0 + 2 ^ e * (t + 1)) := by positivity
    have hm : 2 ^ u * (q0 + 2 ^ e * (t + 1)) - 1 + 1 = 2 ^ u * (q0 + 2 ^ e * (t + 1)) := by omega
    refine ⟨?_, ?_⟩
    · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      have : 2 ^ (v + 1) * (q0 + 2 ^ e * (t + 1)) = 2 * (2 ^ v * (q0 + 2 ^ e * (t + 1))) := by
        rw [pow_succ]; ring
      show Odd (2 ^ (v + 1) * (q0 + 2 ^ e * (t + 1)) - 1)
      rw [Nat.odd_iff]
      omega
    · have hdm := Nat.div_add_mod (3 ^ u * q0) (2 ^ e)
      rw [hq0] at hdm
      refine key u e (q0 + 2 ^ e * (t + 1)) (3 ^ u * q0 / 2 ^ e + 3 ^ u * (t + 1)) _ he1 ?_ ?_ ?_ hm ?_
      · rwa [show e - 1 + u = Nat.log 2 (3 ^ u) by omega]
      · rwa [← he]
      · nlinarith
      · generalize 3 ^ u * q0 / 2 ^ e = A at hdm ⊢
        linear_combination hdm

lemma second (m : ℕ) (hm : 2 ≤ m) (h : Even m) : IsDroppingTime m (a 1) := by
  have h1 : a 1 = 1 := by simp [a]
  rw [h1]
  have h2 := Nat.even_iff.1 h
  constructor
  · show collatz m < m
    unfold collatz; rw [if_pos h2]; omega
  · intro j hj
    by_contra hc
    have : j = 0 := by omega
    subst this
    exact absurd hj (lt_irrefl m)

lemma bits (n : ℕ) (hn : 1 ≤ n) : a n = (Nat.digits 2 (6 ^ (n - 1))).length := by
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
  rw [Nat.length_digits 2 _ (by norm_num) (by positivity)]
  unfold a
  rw [Nat.add_sub_cancel]
  have : Nat.log 2 (6 ^ u) = Nat.log 2 (3 ^ u) + u := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
    have l1 : 2 ^ Nat.log 2 (3 ^ u) ≤ 3 ^ u := Nat.pow_log_le_self 2 (by positivity)
    have l2 : 3 ^ u < 2 ^ (Nat.log 2 (3 ^ u) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · rw [pow_add]; exact Nat.mul_le_mul_right _ l1
    · rw [show Nat.log 2 (3 ^ u) + u + 1 = (Nat.log 2 (3 ^ u) + 1) + u by ring, pow_add _ _ u]
      exact Nat.mul_lt_mul_of_pos_right l2 (by positivity)
  omega

end Drop

theorem OMA.solution : type_of% @OMA.S_oeis_a122437_c2.main :=
  ⟨⟨by decide +kernel, Drop.bits⟩, Drop.second, Drop.third⟩
