import OMAStatements.S_oeis_a334413
import Mathlib

/-!
Proof of the two claims of A334413. Write A(m) = A101803(m). By irrationality of the golden ratio,
m(phi-1) is always at distance < 1/2 from A(m), so a(m) is 0 or 1. With p = 3m + 2A(m), the length
of the image under mu of the first m letters of a, one gets A(p+j) = 2m + A(m) + c for the small j
and c = ceil(j/2) of the block of a(m). So mu maps the prefix of length m of a onto the prefix of
length p. Since 101 and 10101 are palindromes, mu commutes with reversal, so mu(S n) = S (n+3);
with the first three letters of a this makes every S n a prefix of a, and the iterates of mu from 1
are the words S (3k).
-/

namespace OMA.P_oeis_a334413

open OMA.S_oeis_a334413 Real goldenRatio

theorem spec (n : ℕ) : |n * (φ - 1) - A101803 n| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := round_eq_iff.1 (rfl : A101803 n = _)
  refine abs_lt.2 ⟨lt_of_le_of_ne (by linarith) fun h => ?_, by linarith⟩
  rcases n with _ | n
  · norm_num [A101803] at h
  · exact (goldenRatio_irrational.natCast_mul n.succ_ne_zero).ne_rat (n + 1 + A101803 (n + 1) - 1 / 2)
      (by push_cast at h ⊢; linarith)

theorem a01 (m : ℕ) : a m = 0 ∨ a m = 1 := by
  have e := abs_lt.1 (spec m)
  have e' := abs_lt.1 (spec (m + 1))
  suffices -1 < a m ∧ a m < 2 by omega
  unfold a; rify; push_cast at *
  constructor <;> linarith [one_lt_goldenRatio, goldenRatio_lt_two]

theorem block (m p j : ℕ) (c : ℤ) (hp : (p : ℤ) = 3 * m + 2 * A101803 m)
    (h : c ≤ j ∧ 2 * c ≤ j + 1 ∧ j ≤ 2 * c ∧ j ≤ 1 + a m + c) :
    A101803 (p + j) = 2 * m + A101803 m + c := by
  apply round_eq_iff.2
  have e := abs_lt.1 (spec m)
  have e' := abs_lt.1 (spec (m + 1))
  have : 0 < 2 * φ - 3 := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
  unfold a at h
  rify at h hp
  push_cast at *
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hp]
  refine ⟨?_, ?_⟩ <;> nlinarith [goldenRatio_sq, goldenRatio_lt_two]

theorem letter (m p j : ℕ) (hp : (p : ℤ) = 3 * m + 2 * A101803 m) (hj : j ≤ 2 + 2 * a m) :
    a (p + j) = 1 - j % 2 := by
  unfold a
  rw [add_assoc, block m p j ((j + 1) / 2) hp (by omega), block m p (j + 1) ((j + 2) / 2) hp (by omega)]
  omega

noncomputable def pre (n : ℕ) : List ℤ := (List.range n).map a

theorem pre_mu (m : ℕ) : ∃ p : ℕ, (p : ℤ) = 3 * m + 2 * A101803 m ∧ (pre m).flatMap mu = pre p := by
  induction m with
  | zero => exact ⟨0, by simp [A101803], rfl⟩
  | succ m ih =>
    obtain ⟨p, hp, h⟩ := ih
    have c := a01 m
    refine ⟨p + (3 + 2 * a m).toNat, by unfold a at c ⊢; omega, ?_⟩
    have e : mu (a m) = (List.range (3 + 2 * a m).toNat).map fun j => a (p + j) := by
      rw [List.map_congr_left fun j hj => letter m p j hp (by simp at hj; omega)]
      rcases c with c | c <;> rw [c] <;> rfl
    simp only [pre] at h ⊢
    rw [List.range_succ, List.map_append, List.flatMap_append, h, List.range_add, List.map_append]
    simp [e]

theorem mu_S : ∀ n, (S n).flatMap mu = S (n + 3)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h : List.reverse ∘ mu = mu := by funext c; by_cases c = 0 <;> simp [mu, *]
    rw [S, List.flatMap_append, List.flatMap_reverse, h, mu_S (n + 1), mu_S n]; rfl

theorem pre_low (k : ℕ) (hk : k ≤ 3) : pre k = (List.range k).map fun j : ℕ => 1 - (j : ℤ) % 2 :=
  List.map_congr_left fun j hj => by
    simpa using letter 0 0 j (by simp [A101803]) (by have := a01 0; simp at hj; omega)

theorem S_pre : ∀ n, ∃ p, S n = pre p
  | 0 => ⟨1, (pre_low 1 (by omega)).symm⟩
  | 1 => ⟨2, (pre_low 2 (by omega)).symm⟩
  | 2 => ⟨3, (pre_low 3 le_rfl).symm⟩
  | n + 3 => by
    obtain ⟨p, hp⟩ := S_pre n
    obtain ⟨q, -, hq⟩ := pre_mu p
    exact ⟨q, by rw [← mu_S, hp, hq]⟩

theorem S_len : ∀ n, n + 1 ≤ (S n).length
  | 0 | 1 => le_rfl
  | n + 2 => by
    have := S_len n
    have := S_len (n + 1)
    simp [S]; omega

theorem iter_S : ∀ k, iter k = S (3 * k)
  | 0 => rfl
  | k + 1 => by rw [iter, iter_S k, mu_S, Nat.mul_succ]

theorem S_get (n i : ℕ) (h : i < n + 1) : (S n)[i]? = some (a i) := by
  obtain ⟨p, hp⟩ := S_pre n
  have := S_len n
  rw [List.getElem?_eq_getElem (by omega)]
  simp [hp, pre]

end OMA.P_oeis_a334413

theorem OMA.solution : type_of% @OMA.S_oeis_a334413.main := by
  refine ⟨fun i => ⟨i, fun n hn => OMA.P_oeis_a334413.S_get n i (by omega)⟩,
    fun i => ⟨i, fun k hk => ?_⟩⟩
  rw [OMA.P_oeis_a334413.iter_S]
  exact OMA.P_oeis_a334413.S_get _ i (by omega)
