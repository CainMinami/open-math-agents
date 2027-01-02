import OMAStatements.S_oeis_a366058
import Mathlib

namespace OMA.P_oeis_a366058

open OMA.S_oeis_a366058

def V {n : ℕ} (q : ℤ × ℤ × ℤ) (s : Fin n → Fin 6) : Prop :=
  ∀ k : ℕ, k < n → sqDist (q + pos s k) ≤ sqDist (q + pos s (k + 1))

lemma V_cons {n : ℕ} (q : ℤ × ℤ × ℤ) (d : Fin 6) (t : Fin n → Fin 6) :
    V q (Fin.cons d t : Fin (n + 1) → Fin 6) ↔ sqDist q ≤ sqDist (q + dir d) ∧ V (q + dir d) t := by
  rw [V, Nat.forall_lt_succ_left]
  simp [V, pos, List.ofFn_succ, add_assoc]

lemma card_and {α : Type} (A : Prop) [Decidable A] (R : α → Prop) :
    Nat.card {t // A ∧ R t} = if A then Nat.card {t // R t} else 0 := by
  split_ifs <;> simp [*]

def zc (t : ℤ) : ℤ := if t = 0 then 1 else 0

def f (n : ℕ) (a b c : ℤ) : ℤ :=
  (a + 1) * (b + 1) * (c + 1) * 3 ^ n -
    (a * (b + 1) * (c + 1) + (a + 1) * b * (c + 1) + (a + 1) * (b + 1) * c) * 2 ^ n +
    (a * b * (c + 1) + a * (b + 1) * c + (a + 1) * b * c) - a * b * c * 0 ^ n

lemma pair (g : ℤ → ℤ) (t : ℤ) :
    ((if 0 ≤ t then g (zc (t + 1)) else 0) + if t ≤ 0 then g (zc (t + -1)) else 0) =
      (1 + zc t) * g 0 := by
  unfold zc
  split_ifs <;> omega

lemma count (n : ℕ) : ∀ q : ℤ × ℤ × ℤ,
    (Nat.card {s : Fin n → Fin 6 // V q s} : ℤ) = f n (zc q.1) (zc q.2.1) (zc q.2.2) := by
  induction n with
  | zero =>
    intro q
    simp [V, f]
    ring
  | succ n ih =>
    rintro ⟨x, y, w⟩
    have c (t : ℤ) : (t ^ 2 ≤ (t + 1) ^ 2 ↔ 0 ≤ t) ∧ (t ^ 2 ≤ (t + -1) ^ 2 ↔ t ≤ 0) := by grind
    rw [Nat.card_congr ((Fin.consEquiv _).subtypeEquivOfSubtype.symm.trans
      (Equiv.subtypeProdEquivSigmaSubtype fun d t => V (x, y, w) (Fin.cons d t))), Nat.card_sigma]
    simp [V_cons, card_and, Fin.sum_univ_six, dir, sqDist, c, ih]
    linear_combination (norm := (simp [f, pow_succ]; ring))
      pair (f n · (zc y) (zc w)) x + pair (f n (zc x) · (zc w)) y + pair (f n (zc x) (zc y)) w

lemma sqDist_ne (p : ℤ × ℤ × ℤ) (d : Fin 6) : sqDist p ≠ sqDist (p + dir d) := by
  fin_cases d <;> simp [dir, sqDist] <;> ring_nf <;> omega

lemma isWalk_iff {n : ℕ} (s : Fin n → Fin 6) : IsWalk s ↔ V 0 s := by
  simp only [IsWalk, V, zero_add, and_iff_right_iff_imp]
  intro h i j hi hj e
  refine StrictMonoOn.injOn (f := fun k => sqDist (pos s k)) (strictMonoOn_of_lt_succ
    Set.ordConnected_Iic fun k _ _ (hk : k < n) => (h k hk).lt_of_ne ?_) hi hj (congrArg sqDist e)
  rw [show pos s (k + 1) = pos s k + dir (s ⟨k, hk⟩) by simp [pos, List.take_add_one, hk]]
  exact sqDist_ne _ _

end OMA.P_oeis_a366058

open OMA.S_oeis_a366058 OMA.P_oeis_a366058 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366058.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight isWalk_iff), count]
  simp [f, zc, pow_succ]
  ring
