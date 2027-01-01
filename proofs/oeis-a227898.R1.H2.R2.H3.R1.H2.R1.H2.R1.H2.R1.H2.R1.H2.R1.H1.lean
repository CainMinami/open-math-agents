import OMAReductions.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds.
   Each representation can be chosen with b at most 348. -/

private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (p % (d + 2) != 0) && trial p d

private theorem trial_sound {p k : ℕ} (h : trial p k = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ¬ d ∣ p := by
  induction k with
  | zero => intro d lo hi; omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne] at h
    intro d lo hi
    by_cases e : d = k + 2
    · subst d
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    exact ih h.2 d lo (by omega)

private def passed (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial p (p.sqrt - 1)

private theorem certified {p : ℕ} (h : passed p = true) : p.Prime := by
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d lo hi
  exact trial_sound h.2 d lo (by omega)

private def threePrimes : List (ℕ × ℕ) :=
  [(1175, 27), (1175, 28), (985, 219), (1175, 30), (1175, 31), (1205, 2),
   (1153, 55), (1175, 34), (1175, 35), (1175, 36), (1205, 7), (1205, 8),
   (1205, 9), (1205, 10), (1153, 63), (1067, 150), (1175, 43), (1153, 66),
   (1135, 85), (1177, 44), (1205, 17), (1175, 48), (1153, 71), (1177, 48),
   (1223, 3), (1205, 22), (1223, 5), (1223, 6), (1223, 7), (1223, 8),
   (1205, 27), (885, 348), (1223, 11), (1223, 12), (1223, 13), (1223, 14),
   (1223, 15), (1175, 64), (1223, 17), (1175, 66), (1223, 19), (1223, 20),
   (1223, 21), (1223, 22), (1223, 23), (1177, 70), (1223, 25), (1223, 26),
   (1223, 27), (1153, 98), (1175, 77), (1153, 100), (1223, 31), (1253, 2),
   (1253, 3), (1253, 4), (1253, 5), (1223, 36), (1223, 37), (1205, 56),
   (1253, 9), (1253, 10), (1175, 89), (1175, 90), (1223, 43), (1223, 44),
   (1223, 45), (1253, 16), (1175, 95), (1265, 6), (1265, 7), (1265, 8),
   (1253, 21), (1223, 52), (1265, 11), (1153, 124), (1253, 25), (1253, 26),
   (1265, 15), (1205, 76), (1265, 17), (1223, 60), (1265, 19), (1265, 20),
   (1265, 21), (1265, 22), (1265, 23), (1175, 114), (1265, 25), (1253, 38),
   (1223, 69), (1265, 28), (1253, 41), (1265, 30), (1265, 31), (1265, 32),
   (1265, 33), (1265, 34), (987, 313), (1265, 36), (1265, 37), (1223, 80),
   (1303, 1), (1223, 82), (1305, 1), (1223, 84), (1305, 3), (1305, 4),
   (1307, 3), (1307, 4), (1265, 47), (1305, 8), (1305, 9), (1307, 8),
   (1307, 9), (1303, 14), (1305, 13), (1303, 16), (1307, 13), (1305, 16),
   (1305, 17), (1223, 100), (1223, 101), (1305, 20), (1307, 19), (1307, 20),
   (1305, 23), (1305, 24), (1307, 23), (1305, 26), (1307, 25), (1305, 28),
   (1333, 1), (1305, 30), (1335, 1), (1335, 2), (1333, 5), (1305, 34),
   (1333, 7), (1335, 6), (1337, 5), (1333, 10), (1303, 41), (1335, 10),
   (1307, 39), (1337, 10), (1303, 45), (1335, 14), (1337, 13), (1335, 16)]

private def represents (n : ℕ) (v : ℕ × ℕ) : Prop :=
  let a := v.1
  let b := v.2
  a + b = n ∧ 0 < b ∧ b ≤ 348 ∧ passed (3 * a + 2) = true ∧
    passed (3 * a + 8) = true ∧ passed (3 * n + 2 + 9 * b ^ 2) = true

private instance (n : ℕ) (v : ℕ × ℕ) : Decidable (represents n v) := by
  rcases v with ⟨a, b⟩
  unfold represents
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    represents (1202 + i.val) (threePrimes.getD i.val (0,0)) := by
  decide +kernel

private theorem project (n : ℕ) (v : ℕ × ℕ) (h : represents n v) :
    ∃ a b : ℕ, a + b = n ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * n + 2 + 9 * b ^ 2).Prime := by
  rcases v with ⟨a, b⟩
  obtain ⟨e, hb, _, h1, h2, h3⟩ := h
  exact ⟨a, b, e, hb, certified h1, certified h2, certified h3⟩

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  let i : Fin 150 := ⟨(n - 1202), by omega⟩
  have e : 1202 + i.val = n := by dsimp [i]; omega
  rw [← e]
  exact project (1202 + i.val) (threePrimes.getD i.val (0,0)) (table i)
