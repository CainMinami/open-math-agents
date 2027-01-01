import OMAStatements.S_oeis_a183690_c2
import Mathlib

-- The former edition's proof of its theorem (from the site), copied with credit; only the
-- namespace opening and the name of its final theorem are adapted.
open OMA.S_oeis_a183690_c2 PowerSeries

namespace P183690

private def c (h : ℕ) (r : Row) : ℤ := ((extensions h r).length : ℤ)

private lemma lsum (l : List Row) (f g k : Row → ℤ) (hl : ∀ s ∈ l, f s = 5 * g s + 8 * k s) :
    (l.map f).sum = 5 * (l.map g).sum + 8 * (l.map k).sum := by
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.map_cons, List.sum_cons]; rw [hl s (by simp), ih (fun x hx => hl x (by simp [hx]))]; ring

private lemma base : ∀ r : Row, c 3 r = 5 * c 2 r + 8 * c 1 r := by decide +kernel

private lemma arec (h : ℕ) : (a (h + 3) : ℤ) = 5 * a (h + 2) + 8 * a (h + 1) := by
  have cs (k : ℕ) (r : Row) : c (k + 1) r = ((neighbors r).map (c k)).sum := by
    simp only [c, extensions, List.length_flatMap, List.length_map]; push_cast [Nat.cast_list_sum]; simp [List.map_map, Function.comp_def]; rfl
  have a_eq (k : ℕ) : (a k : ℤ) = (rows.map (c k)).sum := by
    simp only [a, c, List.length_flatMap, List.length_map]; push_cast [Nat.cast_list_sum]; simp [List.map_map, Function.comp_def]; rfl
  have rec_all : ∀ k r, c (k + 3) r = 5 * c (k + 2) r + 8 * c (k + 1) r := fun k => by
    induction k with
    | zero => exact base
    | succ k ih => intro r; rw [show k + 1 + 3 = (k + 3) + 1 by omega, show k + 1 + 2 = (k + 2) + 1 by omega,
        show k + 1 + 1 = (k + 1) + 1 by omega, cs, cs, cs]; exact lsum _ _ _ _ fun s _ => ih s
  rw [a_eq, a_eq, a_eq]; exact lsum _ _ _ _ fun s _ => rec_all h s

end P183690

theorem P183690.parent_thm :
    series * (1 - 5 * PowerSeries.X - 8 * PowerSeries.X ^ 2) =
      2 * PowerSeries.X * (25 + 32 * PowerSeries.X) ∧
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) =
        ((5 - Real.sqrt 57) ^ n * (-15 + 2 * Real.sqrt 57) +
          (5 + Real.sqrt 57) ^ n * (15 + 2 * Real.sqrt 57)) /
          (2 ^ (n - 1) * Real.sqrt 57) := by
  have v1 : (a 1 : ℤ) = 50 := by decide +kernel
  have v2 : (a 2 : ℤ) = 314 := by decide +kernel
  constructor
  · rw [show series * (1 - 5 * X - 8 * X ^ 2 : ℚ⟦X⟧) = series - C 5 * (series * X ^ 1) - C 8 * (series * X ^ 2) by simp only [map_ofNat]; ring,
      show (2 * X * (25 + 32 * X) : ℚ⟦X⟧) = C 50 * X ^ 1 + C 64 * X ^ 2 by simp only [map_ofNat]; ring]
    ext n; simp only [series, map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C_mul_X_pow, coeff_C]
    rcases Nat.lt_or_ge n 3 with hn | hn
    · have v1' : (a 1 : ℚ) = 50 := by exact_mod_cast v1
      have v2' : (a 2 : ℚ) = 314 := by exact_mod_cast v2
      interval_cases n <;> simp [v1', v2'] <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h' : (a (m + 3) : ℚ) = 5 * a (m + 2) + 8 * a (m + 1) := by exact_mod_cast P183690.arec m
      simp (disch := omega) only [if_pos, if_neg, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]; linarith
  · set s := Real.sqrt 57
    have hs : s ^ 2 = 57 := Real.sq_sqrt (by norm_num)
    have hs0 : s ≠ 0 := by positivity
    set g : ℕ → ℝ := fun n => (5 - s) ^ n * (-15 + 2 * s) + (5 + s) ^ n * (15 + 2 * s) with hg
    have grec (m : ℕ) : g (m + 3) = 10 * g (m + 2) + 32 * g (m + 1) := by
      simp only [hg, pow_succ]
      linear_combination ((5 - s) ^ m * (5 - s) * (-15 + 2 * s) + (5 + s) ^ m * (5 + s) * (15 + 2 * s)) * hs
    intro n hn
    change (a n : ℝ) = g n / (2 ^ (n - 1) * s)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h3
      · rw [show (a 1 : ℝ) = 50 by exact_mod_cast v1]; simp only [hg]; field_simp; ring
      · rw [show (a 2 : ℝ) = 314 by exact_mod_cast v2]; simp only [hg]; field_simp; linear_combination (-4 * s) * hs
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
        have h' : (a (m + 3) : ℝ) = 5 * a (m + 2) + 8 * a (m + 1) := by exact_mod_cast P183690.arec m
        rw [h', ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega), grec m,
          show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
        field_simp; ring

/-! Own part (@pankajarm): the arrays of the entry are counted by the former edition's program.
Removing the first row of an array leaves an array whose first row has nonzero determinant with
the removed one, so the arrays with a given first row satisfy the recursion of `extensions`. -/

namespace OMA.P183690

open OMA.S_oeis_a183690_c2 Finset
open scoped Classical

abbrev R := Fin 2 → Fin 3

/-- A row as a pair. -/
def p (s : R) : Row := (s 0, s 1)

theorem p_inj : Function.Injective p := by
  intro s t h
  simp only [p, Prod.mk.injEq] at h
  funext j
  fin_cases j
  · exact h.1
  · exact h.2

/-- Nonzero determinant of the rows `r` (above) and `s` (below). -/
def Good (r s : R) : Prop := ((r 0 : Nat) : ℤ) * (s 1 : Nat) - ((r 1 : Nat) : ℤ) * (s 0 : Nat) ≠ 0

theorem mem_rows (q : Row) : q ∈ rows := by
  revert q; decide

theorem rows_nodup : rows.Nodup := by decide

theorem good_iff (r s : R) : Good r s ↔ p s ∈ neighbors (p r) := by
  unfold Good neighbors
  simp only [List.mem_filter, mem_rows, true_and, p, bne_iff_ne, ne_eq, sub_eq_zero]
  constructor
  · intro h h'
    apply h
    exact_mod_cast h'
  · intro h h'
    apply h
    exact_mod_cast h'

theorem rows_image : rows.toFinset = (univ : Finset R).image p := by
  ext q
  simp only [List.mem_toFinset, mem_rows, mem_image, mem_univ, true_and, true_iff]
  exact ⟨![q.1, q.2], by simp [p]⟩

theorem nbr_image (r : R) : (neighbors (p r)).toFinset = (univ.filter (Good r)).image p := by
  ext q
  simp only [List.mem_toFinset, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hq
    refine ⟨![q.1, q.2], ?_, by simp [p]⟩
    rw [good_iff]
    simpa [p] using hq
  · rintro ⟨s, hs, rfl⟩
    exact (good_iff r s).mp hs

theorem nonsingular_cons {n : ℕ} (r : R) (A : Fin (n + 1) → R) :
    Nonsingular (Fin.cons r A : Fin (n + 2) → R) ↔ Good r (A 0) ∧ Nonsingular A := by
  constructor
  · intro h
    refine ⟨?_, fun i i' hi => ?_⟩
    · have := h 0 1 rfl
      exact this
    · have := h i.succ i'.succ (by simp [hi])
      simpa using this
  · rintro ⟨h0, hA⟩ i i' hi
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => simp at hi
      | succ k =>
        have hk : k = 0 := by ext; simpa using hi
        subst hk
        simpa [Good] using h0
    | succ k =>
      induction i' using Fin.cases with
      | zero => simp at hi
      | succ k' =>
        simpa using hA k k' (by simpa using hi)

/-- Arrays of height `n + 1` with first row `r`. -/
noncomputable def N (n : ℕ) (r : R) : ℕ :=
  (univ.filter fun A : Fin (n + 1) → R => Nonsingular A ∧ A 0 = r).card

theorem N_zero (r : R) : N 0 r = 1 := by
  unfold N
  rw [Finset.card_eq_one]
  refine ⟨fun _ => r, ?_⟩
  ext A
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨-, hA⟩
    funext i
    rw [Fin.fin_one_eq_zero i, hA]
  · rintro rfl
    refine ⟨fun i i' hi => ?_, rfl⟩
    have := i'.isLt
    omega

theorem N_succ (n : ℕ) (r : R) : N (n + 1) r = ∑ s ∈ univ.filter (Good r), N n s := by
  have h1 : (univ.filter fun A : Fin (n + 2) → R => Nonsingular A ∧ A 0 = r) =
      (univ.filter fun A : Fin (n + 1) → R => Good r (A 0) ∧ Nonsingular A).map
        ⟨fun A => Fin.cons r A, fun A B h => by simpa using congrArg Fin.tail h⟩ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hB, rfl⟩
      refine ⟨Fin.tail B, ?_, Fin.cons_self_tail B⟩
      rw [← nonsingular_cons, Fin.cons_self_tail]; exact hB
    · rintro ⟨A, hA, rfl⟩
      exact ⟨(nonsingular_cons r A).mpr hA, rfl⟩
  unfold N
  rw [h1, card_map, Finset.card_eq_sum_card_fiberwise (t := univ.filter (Good r))
    (f := fun A : Fin (n + 1) → R => A 0) (by
      intro A hA
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      exact hA.1)]
  apply sum_congr rfl
  intro s hs
  simp only [mem_filter, mem_univ, true_and] at hs
  congr 1
  ext A
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, hA⟩, h⟩; exact ⟨hA, h⟩
  · rintro ⟨hA, rfl⟩; exact ⟨⟨hs, hA⟩, rfl⟩

/-- The former edition's list counts. -/
def L (n : ℕ) (q : Row) : ℕ := (extensions n q).length

theorem L_succ (n : ℕ) (q : Row) : L (n + 1) q = ((neighbors q).map (L n)).sum := by
  simp [L, extensions, List.length_flatMap]
  rfl

theorem N_eq_L (n : ℕ) : ∀ r : R, N n r = L n (p r) := by
  induction n with
  | zero => intro r; rw [N_zero]; simp [L, extensions]
  | succ n ih =>
    intro r
    rw [N_succ, L_succ, ← List.sum_toFinset _ (show (neighbors (p r)).Nodup from
      List.Nodup.filter _ rows_nodup), nbr_image, sum_image (fun x _ y _ h => p_inj h)]
    exact sum_congr rfl fun s _ => ih s

theorem count_eq (n : ℕ) : count (n + 1) = a n := by
  have h1 : count (n + 1) = (univ.filter fun A : Fin (n + 1) → R => Nonsingular A).card := by
    unfold count
    rw [← Set.ncard_coe_finset]; congr 1; ext A; simp
  rw [h1, Finset.card_eq_sum_card_fiberwise (t := univ)
    (f := fun A : Fin (n + 1) → R => A 0) (by intro A _; simp)]
  have h2 : a n = (rows.map (L n)).sum := by
    simp [a, L, List.length_flatMap]; rfl
  rw [h2, ← List.sum_toFinset _ rows_nodup, rows_image, sum_image (fun x _ y _ h => p_inj h)]
  refine sum_congr rfl fun s _ => ?_
  rw [← N_eq_L n s]
  unfold N
  congr 1
  ext A
  simp

end OMA.P183690

theorem OMA.solution : type_of% @OMA.S_oeis_a183690_c2.main :=
  ⟨OMA.P183690.count_eq, P183690.parent_thm⟩
