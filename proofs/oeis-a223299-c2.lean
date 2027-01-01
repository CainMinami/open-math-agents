import OMAStatements.S_oeis_a223299_c2
import Mathlib

/-! Completing edition of oeis-a223299. The namespace TriangularArrays is the former edition's
proof on the site (Barker's recurrence, g.f. and closed form for the list program), unchanged except
for the namespace it opens and two option lines it no longer needs. OMA.P223299 is new: it shows
that the list program counts the admissible arrays. -/

open OMA.S_oeis_a223299_c2 PowerSeries

namespace TriangularArrays

private def count (n : ℕ) (r : Row) := (grids n r).length

private lemma step (n : ℕ) (r : Row) :
    count (n+1) r = ((after r).map (count n)).sum := by
  simp [count, grids, List.length_flatMap]
  rfl

private lemma totals (n : ℕ) : a (n+1) = (rows.map (count n)).sum := by
  simp [a, List.length_flatMap]
  rfl

private lemma sum_relation (rs : List Row) (u v w : Row → ℕ)
    (h : ∀ r ∈ rs, u r + 12*v r = 11*w r) :
    (rs.map u).sum + 12*(rs.map v).sum = 11*(rs.map w).sum := by
  simpa only [List.sum_map_add, List.sum_map_mul_left] using
    congrArg List.sum (List.map_congr_left h)

-- Each oriented edge has 6, 9, or 12 possible successors. The sum of their
-- degrees is eleven times its degree minus twelve, as checked on all 36 rows.
private lemma rows_rec (n : ℕ) (r : Row) (hr : r ∈ rows) :
    count (n+2) r + 12*count n r = 11*count (n+1) r := by
  induction n generalizing r with
  | zero =>
    have table : rows.all (fun r =>
        decide (count 2 r + 12 * count 0 r = 11 * count 1 r)) = true := by
      decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp table) r hr)
  | succ n ih =>
    rw [step (n+2) r, step n r, step (n+1) r]
    exact sum_relation _ _ _ _ (fun s hs => ih s (List.mem_filter.mp hs).1)

private lemma recurrence (n : ℕ) : a (n+3) + 12*a (n+1) = 11*a (n+2) := by
  rw [totals (n+2), totals n, totals (n+1)]
  exact sum_relation _ _ _ _ (rows_rec n)

private lemma initial : a 0 = 0 ∧ a 1 = 36 ∧ a 2 = 324 := by decide +kernel

private lemma series :
    (1 - 11*X + 12*X^2) * (mk (fun n => (a n : ℚ))) = 36*X*(1-2*X) := by
  let F := mk (fun n => (a n : ℚ))
  have h : F - C (11:ℚ)*(F*X) + C (12:ℚ)*((F*X)*X) =
      C (36:ℚ)*X - C (72:ℚ)*X^2 := by
    ext k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow,
        coeff_zero_eq_constantCoeff, initial.1, initial.2.1, initial.2.2]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
      have hr : (a (j+3) : ℚ) + 12*(a (j+1) : ℚ) = 11*(a (j+2) : ℚ) := by
        exact_mod_cast recurrence j
      simp [F, coeff_C_mul, coeff_succ_mul_X, coeff_X_pow]
      linarith
  change (1 - 11*X + 12*X^2) * F = _
  simp only [map_ofNat] at h
  linear_combination h

private lemma power_rec (z : ℝ) (hz : z^2+12=11*z) (n : ℕ) :
    z^(n+3)+12*z^(n+1)=11*z^(n+2) := by
  simp only [show n+3=(n+1)+2 by omega, show n+2=(n+1)+1 by omega, pow_add, pow_one]
  linear_combination (z^n*z)*hz

private lemma closed_rec (n : ℕ) :
    closedValue (n+3) + 12*closedValue (n+1) = 11*closedValue (n+2) := by
  let s := Real.sqrt 73
  have hs : s^2 = 73 := Real.sq_sqrt (by norm_num)
  have hu : ((11-s)/2)^2+12 = 11*((11-s)/2) := by nlinarith
  have hv : ((11+s)/2)^2+12 = 11*((11+s)/2) := by nlinarith
  unfold closedValue
  linear_combination (3/s*(s-1))*power_rec _ hu n + (3/s*(s+1))*power_rec _ hv n

private lemma closed (n : ℕ) : (a (n+1) : ℝ) = closedValue (n+1) := by
  have hs : (Real.sqrt 73)^2 = 73 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 73 ≠ 0 := by positivity
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [initial.2.1]
    unfold closedValue
    norm_num
    field_simp
    ring
  | one =>
    rw [initial.2.2]
    unfold closedValue
    norm_num
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 73) hs]
  | more n ih₀ ih₁ =>
    have hr : (a (n+3) : ℝ) + 12*(a (n+1) : ℝ) = 11*(a (n+2) : ℝ) := by
      exact_mod_cast recurrence n
    linarith [closed_rec n]

end TriangularArrays


namespace OMA.P223299

open OMA.S_oeis_a223299_c2 Finset
open scoped Classical

abbrev R := Fin 2 → Fin 10

/-- A row as a pair of naturals. -/
def p (s : R) : Row := ((s 0 : ℕ), (s 1 : ℕ))

theorem p_inj : Function.Injective p := by
  intro s t h
  simp only [p, Prod.mk.injEq] at h
  funext j
  fin_cases j
  · exact Fin.ext h.1
  · exact Fin.ext h.2

theorem adj_iff (x y : Fin 10) : Adj x y ↔ ((x : ℕ), (y : ℕ)) ∈ rows := by
  unfold Adj rows
  simp only [List.mem_append, List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, _, h, rfl, rfl⟩
  · rintro (h | ⟨a, b, h, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr h

theorem rows_lt : ∀ r ∈ rows, r.1 < 10 ∧ r.2 < 10 := by decide

theorem rows_nodup : rows.Nodup := by decide

theorem rows_image : rows.toFinset = (univ.filter fun s : R => Adj (s 0) (s 1)).image p := by
  ext r
  simp only [List.mem_toFinset, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hr
    obtain ⟨h1, h2⟩ := rows_lt r hr
    refine ⟨![⟨r.1, h1⟩, ⟨r.2, h2⟩], ?_, ?_⟩
    · rw [adj_iff]; simpa using hr
    · simp [p]
  · rintro ⟨s, hs, rfl⟩
    exact (adj_iff _ _).mp hs

/-- Admissible arrays of height `n + 1` with first row `r`. -/
noncomputable def N (n : ℕ) (r : R) : ℕ :=
  (univ.filter fun A : Fin (n + 1) → R => Admissible A ∧ A 0 = r).card

theorem admissible_cons {n : ℕ} (r : R) (A : Fin (n + 1) → R) :
    Admissible (Fin.cons r A : Fin (n + 2) → R) ↔
      Adj (r 0) (r 1) ∧ Adj (r 0) (A 0 0) ∧ Adj (r 1) (A 0 1) ∧ Admissible A := by
  unfold Admissible
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 0, h2 0 0 (by simp), h2 0 1 (by simp), fun i => h1 i.succ, ?_⟩
    intro i j h
    have := h2 i.succ j (by simp; omega)
    have e : (⟨(i.succ : ℕ) + 1, by simp; omega⟩ : Fin (n + 2)) =
        (⟨(i : ℕ) + 1, h⟩ : Fin (n + 1)).succ := by ext; simp
    rw [e, Fin.cons_succ, Fin.cons_succ] at this
    exact this
  · rintro ⟨hr, h0, h1, hA1, hA2⟩
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using hr
      · simpa using hA1 k
    · refine Fin.cases (motive := fun i => ∀ h : (i : ℕ) + 1 < n + 2,
        Adj ((Fin.cons r A : Fin (n + 2) → R) i j)
          ((Fin.cons r A : Fin (n + 2) → R) ⟨(i : ℕ) + 1, h⟩ j)) ?_ (fun k => ?_) i h
      · intro _
        have e : (⟨0 + 1, by omega⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
        simp only [Fin.val_zero, Fin.cons_zero]
        rw [show (⟨(0 : ℕ) + 1, _⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, Fin.cons_succ]
        fin_cases j
        · exact h0
        · exact h1
      · intro hk
        have e : (⟨(k.succ : ℕ) + 1, hk⟩ : Fin (n + 2)) = (⟨(k : ℕ) + 1, by simp at hk; omega⟩ : Fin (n + 1)).succ := by
          ext; simp
        rw [e, Fin.cons_succ, Fin.cons_succ]
        exact hA2 k j _

theorem N_zero (r : R) : N 0 r = if Adj (r 0) (r 1) then 1 else 0 := by
  unfold N
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨fun _ => r, ?_⟩
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, hA⟩
      funext i
      rw [Fin.fin_one_eq_zero i, hA]
    · rintro rfl
      refine ⟨⟨fun _ => h, fun i j hi => by omega⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro A - ⟨hA, rfl⟩
    exact h (hA.1 0)

theorem N_not (n : ℕ) (r : R) (h : ¬ Adj (r 0) (r 1)) : N n r = 0 := by
  unfold N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro A - ⟨hA, rfl⟩
  exact h (hA.1 0)

theorem N_succ (n : ℕ) (r : R) :
    N (n + 1) r = ∑ s ∈ univ.filter (fun s : R => Adj (s 0) (s 1) ∧ Adj (r 0) (s 0) ∧
      Adj (r 1) (s 1)), if Adj (r 0) (r 1) then N n s else 0 := by
  have h1 : (univ.filter fun A : Fin (n + 2) → R => Admissible A ∧ A 0 = r) =
      (univ.filter fun A : Fin (n + 1) → R =>
        Adj (r 0) (r 1) ∧ Adj (r 0) (A 0 0) ∧ Adj (r 1) (A 0 1) ∧ Admissible A).map
        ⟨fun A => Fin.cons r A, fun A B h => by simpa using congrArg Fin.tail h⟩ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hB, rfl⟩
      refine ⟨Fin.tail B, ?_, Fin.cons_self_tail B⟩
      rw [← admissible_cons, Fin.cons_self_tail]; exact hB
    · rintro ⟨A, hA, rfl⟩
      exact ⟨(admissible_cons r A).mpr hA, rfl⟩
  unfold N
  rw [h1, card_map]
  split_ifs with hr
  · rw [Finset.card_eq_sum_card_fiberwise (t := univ.filter (fun s : R => Adj (s 0) (s 1) ∧
        Adj (r 0) (s 0) ∧ Adj (r 1) (s 1))) (f := fun A : Fin (n + 1) → R => A 0) (by
        intro A hA
        simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
        obtain ⟨-, h1, h2, h3⟩ := hA
        exact ⟨h3.1 0, h1, h2⟩)]
    apply sum_congr rfl
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    congr 1
    ext A
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, -, -, hA⟩, h⟩; exact ⟨hA, h⟩
    · rintro ⟨hA, rfl⟩; exact ⟨⟨hr, hs.2.1, hs.2.2, hA⟩, rfl⟩
  · rw [sum_const_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro A - ⟨h, -⟩; exact hr h

/-- The former edition's list counts. -/
def L (n : ℕ) (q : Row) : ℕ := (grids n q).length

theorem L_succ (n : ℕ) (q : Row) : L (n + 1) q = ((after q).map (L n)).sum := by
  simp [L, grids, List.length_flatMap]
  rfl

theorem after_toFinset (r : R) :
    (after (p r)).toFinset = (univ.filter fun s : R => Adj (s 0) (s 1) ∧ Adj (r 0) (s 0) ∧
      Adj (r 1) (s 1)).image p := by
  ext q
  simp only [after, List.mem_toFinset, List.mem_filter, mem_image, mem_filter, mem_univ, true_and,
    Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨hq, h1, h2⟩
    obtain ⟨a, b⟩ := rows_lt q hq
    refine ⟨![⟨q.1, a⟩, ⟨q.2, b⟩], ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [adj_iff]; simpa using hq
    · rw [adj_iff]; simpa [p] using h1
    · rw [adj_iff]; simpa [p] using h2
    · simp [p]
  · rintro ⟨s, ⟨hs, h1, h2⟩, rfl⟩
    exact ⟨(adj_iff _ _).mp hs, (adj_iff _ _).mp h1, (adj_iff _ _).mp h2⟩

theorem N_eq_L (n : ℕ) : ∀ r : R, Adj (r 0) (r 1) → N n r = L n (p r) := by
  induction n with
  | zero => intro r hr; rw [N_zero, if_pos hr]; simp [L, grids]
  | succ n ih =>
    intro r hr
    rw [N_succ, L_succ, ← List.sum_toFinset _ (show (after (p r)).Nodup from List.Nodup.filter _ rows_nodup),
      after_toFinset, sum_image (fun x _ y _ h => p_inj h)]
    apply sum_congr rfl
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [if_pos hr, ih s hs.1]

theorem count_eq (n : ℕ) (hn : 1 ≤ n) : count n = a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : count (m + 1) = (univ.filter fun A : Fin (m + 1) → R => Admissible A).card := by
    unfold count
    rw [← Set.ncard_coe_finset]; congr 1; ext A; simp
  rw [h1, Finset.card_eq_sum_card_fiberwise (t := univ.filter fun s : R => Adj (s 0) (s 1))
    (f := fun A : Fin (m + 1) → R => A 0) (by
      intro A hA
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      exact hA.1 0)]
  have h2 : a (m + 1) = (rows.map (L m)).sum := by
    simp [a, L, List.length_flatMap]; rfl
  rw [h2, ← List.sum_toFinset _ rows_nodup, rows_image, sum_image (fun x _ y _ h => p_inj h)]
  apply sum_congr rfl
  intro s hs
  simp only [mem_filter, mem_univ, true_and] at hs
  rw [← N_eq_L m s hs]
  unfold N
  congr 1
  ext A
  simp

end OMA.P223299

theorem OMA.solution : type_of% @OMA.S_oeis_a223299_c2.main :=
  ⟨OMA.P223299.count_eq, TriangularArrays.recurrence, TriangularArrays.series,
    TriangularArrays.closed⟩
