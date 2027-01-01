import OMAStatements.S_oeis_a143955_c2
import Mathlib

namespace OMA.P_oeis_a143955_c2

open OMA.S_oeis_a143955_c2 PowerSeries

lemma len_ge : ∀ (p : List Step) (h : ℕ), IsDyck h p → h ≤ p.length
  | [], h, hp => by simp only [IsDyck] at hp; simp [hp]
  | Step.U :: q, h, hp => by
    have := len_ge q (h + 1) hp
    simp only [List.length_cons]; omega
  | Step.D :: q, 0, _ => by simp
  | Step.D :: q, h + 1, hp => by
    have := len_ge q h hp
    simp only [List.length_cons]; omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (h0.map List.cons_injective) (h0.map List.cons_injective) ?_
    simp [List.disjoint_left]

lemma countP_sum (l : List (List Step)) (P : List Step → Prop) [DecidablePred P] :
    l.countP (fun x => decide (P x)) = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    by_cases hx : P x <;> simp [hx, add_comm]


lemma sum_split (l : List (List Step)) (F F1 F2 : List Step → ℕ) (hF : ∀ p, F p = F1 p + F2 p) :
    (l.map F).sum = (l.map F1).sum + (l.map F2).sum := by
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left (fun p _ => hF p)

lemma fv_U (h : ℕ) (p : List Step) : firstValley h (Step.U :: p) = firstValley (h + 1) p := by
  simp [firstValley]

lemma fv_D (h : ℕ) (p : List Step) : firstValley (h + 1) (Step.D :: p)
    = if p.head? = some Step.U then h else firstValley h p := by
  rcases p with _ | ⟨s, r⟩
  · simp [firstValley]
  · rcases s
    · simp [firstValley]
    · simp [firstValley]

lemma fv_le : ∀ (p : List Step) (h : ℕ), firstValley h p ≤ h + p.length
  | [], h => by simp [firstValley]
  | Step.U :: r, h => by
    have := fv_le r (h + 1)
    simp only [firstValley, List.length_cons]; omega
  | [Step.D], h => by simp [firstValley]
  | Step.D :: Step.U :: r, h => by
    simp only [firstValley, List.length_cons]; omega
  | Step.D :: Step.D :: r, h => by
    have := fv_le (Step.D :: r) (h - 1)
    simp only [firstValley, List.length_cons] at this ⊢
    omega

open Classical in
/-- The paths of length `L` from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (IsDyck h p))

open Classical in
/-- Those that start with a U step. -/
noncomputable def gH (L h : ℕ) : ℕ :=
  (ws L).countP (fun p => decide (IsDyck h p ∧ p.head? = some Step.U))

open Classical in
/-- Their summed altitudes of the leftmost valleys. -/
noncomputable def TA (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsDyck h p then firstValley h p else 0)).sum

open Classical in
/-- The same over the paths that do not start with a U step. -/
noncomputable def TB (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsDyck h p ∧ p.head? ≠ some Step.U then firstValley h p else 0)).sum

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [g, ws, IsDyck, h0]

lemma g_lt (L h : ℕ) (hl : L < h) : g L h = 0 := by
  classical
  rw [g, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw
  omega

lemma TA_lt (L h : ℕ) (hl : L < h) : TA L h = 0 := by
  classical
  rw [TA, List.sum_eq_zero]
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [mem_ws] at hp
  rw [if_neg]
  intro hw
  have := len_ge p h hw
  omega

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = g L (h + 2) + g L h := by
  classical
  simp [g, ws, List.countP_append, List.countP_map, Function.comp_def, IsDyck]
  all_goals (first | rfl | (congr 1 <;> (congr 1; funext p; exact decide_eq_decide.2 Iff.rfl)) | (congr 1; funext p; exact decide_eq_decide.2 Iff.rfl) | (intro _ _; exact decide_eq_false id))

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = g L 1 := by
  classical
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def]
  have h0 : List.countP (fun x => decide (IsDyck 0 (Step.D :: x))) (ws L) = 0 :=
    List.countP_eq_zero.2 (fun p _ => by simp only [decide_eq_true_eq]; simp [IsDyck])
  rw [h0, add_zero]
  rfl

lemma gH_zero (h : ℕ) : gH 0 h = 0 := by
  classical
  simp [gH, ws]

lemma gH_succ (L h : ℕ) : gH (L + 1) h = g L (h + 1) := by
  classical
  simp [gH, g, ws, List.countP_append, List.countP_map, Function.comp_def, IsDyck]
  all_goals (first | rfl | (congr 1 <;> (congr 1; funext p; exact decide_eq_decide.2 Iff.rfl)) | (congr 1; funext p; exact decide_eq_decide.2 Iff.rfl) | (intro _ _; exact decide_eq_false id))

lemma TA_zero (h : ℕ) : TA 0 h = 0 := by
  classical
  simp [TA, ws, firstValley]

lemma TB_zero (h : ℕ) : TB 0 h = 0 := by
  classical
  simp [TB, ws, firstValley]

lemma TA_succ (L h : ℕ) : TA (L + 1) h = TA L (h + 1) + TB (L + 1) h := by
  classical
  simp [TA, TB, ws, List.map_append, List.sum_append, Function.comp_def, IsDyck, fv_U]

lemma TB_succ0 (L : ℕ) : TB (L + 1) 0 = 0 := by
  classical
  simp [TB, ws, List.map_append, List.sum_append, Function.comp_def, IsDyck]

lemma TB_succ (L h : ℕ) : TB (L + 1) (h + 1) = TB L h + h * gH L h := by
  classical
  simp only [TB, gH, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    IsDyck, List.head?_cons, fv_D]
  simp only [ne_eq, not_true_eq_false, and_false, if_false, reduceCtorEq, Option.some.injEq,
    not_false_eq_true, and_true, List.map_const', List.sum_replicate, smul_zero, zero_add]
  rw [countP_sum, ← List.sum_map_mul_left]
  apply sum_split
  intro p
  by_cases hd : IsDyck h p <;> by_cases hu : p.head? = some Step.U <;> simp [hd, hu]

/-- The generating functions by semilength. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g (2 * m + h) h : ℚ)
noncomputable def A (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TA (2 * m + h) h : ℚ)
noncomputable def B (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TB (2 * m + h) h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * Φ 1 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · simp only [Φ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * Φ (h + 2) + Φ h := by
  ext n
  simp only [Φ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, g_succ]
  rcases n with _ | k
  · have h1 := g_lt h (h + 2) (by omega)
    simp [h1]
  · simp only [coeff_succ_X_mul, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma A_rec (h : ℕ) : A h = X * A (h + 1) + B h := by
  ext n
  simp only [A, B, coeff_mk, map_add]
  rcases n with _ | k
  · rcases h with _ | j
    · simp [TA_zero, TB_zero]
    · rw [show 2 * 0 + (j + 1) = j + 1 by ring, TA_succ, TA_lt j (j + 2) (by omega)]
      simp
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = (2 * k + (h + 1)) + 1 by ring, TA_succ]
    push_cast; ring

lemma B_zero : B 0 = 0 := by
  ext n
  rcases n with _ | m
  · simp [B, TB_zero]
  · simp only [B, coeff_mk, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TB_succ0]
    simp

lemma B_succ (h : ℕ) : B (h + 1) = B h + C (h : ℚ) * (X * Φ (h + 1)) := by
  ext n
  simp only [B, Φ, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TB_succ]
  rcases n with _ | k
  · have : gH h h = 0 := by
      rcases h with _ | j
      · simp [gH_zero]
      · rw [gH_succ, g_lt j (j + 2) (by omega)]
    simp [this]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = (2 * k + (h + 1)) + 1 by ring, gH_succ]
    push_cast; ring

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h


lemma X_Cat : X * Cat = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [Cat]

lemma S_eq : S = 1 - 2 * X * Cat := by
  rw [mul_assoc, X_Cat, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma hq : X * Cat ^ 2 - Cat + 1 = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * Cat ^ 2 - Cat + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''


lemma Φ_eq : ∀ h, Φ h = Cat ^ (h + 1) := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ Φ h - Cat ^ (h + 1) := by
    intro n
    induction n with
    | zero => exact fun h => by simp
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      induction h with
      | zero =>
        have e : Φ 0 - Cat ^ (0 + 1) = X * (Φ 1 - Cat ^ (1 + 1)) := by
          rw [Φ_zero]; linear_combination hq
        rw [e]; exact xs _ (ih 1)
      | succ h ih2 =>
        have e : Φ (h + 1) - Cat ^ (h + 1 + 1) = X * (Φ (h + 2) - Cat ^ (h + 2 + 1))
            + (Φ h - Cat ^ (h + 1)) := by
          rw [Φ_succ]; linear_combination (Cat ^ (h + 1)) * hq
        rw [e]; exact dvd_add (xs _ (ih (h + 2))) ih2
  intro h
  have z : ∀ E : ℚ⟦X⟧, (∀ n : ℕ, X ^ n ∣ E) → E = 0 := fun E hE => by
    ext n
    have := (X_pow_dvd_iff.1 (hE (n + 1))) n (by omega)
    simpa using this
  exact sub_eq_zero.1 (z _ (fun n => hd n h))

lemma B_eq : ∀ h : ℕ, X * B h = (X * (h : ℚ⟦X⟧) - (1 - X * Cat)) * Cat ^ h + (1 - X * Cat)
  | 0 => by simp [B_zero]
  | h + 1 => by
    have ih := B_eq h
    rw [B_succ, Φ_eq]
    rw [show (C (h : ℚ) : ℚ⟦X⟧) = (h : ℚ⟦X⟧) by simp]
    push_cast
    linear_combination ih + (Cat ^ h * (X * (h : ℚ⟦X⟧) - 1)) * hq

noncomputable def Ei : ℚ⟦X⟧ := (1 - X)⁻¹

lemma hEi : Ei * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

lemma A_eq (h : ℕ) : X * A h = (X ^ 2 * Cat ^ 3 - 1 + X * Cat * (h : ℚ⟦X⟧)) * Cat ^ h
    + (1 - X * Cat) * Ei := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ X * A h - ((X ^ 2 * Cat ^ 3 - 1 + X * Cat * (h : ℚ⟦X⟧)) * Cat ^ h
      + (1 - X * Cat) * Ei) := by
    intro n
    induction n with
    | zero => exact fun h => by simp
    | succ n ih =>
      intro h
      have e : X * A h - ((X ^ 2 * Cat ^ 3 - 1 + X * Cat * (h : ℚ⟦X⟧)) * Cat ^ h + (1 - X * Cat) * Ei)
          = X * (X * A (h + 1) - ((X ^ 2 * Cat ^ 3 - 1 + X * Cat * ((h + 1 : ℕ) : ℚ⟦X⟧)) * Cat ^ (h + 1)
            + (1 - X * Cat) * Ei)) := by
        have hb := B_eq h
        rw [A_rec]
        push_cast
        linear_combination hb - (1 - X * Cat) * hEi + (Cat ^ h * X * (Cat ^ 2 * X + (h : ℚ⟦X⟧))) * hq
      rw [e, pow_succ, mul_comm (X ^ n) X]
      exact mul_dvd_mul_left _ (ih (h + 1))
  have z : ∀ E : ℚ⟦X⟧, (∀ n : ℕ, X ^ n ∣ E) → E = 0 := fun E hE => by
    ext n
    have := (X_pow_dvd_iff.1 (hE (n + 1))) n (by omega)
    simpa using this
  exact sub_eq_zero.1 (z _ (fun n => hd n h))

lemma canc (M E : ℚ⟦X⟧) (hM : constantCoeff M ≠ 0) (h : M * E = 0) : E = 0 :=
  (mul_eq_zero.1 h).resolve_left (fun e => hM (by rw [e, map_zero]))

lemma A_0 : A 0 = G := by
  have h := A_eq 0
  simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, Ei] at h
  have hE := hEi
  simp only [Ei] at hE
  have E0 : X ^ 2 * Cat ^ 3 - 1 + (1 - X * Cat) * (1 - X)⁻¹ - X ^ 4 * Cat ^ 5 * (1 - X)⁻¹ = 0 :=
    canc (1 - X) _ (by simp) (by
      linear_combination (-Cat ^ 5 * X ^ 4 - Cat * X + 1) * hE + (-X * (Cat ^ 3 * X ^ 2 + Cat ^ 2 * X - 1)) * hq)
  have k : X * (A 0 - G) = 0 := by
    rw [G]
    linear_combination h + E0
  exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left X_ne_zero)

lemma a_eq (n : ℕ) : a n = TA (2 * n) 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws (2 * n)).toFinset ×ˢ Finset.range (2 * n)).filter
      (fun q => IsDyck 0 q.1 ∧ q.2 < firstValley 0 q.1)
  have e : {q : List Step × ℕ // q.1.length = 2 * n ∧ IsDyck 0 q.1 ∧
      q.2 < firstValley 0 q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h4⟩
        exact ⟨⟨h1, by have := fv_le q.1 0; omega⟩, h2, h4⟩
      · rintro ⟨⟨h1, _⟩, h2, h4⟩
        exact ⟨h1, h2, h4⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, TA, ← List.sum_toFinset _ (nodup_ws _)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsDyck 0 p
  · have hf := fv_le p 0
    have hr : (Finset.range (2 * n)).filter (fun i => i < firstValley 0 p) =
        Finset.range (firstValley 0 p) := by
      ext i; simp; omega
    simp only [hW, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [← A_0, a_eq]
  simp [A]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2)
    ((1 - 5 * X + 5 * X ^ 2 + (-1 + 3 * X - X ^ 2) * S) * (2 - 2 * X : PowerSeries ℚ)⁻¹)

lemma pa_eq (n : ℕ) : pa n = coeff n G := by
  have h2 : (2 - 2 * X : ℚ⟦X⟧) * (2 - 2 * X : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hN : (1 - 5 * X + 5 * X ^ 2 + (-1 + 3 * X - X ^ 2) * S : ℚ⟦X⟧) = 2 * X ^ 5 * Cat ^ 5 := by
    rw [S_eq]
    linear_combination (-2*X*(Cat^3*X^3 + Cat^2*X^2 - Cat*X^2 + Cat*X - 2*X + 1)) * hq
  have k : (1 - 5 * X + 5 * X ^ 2 + (-1 + 3 * X - X ^ 2) * S) * (2 - 2 * X : PowerSeries ℚ)⁻¹
      = X ^ 2 * G := by
    rw [hN, G]
    have hE := hEi
    simp only [Ei] at hE
    linear_combination (X ^ 5 * Cat ^ 5) * ((1 - X)⁻¹ * h2 - 2 * (2 - 2 * X : PowerSeries ℚ)⁻¹ * hE)
  rw [pa, k, mul_comm, coeff_mul_X_pow]

theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 2) * pa n + (-8 * (n : ℚ) - 4) * pa (n - 1) + (20 * (n : ℚ) - 18) * pa (n - 2)
      + (-17 * (n : ℚ) + 34) * pa (n - 3) + (4 * (n : ℚ) - 14) * pa (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold pa
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (4 * X - 32 * X ^ 2 + 80 * X ^ 3 - 68 * X ^ 4 + 16 * X ^ 5) * d⁄dX ℚ G + (16 * X
        - 72 * X ^ 2 + 68 * X ^ 3 - 24 * X ^ 4) * G =
      20 * X ^ 5 := by
    linear_combination -X * ((-2 + 14 * X - 26 * X ^ 2 + 8 * X ^ 3) * h2 - (10 - 40 * X
      + 20 * X ^ 2) * hG + (-1 + 3 * X - X ^ 2) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a143955_c2

open OMA.P_oeis_a143955_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143955_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff, ← pa_eq]
  exact pa_rec n hn
