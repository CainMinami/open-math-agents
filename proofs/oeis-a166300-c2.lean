import OMAStatements.S_oeis_a166300_c2
import Mathlib

namespace OMA.P_oeis_a166300_c2

open OMA.S_oeis_a166300_c2 PowerSeries

/-- Paths from height `h`, after the step `b`, counted by the entry. -/
def W (h : ℕ) (b : Option Step) (p : List Step) : Prop :=
  IsDyck h p ∧ NoShort b p ∧ NoUUDD0 h p

lemma W_nil (h : ℕ) (b : Option Step) : W h b [] ↔ h = 0 := by
  simp [W, IsDyck, NoShort, NoUUDD0]

lemma W_aU (h : ℕ) (q : List Step) :
    W (h + 1) (some Step.U) (Step.U :: q) ↔ W (h + 2) (some Step.U) q := by
  simp [W, IsDyck, NoShort, NoUUDD0]

lemma W_aD1 (h : ℕ) : ¬ W h (some Step.U) [Step.D] := by simp [W, NoShort]

lemma W_aDU (h : ℕ) (r : List Step) : ¬ W h (some Step.U) (Step.D :: Step.U :: r) := by
  simp [W, NoShort]

lemma W_aDD (h : ℕ) (r : List Step) :
    W (h + 2) (some Step.U) (Step.D :: Step.D :: r) ↔ W h (some Step.D) r := by
  simp [W, IsDyck, NoShort, NoUUDD0]

lemma W_aDD1 (r : List Step) : ¬ W 1 (some Step.U) (Step.D :: Step.D :: r) := by
  simp [W, IsDyck]

lemma W_bD (h : ℕ) (q : List Step) :
    W (h + 1) (some Step.D) (Step.D :: q) ↔ W h (some Step.D) q := by
  simp [W, IsDyck, NoShort, NoUUDD0]

lemma W_bD0 (q : List Step) : ¬ W 0 (some Step.D) (Step.D :: q) := by simp [W, IsDyck]

lemma W_bU1 (h : ℕ) : ¬ W h (some Step.D) [Step.U] := by simp [W, NoShort]

lemma W_bUD (h : ℕ) (r : List Step) : ¬ W h (some Step.D) (Step.U :: Step.D :: r) := by
  simp [W, NoShort]

lemma W_bUU (h : ℕ) (r : List Step) :
    W (h + 1) (some Step.D) (Step.U :: Step.U :: r) ↔ W (h + 3) (some Step.U) r := by
  simp [W, IsDyck, NoShort, NoUUDD0]

lemma W_0UU1 : ¬ W 0 (some Step.D) [Step.U, Step.U] := by simp [W, IsDyck]

lemma W_0UUU (r : List Step) :
    W 0 (some Step.D) (Step.U :: Step.U :: Step.U :: r) ↔ W 3 (some Step.U) r := by
  simp [W, IsDyck, NoShort, NoUUDD0]

lemma W_0UUD (r : List Step) : ¬ W 0 (some Step.D) (Step.U :: Step.U :: Step.D :: r) := by
  rcases r with _ | ⟨x, r⟩
  · simp [W, IsDyck]
  · cases x
    · simp [W, NoShort]
    · simp [W, NoUUDD0]

lemma W_start (p : List Step) : W 0 none p ↔ W 0 (some Step.D) p := by
  rcases p with _ | ⟨x, q⟩
  · simp [W, NoShort]
  · cases x
    · simp [W, NoShort]
    · simp [W, IsDyck]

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

open Classical in
/-- Paths after a U step, from height `h`. -/
noncomputable def cA (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (some Step.U) p))

open Classical in
/-- Paths after a D step, from height `h`. -/
noncomputable def cB (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (some Step.D) p))

open Classical in
/-- After a U step at height `h + 1`, those that go on with a D step. -/
noncomputable def cE (L h : ℕ) : ℕ :=
  (ws L).countP (fun p => decide (W (h + 1) (some Step.U) (Step.D :: p)))

open Classical in
/-- After a D step at height `h`, those that go on with a U step. -/
noncomputable def cF (L h : ℕ) : ℕ :=
  (ws L).countP (fun p => decide (W h (some Step.D) (Step.U :: p)))

open Classical in
/-- After a D step at height 0, those that go on with U U. -/
noncomputable def cH (L : ℕ) : ℕ :=
  (ws L).countP (fun p => decide (W 0 (some Step.D) (Step.U :: Step.U :: p)))

lemma cA_lt (L h : ℕ) (hl : L < h) : cA L h = 0 := by
  classical
  rw [cA, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw.1
  omega

lemma cA_succ (L h : ℕ) : cA (L + 1) (h + 1) = cA L (h + 2) + cE L h := by
  classical
  simp only [cA, cE, ws, List.countP_append, List.countP_map, Function.comp_def, W_aU]

lemma cE_zero (h : ℕ) : cE 0 h = 0 := by
  classical
  simp [cE, ws, W_aD1]

lemma cE_succ0 (L : ℕ) : cE (L + 1) 0 = 0 := by
  classical
  simp [cE, ws, List.countP_append, List.countP_map, Function.comp_def, W_aDU, W_aDD1]

lemma cE_succ (L k : ℕ) : cE (L + 1) (k + 1) = cB L k := by
  classical
  simp [cE, cB, ws, List.countP_append, List.countP_map, Function.comp_def, W_aDU, W_aDD]

lemma cB_zero0 : cB 0 0 = 1 := by
  classical
  simp [cB, ws, W_nil]

lemma cB_succ0 (L : ℕ) : cB (L + 1) 0 = cF L 0 := by
  classical
  simp [cB, cF, ws, List.countP_append, List.countP_map, Function.comp_def, W_bD0]

lemma cB_succ (L k : ℕ) : cB (L + 1) (k + 1) = cB L k + cF L (k + 1) := by
  classical
  simp only [cB, cF, ws, List.countP_append, List.countP_map, Function.comp_def, W_bD]
  ring

lemma cF_zero (h : ℕ) : cF 0 h = 0 := by
  classical
  simp [cF, ws, W_bU1]

lemma cF_succ (L k : ℕ) : cF (L + 1) (k + 1) = cA L (k + 3) := by
  classical
  simp [cF, cA, ws, List.countP_append, List.countP_map, Function.comp_def, W_bUD, W_bUU]

lemma cF_succ0 (L : ℕ) : cF (L + 1) 0 = cH L := by
  classical
  simp [cF, cH, ws, List.countP_append, List.countP_map, Function.comp_def, W_bUD]

lemma cH_zero : cH 0 = 0 := by
  classical
  simp [cH, ws, W_0UU1]

lemma cH_succ (L : ℕ) : cH (L + 1) = cA L 3 := by
  classical
  simp [cH, cA, ws, List.countP_append, List.countP_map, Function.comp_def, W_0UUU, W_0UUD]

/-- The generating functions by semilength. -/
noncomputable def Aser (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cA (2 * m + h) h : ℚ)
noncomputable def Bser (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cB (2 * m + h) h : ℚ)

lemma A_one : Aser 1 = X * Aser 2 := by
  ext n
  simp only [Aser, coeff_mk]
  rcases n with _ | m
  · simp [cA_succ 0 0, cA_lt 0 2 (by omega), cE_zero]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, cA_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 by ring, cE_succ0]
    simp

lemma A_succ (k : ℕ) : Aser (k + 2) = X * Aser (k + 3) + Bser k := by
  ext n
  simp only [Aser, Bser, coeff_mk, map_add]
  rw [show 2 * n + (k + 2) = (2 * n + k + 1) + 1 by ring, cA_succ,
    show 2 * n + k + 1 = (2 * n + k) + 1 by ring, cE_succ]
  rcases n with _ | m
  · simp; exact cA_lt _ _ (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (m + 1) + k + 1 = 2 * m + (k + 3) by ring]
    push_cast; ring

lemma B_zero : Bser 0 = 1 + X ^ 3 * Aser 3 := by
  ext n
  simp only [Aser, Bser, coeff_mk, map_add, coeff_one]
  rcases n with _ | _ | _ | m
  · simp [cB_zero0]
  · simp [coeff_X_pow_mul', cB_succ0, cF_succ0, cH_zero]
  · simp [coeff_X_pow_mul', cB_succ0, cF_succ0, cH_succ, cA_lt 1 3 (by omega)]
  · rw [show 2 * (m + 1 + 1 + 1) + 0 = ((2 * m + 3 + 1) + 1) + 1 by ring, cB_succ0, cF_succ0,
      cH_succ]
    simp [coeff_X_pow_mul']

lemma B_succ (k : ℕ) : Bser (k + 1) = Bser k + X ^ 2 * Aser (k + 3) := by
  ext n
  simp only [Aser, Bser, coeff_mk, map_add]
  rw [show 2 * n + (k + 1) = (2 * n + k) + 1 by ring, cB_succ]
  push_cast
  congr 1
  rcases n with _ | _ | m
  · rcases k with _ | k
    · simp [cF_zero]
    · simp [cF_succ, cA_lt k (k + 1 + 3) (by omega)]
  · rw [show 2 * (0 + 1) + k = (k + 1) + 1 by ring]
    rcases k with _ | k
    · simp [cF_succ, cA_lt 1 3 (by omega), coeff_X_pow_mul']
    · simp [cF_succ, cA_lt (k + 1 + 1) (k + 1 + 3) (by omega), coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, coeff_mk,
      show 2 * (m + 1 + 1) + k = (2 * m + (k + 3)) + 1 by ring, cF_succ]

lemma uniq (DA DB : ℕ → ℚ⟦X⟧) (h1 : DA 1 = X * DA 2)
    (hA : ∀ k, DA (k + 2) = X * DA (k + 3) + DB k) (h0 : DB 0 = X ^ 3 * DA 3)
    (hB : ∀ k, DB (k + 1) = DB k + X ^ 2 * DA (k + 3)) :
    ∀ k, DB k = 0 := by
  have hd : ∀ n : ℕ, (∀ k, X ^ n ∣ DB k) ∧ (∀ j, X ^ n ∣ DA (j + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨fun k => by simp, fun j => by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have x2 : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X ^ 2 * Y := fun Y hY => by
        rw [show (X : ℚ⟦X⟧) ^ 2 * Y = X * (X * Y) by ring]
        exact xs _ (Dvd.dvd.mul_left hY _)
      have hD : ∀ k, X ^ (n + 1) ∣ DB k := by
        intro k
        induction k with
        | zero =>
          rw [h0, show (X : ℚ⟦X⟧) ^ 3 * DA 3 = X * (X ^ 2 * DA (2 + 1)) by ring]
          exact xs _ (Dvd.dvd.mul_left (ih2 2) _)
        | succ k ih4 => rw [hB k]; exact dvd_add ih4 (x2 _ (ih2 (k + 2)))
      refine ⟨hD, fun j => ?_⟩
      rcases j with _ | j
      · rw [h1]; exact xs _ (ih2 1)
      · rw [hA j]; exact dvd_add (xs _ (ih2 (j + 2))) (hD j)
  intro k
  ext n
  have := (X_pow_dvd_iff.1 ((hd (n + 1)).1 k)) n (by omega)
  simpa using this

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

/-- The numerator 1 + x - x^2 - S divided by x. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) (1 + X - X ^ 2 - S)

lemma XM : X * M = 1 + X - X ^ 2 - S := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [M]

/-- The excursions with no ascent or descent of length 1. -/
noncomputable def P : ℚ⟦X⟧ := M * (2 : ℚ⟦X⟧)⁻¹

lemma hQ2 : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma PQ : P * 2 = M := by
  unfold P
  linear_combination M * hQ2

lemma S_eq : S = 1 + X - X ^ 2 - 2 * X * P := by
  linear_combination XM + X * PQ

lemma quad : X * P ^ 2 - (1 + X - X ^ 2) * P + 1 = 0 := by
  have h4 : (4 * X) * (X * P ^ 2 - (1 + X - X ^ 2) * P + 1) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 1) h'
    simp [← map_ofNat C] at this
  · exact h'

noncomputable def K : ℚ⟦X⟧ := (1 - X * P)⁻¹

lemma hK : K * (1 - X * P) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

noncomputable def Q : ℚ⟦X⟧ := (1 - X ^ 3 * P * K)⁻¹

lemma hQ : Q * (1 - X ^ 3 * P * K) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate solution. -/
noncomputable def ΨB (k : ℕ) : ℚ⟦X⟧ := Q * P ^ k
noncomputable def ΨA : ℕ → ℚ⟦X⟧
  | 0 => 0
  | 1 => X * Q * K
  | (j + 2) => Q * P ^ j * K

lemma B_eq (k : ℕ) : Bser k = ΨB k := by
  have := uniq (fun j => Aser j - ΨA j) (fun k => Bser k - ΨB k)
    (by
      have e1 := A_one
      have e2 : ΨA 1 = X * ΨA 2 := by simp only [ΨA]; ring
      linear_combination e1 - e2)
    (fun k => by
      have e1 := A_succ k
      have e2 : ΨA (k + 2) = X * ΨA (k + 3) + ΨB k := by
        simp only [ΨA, ΨB]
        linear_combination (Q * P ^ k) * hK
      linear_combination e1 - e2)
    (by
      have e1 := B_zero
      have e2 : ΨB 0 = 1 + X ^ 3 * ΨA 3 := by
        simp only [ΨA, ΨB]
        linear_combination hQ
      linear_combination e1 - e2)
    (fun k => by
      have e1 := B_succ k
      have e2 : ΨB (k + 1) = ΨB k + X ^ 2 * ΨA (k + 3) := by
        simp only [ΨA, ΨB]
        linear_combination (Q * P ^ k) * (-K * quad - (P - 1) * hK)
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this k)

lemma G_eq : G = X * Q := by
  have hD : (2 + 2 * X + 2 * X ^ 2 : ℚ⟦X⟧) * (2 + 2 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hQ' : Q * (1 - X * P - X ^ 3 * P) = 1 - X * P := by
    linear_combination (1 - X * P) * hQ + (Q * X ^ 3 * P) * hK
  have hne : (1 - X * P - X ^ 3 * P : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  have k0 : (Q * (1 + X + X ^ 2) - X - P) * (1 - X * P - X ^ 3 * P) = 0 := by
    linear_combination (1 + X + X ^ 2) * hQ' + (1 + X ^ 2) * quad
  have k1 : Q * (1 + X + X ^ 2) = X + P := by
    rcases mul_eq_zero.1 k0 with h' | h'
    · linear_combination h'
    · exact absurd h' hne
  have key : X * Q * (2 + 2 * X + 2 * X ^ 2) = 1 + X + X ^ 2 - S := by
    rw [S_eq]
    linear_combination 2 * X * k1
  rw [G, ← key, mul_assoc, hD, mul_one]

lemma a_eq_cB (n : ℕ) : a n = cB (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 (some Step.D) p))
  have e : {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoShort none p ∧ NoUUDD0 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq, ← W_start]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), cB, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (B_eq 0)
  simp only [Bser, ΨB, coeff_mk, add_zero, pow_zero, mul_one] at h
  rw [a_eq_cB, h, G_eq, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
argument is the proof of oeis-a166300 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 1) * pa n + (-2 * (n : ℚ) + 2) * pa (n - 1) + (-(n : ℚ) + 1) * pa (n - 2)
      + (-2 * (n : ℚ) + 2) * pa (n - 3) + ((n : ℚ) - 3) * pa (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold pa G
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (4 * X - 8 * X ^ 2 - 4 * X ^ 3 - 8 * X ^ 4 + 4 * X ^ 5) * d⁄dX ℚ G + (8 * X
        - 8 * X ^ 3) * G =
      4 * X - 4 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 + X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    linear_combination -X * ((-2 + 4 * X + 2 * X ^ 2 + 4 * X ^ 3 - 2 * X ^ 4) * h2 - (2 + 2 * X
      + 6 * X ^ 2 - 4 * X ^ 3) * hG + (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a166300_c2

open OMA.P_oeis_a166300_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a166300_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
