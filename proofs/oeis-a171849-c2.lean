import OMAStatements.S_oeis_a171849_c2
import Mathlib

namespace OMA.P_oeis_a171849_c2

open OMA.S_oeis_a171849_c2 PowerSeries

/-- Peakless Motzkin paths from height `h`. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ NoPeak p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, NoPeak]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoPeak]

lemma W_UH (h : ℕ) (r : List Step) : W h (Step.U :: Step.H :: r) ↔ W (h + 1) (Step.H :: r) := by
  simp [W, IsMotzkin, NoPeak]

lemma W_UD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.D :: r) := by simp [W, NoPeak]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_H (h : ℕ) (p : List Step) : W h (Step.H :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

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
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

/-- The sum of `f` over all step lists of length `n`. -/
def SW (f : List Step → ℕ) (n : ℕ) : ℕ := ((ws n).map f).sum

lemma SW_succ (f : List Step → ℕ) (n : ℕ) : SW f (n + 1) =
    SW (fun p => f (Step.U :: p)) n + SW (fun p => f (Step.H :: p)) n +
      SW (fun p => f (Step.D :: p)) n := by
  simp [SW, ws, List.map_map, Function.comp_def]
  omega

lemma SW_zero_fun (n : ℕ) : SW (fun _ => 0) n = 0 := by simp [SW]

lemma SW_add (f g : List Step → ℕ) (n : ℕ) : SW (fun p => f p + g p) n = SW f n + SW g n := by
  simp [SW, List.sum_map_add]

lemma SW_congr (f g : List Step → ℕ) (h : ∀ p, f p = g p) (n : ℕ) : SW f n = SW g n := by
  rw [show f = g from funext h]


open Classical in
/-- The number of peakless paths of length `m` from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := SW (fun p => if W h p then 1 else 0) m

open Classical in
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := SW (fun p => if W h (Step.U :: p) then 1 else 0) m


lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, SW, ws, W_nil, hh]


lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, SW, ws, W_U1]


lemma g_succ (m h : ℕ) :
    g (m + 1) h = gU m h + g m h + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  rw [g, SW_succ]
  have eH : SW (fun p => if W h (Step.H :: p) then 1 else 0) m =
      SW (fun p => if W h p then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W h p
    · rw [if_pos ((W_H h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp]
  have eD : SW (fun p => if W h (Step.D :: p) then 1 else 0) m =
      (if h = 0 then 0 else g m (h - 1)) := by
    rcases h with _ | h
    · rw [if_pos rfl, SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
    · rw [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, g]
      apply SW_congr; intro p
      by_cases hp : W h p
      · rw [if_pos ((W_D h p).2 hp), if_pos hp]
      · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp]
  rw [eH, eD]
  rfl

lemma gU_succ (m h : ℕ) : gU (m + 1) h + g m h = g (m + 1) (h + 1) := by
  classical
  rw [gU, g, g, SW_succ, SW_succ]
  have e1 : SW (fun p => if W h (Step.U :: Step.U :: p) then 1 else 0) m =
      SW (fun p => if W (h + 1) (Step.U :: p) then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.U :: p)
    · rw [if_pos ((W_UU h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_UU h p).1 e)), if_neg hp]
  have e2 : SW (fun p => if W h (Step.U :: Step.H :: p) then 1 else 0) m =
      SW (fun p => if W (h + 1) (Step.H :: p) then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.H :: p)
    · rw [if_pos ((W_UH h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_UH h p).1 e)), if_neg hp]
  have e3 : SW (fun p => if W h (Step.U :: Step.D :: p) then 1 else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_UD h p)), SW_zero_fun]
  have e4 : SW (fun p => if W (h + 1) (Step.D :: p) then 1 else 0) m =
      SW (fun p => if W h p then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W h p
    · rw [if_pos ((W_D h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp]
  rw [e1, e2, e3, e4]
  omega


/-- The generating function of the peakless paths from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)


noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma g_one (h : ℕ) : g 1 h = g 0 h + (if h = 0 then 0 else g 0 (h - 1)) := by
  rw [g_succ, gU_zero, zero_add]

lemma g_two (m h : ℕ) :
    (g (m + 2) h : ℚ) = g (m + 1) (h + 1) + g (m + 1) h +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) - g m h := by
  have e1 := g_succ (m + 1) h
  have e2 : (gU (m + 1) h : ℚ) + g m h = g (m + 1) (h + 1) := by exact_mod_cast gU_succ m h
  have e1' : (g (m + 2) h : ℚ) = gU (m + 1) h + g (m + 1) h +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) := by
    rw [e1]; push_cast; split_ifs <;> simp
  rw [e1']
  linear_combination e2

lemma t2 (n : ℕ) (f : ℚ⟦X⟧) : coeff n (2 * f) = 2 * coeff n f := by
  rw [← map_ofNat C 2, coeff_C_mul]

lemma Φ_rec (h : ℕ) :
    Φ h = e0 h + X * (Φ (h + 1) + Φ h + c2 h * Φ (h - 1) - X * Φ h) := by
  ext n
  rcases n with _ | _ | m
  · by_cases hh : h = 0 <;> simp [Φ, e0, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (e0 h) = 0 := by
      unfold e0
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_one]
    by_cases h0 : h = 0 <;> simp [c2, h0, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 2) (e0 h) = 0 := by
      unfold e0
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_two]
    by_cases h0 : h = 0 <;> simp [c2, h0, coeff_succ_X_mul]


lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + D h + c2 h * D (h - 1) - X * D h)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_sub (dvd_add (dvd_add (ih (h + 1)) (ih h)) (Dvd.dvd.mul_left (ih (h - 1)) _))
        (Dvd.dvd.mul_left (ih h) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- The radicand 1 - 2x - x^2 - 2x^3 + x^4 = (1 + x + x^2)(1 - 3x + x^2). -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- Its square root with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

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

lemma S_one : coeff 1 S = -1 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

/-- The numerator 1 - x + x^2 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) (1 - X + X ^ 2 - S)

lemma X2M : X ^ 2 * M = 1 - X + X ^ 2 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  · simp [coeff_X_pow_mul', M]

/-- The series of the peakless Motzkin paths. -/
noncomputable def P : ℚ⟦X⟧ := M * (2 : ℚ⟦X⟧)⁻¹

lemma hQ : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma PQ : P * 2 = M := by
  unfold P
  linear_combination M * hQ

lemma S_eq : S = (1 - X + X ^ 2) - 2 * X ^ 2 * P := by
  linear_combination X2M + X ^ 2 * PQ

lemma Pq : X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1 = 0 := by
  have h4 : (4 * X ^ 2) * (X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow] at this
  · exact h'


lemma Φ_eq (h : ℕ) : Φ h = P * (X * P) ^ h := by
  have e2 : ∀ h, P * (X * P) ^ h = e0 h + X * (P * (X * P) ^ (h + 1) + P * (X * P) ^ h +
      c2 h * (P * (X * P) ^ (h - 1)) - X * (P * (X * P) ^ h)) := by
    intro h
    rcases h with _ | k
    · simp only [e0, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
      linear_combination -Pq
    · simp only [e0, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, zero_add,
        show k + 1 - 1 = k by omega]
      linear_combination (-(X * P * (X * P) ^ k)) * Pq
  have := uniq (fun h => Φ h - P * (X * P) ^ h) (fun h => by
    have e1 := Φ_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)


lemma SW_mul (c : ℕ) (f : List Step → ℕ) (n : ℕ) :
    SW (fun p => c * f p) n = c * SW f n := by
  simp [SW, List.sum_map_mul_left]

open Classical in
lemma a_eq_SW (n : ℕ) : a n = SW (fun p => if W 0 p then levelArea 0 p else 0) n := by
  have hs : {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} =
      ↑((ws n).toFinset.filter (fun p => IsMotzkin 0 p ∧ NoPeak p)) := by
    ext p
    simp [mem_ws]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_filter, List.sum_toFinset _ (nodup_ws n)]
  unfold SW
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases hp : IsMotzkin 0 p ∧ NoPeak p
  · rw [if_pos hp, if_pos (show W 0 p from hp)]
  · rw [if_neg hp, if_neg (show ¬ W 0 p from hp)]

/-- The weight of an H step at height `h` (its area). -/
def wt (h : ℕ) : ℕ := h

open Classical in
/-- The total statistic over the peakless paths of length `m` from height `h`. -/
noncomputable def t (m h : ℕ) : ℕ := SW (fun p => if W h p then levelArea h p else 0) m

open Classical in
/-- The same for the paths that start with an up step. -/
noncomputable def tU (m h : ℕ) : ℕ :=
  SW (fun p => if W h (Step.U :: p) then levelArea h (Step.U :: p) else 0) m

lemma t_zero (h : ℕ) : t 0 h = 0 := by
  classical
  simp [t, SW, ws, levelArea]

lemma tU_zero (h : ℕ) : tU 0 h = 0 := by
  classical
  simp [tU, SW, ws, W_U1]

open Classical in
lemma SW_H' (m h : ℕ) :
    SW (fun p => if W h (Step.H :: p) then levelArea h (Step.H :: p) else 0) m =
    wt h * g m h + t m h := by
  rw [g, t, ← SW_mul, ← SW_add]
  apply SW_congr; intro p
  by_cases hp : W h p
  · rw [if_pos ((W_H h p).2 hp), if_pos hp, if_pos hp]
    simp [levelArea, wt]
  · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp, if_neg hp, mul_zero]

lemma t_succ (m h : ℕ) : t (m + 1) h = tU m h + (wt h * g m h + t m h) +
    (if h = 0 then 0 else t m (h - 1)) := by
  classical
  rw [t, SW_succ, SW_H']
  have eD : SW (fun p => if W h (Step.D :: p) then levelArea h (Step.D :: p) else 0) m =
      (if h = 0 then 0 else t m (h - 1)) := by
    rcases h with _ | h
    · rw [if_pos rfl, SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
    · rw [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, t]
      apply SW_congr; intro p
      by_cases hp : W h p
      · rw [if_pos ((W_D h p).2 hp), if_pos hp]
        simp [levelArea]
      · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp]
  rw [eD]
  rfl

lemma tU_succ (m h : ℕ) : tU (m + 1) h + t m h = t (m + 1) (h + 1) := by
  classical
  have ht := t_succ m (h + 1)
  simp only [show h + 1 - 1 = h by omega, if_neg (show h + 1 ≠ 0 by omega)] at ht
  have eU : SW (fun p => if W h (Step.U :: Step.U :: p) then levelArea h (Step.U :: Step.U :: p)
      else 0) m = tU m (h + 1) := by
    rw [tU]
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.U :: p)
    · rw [if_pos ((W_UU h p).2 hp), if_pos hp]
      conv_lhs => rw [levelArea]
    · rw [if_neg (fun e => hp ((W_UU h p).1 e)), if_neg hp]
  have eH : SW (fun p => if W h (Step.U :: Step.H :: p) then levelArea h (Step.U :: Step.H :: p)
      else 0) m = wt (h + 1) * g m (h + 1) + t m (h + 1) := by
    rw [← SW_H']
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.H :: p)
    · rw [if_pos ((W_UH h p).2 hp), if_pos hp]
      conv_lhs => rw [levelArea]
    · rw [if_neg (fun e => hp ((W_UH h p).1 e)), if_neg hp]
  have eD : SW (fun p => if W h (Step.U :: Step.D :: p) then levelArea h (Step.U :: Step.D :: p)
      else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_UD h p)), SW_zero_fun]
  have htU : tU (m + 1) h = tU m (h + 1) + (wt (h + 1) * g m (h + 1) + t m (h + 1)) := by
    rw [tU, SW_succ, eU, eH, eD, add_zero]
  rw [htU, ht]

lemma t_one (h : ℕ) : t 1 h = wt h * g 0 h := by
  rw [t_succ, tU_zero, t_zero]
  split_ifs <;> simp [t_zero]

lemma t_two (m h : ℕ) :
    (t (m + 2) h : ℚ) = t (m + 1) (h + 1) + t (m + 1) h +
      (if h = 0 then 0 else (t (m + 1) (h - 1) : ℚ)) - t m h + (wt h : ℚ) * g (m + 1) h := by
  have e1 := t_succ (m + 1) h
  have e2 : (tU (m + 1) h : ℚ) + t m h = t (m + 1) (h + 1) := by exact_mod_cast tU_succ m h
  have e1' : (t (m + 2) h : ℚ) = tU (m + 1) h + ((wt h : ℚ) * g (m + 1) h + t (m + 1) h) +
      (if h = 0 then 0 else (t (m + 1) (h - 1) : ℚ)) := by
    rw [e1]; push_cast; split_ifs <;> simp
  rw [e1']
  linear_combination e2

/-- The generating function of the totals from height `h`. -/
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (t m h : ℚ)

lemma T_rec (h : ℕ) :
    T h = X * (T (h + 1) + T h + c2 h * T (h - 1) - X * T h) + C (wt h : ℚ) * (X * Φ h) := by
  ext n
  rcases n with _ | _ | m
  · simp [T, t_zero]
  · rw [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [T, Φ, coeff_mk, zero_add, t_one]
    push_cast
    unfold c2
    split_ifs <;> simp [t_zero]
  · rw [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [T, Φ, coeff_mk]
    rw [t_two]
    by_cases h0 : h = 0 <;> simp [c2, h0, coeff_succ_X_mul]

/-- The inverse of 1 - (xP)^2. -/
noncomputable def Ir : ℚ⟦X⟧ := (1 - (X * P) ^ 2)⁻¹

lemma hIr : (1 - (X * P) ^ 2) * Ir = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The quadratic part of the closed form. -/
noncomputable def g2 : ℚ⟦X⟧ := P * (X * P) * Ir

/-- The linear part of the closed form. -/
noncomputable def b2 : ℚ⟦X⟧ := P * (X * P) * (1 + (X * P) ^ 2) * Ir ^ 2

/-- The constant part of the closed form. -/
noncomputable def a2 : ℚ⟦X⟧ := 2 * X * P ^ 2 * (X * P) ^ 2 * Ir ^ 2

/-- Twice the totals from height `h`, in closed form. -/
noncomputable def Tc (h : ℕ) : ℚ⟦X⟧ :=
  (a2 + b2 * (h : ℚ⟦X⟧) + g2 * (h : ℚ⟦X⟧) ^ 2) * (X * P) ^ h

lemma Tc_rec (h : ℕ) : Tc h = X * (Tc (h + 1) + Tc h + c2 h * Tc (h - 1) - X * Tc h) +
    2 * (h : ℚ⟦X⟧) * X * (P * (X * P) ^ h) := by
  have w : ((1 - (X * P) ^ 2) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  rcases h with _ | k
  · simp only [Tc, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_add, one_pow]
    apply mul_right_cancel₀ w
    unfold a2 b2 g2
    linear_combination
      (P ^ 3 * X ^ 3 * (3 * Ir * P ^ 4 * X ^ 4 - 2 * Ir * P ^ 3 * X ^ 4 + 2 * Ir * P ^ 3 * X ^ 3
        - 2 * Ir * P ^ 3 * X ^ 2 - 2 * Ir * P ^ 2 * X ^ 2 + 2 * Ir * P * X ^ 2 - 2 * Ir * P * X
        + 2 * Ir * P - Ir - 2 * P ^ 2 * X ^ 2 + 2 * P * X ^ 2 - 2 * P * X + 2 * P - 2)) * hIr
      + (-2 * P ^ 3 * X ^ 3) * Pq
  · simp only [Tc, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, show k + 1 - 1 = k by omega]
    push_cast
    apply mul_right_cancel₀ w
    unfold a2 b2 g2
    linear_combination
      (P ^ 2 * X ^ 2 * (X * P) ^ k * (Ir * P ^ 6 * X ^ 6 * k + 4 * Ir * P ^ 6 * X ^ 6
        - Ir * P ^ 5 * X ^ 6 * k - 3 * Ir * P ^ 5 * X ^ 6 + Ir * P ^ 5 * X ^ 5 * k
        + 3 * Ir * P ^ 5 * X ^ 5 - Ir * P ^ 5 * X ^ 4 * k - 3 * Ir * P ^ 5 * X ^ 4
        + Ir * P ^ 4 * X ^ 4 * k + 2 * Ir * P ^ 3 * X ^ 4 - 2 * Ir * P ^ 3 * X ^ 3
        + 2 * Ir * P ^ 3 * X ^ 2 - Ir * P ^ 2 * X ^ 2 * k - 4 * Ir * P ^ 2 * X ^ 2
        + Ir * P * X ^ 2 * k + Ir * P * X ^ 2 - Ir * P * X * k - Ir * P * X + Ir * P * k + Ir * P
        - Ir * k + P ^ 4 * X ^ 4 * k ^ 2 + 3 * P ^ 4 * X ^ 4 * k - P ^ 3 * X ^ 4 * k ^ 2
        - P ^ 3 * X ^ 4 * k + 2 * P ^ 3 * X ^ 4 + P ^ 3 * X ^ 3 * k ^ 2 + P ^ 3 * X ^ 3 * k
        - 2 * P ^ 3 * X ^ 3 - P ^ 3 * X ^ 2 * k ^ 2 - P ^ 3 * X ^ 2 * k + 2 * P ^ 3 * X ^ 2
        - 6 * P ^ 2 * X ^ 2 * k - 8 * P ^ 2 * X ^ 2 + P * X ^ 2 * k ^ 2 + 3 * P * X ^ 2 * k
        + 2 * P * X ^ 2 - P * X * k ^ 2 - 3 * P * X * k - 2 * P * X + P * k ^ 2 + 3 * P * k
        + 2 * P - k ^ 2 - k)) * hIr
      + (P ^ 2 * X ^ 2 * (X * P) ^ k * (k + 2) * (P ^ 2 * X ^ 2 * k - P ^ 2 * X ^ 2 - k - 1)) * Pq

lemma T_eq (h : ℕ) : 2 * T h = Tc h := by
  have := uniq (fun h => 2 * T h - Tc h) (fun h => by
    have e1 := T_rec h
    have e3 := Tc_rec h
    rw [Φ_eq h] at e1
    simp only [wt, map_natCast] at e1
    linear_combination 2 * e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma T0_eq : T 0 = X * P ^ 2 * (X * P) ^ 2 * Ir ^ 2 := by
  have h := T_eq 0
  simp only [Tc, a2, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  have h4 : (2 : ℚ⟦X⟧) * (T 0 - X * P ^ 2 * (X * P) ^ 2 * Ir ^ 2) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg constantCoeff h'
    rw [← map_ofNat C 2, constantCoeff_C, map_zero] at this
    norm_num at this
  · exact sub_eq_zero.1 h'

/-- The equation of the entry's g has only one power series solution. -/
lemma T_uniq (T : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) : T = P := by
  have hP : P = 1 + X * P + X ^ 2 * P * (P - 1) := by linear_combination -Pq
  have hd : ∀ n : ℕ, X ^ n ∣ T - P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : T - P = X * ((T - P) + X * ((T - P) * (T + P - 1))) := by
        linear_combination hT - hP
      rw [e, pow_succ, mul_comm (X ^ n) X]
      exact mul_dvd_mul_left X (dvd_add ih (Dvd.dvd.mul_left (Dvd.dvd.mul_right ih _) _))
  have : T - P = 0 := by
    ext n
    have := (X_pow_dvd_iff.1 (hd (n + 1))) n (by omega)
    simpa using this
  exact sub_eq_zero.1 this

lemma G_eq (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1))
    (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 3 * T ^ 2) :
    G = X * P ^ 2 * (X * P) ^ 2 * Ir ^ 2 := by
  rw [T_uniq T hT] at hG
  have key : X * P ^ 2 * (X * P) ^ 2 * Ir ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) =
      X ^ 3 * P ^ 2 := by
    have w : ((1 - (X * P) ^ 2) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp at this
    apply mul_right_cancel₀ w
    linear_combination
      (-P ^ 4 * X ^ 3 * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1) * (Ir * P ^ 2 * X ^ 2 - Ir - 1)) * hIr
      + (-P ^ 2 * X ^ 3 * (P ^ 2 * X ^ 2 + P * X ^ 2 - P * X + P + 1)) * Pq
  have w : ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  exact mul_right_cancel₀ w (hG.trans key.symm)

lemma a_eq_coeff (F G : ℚ⟦X⟧) (hF : F = 1 + X * F + X ^ 2 * F * (F - 1))
    (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 3 * F ^ 2) (n : ℕ) :
    (a n : ℚ) = coeff n G := by
  rw [G_eq F G hF hG, ← T0_eq, T, coeff_mk, a_eq_SW]
  rfl

/-- The former edition's theorem: Mathar's recurrence for the coefficients of `G` (the proof is
the proof of oeis-a171849 on upstream main). -/
theorem pa_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 3 * T ^ 2 →
    ∀ n : ℕ, 10 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (-5 * (n : ℚ)) * coeff (n - 1) G +
        (-11 + 7 * (n : ℚ)) * coeff (n - 2) G + (20 - 6 * (n : ℚ)) * coeff (n - 3) G +
        (-31 + 13 * (n : ℚ)) * coeff (n - 4) G + (44 - 11 * (n : ℚ)) * coeff (n - 5) G +
        (-73 + 13 * (n : ℚ)) * coeff (n - 6) G + (28 - 6 * (n : ℚ)) * coeff (n - 7) G +
        (-45 + 7 * (n : ℚ)) * coeff (n - 8) G + (40 - 5 * (n : ℚ)) * coeff (n - 9) G +
        (-9 + (n : ℚ)) * coeff (n - 10) G = 0 := by
  intro T G hT hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Complete the square in the quadratic for T.
  generalize v : 2*X^2*T - (1-X+X^2) = V
  have hV : V^2 = 1-2*X-X^2-2*X^3+X^4 := by
    rw [← v]
    linear_combination -4*X^2*hT
  have h : 2*X*(1-2*X-X^2-2*X^3+X^4)*G = (1-X+X^2)*V+(1-X+X^2)^2-2*X^2 := by
    rw [← v]
    linear_combination 2*X*hG - 2*X^2*hT
  have d := congrArg (d⁄dX ℚ) h
  have e := congrArg (d⁄dX ℚ) hV
  simp [← map_ofNat C] at d e
  simp only [map_ofNat] at d e
  have key : d⁄dX ℚ G*(X-5*X^2+7*X^3-6*X^4+13*X^5-11*X^6+13*X^7-6*X^8+7*X^9-5*X^10+X^11) +
      G*(1-5*X+3*X^2+2*X^3+21*X^4-11*X^5+5*X^6-14*X^7+11*X^8-5*X^9+X^10) = 4*X^3-4*X^5 := by
    apply mul_left_cancel₀ (show (4 : ℚ⟦X⟧) ≠ 0 by rw [← map_ofNat C 4]; simp)
    let A : ℚ⟦X⟧ := 1-X+X^2
    let B : ℚ⟦X⟧ := 1-2*X-X^2-2*X^3+X^4
    linear_combination 2*A*B*d + A^2*(V*e - 2*d⁄dX ℚ V*hV) -
      (A*(-2-2*X-6*X^2+4*X^3)+2*B*(-1+2*X))*h
  have h := congrArg (coeff (m+10)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat C] at h ⊢ <;>
  linarith

theorem core_result : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 3 * T ^ 2 →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 10 ≤ n →
      (1 + (n : ℚ)) * (a n : ℚ) + (-5 * (n : ℚ)) * (a (n - 1) : ℚ) +
        (-11 + 7 * (n : ℚ)) * (a (n - 2) : ℚ) + (20 - 6 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (-31 + 13 * (n : ℚ)) * (a (n - 4) : ℚ) + (44 - 11 * (n : ℚ)) * (a (n - 5) : ℚ) +
        (-73 + 13 * (n : ℚ)) * (a (n - 6) : ℚ) + (28 - 6 * (n : ℚ)) * (a (n - 7) : ℚ) +
        (-45 + 7 * (n : ℚ)) * (a (n - 8) : ℚ) + (40 - 5 * (n : ℚ)) * (a (n - 9) : ℚ) +
        (-9 + (n : ℚ)) * (a (n - 10) : ℚ) = 0) := by
  intro T G hT hG
  refine ⟨a_eq_coeff T G hT hG, fun n hn => ?_⟩
  simp only [a_eq_coeff T G hT hG]
  exact pa_rec T G hT hG n hn

end OMA.P_oeis_a171849_c2

open OMA.S_oeis_a171849_c2 OMA.P_oeis_a171849_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171849_c2.main := core_result
