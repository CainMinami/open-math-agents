import OMAStatements.S_oeis_a171851_c2
import Mathlib

namespace OMA.P_oeis_a171851_c2

open OMA.S_oeis_a171851_c2 PowerSeries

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
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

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


/-- The statistic with integer weights: a U or H step from height h counts h, a D step from
height h + 1 counts h. -/
def ms : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => h + ms (h + 1) p
  | h, Step.H :: p => h + ms h p
  | 0, Step.D :: p => ms 0 p
  | h + 1, Step.D :: p => h + ms h p

theorem area2_eq : ∀ (p : List Step) (h : ℕ), IsMotzkin h p →
    area2 h p = 2 * ms h p + 2 * ups p + h
  | [], h, hp => by
    simp only [IsMotzkin] at hp
    subst hp
    simp [area2, ms, ups]
  | Step.U :: p, h, hp => by
    have := area2_eq p (h + 1) hp
    simp only [area2, ms, ups, this]
    ring
  | Step.H :: p, h, hp => by
    have := area2_eq p h hp
    simp only [area2, ms, ups, this]
    ring
  | Step.D :: _, 0, hp => by simp [IsMotzkin] at hp
  | Step.D :: p, h + 1, hp => by
    have := area2_eq p h hp
    simp only [area2, ms, ups, this]
    ring

open Classical in
lemma a_eq_SW (n : ℕ) : a n = (SW (fun p => if W 0 p then ms 0 p else 0) n : ℚ) := by
  have hs : {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} =
      ↑((ws n).toFinset.filter (fun p => IsMotzkin 0 p ∧ NoPeak p)) := by
    ext p
    simp [mem_ws]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_filter, List.sum_toFinset _ (nodup_ws n)]
  unfold SW
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  by_cases hp : IsMotzkin 0 p ∧ NoPeak p
  · rw [if_pos hp, if_pos (show W 0 p from hp), area2_eq p 0 hp.1]
    push_cast
    ring
  · rw [if_neg hp, if_neg (show ¬ W 0 p from hp)]
    simp

open Classical in
/-- The total statistic over the peakless paths of length `m` from height `h`. -/
noncomputable def t (m h : ℕ) : ℕ := SW (fun p => if W h p then ms h p else 0) m

open Classical in
/-- The same for the paths that start with an up step. -/
noncomputable def tU (m h : ℕ) : ℕ :=
  SW (fun p => if W h (Step.U :: p) then ms h (Step.U :: p) else 0) m

lemma t_zero (h : ℕ) : t 0 h = 0 := by
  classical
  simp [t, SW, ws, ms]

lemma tU_zero (h : ℕ) : tU 0 h = 0 := by
  classical
  simp [tU, SW, ws, W_U1]

open Classical in
lemma SW_H' (m h : ℕ) : SW (fun p => if W h (Step.H :: p) then ms h (Step.H :: p) else 0) m =
    h * g m h + t m h := by
  rw [g, t, ← SW_mul, ← SW_add]
  apply SW_congr; intro p
  by_cases hp : W h p
  · rw [if_pos ((W_H h p).2 hp), if_pos hp, if_pos hp]
    simp [ms]
  · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp, if_neg hp, mul_zero]

lemma t_succ (m h : ℕ) : t (m + 1) h = tU m h + (h * g m h + t m h) +
    (if h = 0 then 0 else (h - 1) * g m (h - 1) + t m (h - 1)) := by
  classical
  rw [t, SW_succ, SW_H']
  have eD : SW (fun p => if W h (Step.D :: p) then ms h (Step.D :: p) else 0) m =
      (if h = 0 then 0 else (h - 1) * g m (h - 1) + t m (h - 1)) := by
    rcases h with _ | h
    · rw [if_pos rfl, SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
    · rw [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, g, t, ← SW_mul,
        ← SW_add]
      apply SW_congr; intro p
      by_cases hp : W h p
      · rw [if_pos ((W_D h p).2 hp), if_pos hp, if_pos hp]
        simp [ms]
      · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp, if_neg hp, mul_zero]
  rw [eD]
  rfl

lemma tU_succ (m h : ℕ) : tU (m + 1) h =
    (h * gU m (h + 1) + tU m (h + 1)) + ((h + (h + 1)) * g m (h + 1) + t m (h + 1)) := by
  classical
  have eU : SW (fun p => if W h (Step.U :: Step.U :: p) then ms h (Step.U :: Step.U :: p)
      else 0) m = h * gU m (h + 1) + tU m (h + 1) := by
    rw [tU, gU, ← SW_mul, ← SW_add]
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.U :: p)
    · rw [if_pos ((W_UU h p).2 hp), if_pos hp, if_pos hp]
      conv_lhs => rw [ms]
      ring
    · rw [if_neg (fun e => hp ((W_UU h p).1 e)), if_neg hp, if_neg hp, mul_zero]
  have eH : SW (fun p => if W h (Step.U :: Step.H :: p) then ms h (Step.U :: Step.H :: p)
      else 0) m = (h + (h + 1)) * g m (h + 1) + t m (h + 1) := by
    rw [t, g, ← SW_mul, ← SW_add]
    apply SW_congr; intro p
    by_cases hp : W (h + 1) p
    · rw [if_pos ((W_UH h p).2 ((W_H (h + 1) p).2 hp)), if_pos hp, if_pos hp]
      simp [ms]
      ring
    · rw [if_neg (fun e => hp ((W_H (h + 1) p).1 ((W_UH h p).1 e))), if_neg hp, if_neg hp,
        mul_zero]
  have eD : SW (fun p => if W h (Step.U :: Step.D :: p) then ms h (Step.U :: Step.D :: p)
      else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_UD h p)), SW_zero_fun]
  rw [tU, SW_succ, eU, eH, eD, add_zero]

lemma t_one (h : ℕ) : t 1 h = 0 := by
  rw [t_succ, tU_zero, t_zero, g_zero]
  rcases h with _ | _ | h <;> simp [t_zero, g_zero]

lemma t_two (m h : ℕ) :
    (t (m + 2) h : ℚ) = t (m + 1) (h + 1) + t (m + 1) h +
      (if h = 0 then 0 else (t (m + 1) (h - 1) : ℚ)) - t m h + (h : ℚ) * g (m + 1) (h + 1) +
      (h : ℚ) * g (m + 1) h + (if h = 0 then 0 else ((h : ℚ) - 1) * g (m + 1) (h - 1)) -
      2 * (h : ℚ) * g m h := by
  have e1 := t_succ (m + 1) h
  have e2 := tU_succ m h
  have e3 := t_succ m (h + 1)
  have e4 := g_succ m (h + 1)
  simp only [show h + 1 - 1 = h by omega, if_neg (show h + 1 ≠ 0 by omega)] at e3 e4
  have e2' : (tU (m + 1) h : ℚ) = (h : ℚ) * gU m (h + 1) + tU m (h + 1) +
      (((h : ℚ) + (h + 1)) * g m (h + 1) + t m (h + 1)) := by
    rw [e2]; push_cast; ring
  have e3' : (t (m + 1) (h + 1) : ℚ) = tU m (h + 1) + (((h : ℚ) + 1) * g m (h + 1) + t m (h + 1))
      + ((h : ℚ) * g m h + t m h) := by
    rw [e3]; push_cast; ring
  have e4' : (g (m + 1) (h + 1) : ℚ) = gU m (h + 1) + g m (h + 1) + g m h := by
    rw [e4]; push_cast; ring
  rcases h with _ | k
  · have e1' : (t (m + 2) 0 : ℚ) = tU (m + 1) 0 + ((0 : ℚ) * g (m + 1) 0 + t (m + 1) 0) := by
      rw [e1]; simp
    simp only [if_true, Nat.cast_zero] at e2' e3' e4' ⊢
    rw [e1']
    linear_combination e2' - e3'
  · have e1' : (t (m + 2) (k + 1) : ℚ) = tU (m + 1) (k + 1) + (((k : ℚ) + 1) * g (m + 1) (k + 1)
        + t (m + 1) (k + 1)) + ((k : ℚ) * g (m + 1) k + t (m + 1) k) := by
      rw [e1]; simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega]
      push_cast; ring
    simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega]
    push_cast at e2' e3' e4' ⊢
    rw [e1']
    linear_combination e2' - e3' - ((k : ℚ) + 1) * e4'

/-- The generating function of the totals from height `h`. -/
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (t m h : ℚ)

lemma T_rec (h : ℕ) :
    T h = X * (T (h + 1) + T h + c2 h * T (h - 1) - X * T h + C (h : ℚ) * Φ (h + 1)
      + C (h : ℚ) * Φ h + c2 h * (C ((h : ℚ) - 1) * Φ (h - 1)) - X * (C (2 * (h : ℚ)) * Φ h)) := by
  ext n
  rcases n with _ | _ | m
  · simp [T, t_zero]
  · rw [coeff_succ_X_mul]
    simp only [T, Φ, coeff_mk, zero_add, t_one, map_add, map_sub, coeff_C_mul, coeff_zero_X_mul,
      Nat.cast_zero]
    unfold c2
    rcases h with _ | _ | h <;> simp [t_zero, g_zero]
  · rw [coeff_succ_X_mul]
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, T, Φ, coeff_mk]
    rw [t_two]
    by_cases h0 : h = 0
    · subst h0; simp [c2]
    · have hc : ∀ F : ℚ⟦X⟧, coeff (m + 1) (c2 h * ((C (h : ℚ) - C 1) * F)) =
          ((h : ℚ) - 1) * coeff (m + 1) F := fun F => by
        simp only [c2, if_neg h0, one_mul, ← map_sub, coeff_C_mul]
      rw [hc]
      simp only [c2, if_neg h0, one_mul, coeff_mk]

/-- The inverse of 1 - (xP)^2. -/
noncomputable def Ir : ℚ⟦X⟧ := (1 - (X * P) ^ 2)⁻¹

lemma hIr : (1 - (X * P) ^ 2) * Ir = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The quadratic part of the closed form. -/
noncomputable def G2 : ℚ⟦X⟧ := P * ((X * P) ^ 2 + X * P + 1 - 2 * X * (X * P)) * Ir

/-- The linear part of the closed form. -/
noncomputable def B2 : ℚ⟦X⟧ := (G2 * (1 + (X * P) ^ 2) - 2 * P) * Ir

/-- The constant part of the closed form. -/
noncomputable def A2 : ℚ⟦X⟧ := P * X * (X * P) * (B2 + G2)

/-- Twice the totals from height `h`, in closed form. -/
noncomputable def Tc (h : ℕ) : ℚ⟦X⟧ :=
  (A2 + B2 * (h : ℚ⟦X⟧) + G2 * (h : ℚ⟦X⟧) ^ 2) * (X * P) ^ h

lemma Tc_rec (h : ℕ) : Tc h = X * (Tc (h + 1) + Tc h + c2 h * Tc (h - 1) - X * Tc h
    + 2 * ((h : ℚ⟦X⟧) * (P * (X * P) ^ (h + 1))) + 2 * ((h : ℚ⟦X⟧) * (P * (X * P) ^ h))
    + c2 h * (2 * (((h : ℚ⟦X⟧) - 1) * (P * (X * P) ^ (h - 1))))
    - X * (2 * (2 * (h : ℚ⟦X⟧)) * (P * (X * P) ^ h))) := by
  have w : ((1 - (X * P) ^ 2) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  rcases h with _ | k
  · simp only [Tc, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_add, one_pow, sub_zero]
    apply mul_right_cancel₀ w
    unfold A2 B2 G2
    linear_combination
      (P^2 * X^2 * (P^2 * X^2 - P * X^2 + P * X - P + 1) * (Ir * P^6 * X^6 - 2 * Ir * P^5 * X^6 +
          Ir * P^5 * X^5 + Ir * P^4 * X^4 - Ir * P^2 * X^2 + 2 * Ir * P * X^2 - Ir * P * X
          - Ir - 4 * P^2 * X^2 + 4 * P * X^2 - 2 * P * X)) * hIr
      + (-2 * P^3 * X^3 * (2 * P * X - 2 * X + 1)) * Pq
  · simp only [Tc, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, show k + 1 - 1 = k by omega]
    push_cast
    apply mul_right_cancel₀ w
    unfold A2 B2 G2
    linear_combination
      (P * X * (X * P) ^ k * (Ir * P^10 * X^10 - 3 * Ir * P^9 * X^10 + 2 * Ir * P^9 * X^9 - Ir *
          P^9 * X^8 + 2 * Ir * P^8 * X^10 - 3 * Ir * P^8 * X^9 + Ir * P^8 * X^8 * k + 7 *
          Ir * P^8 * X^8 - Ir * P^8 * X^7 - 3 * Ir * P^7 * X^8 * k - 8 * Ir * P^7 * X^8 +
          2 * Ir * P^7 * X^7 * k + 5 * Ir * P^7 * X^7 - Ir * P^7 * X^6 * k - 2 * Ir * P^7
          * X^6 + 2 * Ir * P^6 * X^8 * k + 2 * Ir * P^6 * X^8 - 3 * Ir * P^6 * X^7 * k - 3
          * Ir * P^6 * X^7 + 5 * Ir * P^6 * X^6 * k + 5 * Ir * P^6 * X^6 - Ir * P^6 * X^5
          * k - Ir * P^6 * X^5 - 3 * Ir * P^5 * X^6 * k + 2 * Ir * P^5 * X^6 + 2 * Ir *
          P^5 * X^5 * k - Ir * P^5 * X^5 - Ir * P^5 * X^4 * k - 2 * Ir * P^4 * X^6 + 3 *
          Ir * P^4 * X^5 - 7 * Ir * P^4 * X^4 + Ir * P^4 * X^3 + 3 * Ir * P^3 * X^4 * k +
          8 * Ir * P^3 * X^4 - 2 * Ir * P^3 * X^3 * k - 5 * Ir * P^3 * X^3 + Ir * P^3 *
          X^2 * k + 2 * Ir * P^3 * X^2 - 2 * Ir * P^2 * X^4 * k - 2 * Ir * P^2 * X^4 + 3 *
          Ir * P^2 * X^3 * k + 3 * Ir * P^2 * X^3 - 5 * Ir * P^2 * X^2 * k - 6 * Ir * P^2
          * X^2 + Ir * P^2 * X * k + Ir * P^2 * X + 3 * Ir * P * X^2 * k + Ir * P * X^2 -
          2 * Ir * P * X * k - Ir * P * X + Ir * P * k + Ir * P - Ir * k + P^6 * X^6 * k^2
          + 3 * P^6 * X^6 * k - 2 * P^6 * X^6 - 3 * P^5 * X^6 * k^2 - 7 * P^5 * X^6 * k +
          4 * P^5 * X^6 + 2 * P^5 * X^5 * k^2 + 4 * P^5 * X^5 * k - 4 * P^5 * X^5 - P^5 *
          X^4 * k^2 - P^5 * X^4 * k + 4 * P^5 * X^4 + 2 * P^4 * X^6 * k^2 + 2 * P^4 * X^6
          * k - 4 * P^4 * X^6 - 3 * P^4 * X^5 * k^2 - 3 * P^4 * X^5 * k + 6 * P^4 * X^5 +
          4 * P^4 * X^4 * k^2 - 2 * P^4 * X^4 * k - 18 * P^4 * X^4 - P^4 * X^3 * k^2 - P^4
          * X^3 * k + 2 * P^4 * X^3 + 16 * P^3 * X^4 * k + 20 * P^3 * X^4 - 10 * P^3 * X^3
          * k - 12 * P^3 * X^3 + 4 * P^3 * X^2 * k + 4 * P^3 * X^2 - 2 * P^2 * X^4 * k^2 -
          6 * P^2 * X^4 * k - 4 * P^2 * X^4 + 3 * P^2 * X^3 * k^2 + 9 * P^2 * X^3 * k + 6
          * P^2 * X^3 - 4 * P^2 * X^2 * k^2 - 16 * P^2 * X^2 * k - 8 * P^2 * X^2 + P^2 * X
          * k^2 + 3 * P^2 * X * k + 2 * P^2 * X + 3 * P * X^2 * k^2 + 3 * P * X^2 * k - 2
          * P * X * k^2 - 2 * P * X * k + P * k^2 + P * k - k^2 + k)) * hIr
      + (P * X * (X * P) ^ k * (P^4 * X^4 * k^2 + P^4 * X^4 * k - 4 * P^4 * X^4 - 2 * P^3 * X^4 *
          k^2 - 2 * P^3 * X^4 * k + 4 * P^3 * X^4 + P^3 * X^3 * k^2 + P^3 * X^3 * k - 2 *
          P^3 * X^3 - 4 * P^2 * X^2 * k - 4 * P^2 * X^2 + 2 * P * X^2 * k^2 + 6 * P * X^2
          * k + 4 * P * X^2 - P * X * k^2 - 3 * P * X * k - 2 * P * X - k^2 - k)) * Pq

lemma T_eq (h : ℕ) : 2 * T h = Tc h := by
  have := uniq (fun h => 2 * T h - Tc h) (fun h => by
    have e1 := T_rec h
    have e3 := Tc_rec h
    rw [Φ_eq h, Φ_eq (h + 1), Φ_eq (h - 1)] at e1
    simp only [map_natCast, map_sub, map_one, map_mul, map_ofNat] at e1
    linear_combination 2 * e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma T0_eq : 2 * T 0 = A2 := by
  have h := T_eq 0
  simp only [Tc, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact h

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

lemma G_eq (F G : ℚ⟦X⟧) (hF : F = 1 + X * F + X ^ 2 * F * (F - 1))
    (hG : G * (1 - X + X ^ 2 - 2 * X ^ 2 * F) ^ 2 = X ^ 3 * F ^ 2 * (1 - 2 * X + 2 * X * F)) :
    2 * G = 2 * T 0 := by
  rw [T_uniq F hF] at hG
  have key : A2 * (1 - X + X ^ 2 - 2 * X ^ 2 * P) ^ 2 = 2 * (X ^ 3 * P ^ 2 * (1 - 2 * X + 2 * X * P)) := by
    have w : ((1 - (X * P) ^ 2) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp at this
    apply mul_right_cancel₀ w
    unfold A2 B2 G2
    linear_combination
      (-P^3 * X^2 * (2 * P * X^2 - X^2 + X - 1)^2 * (Ir * P^6 * X^6 - 2 * Ir * P^5 * X^6 + Ir *
          P^5 * X^5 + Ir * P^4 * X^4 - Ir * P^2 * X^2 + 2 * Ir * P * X^2 - Ir * P * X - Ir
          - 4 * P^2 * X^2 + 4 * P * X^2 - 2 * P * X)) * hIr
      + (2 * P^2 * X^3 * (2 * P * X - 2 * X + 1) * (3 * P^2 * X^2 - P * X^2 + P * X - P - 1)) * Pq
  have w : ((1 - X + X ^ 2 - 2 * X ^ 2 * P) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  rw [T0_eq]
  apply mul_right_cancel₀ w
  rw [key, mul_assoc, hG]

lemma a_eq_coeff (F G : ℚ⟦X⟧) (hF : F = 1 + X * F + X ^ 2 * F * (F - 1))
    (hG : G * (1 - X + X ^ 2 - 2 * X ^ 2 * F) ^ 2 = X ^ 3 * F ^ 2 * (1 - 2 * X + 2 * X * F))
    (n : ℕ) : a n = coeff n G := by
  have h2 : G = T 0 := by
    have e := G_eq F G hF hG
    have h4 : (2 : ℚ⟦X⟧) * (G - T 0) = 0 := by linear_combination e
    rcases mul_eq_zero.1 h4 with h' | h'
    · exfalso
      have := congrArg constantCoeff h'
      rw [← map_ofNat C 2, constantCoeff_C, map_zero] at this
      norm_num at this
    · exact sub_eq_zero.1 h'
  rw [h2, T, coeff_mk, a_eq_SW]
  rfl

namespace A171851Aux

open PowerSeries

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key (G : ℚ⟦X⟧)
    (hP : (2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : ℚ⟦X⟧) * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    (-2176 * X ^ 2 + 10968 * X ^ 3 - 13408 * X ^ 4 + 4528 * X ^ 5 - 23936 * X ^ 6 + 24904 * X ^ 7 - 4352 * X ^ 8 + 13232 * X ^ 9 - 11232 * X ^ 10 + 2264 * X ^ 11) * derivative ℚ (derivative ℚ G) + (6306 * X - 22885 * X ^ 2 + 24576 * X ^ 3 - 5762 * X ^ 4 - 50314 * X ^ 5 + 30569 * X ^ 6 - 20028 * X ^ 7 + 67814 * X ^ 8 - 60530 * X ^ 9 + 14099 * X ^ 10) * derivative ℚ G + (25668 - 104073 * X + 74306 * X ^ 2 + 12890 * X ^ 3 + 100740 * X ^ 4 - 82551 * X ^ 5 - 40104 * X ^ 6 + 63582 * X ^ 7 - 38066 * X ^ 8 + 9571 * X ^ 9) * G =
      31530 * X ^ 3 - 7800 * X ^ 4 + 3090 * X ^ 5 := by
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := dnum 2
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := dnum 4
  have d6 : derivative ℚ (6 : ℚ⟦X⟧) = 0 := dnum 6
  have d8 : derivative ℚ (8 : ℚ⟦X⟧) = 0 := dnum 8
  have d9 : derivative ℚ (9 : ℚ⟦X⟧) = 0 := dnum 9
  have d10 : derivative ℚ (10 : ℚ⟦X⟧) = 0 := dnum 10
  have d11 : derivative ℚ (11 : ℚ⟦X⟧) = 0 := dnum 11
  have d12 : derivative ℚ (12 : ℚ⟦X⟧) = 0 := dnum 12
  have d16 : derivative ℚ (16 : ℚ⟦X⟧) = 0 := dnum 16
  have d18 : derivative ℚ (18 : ℚ⟦X⟧) = 0 := dnum 18
  have d20 : derivative ℚ (20 : ℚ⟦X⟧) = 0 := dnum 20
  have d22 : derivative ℚ (22 : ℚ⟦X⟧) = 0 := dnum 22
  have d32 : derivative ℚ (32 : ℚ⟦X⟧) = 0 := dnum 32
  have d36 : derivative ℚ (36 : ℚ⟦X⟧) = 0 := dnum 36
  have d42 : derivative ℚ (42 : ℚ⟦X⟧) = 0 := dnum 42
  have d48 : derivative ℚ (48 : ℚ⟦X⟧) = 0 := dnum 48
  have d55 : derivative ℚ (55 : ℚ⟦X⟧) = 0 := dnum 55
  have d66 : derivative ℚ (66 : ℚ⟦X⟧) = 0 := dnum 66
  have d72 : derivative ℚ (72 : ℚ⟦X⟧) = 0 := dnum 72
  have hp0 : (2 * (X * X * X) - 1 * (X * X * X * X) + 2 * (X * X * X * X * X) : ℚ⟦X⟧) + (-2 + 9 * X - 10 * (X * X) + 6 * (X * X * X) - 18 * (X * X * X * X) + 11 * (X * X * X * X * X) - 8 * (X * X * X * X * X * X) + 6 * (X * X * X * X * X * X * X) - 4 * (X * X * X * X * X * X * X * X) + 1 * (X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G + (1 * (X * X) - 4 * (X * X * X) + 2 * (X * X * X * X) + 11 * (X * X * X * X * X * X) + 2 * (X * X * X * X * X * X * X * X) - 4 * (X * X * X * X * X * X * X * X * X) + 1 * (X * X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G * G = 0 := by linear_combination hP
  have hL1 : derivative ℚ ((2 * (X * X * X) - 1 * (X * X * X * X) + 2 * (X * X * X * X * X) : ℚ⟦X⟧) + (-2 + 9 * X - 10 * (X * X) + 6 * (X * X * X) - 18 * (X * X * X * X) + 11 * (X * X * X * X * X) - 8 * (X * X * X * X * X * X) + 6 * (X * X * X * X * X * X * X) - 4 * (X * X * X * X * X * X * X * X) + 1 * (X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G + (1 * (X * X) - 4 * (X * X * X) + 2 * (X * X * X * X) + 11 * (X * X * X * X * X * X) + 2 * (X * X * X * X * X * X * X * X) - 4 * (X * X * X * X * X * X * X * X * X) + 1 * (X * X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G * G) =
      (6 * X ^ 2 - 4 * X ^ 3 + 10 * X ^ 4 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * (derivative ℚ G) + (9 - 20 * X + 18 * X ^ 2 - 72 * X ^ 3 + 55 * X ^ 4 - 48 * X ^ 5 + 42 * X ^ 6 - 32 * X ^ 7 + 9 * X ^ 8 : ℚ⟦X⟧) * G + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * G * (derivative ℚ G) + (2 * X - 12 * X ^ 2 + 8 * X ^ 3 + 66 * X ^ 5 + 16 * X ^ 7 - 36 * X ^ 8 + 10 * X ^ 9 : ℚ⟦X⟧) * G ^ 2 := by
    simp [Derivation.leibniz, d2, d4, d6, d8, d9, d10, d11, d18]
    ring
  have hd1 : (6 * X ^ 2 - 4 * X ^ 3 + 10 * X ^ 4 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * (derivative ℚ G) + (9 - 20 * X + 18 * X ^ 2 - 72 * X ^ 3 + 55 * X ^ 4 - 48 * X ^ 5 + 42 * X ^ 6 - 32 * X ^ 7 + 9 * X ^ 8 : ℚ⟦X⟧) * G + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * G * (derivative ℚ G) + (2 * X - 12 * X ^ 2 + 8 * X ^ 3 + 66 * X ^ 5 + 16 * X ^ 7 - 36 * X ^ 8 + 10 * X ^ 9 : ℚ⟦X⟧) * G ^ 2 = 0 := by rw [← hL1, hp0, map_zero]
  have hp1 : (6 * (X * X) - 4 * (X * X * X) + 10 * (X * X * X * X) : ℚ⟦X⟧) + (-2 + 9 * X - 10 * (X * X) + 6 * (X * X * X) - 18 * (X * X * X * X) + 11 * (X * X * X * X * X) - 8 * (X * X * X * X * X * X) + 6 * (X * X * X * X * X * X * X) - 4 * (X * X * X * X * X * X * X * X) + 1 * (X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * (derivative ℚ G) + (9 - 20 * X + 18 * (X * X) - 72 * (X * X * X) + 55 * (X * X * X * X) - 48 * (X * X * X * X * X) + 42 * (X * X * X * X * X * X) - 32 * (X * X * X * X * X * X * X) + 9 * (X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G + (2 * (X * X) - 8 * (X * X * X) + 4 * (X * X * X * X) + 22 * (X * X * X * X * X * X) + 4 * (X * X * X * X * X * X * X * X) - 8 * (X * X * X * X * X * X * X * X * X) + 2 * (X * X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G * (derivative ℚ G) + (2 * X - 12 * (X * X) + 8 * (X * X * X) + 66 * (X * X * X * X * X) + 16 * (X * X * X * X * X * X * X) - 36 * (X * X * X * X * X * X * X * X) + 10 * (X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G * G = 0 := by linear_combination hd1
  have hL2 : derivative ℚ ((6 * (X * X) - 4 * (X * X * X) + 10 * (X * X * X * X) : ℚ⟦X⟧) + (-2 + 9 * X - 10 * (X * X) + 6 * (X * X * X) - 18 * (X * X * X * X) + 11 * (X * X * X * X * X) - 8 * (X * X * X * X * X * X) + 6 * (X * X * X * X * X * X * X) - 4 * (X * X * X * X * X * X * X * X) + 1 * (X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * (derivative ℚ G) + (9 - 20 * X + 18 * (X * X) - 72 * (X * X * X) + 55 * (X * X * X * X) - 48 * (X * X * X * X * X) + 42 * (X * X * X * X * X * X) - 32 * (X * X * X * X * X * X * X) + 9 * (X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G + (2 * (X * X) - 8 * (X * X * X) + 4 * (X * X * X * X) + 22 * (X * X * X * X * X * X) + 4 * (X * X * X * X * X * X * X * X) - 8 * (X * X * X * X * X * X * X * X * X) + 2 * (X * X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G * (derivative ℚ G) + (2 * X - 12 * (X * X) + 8 * (X * X * X) + 66 * (X * X * X * X * X) + 16 * (X * X * X * X * X * X * X) - 36 * (X * X * X * X * X * X * X * X) + 10 * (X * X * X * X * X * X * X * X * X) : ℚ⟦X⟧) * G * G) =
      (12 * X - 12 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * (derivative ℚ (derivative ℚ G)) + (18 - 40 * X + 36 * X ^ 2 - 144 * X ^ 3 + 110 * X ^ 4 - 96 * X ^ 5 + 84 * X ^ 6 - 64 * X ^ 7 + 18 * X ^ 8 : ℚ⟦X⟧) * (derivative ℚ G) + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * (derivative ℚ G) ^ 2 + (-20 + 36 * X - 216 * X ^ 2 + 220 * X ^ 3 - 240 * X ^ 4 + 252 * X ^ 5 - 224 * X ^ 6 + 72 * X ^ 7 : ℚ⟦X⟧) * G + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * G * (derivative ℚ (derivative ℚ G)) + (8 * X - 48 * X ^ 2 + 32 * X ^ 3 + 264 * X ^ 5 + 64 * X ^ 7 - 144 * X ^ 8 + 40 * X ^ 9 : ℚ⟦X⟧) * G * (derivative ℚ G) + (2 - 24 * X + 24 * X ^ 2 + 330 * X ^ 4 + 112 * X ^ 6 - 288 * X ^ 7 + 90 * X ^ 8 : ℚ⟦X⟧) * G ^ 2 := by
    simp [Derivation.leibniz, d2, d4, d6, d8, d9, d10, d11, d12, d16, d18, d20, d22, d32, d36, d42, d48, d55, d66, d72]
    ring
  have hd2 : (12 * X - 12 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * (derivative ℚ (derivative ℚ G)) + (18 - 40 * X + 36 * X ^ 2 - 144 * X ^ 3 + 110 * X ^ 4 - 96 * X ^ 5 + 84 * X ^ 6 - 64 * X ^ 7 + 18 * X ^ 8 : ℚ⟦X⟧) * (derivative ℚ G) + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * (derivative ℚ G) ^ 2 + (-20 + 36 * X - 216 * X ^ 2 + 220 * X ^ 3 - 240 * X ^ 4 + 252 * X ^ 5 - 224 * X ^ 6 + 72 * X ^ 7 : ℚ⟦X⟧) * G + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * G * (derivative ℚ (derivative ℚ G)) + (8 * X - 48 * X ^ 2 + 32 * X ^ 3 + 264 * X ^ 5 + 64 * X ^ 7 - 144 * X ^ 8 + 40 * X ^ 9 : ℚ⟦X⟧) * G * (derivative ℚ G) + (2 - 24 * X + 24 * X ^ 2 + 330 * X ^ 4 + 112 * X ^ 6 - 288 * X ^ 7 + 90 * X ^ 8 : ℚ⟦X⟧) * G ^ 2 = 0 := by rw [← hL2, hp1, map_zero]
  have hfull : ((-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * G) ^ 3 * ((-2176 * X ^ 2 + 10968 * X ^ 3 - 13408 * X ^ 4 + 4528 * X ^ 5 - 23936 * X ^ 6 + 24904 * X ^ 7 - 4352 * X ^ 8 + 13232 * X ^ 9 - 11232 * X ^ 10 + 2264 * X ^ 11) * derivative ℚ (derivative ℚ G) + (6306 * X - 22885 * X ^ 2 + 24576 * X ^ 3 - 5762 * X ^ 4 - 50314 * X ^ 5 + 30569 * X ^ 6 - 20028 * X ^ 7 + 67814 * X ^ 8 - 60530 * X ^ 9 + 14099 * X ^ 10) * derivative ℚ G + (25668 - 104073 * X + 74306 * X ^ 2 + 12890 * X ^ 3 + 100740 * X ^ 4 - 82551 * X ^ 5 - 40104 * X ^ 6 + 63582 * X ^ 7 - 38066 * X ^ 8 + 9571 * X ^ 9) * G - (31530 * X ^ 3 - 7800 * X ^ 4 + 3090 * X ^ 5)) = 0 := by
    linear_combination ((102672 - 1226832 * X + 5709252 * X ^ 2 - 12955008 * X ^ 3 + 15896904 * X ^ 4 - 16649236 * X ^ 5 + 19798188 * X ^ 6 + 6104972 * X ^ 7 - 61872352 * X ^ 8 + 113529708 * X ^ 9 - 214107176 * X ^ 10 + 332082944 * X ^ 11 - 417818856 * X ^ 12 + 528113100 * X ^ 13 - 575798276 * X ^ 14 + 590489332 * X ^ 15 - 568866048 * X ^ 16 + 498351572 * X ^ 17 - 409822568 * X ^ 18 + 310394512 * X ^ 19 - 215759064 * X ^ 20 + 138006356 * X ^ 21 - 77777812 * X ^ 22 + 39151388 * X ^ 23 - 17271008 * X ^ 24 + 5613636 * X ^ 25 - 1070972 * X ^ 26 + 86440 * X ^ 27 : ℚ⟦X⟧) + (-240160 * X ^ 2 + 2648336 * X ^ 3 - 10770656 * X ^ 4 + 18799808 * X ^ 5 - 13409264 * X ^ 6 + 15367152 * X ^ 7 - 25955152 * X ^ 8 - 39271360 * X ^ 9 + 110595984 * X ^ 10 - 122777760 * X ^ 11 + 280093344 * X ^ 12 - 385577536 * X ^ 13 + 399053392 * X ^ 14 - 544319440 * X ^ 15 + 509137040 * X ^ 16 - 500129216 * X ^ 17 + 462747056 * X ^ 18 - 366302880 * X ^ 19 + 277828000 * X ^ 20 - 201217856 * X ^ 21 + 126176304 * X ^ 22 - 68966928 * X ^ 23 + 36053424 * X ^ 24 - 16174784 * X ^ 25 + 4894608 * X ^ 26 - 817648 * X ^ 27 + 55968 * X ^ 28 : ℚ⟦X⟧) * G + (120080 * X ^ 4 - 1264128 * X ^ 5 + 4633184 * X ^ 6 - 6059344 * X ^ 7 + 1089712 * X ^ 8 - 6730192 * X ^ 9 + 13555776 * X ^ 10 + 29185072 * X ^ 11 - 40282912 * X ^ 12 + 16426816 * X ^ 13 - 125613536 * X ^ 14 + 128432688 * X ^ 15 - 96922384 * X ^ 16 + 224179344 * X ^ 17 - 141138752 * X ^ 18 + 165234832 * X ^ 19 - 169146784 * X ^ 20 + 104680192 * X ^ 21 - 96613152 * X ^ 22 + 72359696 * X ^ 23 - 36771536 * X ^ 24 + 22568432 * X ^ 25 - 13351936 * X ^ 26 + 4670736 * X ^ 27 - 817648 * X ^ 28 + 55968 * X ^ 29 : ℚ⟦X⟧) * G ^ 2) * hP +
      ((25224 * X - 396892 * X ^ 2 + 2606630 * X ^ 3 - 9431949 * X ^ 4 + 21971372 * X ^ 5 - 41045134 * X ^ 6 + 75569174 * X ^ 7 - 126741681 * X ^ 8 + 177344748 * X ^ 9 - 239738902 * X ^ 10 + 318197148 * X ^ 11 - 364429586 * X ^ 12 + 399108444 * X ^ 13 - 431379718 * X ^ 14 + 414782198 * X ^ 15 - 378774105 * X ^ 16 + 333543156 * X ^ 17 - 270281642 * X ^ 18 + 202946684 * X ^ 19 - 143815250 * X ^ 20 + 94479540 * X ^ 21 - 56211234 * X ^ 22 + 29890550 * X ^ 23 - 14358001 * X ^ 24 + 5968828 * X ^ 25 - 1833174 * X ^ 26 + 336758 * X ^ 27 - 26653 * X ^ 28 : ℚ⟦X⟧) + (-8704 * X ^ 4 + 117856 * X ^ 5 - 644144 * X ^ 6 + 1849312 * X ^ 7 - 3359968 * X ^ 8 + 5769376 * X ^ 9 - 11224560 * X ^ 10 + 16810688 * X ^ 11 - 19952544 * X ^ 12 + 29146656 * X ^ 13 - 37747552 * X ^ 14 + 35748640 * X ^ 15 - 41687136 * X ^ 16 + 45458528 * X ^ 17 - 37112432 * X ^ 18 + 34471360 * X ^ 19 - 30930784 * X ^ 20 + 22481248 * X ^ 21 - 15938144 * X ^ 22 + 11587296 * X ^ 23 - 7183520 * X ^ 24 + 3748832 * X ^ 25 - 1951984 * X ^ 26 + 940672 * X ^ 27 - 314848 * X ^ 28 + 58688 * X ^ 29 - 4528 * X ^ 30 : ℚ⟦X⟧) * (derivative ℚ G) + (-85264 * X ^ 3 + 1192112 * X ^ 4 - 6765652 * X ^ 5 + 20301368 * X ^ 6 - 38412280 * X ^ 7 + 66193216 * X ^ 8 - 128704340 * X ^ 9 + 199653504 * X ^ 10 - 241926536 * X ^ 11 + 348160680 * X ^ 12 - 464543032 * X ^ 13 + 452236520 * X ^ 14 - 518419128 * X ^ 15 + 582433232 * X ^ 16 - 485359220 * X ^ 17 + 450116960 * X ^ 18 - 411478648 * X ^ 19 + 306736664 * X ^ 20 - 218335256 * X ^ 21 + 161424920 * X ^ 22 - 102989800 * X ^ 23 + 54399664 * X ^ 24 - 28780852 * X ^ 25 + 14393008 * X ^ 26 - 4991400 * X ^ 27 + 954328 * X ^ 28 - 74916 * X ^ 29 : ℚ⟦X⟧) * G + (8704 * X ^ 6 - 113504 * X ^ 7 + 578688 * X ^ 8 - 1463872 * X ^ 9 + 2241536 * X ^ 10 - 3992544 * X ^ 11 + 8691968 * X ^ 12 - 11221696 * X ^ 13 + 11539584 * X ^ 14 - 22237632 * X ^ 15 + 26279808 * X ^ 16 - 17998656 * X ^ 17 + 31899392 * X ^ 18 - 32551648 * X ^ 19 + 17912064 * X ^ 20 - 26041152 * X ^ 21 + 22624128 * X ^ 22 - 11583936 * X ^ 23 + 11191424 * X ^ 24 - 8819392 * X ^ 25 + 4052736 * X ^ 26 - 2251744 * X ^ 27 + 1484288 * X ^ 28 - 593472 * X ^ 29 + 117376 * X ^ 30 - 9056 * X ^ 31 : ℚ⟦X⟧) * G * (derivative ℚ G) + (51336 * X ^ 5 - 686068 * X ^ 6 + 3595520 * X ^ 7 - 9386776 * X ^ 8 + 14770216 * X ^ 9 - 26221796 * X ^ 10 + 57846576 * X ^ 11 - 77560680 * X ^ 12 + 79966432 * X ^ 13 - 152951272 * X ^ 14 + 189880992 * X ^ 15 - 130779832 * X ^ 16 + 226404040 * X ^ 17 - 246893124 * X ^ 18 + 132905104 * X ^ 19 - 194266968 * X ^ 20 + 176585536 * X ^ 21 - 89848360 * X ^ 22 + 87007072 * X ^ 23 - 70809992 * X ^ 24 + 32893064 * X ^ 25 - 18231588 * X ^ 26 + 12278000 * X ^ 27 - 5024696 * X ^ 28 + 1013016 * X ^ 29 - 79444 * X ^ 30 : ℚ⟦X⟧) * G ^ 2) * hd1 +
      ((-8704 * X ^ 2 + 122208 * X ^ 3 - 711776 * X ^ 4 + 2271832 * X ^ 5 - 4727872 * X ^ 6 + 8377360 * X ^ 7 - 15202720 * X ^ 8 + 24097144 * X ^ 9 - 31668352 * X ^ 10 + 42102544 * X ^ 11 - 53958272 * X ^ 12 + 58368112 * X ^ 13 - 62232768 * X ^ 14 + 65052752 * X ^ 15 - 59822496 * X ^ 16 + 52438200 * X ^ 17 - 44578688 * X ^ 18 + 34833392 * X ^ 19 - 24833792 * X ^ 20 + 16907888 * X ^ 21 - 10750784 * X ^ 22 + 6054128 * X ^ 23 - 3060256 * X ^ 24 + 1425272 * X ^ 25 - 569600 * X ^ 26 + 166480 * X ^ 27 - 29344 * X ^ 28 + 2264 * X ^ 29 : ℚ⟦X⟧) + (17408 * X ^ 4 - 235712 * X ^ 5 + 1288288 * X ^ 6 - 3698624 * X ^ 7 + 6719936 * X ^ 8 - 11538752 * X ^ 9 + 22449120 * X ^ 10 - 33621376 * X ^ 11 + 39905088 * X ^ 12 - 58293312 * X ^ 13 + 75495104 * X ^ 14 - 71497280 * X ^ 15 + 83374272 * X ^ 16 - 90917056 * X ^ 17 + 74224864 * X ^ 18 - 68942720 * X ^ 19 + 61861568 * X ^ 20 - 44962496 * X ^ 21 + 31876288 * X ^ 22 - 23174592 * X ^ 23 + 14367040 * X ^ 24 - 7497664 * X ^ 25 + 3903968 * X ^ 26 - 1881344 * X ^ 27 + 629696 * X ^ 28 - 117376 * X ^ 29 + 9056 * X ^ 30 : ℚ⟦X⟧) * G + (-8704 * X ^ 6 + 113504 * X ^ 7 - 578688 * X ^ 8 + 1463872 * X ^ 9 - 2241536 * X ^ 10 + 3992544 * X ^ 11 - 8691968 * X ^ 12 + 11221696 * X ^ 13 - 11539584 * X ^ 14 + 22237632 * X ^ 15 - 26279808 * X ^ 16 + 17998656 * X ^ 17 - 31899392 * X ^ 18 + 32551648 * X ^ 19 - 17912064 * X ^ 20 + 26041152 * X ^ 21 - 22624128 * X ^ 22 + 11583936 * X ^ 23 - 11191424 * X ^ 24 + 8819392 * X ^ 25 - 4052736 * X ^ 26 + 2251744 * X ^ 27 - 1484288 * X ^ 28 + 593472 * X ^ 29 - 117376 * X ^ 30 + 9056 * X ^ 31 : ℚ⟦X⟧) * G ^ 2) * hd2
  have k2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := cnum 2
  have hPG : (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) + (2 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 + 22 * X ^ 6 + 4 * X ^ 8 - 8 * X ^ 9 + 2 * X ^ 10 : ℚ⟦X⟧) * G ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [h0, k2] at h'
  have h2 := (mul_eq_zero.mp hfull).resolve_left (pow_ne_zero 3 hPG)
  linear_combination h2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem keyC (G : ℚ⟦X⟧)
    (hP : (2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : ℚ⟦X⟧) * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    derivative ℚ (derivative ℚ G) * X * X * C (-2176) + derivative ℚ (derivative ℚ G) * X * X * X * C 10968 +
      derivative ℚ (derivative ℚ G) * X * X * X * X * C (-13408) + derivative ℚ (derivative ℚ G) * X * X * X * X * X * C 4528 +
      derivative ℚ (derivative ℚ G) * X * X * X * X * X * X * C (-23936) + derivative ℚ (derivative ℚ G) * X * X * X * X * X * X * X * C 24904 +
      derivative ℚ (derivative ℚ G) * X * X * X * X * X * X * X * X * C (-4352) + derivative ℚ (derivative ℚ G) * X * X * X * X * X * X * X * X * X * C 13232 +
      derivative ℚ (derivative ℚ G) * X * X * X * X * X * X * X * X * X * X * C (-11232) + derivative ℚ (derivative ℚ G) * X * X * X * X * X * X * X * X * X * X * X * C 2264 +
      derivative ℚ G * X * C 6306 + derivative ℚ G * X * X * C (-22885) +
      derivative ℚ G * X * X * X * C 24576 + derivative ℚ G * X * X * X * X * C (-5762) +
      derivative ℚ G * X * X * X * X * X * C (-50314) + derivative ℚ G * X * X * X * X * X * X * C 30569 +
      derivative ℚ G * X * X * X * X * X * X * X * C (-20028) + derivative ℚ G * X * X * X * X * X * X * X * X * C 67814 +
      derivative ℚ G * X * X * X * X * X * X * X * X * X * C (-60530) + derivative ℚ G * X * X * X * X * X * X * X * X * X * X * C 14099 +
      G * C 25668 + G * X * C (-104073) +
      G * X * X * C 74306 + G * X * X * X * C 12890 +
      G * X * X * X * X * C 100740 + G * X * X * X * X * X * C (-82551) +
      G * X * X * X * X * X * X * C (-40104) + G * X * X * X * X * X * X * X * C 63582 +
      G * X * X * X * X * X * X * X * X * C (-38066) + G * X * X * X * X * X * X * X * X * X * C 9571 =
      C 31530 * X * X * X + C (-7800) * X * X * X * X +
      C 3090 * X * X * X * X * X := by
  have h := key G hP h0
  simp only [map_ofNat, map_neg]
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rel (G : ℚ⟦X⟧)
    (hP : (2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : ℚ⟦X⟧) * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) (m : ℕ) :
    (-2176) * ((m : ℚ) + 11) * ((m : ℚ) + 10) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 10968 * ((m : ℚ) + 10) * ((m : ℚ) + 9) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-13408) * ((m : ℚ) + 9) * ((m : ℚ) + 8) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 4528 * ((m : ℚ) + 8) * ((m : ℚ) + 7) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-23936) * ((m : ℚ) + 7) * ((m : ℚ) + 6) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 24904 * ((m : ℚ) + 6) * ((m : ℚ) + 5) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-4352) * ((m : ℚ) + 5) * ((m : ℚ) + 4) * coeff (m + 1 + 1 + 1 + 1 + 1) G + 13232 * ((m : ℚ) + 4) * ((m : ℚ) + 3) * coeff (m + 1 + 1 + 1 + 1) G +
      (-11232) * ((m : ℚ) + 3) * ((m : ℚ) + 2) * coeff (m + 1 + 1 + 1) G + 2264 * ((m : ℚ) + 2) * ((m : ℚ) + 1) * coeff (m + 1 + 1) G +
      6306 * ((m : ℚ) + 11) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-22885) * ((m : ℚ) + 10) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      24576 * ((m : ℚ) + 9) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-5762) * ((m : ℚ) + 8) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-50314) * ((m : ℚ) + 7) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 30569 * ((m : ℚ) + 6) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-20028) * ((m : ℚ) + 5) * coeff (m + 1 + 1 + 1 + 1 + 1) G + 67814 * ((m : ℚ) + 4) * coeff (m + 1 + 1 + 1 + 1) G +
      (-60530) * ((m : ℚ) + 3) * coeff (m + 1 + 1 + 1) G + 14099 * ((m : ℚ) + 2) * coeff (m + 1 + 1) G +
      25668 * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-104073) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      74306 * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 12890 * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      100740 * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-82551) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-40104) * coeff (m + 1 + 1 + 1 + 1 + 1) G + 63582 * coeff (m + 1 + 1 + 1 + 1) G +
      (-38066) * coeff (m + 1 + 1 + 1) G + 9571 * coeff (m + 1 + 1) G = 0 := by
  have h := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte] at h
  push_cast at h
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem relE0 (G : ℚ⟦X⟧)
    (hP : (2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : ℚ⟦X⟧) * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    (-156672) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 614208 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-563136) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 135840 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-478720) * coeff (0 + 1 + 1 + 1 + 1 + 1) G + 298848 * coeff (0 + 1 + 1 + 1 + 1) G +
      (-26112) * coeff (0 + 1 + 1 + 1) G + 26464 * coeff (0 + 1 + 1) G +
      56754 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-183080) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      172032 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-34572) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-251570) * coeff (0 + 1 + 1 + 1 + 1 + 1) G + 122276 * coeff (0 + 1 + 1 + 1 + 1) G +
      (-60084) * coeff (0 + 1 + 1 + 1) G + 135628 * coeff (0 + 1 + 1) G +
      (-60530) * coeff (0 + 1) G + 25668 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-104073) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 74306 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      12890 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1) G + 100740 * coeff (0 + 1 + 1 + 1 + 1 + 1) G +
      (-82551) * coeff (0 + 1 + 1 + 1 + 1) G + (-40104) * coeff (0 + 1 + 1 + 1) G +
      63582 * coeff (0 + 1 + 1) G + (-38066) * coeff (0 + 1) G +
      9571 * coeff (0) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem relE1 (G : ℚ⟦X⟧)
    (hP : (2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : ℚ⟦X⟧) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : ℚ⟦X⟧) * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    (-195840) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 789696 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-750848) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 190176 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-718080) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1) G + 498080 * coeff (0 + 1 + 1 + 1 + 1 + 1) G +
      (-52224) * coeff (0 + 1 + 1 + 1 + 1) G + 79392 * coeff (0 + 1 + 1 + 1) G +
      (-22464) * coeff (0 + 1 + 1) G + 63060 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-205965) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 196608 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-40334) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + (-301884) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1) G +
      152845 * coeff (0 + 1 + 1 + 1 + 1 + 1) G + (-80112) * coeff (0 + 1 + 1 + 1 + 1) G +
      203442 * coeff (0 + 1 + 1 + 1) G + (-121060) * coeff (0 + 1 + 1) G +
      14099 * coeff (0 + 1) G + 25668 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-104073) * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 74306 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
      12890 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) G + 100740 * coeff (0 + 1 + 1 + 1 + 1 + 1 + 1) G +
      (-82551) * coeff (0 + 1 + 1 + 1 + 1 + 1) G + (-40104) * coeff (0 + 1 + 1 + 1 + 1) G +
      63582 * coeff (0 + 1 + 1 + 1) G + (-38066) * coeff (0 + 1 + 1) G +
      9571 * coeff (0 + 1) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h
  linear_combination h

end A171851Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The former edition's theorem: Mathar's recurrence for the coefficients of `G` (the proof is
the proof of oeis-a171851 on upstream main, with its helper namespace). -/
theorem pa_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * (1 - X + X ^ 2 - 2 * X ^ 2 * T) ^ 2 = X ^ 3 * T ^ 2 * (1 - 2 * X + 2 * X * T) →
    ∀ n : ℕ, 9 ≤ n →
      (25668 + 8482 * (n : ℚ) - 2176 * (n : ℚ) ^ 2) * coeff n G + (-59252 - 55789 * (n : ℚ) + 10968 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-55294 + 91616 * (n : ℚ) - 13408 * (n : ℚ) ^ 2) * coeff (n - 2) G + (84512 - 37458 * (n : ℚ) + 4528 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-176724 + 165110 * (n : ℚ) - 23936 * (n : ℚ) ^ 2) * coeff (n - 4) G + (511724 - 243375 * (n : ℚ) + 24904 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (-102720 + 36548 * (n : ℚ) - 4352 * (n : ℚ) ^ 2) * coeff (n - 6) G + (329876 - 130666 * (n : ℚ) + 13232 * (n : ℚ) ^ 2) * coeff (n - 7) G +
        (-362530 + 130414 * (n : ℚ) - 11232 * (n : ℚ) ^ 2) * coeff (n - 8) G + (86440 - 28917 * (n : ℚ) + 2264 * (n : ℚ) ^ 2) * coeff (n - 9) G = 0 := by
  intro T G hT hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := ⟨n - 9, by omega⟩
  have e1 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 1 = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  have e2 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 2 = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  have e3 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 3 = m + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  have e4 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 4 = m + 1 + 1 + 1 + 1 + 1 := rfl
  have e5 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 5 = m + 1 + 1 + 1 + 1 := rfl
  have e6 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 6 = m + 1 + 1 + 1 := rfl
  have e7 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 = m + 1 + 1 := rfl
  have e8 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 8 = m + 1 := rfl
  have e9 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 9 = m := rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have kn2 : constantCoeff (2 : PowerSeries ℚ) = 2 := A171851Aux.cnum 2
  have kn3 : constantCoeff (3 : PowerSeries ℚ) = 3 := A171851Aux.cnum 3
  have kn4 : constantCoeff (4 : PowerSeries ℚ) = 4 := A171851Aux.cnum 4
  have hN1 : ((1) + (-2) * X + (3) * X ^ 2 + (-4) * X ^ 2 * T + (-2) * X ^ 3 + (4) * X ^ 3 * T + (1) * X ^ 4 + (-4) * X ^ 4 * T + (4) * X ^ 4 * T ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [kn2, kn3, kn4] at h'
  have hM : ((-1 : PowerSeries ℚ) * X ^ 10) * (((1) + (-2) * X + (3) * X ^ 2 + (-4) * X ^ 2 * T + (-2) * X ^ 3 + (4) * X ^ 3 * T + (1) * X ^ 4 + (-4) * X ^ 4 * T + (4) * X ^ 4 * T ^ 2) ^ 2 * ((2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : PowerSeries ℚ) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : PowerSeries ℚ) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : PowerSeries ℚ) * G ^ 2)) = 0 := by
    linear_combination ((2) * X ^ 13 + (2) * X ^ 13 * T + (-9) * X ^ 14 + (-11) * X ^ 14 * T + (4) * X ^ 14 * T ^ 2 + (26) * X ^ 15 + (21) * X ^ 15 * T + (-28) * X ^ 15 * T ^ 2 + (-50) * X ^ 16 + (-29) * X ^ 16 * T + (73) * X ^ 16 * T ^ 2 + (-12) * X ^ 16 * T ^ 3 + (74) * X ^ 17 + (14) * X ^ 17 * T + (-108) * X ^ 17 * T ^ 2 + (56) * X ^ 17 * T ^ 3 + (-83) * X ^ 18 + (1) * X ^ 18 * T + (142) * X ^ 18 * T ^ 2 + (-76) * X ^ 18 * T ^ 3 + (4) * X ^ 18 * T ^ 4 + (74) * X ^ 19 + (-17) * X ^ 19 * T + (-132) * X ^ 19 * T ^ 2 + (64) * X ^ 19 * T ^ 3 + (-16) * X ^ 19 * T ^ 4 + (-50) * X ^ 20 + (1) * X ^ 20 * T + (147) * X ^ 20 * T ^ 2 + (-108) * X ^ 20 * T ^ 3 + (8) * X ^ 20 * T ^ 4 + (26) * X ^ 21 + (14) * X ^ 21 * T + (-112) * X ^ 21 * T ^ 2 + (88) * X ^ 21 * T ^ 3 + (-9) * X ^ 22 + (-29) * X ^ 22 * T + (102) * X ^ 22 * T ^ 2 + (-100) * X ^ 22 * T ^ 3 + (44) * X ^ 22 * T ^ 4 + (2) * X ^ 23 + (21) * X ^ 23 * T + (-56) * X ^ 23 * T ^ 2 + (32) * X ^ 23 * T ^ 3 + (-11) * X ^ 24 * T + (33) * X ^ 24 * T ^ 2 + (-36) * X ^ 24 * T ^ 3 + (8) * X ^ 24 * T ^ 4 + (2) * X ^ 25 * T + (-8) * X ^ 25 * T ^ 2 + (24) * X ^ 25 * T ^ 3 + (-16) * X ^ 25 * T ^ 4 + (-4) * X ^ 26 * T ^ 3 + (4) * X ^ 26 * T ^ 4) * hT +
      ((2) * X ^ 10 + (-13) * X ^ 11 + (34) * X ^ 12 + (-8) * X ^ 12 * T + (-1) * X ^ 12 * G + (-57) * X ^ 13 + (44) * X ^ 13 * T + (6) * X ^ 13 * G + (80) * X ^ 14 + (-84) * X ^ 14 * T + (8) * X ^ 14 * T ^ 2 + (-13) * X ^ 14 * G + (4) * X ^ 14 * G * T + (-94) * X ^ 15 + (100) * X ^ 15 * T + (-37) * X ^ 15 * T ^ 2 + (18) * X ^ 15 * G + (-20) * X ^ 15 * G * T + (106) * X ^ 16 + (-136) * X ^ 16 * T + (46) * X ^ 16 * T ^ 2 + (-2) * X ^ 16 * T ^ 3 + (-26) * X ^ 16 * G + (28) * X ^ 16 * G * T + (-4) * X ^ 16 * G * T ^ 2 + (-97) * X ^ 17 + (140) * X ^ 17 * T + (-34) * X ^ 17 * T ^ 2 + (8) * X ^ 17 * T ^ 3 + (30) * X ^ 17 * G + (-24) * X ^ 17 * G * T + (16) * X ^ 17 * G * T ^ 2 + (80) * X ^ 18 + (-148) * X ^ 18 * T + (76) * X ^ 18 * T ^ 2 + (-4) * X ^ 18 * T ^ 3 + (-37) * X ^ 18 * G + (52) * X ^ 18 * G * T + (-8) * X ^ 18 * G * T ^ 2 + (-54) * X ^ 19 + (100) * X ^ 19 * T + (-55) * X ^ 19 * T ^ 2 + (30) * X ^ 19 * G + (-44) * X ^ 19 * G * T + (34) * X ^ 20 + (-72) * X ^ 20 * T + (54) * X ^ 20 * T ^ 2 + (-22) * X ^ 20 * T ^ 3 + (-26) * X ^ 20 * G + (52) * X ^ 20 * G * T + (-44) * X ^ 20 * G * T ^ 2 + (-17) * X ^ 21 + (44) * X ^ 21 * T + (-26) * X ^ 21 * T ^ 2 + (18) * X ^ 21 * G + (-24) * X ^ 21 * G * T + (6) * X ^ 22 + (-20) * X ^ 22 * T + (24) * X ^ 22 * T ^ 2 + (-4) * X ^ 22 * T ^ 3 + (-13) * X ^ 22 * G + (28) * X ^ 22 * G * T + (-8) * X ^ 22 * G * T ^ 2 + (-1) * X ^ 23 + (4) * X ^ 23 * T + (-13) * X ^ 23 * T ^ 2 + (8) * X ^ 23 * T ^ 3 + (6) * X ^ 23 * G + (-20) * X ^ 23 * G * T + (16) * X ^ 23 * G * T ^ 2 + (2) * X ^ 24 * T ^ 2 + (-2) * X ^ 24 * T ^ 3 + (-1) * X ^ 24 * G + (4) * X ^ 24 * G * T + (-4) * X ^ 24 * G * T ^ 2) * hG
  have hLne : ((-1 : PowerSeries ℚ) * X ^ 10) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 X_ne_zero)
  have hP : (2 * X ^ 3 - X ^ 4 + 2 * X ^ 5 : PowerSeries ℚ) + (-2 + 9 * X - 10 * X ^ 2 + 6 * X ^ 3 - 18 * X ^ 4 + 11 * X ^ 5 - 8 * X ^ 6 + 6 * X ^ 7 - 4 * X ^ 8 + X ^ 9 : PowerSeries ℚ) * G + (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 6 + 2 * X ^ 8 - 4 * X ^ 9 + X ^ 10 : PowerSeries ℚ) * G ^ 2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left hLne)).resolve_left (pow_ne_zero 2 hN1)
  have h0c : constantCoeff G = (0 : ℚ) := by
    have h := congrArg constantCoeff hG
    simpa using h
  cases m with
  | zero =>
    have r := A171851Aux.relE0 G hP h0c
    push_cast
    linear_combination r
  | succ m =>
    cases m with
    | zero =>
      have r := A171851Aux.relE1 G hP h0c
      push_cast
      linear_combination r
    | succ m =>
      have r := A171851Aux.rel G hP h0c m
      push_cast
      linear_combination r

theorem core_result : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * (1 - X + X ^ 2 - 2 * X ^ 2 * T) ^ 2 = X ^ 3 * T ^ 2 * (1 - 2 * X + 2 * X * T) →
    (∀ n : ℕ, a n = coeff n G) ∧
    (∀ n : ℕ, 9 ≤ n →
      (25668 + 8482 * (n : ℚ) - 2176 * (n : ℚ) ^ 2) * a n
        + (-59252 - 55789 * (n : ℚ) + 10968 * (n : ℚ) ^ 2) * a (n - 1)
        + (-55294 + 91616 * (n : ℚ) - 13408 * (n : ℚ) ^ 2) * a (n - 2)
        + (84512 - 37458 * (n : ℚ) + 4528 * (n : ℚ) ^ 2) * a (n - 3)
        + (-176724 + 165110 * (n : ℚ) - 23936 * (n : ℚ) ^ 2) * a (n - 4)
        + (511724 - 243375 * (n : ℚ) + 24904 * (n : ℚ) ^ 2) * a (n - 5)
        + (-102720 + 36548 * (n : ℚ) - 4352 * (n : ℚ) ^ 2) * a (n - 6)
        + (329876 - 130666 * (n : ℚ) + 13232 * (n : ℚ) ^ 2) * a (n - 7)
        + (-362530 + 130414 * (n : ℚ) - 11232 * (n : ℚ) ^ 2) * a (n - 8)
        + (86440 - 28917 * (n : ℚ) + 2264 * (n : ℚ) ^ 2) * a (n - 9) = 0) := by
  intro T G hT hG
  refine ⟨a_eq_coeff T G hT hG, fun n hn => ?_⟩
  simp only [a_eq_coeff T G hT hG]
  have := pa_rec T G hT hG n hn
  linear_combination this

end OMA.P_oeis_a171851_c2

open OMA.S_oeis_a171851_c2 OMA.P_oeis_a171851_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171851_c2.main := core_result
