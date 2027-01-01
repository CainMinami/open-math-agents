import OMAStatements.S_oeis_a128096_c2
import Mathlib

namespace OMA.P_oeis_a128096_c2

open OMA.S_oeis_a128096_c2 PowerSeries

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
lemma a_eq_SW (n : ℕ) : a n = SW (fun p => if W 0 p then touches 0 p else 0) n := by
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

open Classical in
/-- The number of peakless paths of length `m` from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := SW (fun p => if W h p then 1 else 0) m

open Classical in
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := SW (fun p => if W h (Step.U :: p) then 1 else 0) m

open Classical in
/-- The total number of touching steps of the peakless paths of length `m` from height `h`. -/
noncomputable def t (m h : ℕ) : ℕ := SW (fun p => if W h p then touches h p else 0) m

open Classical in
/-- The same for the paths that start with an up step. -/
noncomputable def tU (m h : ℕ) : ℕ :=
  SW (fun p => if W h (Step.U :: p) then touches h (Step.U :: p) else 0) m

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, SW, ws, W_nil, hh]

lemma t_zero (h : ℕ) : t 0 h = 0 := by
  classical
  simp [t, SW, ws, touches]

lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, SW, ws, W_U1]

lemma tU_zero (h : ℕ) : tU 0 h = 0 := by
  classical
  simp [tU, SW, ws, W_U1]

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

lemma ite_add' (c : Prop) [Decidable c] (x y : ℕ) :
    (if c then x + y else 0) = (if c then x else 0) + (if c then y else 0) := by
  split_ifs <;> simp

open Classical in
lemma SW_H (m h : ℕ) (f : ℕ → List Step → ℕ) (hf : ∀ p, f h (Step.H :: p) = f h p) :
    SW (fun p => if W h (Step.H :: p) then f h (Step.H :: p) else 0) m =
      SW (fun p => if W h p then f h p else 0) m := by
  apply SW_congr; intro p
  by_cases hp : W h p
  · rw [if_pos ((W_H h p).2 hp), if_pos hp, hf]
  · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp]

lemma t_succ0 (m : ℕ) : t (m + 1) 0 = tU m 0 + (g m 0 + t m 0) := by
  classical
  rw [t, SW_succ]
  have eH : SW (fun p => if W 0 (Step.H :: p) then touches 0 (Step.H :: p) else 0) m =
      g m 0 + t m 0 := by
    rw [g, t, ← SW_add]
    apply SW_congr; intro p
    by_cases hp : W 0 p
    · rw [if_pos ((W_H 0 p).2 hp), if_pos hp, if_pos hp]
      simp [touches]
    · rw [if_neg (fun e => hp ((W_H 0 p).1 e)), if_neg hp, if_neg hp]
  have eD : SW (fun p => if W 0 (Step.D :: p) then touches 0 (Step.D :: p) else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
  rw [eH, eD, add_zero]
  rfl

lemma t_succ (m k : ℕ) : t (m + 1) (k + 1) =
    tU m (k + 1) + t m (k + 1) + ((if k = 0 then g m k else 0) + t m k) := by
  classical
  rw [t, SW_succ]
  have eH : SW (fun p => if W (k + 1) (Step.H :: p) then touches (k + 1) (Step.H :: p) else 0) m =
      t m (k + 1) := by
    rw [t]
    apply SW_congr; intro p
    by_cases hp : W (k + 1) p
    · rw [if_pos ((W_H (k + 1) p).2 hp), if_pos hp]
      simp [touches]
    · rw [if_neg (fun e => hp ((W_H (k + 1) p).1 e)), if_neg hp]
  have eD : SW (fun p => if W (k + 1) (Step.D :: p) then touches (k + 1) (Step.D :: p) else 0) m =
      (if k = 0 then g m k else 0) + t m k := by
    have e1 : SW (fun p => if W (k + 1) (Step.D :: p) then touches (k + 1) (Step.D :: p) else 0) m
        = SW (fun p => (if W k p then (if k = 0 then 1 else 0) else 0) +
            (if W k p then touches k p else 0)) m := by
      apply SW_congr; intro p
      by_cases hp : W k p
      · rw [if_pos ((W_D k p).2 hp), if_pos hp, if_pos hp]
        simp [touches]
      · rw [if_neg (fun e => hp ((W_D k p).1 e)), if_neg hp, if_neg hp]
    rw [e1, SW_add]
    congr 1
    rcases k with _ | k
    · rfl
    · simp [SW_zero_fun]
  rw [eH, eD]
  rfl

lemma tU_succ (m h : ℕ) : tU (m + 1) h + 2 * (if h = 0 then g m h else 0) + t m h =
    (if h = 0 then g (m + 1) (h + 1) else 0) + t (m + 1) (h + 1) := by
  classical
  have hg := g_succ m (h + 1)
  have ht := t_succ m h
  simp only [show h + 1 - 1 = h by omega, if_neg (show h + 1 ≠ 0 by omega)] at hg
  have eU : SW (fun p => if W h (Step.U :: Step.U :: p) then touches h (Step.U :: Step.U :: p)
      else 0) m = (if h = 0 then gU m (h + 1) else 0) + tU m (h + 1) := by
    have e1 : SW (fun p => if W h (Step.U :: Step.U :: p) then touches h (Step.U :: Step.U :: p)
        else 0) m = SW (fun p => (if W (h + 1) (Step.U :: p) then (if h = 0 then 1 else 0) else 0)
          + (if W (h + 1) (Step.U :: p) then touches (h + 1) (Step.U :: p) else 0)) m := by
      apply SW_congr; intro p
      by_cases hp : W (h + 1) (Step.U :: p)
      · rw [if_pos ((W_UU h p).2 hp), if_pos hp, if_pos hp]
        conv_lhs => rw [touches]
      · rw [if_neg (fun e => hp ((W_UU h p).1 e)), if_neg hp, if_neg hp]
    rw [e1, SW_add]
    congr 1
    by_cases h0 : h = 0
    · subst h0; rfl
    · simp [h0, SW_zero_fun]
  have eH : SW (fun p => if W h (Step.U :: Step.H :: p) then touches h (Step.U :: Step.H :: p)
      else 0) m = (if h = 0 then g m (h + 1) else 0) + t m (h + 1) := by
    have e1 : SW (fun p => if W h (Step.U :: Step.H :: p) then touches h (Step.U :: Step.H :: p)
        else 0) m = SW (fun p => (if W (h + 1) p then (if h = 0 then 1 else 0) else 0)
          + (if W (h + 1) p then touches (h + 1) p else 0)) m := by
      apply SW_congr; intro p
      by_cases hp : W (h + 1) p
      · rw [if_pos ((W_UH h p).2 ((W_H (h + 1) p).2 hp)), if_pos hp, if_pos hp]
        simp [touches]
      · rw [if_neg (fun e => hp ((W_H (h + 1) p).1 ((W_UH h p).1 e))), if_neg hp, if_neg hp]
    rw [e1, SW_add]
    congr 1
    by_cases h0 : h = 0
    · subst h0; rfl
    · simp [h0, SW_zero_fun]
  have eD : SW (fun p => if W h (Step.U :: Step.D :: p) then touches h (Step.U :: Step.D :: p)
      else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_UD h p)), SW_zero_fun]
  have htU : tU (m + 1) h = (if h = 0 then gU m (h + 1) else 0) + tU m (h + 1) +
      ((if h = 0 then g m (h + 1) else 0) + t m (h + 1)) := by
    rw [tU, SW_succ, eU, eH, eD, add_zero]
  rw [htU, ht, hg]
  by_cases h0 : h = 0
  · subst h0; simp; ring
  · simp [h0]

/-- The generating function of the peakless paths from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

/-- The generating function of the touching totals from height `h`. -/
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (t m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0
noncomputable def e1 (h : ℕ) : ℚ⟦X⟧ := if h = 1 then 1 else 0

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

lemma t_one (h : ℕ) : t 1 h = (if h = 0 then 1 else 0) + (if h = 1 then 1 else 0) := by
  rcases h with _ | k
  · rw [t_succ0, tU_zero, g_zero, t_zero]; simp
  · rw [t_succ, tU_zero, t_zero, t_zero, g_zero]
    rcases k with _ | k <;> simp

lemma t_two (m h : ℕ) :
    (t (m + 2) h : ℚ) = t (m + 1) (h + 1) + t (m + 1) h +
      (if h = 0 then 0 else (t (m + 1) (h - 1) : ℚ)) - t m h +
      (if h = 0 then (g (m + 1) 1 + g (m + 1) 0 - 2 * g m 0 : ℚ) else 0) +
      (if h = 1 then (g (m + 1) 0 : ℚ) else 0) := by
  rcases h with _ | k
  · have e1 := t_succ0 (m + 1)
    have e2 := tU_succ m 0
    simp only [if_true] at e2 ⊢
    simp only [show ¬ ((0 : ℕ) = 1) by omega, if_false, add_zero]
    have e3 : (tU (m + 1) 0 : ℚ) + 2 * g m 0 + t m 0 = g (m + 1) 1 + t (m + 1) 1 := by
      exact_mod_cast e2
    rw [e1]
    push_cast
    linear_combination e3
  · have e1 := t_succ (m + 1) k
    have e2 := tU_succ m (k + 1)
    simp only [if_neg (show k + 1 ≠ 0 by omega), add_zero, mul_zero, zero_add] at e2 ⊢
    have e3 : (tU (m + 1) (k + 1) : ℚ) + t m (k + 1) = t (m + 1) (k + 1 + 1) := by
      exact_mod_cast e2
    rw [e1, show k + 1 - 1 = k by omega]
    push_cast
    rcases k with _ | k
    · simp only [if_true]
      linear_combination e3
    · simp only [show ¬ (k + 1 = 0) by omega, show ¬ (k + 1 + 1 = 1) by omega, if_false]
      linear_combination e3

lemma T_rec (h : ℕ) :
    T h = X * (T (h + 1) + T h + c2 h * T (h - 1) - X * T h) +
      e0 h * X * (Φ 1 + Φ 0 - 2 * X * Φ 0) + e1 h * X * Φ 0 := by
  ext n
  rcases n with _ | _ | m
  · simp [T, t_zero]
  · have a1 : coeff 1 (X * (T (h + 1) + T h + c2 h * T (h - 1) - X * T h)) = 0 := by
      rw [coeff_succ_X_mul]
      unfold c2
      split_ifs <;> simp [T, t_zero]
    rw [map_add, map_add, a1, zero_add]
    simp only [T, coeff_mk, t_one]
    by_cases h0 : h = 0
    · subst h0
      simp [e0, e1, Φ, coeff_succ_X_mul, g_zero, mul_comm]
    · by_cases h1 : h = 1
      · subst h1
        simp [e0, e1, Φ, coeff_succ_X_mul, g_zero, mul_comm]
      · simp [e0, e1, h0, h1]
  · rw [map_add, map_add, coeff_succ_X_mul]
    simp only [T, coeff_mk]
    rw [t_two]
    by_cases h0 : h = 0
    · subst h0
      simp [e0, e1, c2, Φ, coeff_succ_X_mul, mul_assoc, t2]
    · by_cases h1 : h = 1
      · subst h1
        simp [e0, e1, c2, Φ, coeff_succ_X_mul, mul_comm, mul_assoc]
      · simp [e0, e1, c2, h0, h1, coeff_succ_X_mul]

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
    · simp only [e0, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one]
      linear_combination -Pq
    · simp only [e0, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, zero_add,
        show k + 1 - 1 = k by omega]
      linear_combination (-(X * P * (X * P) ^ k)) * Pq
  have := uniq (fun h => Φ h - P * (X * P) ^ h) (fun h => by
    have e1 := Φ_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

/-- The inverse of the denominator 1 - x + x^2 - x^2 P. -/
noncomputable def Qi : ℚ⟦X⟧ := (1 - X + X ^ 2 - X ^ 2 * P)⁻¹

lemma hQi : (1 - X + X ^ 2 - X ^ 2 * P) * Qi = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The g.f. of the totals from height 0. -/
noncomputable def τ : ℚ⟦X⟧ := X * P * (1 - 2 * X + 2 * X * P) * Qi

/-- The candidate solution for the totals. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => τ
  | (k + 1) => (τ + P) * (X * P) ^ (k + 1)

lemma T_eq (h : ℕ) : T h = Ψ h := by
  have e2 : ∀ h, Ψ h = X * (Ψ (h + 1) + Ψ h + c2 h * Ψ (h - 1) - X * Ψ h) +
      e0 h * X * (P * (X * P) ^ 1 + P * (X * P) ^ 0 - 2 * X * (P * (X * P) ^ 0)) +
      e1 h * X * (P * (X * P) ^ 0) := by
    intro h
    rcases h with _ | _ | k
    · simp only [Ψ, e0, e1, c2, if_true, show ¬ ((0 : ℕ) = 1) by omega, if_false, zero_mul,
        add_zero, pow_zero, mul_one, pow_one, one_mul, τ]
      linear_combination (X * P * (1 - 2 * X + 2 * X * P)) * hQi
    · simp only [Ψ, e0, e1, c2, show ¬ ((0 + 1 : ℕ) = 0) by omega, show ((0 + 1 : ℕ) = 1) by omega,
        if_true, if_false, show (0 + 1 - 1 : ℕ) = 0 by omega, zero_mul, add_zero, one_mul,
        pow_zero, mul_one, zero_add]
      linear_combination (-(τ + P) * X) * Pq
    · simp only [Ψ, e0, e1, c2, show ¬ ((k + 1 + 1 : ℕ) = 0) by omega,
        show ¬ ((k + 1 + 1 : ℕ) = 1) by omega, if_false, zero_mul, add_zero, one_mul,
        show (k + 1 + 1 - 1 : ℕ) = k + 1 by omega]
      linear_combination (-(τ + P) * X * (X * P) ^ (k + 1)) * Pq
  have := uniq (fun h => T h - Ψ h) (fun h => by
    have e1 := T_rec h
    have e3 := e2 h
    rw [Φ_eq 0, Φ_eq 1] at e1
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X ^ 4 * τ := by
  have hd : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 := hQ
  have key : 2 * (X ^ 4 * τ) = 2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5 +
      (-2 + 3 * X - X ^ 2 + X ^ 3) * S := by
    have w : (1 - X + X ^ 2 - X ^ 2 * P : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp at this
    apply mul_right_cancel₀ w
    rw [S_eq]
    unfold τ
    linear_combination (2 * X ^ 5 * P * (1 - 2 * X + 2 * X * P)) * hQi
      + (-2 * X ^ 2 * (X - 2) * (X ^ 2 - X + 1)) * Pq
  rw [G, ← key]
  linear_combination (X ^ 4 * τ) * hd

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 4) G := by
  rw [G_eq, coeff_X_pow_mul', if_pos (by omega), show n + 4 - 4 = n by omega]
  have h := congrArg (coeff n) (T_eq 0)
  simp only [T, coeff_mk, Ψ] at h
  rw [← h, a_eq_SW]
  rfl

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- The coefficients of the g.f. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 4) G

/-- The former edition's theorem: Mathar's recurrence for the coefficients of the g.f. (the proof
is the proof of oeis-a128096 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 6 ≤ n →
    (-2176 * (n : ℚ) ^ 2 - 222 * (n : ℚ) + 33928) * pa n
      + (6616 * (n : ℚ) ^ 2 - 12361 * (n : ℚ) - 59102) * pa (n - 1)
      + (-2352 * (n : ℚ) ^ 2 + 13040 * (n : ℚ) - 9970) * pa (n - 2)
      + (2088 * (n : ℚ) ^ 2 - 6071 * (n : ℚ) + 16522) * pa (n - 3)
      + (-6704 * (n : ℚ) ^ 2 + 45764 * (n : ℚ) - 71306) * pa (n - 4)
      + (2264 * (n : ℚ) ^ 2 - 19861 * (n : ℚ) + 37662) * pa (n - 5) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      -C 8704 * D (D A) * X + C 26464 * D (D A) * X ^ 2 - C 9408 * D (D A) * X ^ 3
        + C 8352 * D (D A) * X ^ 4 - C 26816 * D (D A) * X ^ 5 + C 9056 * D (D A) * X ^ 6
        + C 60040 * D A - C 181764 * D A * X + C 80384 * D A * X ^ 2 - C 32636 * D A * X ^ 3
        + C 156240 * D A * X ^ 4 - C 52276 * D A * X ^ 5 + C 150100 * A - C 181832 * A * X
        + C 98724 * A * X ^ 2 - C 285224 * A * X ^ 3 + C 80260 * A * X ^ 4 =
      C 126120 * X ^ 4 - C 31200 * X ^ 5 + C 12360 * X ^ 6 := by
    refine mul_left_cancel₀ (a := (-2 + 3 * X - X ^ 2 + X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-2 + 3 * X - X ^ 2 + X ^ 3)
      (A * (2) - (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-2176 * X + 2264 * X ^ 2) * h2 + (15010 - 17597 * X) * h
  have c := congrArg (coeff (k + 9)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 4) G) ∧
    (∀ n : ℕ, 6 ≤ n →
      (-2176 * (n : ℚ) ^ 2 - 222 * (n : ℚ) + 33928) * (a n : ℚ)
        + (6616 * (n : ℚ) ^ 2 - 12361 * (n : ℚ) - 59102) * (a (n - 1) : ℚ)
        + (-2352 * (n : ℚ) ^ 2 + 13040 * (n : ℚ) - 9970) * (a (n - 2) : ℚ)
        + (2088 * (n : ℚ) ^ 2 - 6071 * (n : ℚ) + 16522) * (a (n - 3) : ℚ)
        + (-6704 * (n : ℚ) ^ 2 + 45764 * (n : ℚ) - 71306) * (a (n - 4) : ℚ)
        + (2264 * (n : ℚ) ^ 2 - 19861 * (n : ℚ) + 37662) * (a (n - 5) : ℚ) = 0) := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn

end OMA.P_oeis_a128096_c2

open OMA.S_oeis_a128096_c2 OMA.P_oeis_a128096_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128096_c2.main := core_result
