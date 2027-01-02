import OMAStatements.S_oeis_a132900_c2
import Mathlib

namespace OMA.P_oeis_a132900_c2

open OMA.S_oeis_a132900_c2 PowerSeries

/-- Colored paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List (Step × Fin 3)) : Prop := IsMotzkin h (p.map Prod.fst)

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin]

lemma W_U (h : ℕ) (c : Fin 3) (p : List (Step × Fin 3)) : W h ((Step.U, c) :: p) ↔ W (h + 1) p := by
  simp [W, IsMotzkin]

lemma W_H (h : ℕ) (c : Fin 3) (p : List (Step × Fin 3)) : W h ((Step.H, c) :: p) ↔ W h p := by
  simp [W, IsMotzkin]

lemma W_D0 (c : Fin 3) (p : List (Step × Fin 3)) : ¬ W 0 ((Step.D, c) :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (c : Fin 3) (p : List (Step × Fin 3)) : W (h + 1) ((Step.D, c) :: p) ↔ W h p := by
  simp [W, IsMotzkin]

/-- All colored step lists of length `n`. -/
def ws : ℕ → List (List (Step × Fin 3))
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons (Step.U, 0)) ++
      (ws n).map (List.cons (Step.U, 1)) ++
      (ws n).map (List.cons (Step.U, 2)) ++
      (ws n).map (List.cons (Step.H, 0)) ++
      (ws n).map (List.cons (Step.H, 1)) ++
      (ws n).map (List.cons (Step.H, 2)) ++
      (ws n).map (List.cons (Step.D, 0)) ++
      (ws n).map (List.cons (Step.D, 1)) ++
      (ws n).map (List.cons (Step.D, 2))

lemma mem_ws : ∀ (n : ℕ) (p : List (Step × Fin 3)), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), ((s, c) :: q) => by
    have ih := mem_ws n q
    rcases s <;> fin_cases c <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]
    all_goals aesop

open Classical in
/-- The number of colored step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = 3 * g m (h + 1) + 3 * g m h + 3 * (if h = 0 then 0 else g m (h - 1)) := by
  classical
  have eU : ∀ c : Fin 3, (fun p => decide (W h ((Step.U, c) :: p))) = fun p => decide (W (h + 1) p) := by
    intro c; funext p; simp [W_U]
  have eH : ∀ c : Fin 3, (fun p => decide (W h ((Step.H, c) :: p))) = fun p => decide (W h p) := by
    intro c; funext p; simp [W_H]
  have eD : ∀ c : Fin 3, List.countP (fun p => decide (W h ((Step.D, c) :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (W (h - 1) p)) (ws m)) := by
    intro c
    rcases h with _ | h
    · simp [W_D0]
    · simp [W_D]
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def]
  rw [eU 0, eU 1, eU 2, eH 0, eH 1, eH 2, eD 0, eD 1, eD 2]
  ring

/-- The generating function of the colored paths counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma t3 (n : ℕ) (f : ℚ⟦X⟧) : coeff n (3 * f) = 3 * coeff n f := by
  rw [← map_ofNat C 3, coeff_C_mul]

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (3 * (Φ (h + 1) + Φ h + c2 h * Φ (h - 1))) := by
  ext n
  rcases n with _ | m
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul, t3]
    have hδ : coeff (m + 1) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_succ]
    by_cases h0 : h = 0 <;> simp [c2, h0] <;> ring

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (3 * (D (h + 1) + D h + c2 h * D (h - 1)))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact Dvd.dvd.mul_left (dvd_add (dvd_add (ih (h + 1)) (ih h))
        (Dvd.dvd.mul_left (ih (h - 1)) _)) _
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- The series of the former edition's numbers. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => ((3 ^ n * motzkin n : ℕ) : ℚ)

lemma hA : A = 1 + 3 * X * A + 9 * X ^ 2 * A ^ 2 := by
  ext n
  match n with
  | 0 => simp [A, motzkin]
  | 1 => simp [A, motzkin, mul_assoc, coeff_X_pow_mul', ← map_ofNat C]
  | n + 2 =>
    have t9 : ∀ (m : ℕ) (f : ℚ⟦X⟧), coeff m (9 * f) = 9 * coeff m f := by
      intro m f; rw [← map_ofNat C 9, coeff_C_mul]
    rw [map_add, map_add, mul_assoc, t3, coeff_succ_X_mul,
      show (9 : ℚ⟦X⟧) * X ^ 2 * A ^ 2 = X ^ 2 * (9 * A ^ 2) by ring, coeff_X_pow_mul, t9, sq,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
    simp only [A, coeff_mk, coeff_one, motzkin]
    rw [Fin.sum_univ_eq_sum_range (fun k => motzkin k * motzkin (n - k))]
    push_cast
    have hs : ∀ k ∈ Finset.range (n + 1), (3 : ℚ) ^ (n + 2) * ((motzkin k : ℚ) * motzkin (n - k)) =
        9 * ((3 ^ k * motzkin k) * (3 ^ (n - k) * motzkin (n - k))) := by
      intro k hk
      have hk' : k + (n - k) = n := by simp at hk; omega
      have : (3 : ℚ) ^ (n + 2) = 9 * (3 ^ k * 3 ^ (n - k)) := by
        rw [← pow_add, hk', pow_add]; norm_num; ring
      rw [this]; ring
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hs, ← Finset.mul_sum]
    ring

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A * (3 * X * A) ^ h

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (3 * (Ψ (h + 1) + Ψ h + c2 h * Ψ (h - 1))) := by
  rcases h with _ | k
  · simp only [Ψ, δ, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
    linear_combination hA
  · simp only [Ψ, δ, c2, show ¬ (k + 1 = 0) by omega, if_false, one_mul,
      show k + 1 - 1 = k by omega]
    linear_combination (3 * X * A * (3 * X * A) ^ k) * hA

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List (Step × Fin 3) // p.length = n ∧ IsMotzkin 0 (p.map Prod.fst)} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq (n : ℕ) : a n = 3 ^ n * motzkin n := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Ψ, pow_zero, mul_one, Φ, A, coeff_mk] at h
  rw [a_eq_g]
  exact_mod_cast h

lemma mk_a : PowerSeries.mk (fun n => (a n : ℚ)) = A := by
  ext n
  simp [A, a_eq]

/-- The former edition's numbers. -/
def pa (n : ℕ) : ℤ := 3 ^ n * (motzkin n : ℤ)

/-- Mathar's recurrence for the former edition's numbers (the argument is the proof of
oeis-a132900 on upstream main, with `pa` for the former `a`). -/
theorem pa_rec : ∀ n : ℕ, 2 ≤ n →
    ((n : ℤ) + 2) * pa n - 3 * (2 * (n : ℤ) + 1) * pa (n - 1) + 27 * (1 - (n : ℤ)) * pa (n - 2)
      = 0 := by
  rintro (_|_|_|m) h
  iterate 3 simp_all [pa, motzkin]
  set A := mk fun n => (motzkin n : ℤ)
  have e : 1 + X * (A + X * (A * A)) = A := by
    ext (_|_|n) <;> simp [A, motzkin]
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  have e1 := congrArg (d⁄dX ℤ) e
  simp at e1
  set B := d⁄dX ℤ A
  have h : X * (X * B + 2 • A) = 2 • (X * (X * (X * B) + 1)) + 3 • (X * (X * (X * (X * B + A) + A))) := by
    linear_combination X ^ 2 * (2 * X ^ 2 * A + X - 1) * e1 - 2 * X * (2 * X ^ 3 * B + 2 * X ^ 2 * A + 1) * e
  apply_fun coeff (m + 4) at h
  simp [-nsmul_eq_mul, A, B, coeff_derivative, pa] at h ⊢
  linear_combination 3 ^ (m + 3) * h

end OMA.P_oeis_a132900_c2

open OMA.P_oeis_a132900_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a132900_c2.main := by
  refine ⟨a_eq, by rw [mk_a]; exact hA, fun n hn => ?_⟩
  have e : ∀ k, (OMA.S_oeis_a132900_c2.a k : ℤ) = pa k := fun k => by
    rw [a_eq, pa]; push_cast; ring
  simp only [e]
  exact pa_rec n hn
