import OMAStatements.S_oeis_a143013_c2
import Mathlib

namespace OMA.P_oeis_a143013_c2

open OMA.S_oeis_a143013_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ FinalOK p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, FinalOK]

lemma W_U (h : ℕ) (p : List Step) : W h (Step.U :: p) ↔ W (h + 1) p := by
  simp [W, IsMotzkin, FinalOK]

lemma W_L (h : ℕ) (p : List Step) : W h (Step.L :: p) ↔ W h p := by
  simp [W, IsMotzkin, FinalOK]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, FinalOK]

lemma W_F1 (h : ℕ) : W h [Step.F] ↔ h = 0 := by simp [W, IsMotzkin, FinalOK]

lemma W_FD (h : ℕ) (r : List Step) : W h (Step.F :: Step.D :: r) ↔ W h (Step.D :: r) := by
  simp only [W, FinalOK]
  rcases h with _ | h <;> simp [IsMotzkin]

lemma W_FU (h : ℕ) (r : List Step) : ¬ W h (Step.F :: Step.U :: r) := by simp [W, FinalOK]
lemma W_FL (h : ℕ) (r : List Step) : ¬ W h (Step.F :: Step.L :: r) := by simp [W, FinalOK]
lemma W_FF (h : ℕ) (r : List Step) : ¬ W h (Step.F :: Step.F :: r) := by simp [W, FinalOK]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.L) ++
      (ws n).map (List.cons Step.F) ++ (ws n).map (List.cons Step.D)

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
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]
    all_goals aesop

open Classical in
/-- The number of step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

open Classical in
/-- Those that start with a final level step. -/
noncomputable def gF (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h (Step.F :: p)))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = g m (h + 1) + g m h + gF m h + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  simp only [g, gF, ws, List.countP_append, List.countP_map, Function.comp_def]
  have eU : (fun p => decide (W h (Step.U :: p))) = fun p => decide (W (h + 1) p) := by
    funext p; simp [W_U]
  have eL : (fun p => decide (W h (Step.L :: p))) = fun p => decide (W h p) := by
    funext p; simp [W_L]
  have e3 : List.countP (fun p => decide (W h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (W (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [W_D0]
    · simp [W_D]
  rw [eU, eL, e3]

lemma gF_zero (h : ℕ) : gF 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [gF, ws, W_F1, hh]

lemma gF_succ (m h : ℕ) : gF (m + 1) h = if h = 0 then 0 else g m (h - 1) := by
  classical
  simp only [g, gF, ws, List.countP_append, List.countP_map, Function.comp_def]
  have eD : (fun p => decide (W h (Step.F :: Step.D :: p))) =
      fun p => decide (W h (Step.D :: p)) := by
    funext p; simp [W_FD]
  rw [eD]
  rcases h with _ | h
  · simp [W_FU, W_FL, W_FF, W_D0]
  · simp [W_FU, W_FL, W_FF, W_D]

/-- The generating function of the paths counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + Φ h + c2 h * Φ (h - 1) + δ h + c2 h * (X * Φ (h - 1))) := by
  ext n
  rcases n with _ | _ | m
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_succ, gF_zero]
    by_cases h0 : h = 0 <;> simp [c2, δ, h0, g_zero]
    all_goals norm_num
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 2) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_succ, gF_succ]
    by_cases h0 : h = 0 <;> simp [c2, δ, h0, coeff_succ_X_mul] <;> ring

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + D h + c2 h * D (h - 1) + c2 h * (X * D (h - 1)))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (dvd_add (ih (h + 1)) (ih h)) (Dvd.dvd.mul_left (ih (h - 1)) _))
        (Dvd.dvd.mul_left (Dvd.dvd.mul_left (ih (h - 1)) _) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- The former edition's defining recursion. -/
def b : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (n + 2) => b (n + 1) + ∑ k : Fin (n + 1), b k * b (n - k)

/-- The series of the recursion. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (b n : ℚ)

lemma hA : A = 1 + X + A * X + (A * X) ^ 2 := by
  ext n
  match n with
  | 0 => simp [A, b]
  | 1 =>
    rw [map_add, map_add, map_add, mul_pow, coeff_mul_X_pow', if_neg (by omega), coeff_succ_mul_X]
    simp [A, b]
    norm_num
  | n + 2 =>
    rw [map_add, map_add, map_add, coeff_succ_mul_X, mul_pow, coeff_mul_X_pow, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
    simp only [A, coeff_mk, b, coeff_one, coeff_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => b k * b (n - k))]
    push_cast
    simp

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A * (X * A) ^ h

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + Ψ h + c2 h * Ψ (h - 1) + δ h + c2 h * (X * Ψ (h - 1))) := by
  rcases h with _ | k
  · simp only [Ψ, δ, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
    linear_combination hA
  · simp only [Ψ, δ, c2, show ¬ (k + 1 = 0) by omega, if_false, one_mul, add_zero,
      show k + 1 - 1 = k by omega]
    linear_combination (X * A * (X * A) ^ k) * hA

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ FinalOK p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_b (n : ℕ) : (a n : ℤ) = b n := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Ψ, pow_zero, mul_one, Φ, A, coeff_mk] at h
  rw [a_eq_g]
  exact_mod_cast h

lemma mk_a : PowerSeries.mk (fun n => (a n : ℚ)) = A := by
  ext n
  have := a_eq_b n
  simp only [A, coeff_mk]
  exact_mod_cast this

/-- The parent's series. -/
abbrev Fb := mk b

/-- Mathar's recurrence for the numbers of the recursion (the former edition's theorem; the
argument is the proof of oeis-a143013 on upstream main, with `b` for the former `a`). -/
theorem b_rec : ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 2) * b n - (2 * (n : ℤ) + 1) * b (n - 1) + 3 * (1 - (n : ℤ)) * b (n - 2)
      + 2 * (5 - 2 * (n : ℤ)) * b (n - 3) = 0 := fun
  | n+3, _ => by
    have hW : Fb = 1 + X * (1 + Fb + X * (Fb * Fb)) := by
      ext (_|_|n) <;> simp [b, coeff_mul _ Fb, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range]
    have h := congr(d⁄dX ℤ $hW)
    simp at h
    let U := d⁄dX ℤ (X * Fb)
    have E := congr(coeff (n+3) $(show X * (2 • U + Fb + X * (3 • U + X * (4 • U - 2 • Fb))) - Fb - U = X^2 - 1 - 1 - 3 • X by
      simp [U]
      linear_combination (-X+X^2+2*X^3*Fb) * h + (-2-4*X^3*d⁄dX ℤ Fb-4*X^2*Fb) * hW))
    simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
    linarith

end OMA.P_oeis_a143013_c2

open OMA.P_oeis_a143013_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143013_c2.main := by
  refine ⟨⟨?_, ?_, fun n => ?_⟩, ?_, fun n hn => ?_⟩
  · have h := a_eq_b 0
    rw [b] at h
    exact_mod_cast h
  · have h := a_eq_b 1
    rw [b] at h
    exact_mod_cast h
  · apply Nat.cast_injective (R := ℤ)
    push_cast
    simp only [a_eq_b]
    rw [b]
  · rw [mk_a]
    exact hA
  · simp only [a_eq_b]
    exact b_rec n hn
