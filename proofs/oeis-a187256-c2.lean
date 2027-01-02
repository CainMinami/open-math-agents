import OMAStatements.S_oeis_a187256_c2
import Mathlib

namespace OMA.P_oeis_a187256_c2

open OMA.S_oeis_a187256_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ NoPeak p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, NoPeak]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoPeak]

lemma W_UH (h : ℕ) (c : Fin 2) (r : List Step) :
    W h (Step.U :: Step.H c :: r) ↔ W (h + 1) (Step.H c :: r) := by
  simp [W, IsMotzkin, NoPeak]

lemma W_UD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.D :: r) := by
  simp [W, NoPeak]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_H (h : ℕ) (c : Fin 2) (p : List Step) : W h (Step.H c :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons (Step.H 0)) ++
      (ws n).map (List.cons (Step.H 1)) ++ (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    rcases x with _ | c | _
    · simp [ws, ih]
    · fin_cases c <;> simp [ws, ih]
    · simp [ws, ih]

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
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h (Step.U :: p)))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

open Classical in
lemma countP_H (m h : ℕ) (c : Fin 2) :
    (ws m).countP (fun p => decide (W h (Step.H c :: p))) = g m h := by
  classical
  simp only [g, W_H]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = gU m h + 2 * g m h + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  have e := countP_H m h
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def] at e ⊢
  have e3 : List.countP (fun p => decide (W h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (W (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [W_D0]
    · simp [W_D]
  rw [e 0, e 1, e3]
  ring

lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, ws, W_U1]

lemma gU_succ (m h : ℕ) : gU (m + 1) h + g m h = g (m + 1) (h + 1) := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def]
  have e1 : (fun p => decide (W h (Step.U :: Step.U :: p))) =
      fun p => decide (W (h + 1) (Step.U :: p)) := by
    funext p
    simp [W_UU]
  have e2 : ∀ c : Fin 2, (fun p => decide (W h (Step.U :: Step.H c :: p))) =
      fun p => decide (W (h + 1) (Step.H c :: p)) := by
    intro c
    funext p
    simp [W_UH]
  have e3 : (fun p => decide (W (h + 1) (Step.D :: p))) = fun p => decide (W h p) := by
    funext p
    simp [W_D]
  rw [e1, e2 0, e2 1, e3]
  simp [W_UD]

lemma g_one (h : ℕ) : g 1 h = 2 * g 0 h + (if h = 0 then 0 else g 0 (h - 1)) := by
  rw [g_succ, gU_zero, zero_add]

lemma g_two (m h : ℕ) :
    (g (m + 2) h : ℚ) = g (m + 1) (h + 1) + 2 * g (m + 1) h +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) - g m h := by
  have e1 := g_succ (m + 1) h
  have e2 := gU_succ m h
  by_cases h0 : h = 0 <;> simp [h0] at e1 e2 ⊢ <;> push_cast [e1, ← e2] <;> ring

/-- The generating function of the paths counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma t2 (n : ℕ) (f : ℚ⟦X⟧) : coeff n (2 * f) = 2 * coeff n f := by
  rw [← map_ofNat C 2, coeff_C_mul]

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + 2 * Φ h + c2 h * Φ (h - 1) - X * Φ h) := by
  ext n
  rcases n with _ | _ | m
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_one]
    by_cases h0 : h = 0 <;> simp [c2, h0, g_zero, map_ofNat]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 2) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_two]
    by_cases h0 : h = 0 <;> simp [c2, h0, coeff_succ_X_mul, t2]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + 2 * D h + c2 h * D (h - 1) - X * D h)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_sub (dvd_add (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih h) _))
        (Dvd.dvd.mul_left (ih (h - 1)) _)) (Dvd.dvd.mul_left (ih h) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- The former edition's defining recursion. -/
def b : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (n + 2) => 2 * b (n + 1) + ∑ k : Fin (n + 1), b k * b (n - k) - b n

/-- The series of the recursion. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (b n : ℚ)

lemma hA : A = 1 + 2 * X * A + X ^ 2 * A * (A - 1) := by
  ext n
  match n with
  | 0 => simp [A, b]
  | 1 => simp [A, b, coeff_X_pow_mul', mul_assoc, t2]
  | n + 2 =>
    rw [map_add, map_add, mul_assoc, t2, coeff_succ_X_mul, mul_assoc, coeff_X_pow_mul, mul_sub,
      mul_one, map_sub, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
    simp only [A, coeff_mk, b, coeff_one]
    rw [Fin.sum_univ_eq_sum_range (fun k => b k * b (n - k))]
    push_cast
    ring

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A * (X * A) ^ h

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + 2 * Ψ h + c2 h * Ψ (h - 1) - X * Ψ h) := by
  rcases h with _ | k
  · simp only [Ψ, δ, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
    linear_combination hA
  · simp only [Ψ, δ, c2, show ¬ (k + 1 = 0) by omega, if_false, one_mul,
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
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} ≃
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

/-- Mathar's recurrence for the numbers of the recursion (the former edition's theorem; the
argument is the proof of oeis-a187256 on upstream main, with `b` for the former `a`). -/
theorem b_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 2) * b n - 2 * (2 * (n : ℤ) + 1) * b (n - 1) + 2 * ((n : ℤ) - 1) * b (n - 2)
      + 2 * (5 - 2 * (n : ℤ)) * b (n - 3) + ((n : ℤ) - 4) * b (n - 4) = 0 := by
  rintro (_|_|_|_|n) _ <;> try omega
  let F := mk b
  have hW : F = 1 + X * (F + F + X * (F * F - F)) := by
    ext (_|_|n) <;> simp [F,b, coeff_mul _ F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
    ring
  have h := congr(d⁄dX ℤ $hW)
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n+5) $(show X * (X * (4 • U + 2 • F + X * (X * (4 • U - 2 • F + X * (F - U)) - 2 • U)) - F - U) = 2 • X ^ 3 - 2 • X by
    simp [U] at h ⊢
    linear_combination (-X^2+2*X^3-X^4+2*X^4*F) * h + (-2*X+2*X^3-4*X^4*d⁄dX ℤ F-4*X^3*F) * hW))
  simp [F,U,coeff_derivative,coeff_X,-nsmul_eq_mul,-Derivation.leibniz] at E ⊢
  linarith

end OMA.P_oeis_a187256_c2

open OMA.P_oeis_a187256_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187256_c2.main := by
  refine ⟨⟨?_, ?_, fun n => ?_⟩, ?_, fun n hn => ?_⟩
  · rw [a_eq_b, b]
  · rw [a_eq_b, b]
  · simp only [a_eq_b]
    rw [b]
  · rw [mk_a]
    exact hA
  · simp only [a_eq_b]
    exact b_rec n hn
