import OMAStatements.S_oeis_a182904_c2
import Mathlib

/-
Route. Paths of weight n are enumerated by `ws (n + 1)` (first step h, d, H or u). `cnt m k` counts the
peakless ones of weight m - 1 ending at height k; a first-letter split gives
(1 - X - X^2 + X^3) Φ_k = [k = 0] + X Φ_(k+1) + X^2 Φ_(k-1) for their generating functions Φ_k.
The same system is solved by Ψ_k = S⁻¹ λ^k (k >= 0) and S⁻¹ μ^(-k) (k < 0), where ν = (A - S)/2 = X λ = X^2 μ
is the small root of ν^2 - A ν + X^3 = 0 and S^2 = A^2 - 4 X^3 is the radicand. The system has only one
solution, so Φ_0 = S⁻¹ = S R⁻¹, the g.f. of the earlier edition, and its recurrence (proof as on upstream
main for oeis-a182904) gives the recurrence for the path count.
-/

namespace OMA.P_oeis_a182904_c2

open OMA.S_oeis_a182904_c2 PowerSeries

instance instDecHasPeak : DecidablePred HasPeak := fun p =>
  inferInstanceAs (Decidable ([Step.u, Step.d] <:+: p))

/-- `ws (n+1)` lists every path of weight `n` exactly once. -/
def ws : ℕ → List (List Step)
  | 0 => []
  | 1 => [[]]
  | (n + 2) => (ws (n + 1)).map (List.cons Step.h) ++ (ws (n + 1)).map (List.cons Step.d) ++
      (ws n).map (List.cons Step.H) ++ (ws n).map (List.cons Step.u)

lemma pathWeight_nil : pathWeight [] = 0 := rfl
lemma pathWeight_cons (x : Step) (p : List Step) :
    pathWeight (x :: p) = x.weight + pathWeight p := by simp [pathWeight]
lemma endHeight_nil : endHeight [] = 0 := rfl
lemma endHeight_cons (x : Step) (p : List Step) :
    endHeight (x :: p) = x.rise + endHeight p := by simp [endHeight]

lemma hasPeak_nil : ¬ HasPeak [] := by
  simp [HasPeak]

lemma hasPeak_cons (x : Step) (p : List Step) :
    HasPeak (x :: p) ↔ (x = Step.u ∧ p.head? = some Step.d) ∨ HasPeak p := by
  unfold HasPeak
  rw [List.infix_cons_iff]
  cases p with
  | nil => simp
  | cons y q => simp [List.cons_prefix_cons, eq_comm]

lemma ws_zero : ws 0 = [] := rfl

lemma ws_two (n : ℕ) : ws (n + 2) = (ws (n + 1)).map (List.cons Step.h) ++
    (ws (n + 1)).map (List.cons Step.d) ++ (ws n).map (List.cons Step.H) ++
    (ws n).map (List.cons Step.u) := rfl

lemma mem_ws (p : List Step) : ∀ n, p ∈ ws (n + 1) ↔ pathWeight p = n := by
  induction p with
  | nil =>
    intro n
    cases n with
    | zero => simp [ws, pathWeight_nil]
    | succ m => simp [ws_two, pathWeight_nil]
  | cons x q ih =>
    intro n
    rw [pathWeight_cons]
    cases n with
    | zero => cases x <;> simp [ws, Step.weight]
    | succ m =>
      rw [ws_two]
      cases m with
      | zero => cases x <;> simp [ws_zero, Step.weight, ih] <;> omega
      | succ m' => cases x <;> simp [Step.weight, ih] <;> omega

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | 1 => by simp [ws]
  | (n + 2) => by
    have h1 := nodup_ws (n + 1)
    have h0 := nodup_ws n
    rw [ws_two]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h1,
      List.Nodup.map List.cons_injective h0]
    constructor
    · rintro a - b (⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) <;> simp
    · rintro a - b (⟨c, -, rfl⟩ | ⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) <;> simp

lemma countP_split {α : Type*} (l : List α) (f g : α → Bool) :
    l.countP f = l.countP (fun x => f x && g x) + l.countP (fun x => f x && !g x) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    cases f x <;> cases g x <;> simp <;> omega

/-- Peakless paths of weight `m - 1` ending at height `k`. -/
def cnt (m : ℕ) (k : ℤ) : ℕ := (ws m).countP (fun p => decide (endHeight p = k ∧ ¬ HasPeak p))

/-- Those that do not start with `d`. -/
def cntN (m : ℕ) (k : ℤ) : ℕ :=
  (ws m).countP (fun p => decide (endHeight p = k ∧ ¬ HasPeak p) && !decide (p.head? = some Step.d))

/-- Those that start with `d`. -/
def cntE (m : ℕ) (k : ℤ) : ℕ :=
  (ws m).countP (fun p => decide (endHeight p = k ∧ ¬ HasPeak p) && decide (p.head? = some Step.d))

lemma cnt_split (m : ℕ) (k : ℤ) : cnt m k = cntE m k + cntN m k := countP_split _ _ _

lemma cnt_one (k : ℤ) : cnt 1 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0 <;> simp [cnt, ws, endHeight_nil, hasPeak_nil, hk, eq_comm]

lemma cntE_one (k : ℤ) : cntE 1 k = 0 := by simp [cntE, ws]

lemma cntE_two (n : ℕ) (k : ℤ) : cntE (n + 2) k = cnt (n + 1) (k + 1) := by
  rw [cntE, cnt, ws_two]
  simp only [List.countP_append, List.countP_map]
  have e1 : ∀ x : ℤ, (-1 + x = k) ↔ x = k + 1 := fun x => by omega
  have e2 : ∀ x : ℤ, (1 + x = k) ↔ x = k - 1 := fun x => by omega
  simp [Function.comp_def, endHeight_cons, hasPeak_cons, Step.rise, e1, e2, Bool.and_comm]

lemma cnt_two (n : ℕ) (k : ℤ) :
    cnt (n + 2) k = cnt (n + 1) k + cnt (n + 1) (k + 1) + cnt n k + cntN n (k - 1) := by
  rw [cnt, cnt, cnt, cnt, cntN, ws_two]
  simp only [List.countP_append, List.countP_map]
  have e1 : ∀ x : ℤ, (-1 + x = k) ↔ x = k + 1 := fun x => by omega
  have e2 : ∀ x : ℤ, (1 + x = k) ↔ x = k - 1 := fun x => by omega
  simp [Function.comp_def, endHeight_cons, hasPeak_cons, Step.rise, e1, e2, Bool.and_comm,
    Bool.and_assoc]

lemma cnt_zero (k : ℤ) : cnt 0 k = 0 := by simp [cnt, ws]
lemma cntE_zero (k : ℤ) : cntE 0 k = 0 := by simp [cntE, ws]

lemma cnt_rec (n : ℕ) (k : ℤ) :
    (cnt (n + 2) k : ℚ) = cnt (n + 1) k + cnt (n + 1) (k + 1) + cnt n k + cnt n (k - 1) - cntE n (k - 1) := by
  rw [cnt_two, cnt_split n (k - 1)]
  push_cast
  ring

/-- The generating function of peakless paths ending at height `k`. -/
noncomputable def Φ (k : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cnt (n + 1) k : ℚ)

/-- The constant series 1 at height 0, and 0 elsewhere. -/
noncomputable def δ (k : ℤ) : ℚ⟦X⟧ := PowerSeries.C (if k = 0 then (1 : ℚ) else 0)

lemma coeff_δ_succ (n : ℕ) (k : ℤ) : coeff (n + 1) (δ k) = 0 := by
  unfold δ
  split_ifs <;> simp

lemma Φ_rec (k : ℤ) :
    (1 - X - X ^ 2 + X ^ 3) * Φ k = δ k + X * Φ (k + 1) + X ^ 2 * Φ (k - 1) := by
  rw [show (1 - X - X ^ 2 + X ^ 3) * Φ k = Φ k - X ^ 1 * Φ k - X ^ 2 * Φ k + X ^ 3 * Φ k by ring,
    show X * Φ (k + 1) = X ^ 1 * Φ (k + 1) by ring]
  ext n
  rcases n with _ | _ | _ | m
  · simp [Φ, δ, cnt_one]
  · have h := cnt_rec 0 k
    rw [cnt_zero, cnt_zero, cntE_zero] at h
    simp [Φ, coeff_δ_succ, coeff_X_pow_mul']
    linear_combination h
  · have h := cnt_rec 1 k
    rw [cntE_one] at h
    simp [Φ, coeff_δ_succ, coeff_X_pow_mul']
    linear_combination h
  · have h := cnt_rec (m + 2) k
    rw [cntE_two, show k - 1 + 1 = k by ring] at h
    simp [Φ, coeff_δ_succ, coeff_X_pow_mul']
    ring_nf at h ⊢
    linear_combination h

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
  rw [sq, coeff_mul, Finset.Nat.antidiagonal_succ] at h
  simp [R, coeff_X_pow, S_const, ← map_ofNat C, coeff_C_mul, coeff_C] at h
  linarith

/-- The kernel polynomial. -/
noncomputable def A : ℚ⟦X⟧ := 1 - X - X ^ 2 + X ^ 3

lemma R_eq : R = A ^ 2 - 4 * X ^ 3 := by
  simp only [R, A]
  ring

lemma S_ne : constantCoeff S ≠ 0 := by
  rw [S_const]
  norm_num

lemma S_inv_mul : S⁻¹ * S = 1 := PowerSeries.inv_mul_cancel _ S_ne

/-- The small root of `ν ^ 2 - A ν + X ^ 3 = 0`. -/
noncomputable def nu : ℚ⟦X⟧ := PowerSeries.C (1 / 2 : ℚ) * (A - S)

lemma two_nu : 2 * nu = A - S := by
  rw [nu, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma nu_quad : nu ^ 2 - A * nu + X ^ 3 = 0 := by
  have h4 : (4 : ℚ⟦X⟧) * (nu ^ 2 - A * nu + X ^ 3) = 0 := by
    have h := S_sq
    rw [R_eq] at h
    linear_combination (2 * nu - A - S) * two_nu + h
  rcases mul_eq_zero.1 h4 with h | h
  · have h' := congrArg constantCoeff h
    rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at h'
    norm_num at h'
  · exact h

lemma nu_zero : constantCoeff nu = 0 := by
  simp [nu, A, S_const]

lemma nu_one : coeff 1 nu = 0 := by
  simp [nu, A, S_one, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]

/-- `ν / X`. -/
noncomputable def lam : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) nu

/-- `ν / X ^ 2`. -/
noncomputable def mu : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) nu

lemma nu_lam : nu = X * lam := by
  ext n
  rcases n with _ | n
  · simp [nu_zero]
  · simp [lam, coeff_succ_X_mul]

lemma nu_mu : nu = X ^ 2 * mu := by
  ext n
  rcases n with _ | _ | n
  · simp [nu_zero]
  · simp [nu_one, coeff_X_pow_mul']
  · simp [mu, coeff_X_pow_mul']

lemma lam_quad : X * lam ^ 2 - A * lam + X ^ 2 = 0 := by
  have h : X * (X * lam ^ 2 - A * lam + X ^ 2) = 0 := by
    have h0 := nu_quad
    rw [nu_lam] at h0
    linear_combination h0
  exact (mul_eq_zero.1 h).resolve_left X_ne_zero

lemma mu_quad : X ^ 2 * mu ^ 2 - A * mu + X = 0 := by
  have h : X ^ 2 * (X ^ 2 * mu ^ 2 - A * mu + X) = 0 := by
    have h0 := nu_quad
    rw [nu_mu] at h0
    linear_combination h0
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 X_ne_zero)

lemma lam_mu : A - X * lam - X ^ 2 * mu = S := by
  linear_combination -two_nu + nu_lam + nu_mu

/-- The candidate generating functions. -/
noncomputable def Ψ (k : ℤ) : ℚ⟦X⟧ :=
  if 0 ≤ k then S⁻¹ * lam ^ k.toNat else S⁻¹ * mu ^ (-k).toNat

lemma Ψ_nat (j : ℕ) : Ψ (j : ℤ) = S⁻¹ * lam ^ j := by
  simp [Ψ]

lemma Ψ_neg (j : ℕ) : Ψ (-(j : ℤ)) = S⁻¹ * mu ^ j := by
  rcases j with _ | j
  · simp [Ψ]
  · simp only [Ψ]
    rw [if_neg (by omega)]
    simp

lemma Ψ_rec (k : ℤ) :
    (1 - X - X ^ 2 + X ^ 3) * Ψ k = δ k + X * Ψ (k + 1) + X ^ 2 * Ψ (k - 1) := by
  have hA : (1 - X - X ^ 2 + X ^ 3 : ℚ⟦X⟧) = A := rfl
  rw [hA]
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rcases j with _ | j
    · have e1 : Ψ ((0 : ℕ) : ℤ) = S⁻¹ := by rw [Ψ_nat]; simp
      have e2 : Ψ (((0 : ℕ) : ℤ) + 1) = S⁻¹ * lam := by
        rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by simp, Ψ_nat, pow_one]
      have e3 : Ψ (((0 : ℕ) : ℤ) - 1) = S⁻¹ * mu := by
        rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by simp, Ψ_neg, pow_one]
      have e4 : δ ((0 : ℕ) : ℤ) = 1 := by simp [δ]
      rw [e1, e2, e3, e4]
      linear_combination S⁻¹ * lam_mu + S_inv_mul
    · have e1 : Ψ (((j + 1 : ℕ) : ℤ) + 1) = S⁻¹ * lam ^ (j + 2) := by
        rw [show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring, Ψ_nat]
      have e2 : Ψ (((j + 1 : ℕ) : ℤ) - 1) = S⁻¹ * lam ^ j := by
        rw [show ((j + 1 : ℕ) : ℤ) - 1 = ((j : ℕ) : ℤ) by push_cast; ring, Ψ_nat]
      have e3 : δ ((j + 1 : ℕ) : ℤ) = 0 := by simp [δ]; omega
      rw [e1, e2, e3, Ψ_nat]
      linear_combination (-(S⁻¹ * lam ^ j)) * lam_quad
  · rcases j with _ | j
    · have e1 : Ψ (-((0 : ℕ) : ℤ)) = S⁻¹ := by rw [Ψ_neg]; simp
      have e2 : Ψ (-((0 : ℕ) : ℤ) + 1) = S⁻¹ * lam := by
        rw [show -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by simp, Ψ_nat, pow_one]
      have e3 : Ψ (-((0 : ℕ) : ℤ) - 1) = S⁻¹ * mu := by
        rw [show -((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by simp, Ψ_neg, pow_one]
      have e4 : δ (-((0 : ℕ) : ℤ)) = 1 := by simp [δ]
      rw [e1, e2, e3, e4]
      linear_combination S⁻¹ * lam_mu + S_inv_mul
    · have e1 : Ψ (-((j + 1 : ℕ) : ℤ) + 1) = S⁻¹ * mu ^ j := by
        rw [show -((j + 1 : ℕ) : ℤ) + 1 = -((j : ℕ) : ℤ) by push_cast; ring, Ψ_neg]
      have e2 : Ψ (-((j + 1 : ℕ) : ℤ) - 1) = S⁻¹ * mu ^ (j + 2) := by
        rw [show -((j + 1 : ℕ) : ℤ) - 1 = -((j + 2 : ℕ) : ℤ) by push_cast; ring, Ψ_neg]
      have e3 : δ (-((j + 1 : ℕ) : ℤ)) = 0 := by simp [δ]; omega
      rw [e1, e2, e3, Ψ_neg]
      linear_combination (-(S⁻¹ * mu ^ j)) * mu_quad

lemma uniq (D : ℤ → ℚ⟦X⟧)
    (h : ∀ k, (1 - X - X ^ 2 + X ^ 3) * D k = X * D (k + 1) + X ^ 2 * D (k - 1)) :
    ∀ k, D k = 0 := by
  have hd : ∀ n : ℕ, ∀ k, X ^ n ∣ D k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have e : D k = X * (D k + X * D k - X ^ 2 * D k + D (k + 1) + X * D (k - 1)) := by
        linear_combination h k
      rw [e, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (dvd_sub (dvd_add (ih k) (Dvd.dvd.mul_left (ih k) _))
        (Dvd.dvd.mul_left (ih k) _)) (ih (k + 1))) (Dvd.dvd.mul_left (ih (k - 1)) _)
  intro k
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) k)) n (by omega)
  simpa using this

lemma Φ_eq_Ψ (k : ℤ) : Φ k = Ψ k := by
  have := uniq (fun k => Φ k - Ψ k) (fun k => by
    linear_combination Φ_rec k - Ψ_rec k)
  exact sub_eq_zero.1 (this k)

lemma a_eq_cnt (n : ℕ) : a n = cnt (n + 1) 0 := by
  classical
  let L := (ws (n + 1)).filter (fun p => decide (endHeight p = 0 ∧ ¬ HasPeak p))
  have e : {p : List Step // pathWeight p = n ∧ endHeight p = 0 ∧ ¬ HasPeak p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by simp [L, mem_ws])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), cnt, List.countP_eq_length_filter]

lemma gf_eq : S * (1 - 2 * X - X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : ℚ⟦X⟧)⁻¹ = S⁻¹ := by
  have hR : (1 - 2 * X - X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : ℚ⟦X⟧) = S ^ 2 := by
    rw [S_sq, R]
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by rw [hR]; simp [S_const]), hR]
  linear_combination S * S_inv_mul

lemma a_eq_aGF (n : ℕ) : (a n : ℚ) = aGF n := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  rw [aGF, gf_eq, a_eq_cnt]
  simpa [Φ, Ψ] using h

/-- The recurrence for the coefficients of the g.f. (the earlier edition's theorem; the argument
follows the proof of oeis-a182904 on upstream main). -/
theorem aGF_rec : ∀ n : ℕ, 7 ≤ n →
    (n : ℚ) * aGF n + ((n : ℚ) - 2) * aGF (n - 1) + (-7 * (n : ℚ) + 10) * aGF (n - 2)
      + (-3 * (n : ℚ) + 6) * aGF (n - 3) + (-(n : ℚ) + 2) * aGF (n - 4)
      + (-5 * (n : ℚ) + 14) * aGF (n - 5) + (-5 * (n : ℚ) + 18) * aGF (n - 6)
      + (3 * (n : ℚ) - 12) * aGF (n - 7) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS := S_sq
  unfold R at hS
  unfold aGF
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat PowerSeries.C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat PowerSeries.C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key :
      (2 + 2 * X - 14 * X ^ 2 - 6 * X ^ 3 - 2 * X ^ 4 - 10 * X ^ 5 - 10 * X ^ 6
        + 6 * X ^ 7) * (X * d⁄dX ℚ G) + (-2 * X - 8 * X ^ 2 - 6 * X ^ 3 - 4 * X ^ 4
        - 22 * X ^ 5 - 24 * X ^ 6 + 18 * X ^ 7) * G =
      0 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X - X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (X + 3 * X ^ 2) * ((2 - 4 * X - 2 * X ^ 2 - 2 * X ^ 4 - 4 * X ^ 5
      + 2 * X ^ 6) * h2 - (-2 - 2 * X - 4 * X ^ 3 - 10 * X ^ 4 + 6 * X ^ 5) * hG + (S * h1
      - 2 * d⁄dX ℚ S * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m + 7)) key
  simp [← map_ofNat PowerSeries.C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t,
    coeff_X_pow_mul'] at h ⊢
  linear_combination h / 2

end OMA.P_oeis_a182904_c2

open OMA.P_oeis_a182904_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182904_c2.main := by
  refine ⟨aGF_rec, fun n hn => ?_⟩
  simp only [a_eq_aGF]
  linear_combination aGF_rec n hn
