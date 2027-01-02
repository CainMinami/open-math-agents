import OMAStatements.S_oeis_a114590_c2
import Mathlib

namespace OMA.P_oeis_a114590_c2

open OMA.S_oeis_a114590_c2 PowerSeries

open Classical in
/-- 1 if `p`, drawn from height `h`, is a hill-free Dyck path, else 0. -/
noncomputable def w (h : ℕ) (p : List Step) : ℚ := if IsDyck h p ∧ HillFree h p then 1 else 0

/-- 1 at even levels. -/
def ev (k : ℕ) : ℚ := if Even k then 1 else 0

lemma len_ge (p : List Step) : ∀ h, IsDyck h p → h ≤ p.length := by
  induction p with
  | nil => simp [IsDyck]
  | cons x q ih =>
    rintro (_ | h) hp <;> cases x <;> simp [IsDyck] at hp ⊢ <;> have := ih _ hp <;> omega

lemma w_long (h : ℕ) (p : List Step) (hp : p.length < h) : w h p = 0 :=
  if_neg fun H => by have := len_ge p h H.1; omega

lemma w_D (h : ℕ) (p : List Step) : w (h + 1) (Step.D :: p) = w h p := rfl

lemma w_UU (p : List Step) : w 0 (Step.U :: Step.U :: p) = w 1 (Step.U :: p) := rfl

lemma w_D0 (p : List Step) : w 0 (Step.D :: p) = 0 := if_neg (by simp [IsDyck])

lemma w_UD (p : List Step) : w 0 (Step.U :: Step.D :: p) = 0 := if_neg (by simp [HillFree])

lemma w_U (h : ℕ) (p : List Step) : w (h + 1) (Step.U :: p) = w (h + 2) p := by
  unfold w
  classical exact if_congr (by rcases p with _ | ⟨_ | _, r⟩ <;> simp [IsDyck, HillFree, add_assoc]) rfl rfl

lemma e_D (h : ℕ) (p : List Step) : evenPeaks (h + 1) (Step.D :: p) = evenPeaks h p := by
  simp [evenPeaks]

lemma e_UU (h : ℕ) (r : List Step) :
    evenPeaks h (Step.U :: Step.U :: r) = evenPeaks (h + 1) (Step.U :: r) := by
  simp [evenPeaks]

lemma e_UD (h : ℕ) (r : List Step) :
    (evenPeaks h (Step.U :: Step.D :: r) : ℚ) = ev (h + 1) + evenPeaks h r := by
  simp [evenPeaks, ev, Nat.even_iff]

/-- All step lists of length `n`. -/
def ws : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => (ws n).image (List.cons Step.U) ∪ (ws n).image (List.cons Step.D)

lemma mem_ws (n : ℕ) : ∀ p, p ∈ ws n ↔ p.length = n := by
  induction n with
  | zero => simp [ws]
  | succ n ih => rintro (_ | ⟨_ | _, q⟩) <;> simp [ws, ih]

lemma sum_ws (L : ℕ) (f : List Step → ℚ) : ∑ p ∈ ws (L + 1), f p =
    ∑ p ∈ ws L, f (Step.U :: p) + ∑ p ∈ ws L, f (Step.D :: p) := by
  rw [ws, Finset.sum_union, Finset.sum_image, Finset.sum_image] <;>
    simp [Finset.disjoint_left, Set.InjOn]

/-- The number of paths of length `L` from height `h`. -/
noncomputable def g (L h : ℕ) : ℚ := ∑ p ∈ ws L, w h p

/-- Their peaks at even levels. -/
noncomputable def T (L h : ℕ) : ℚ := ∑ p ∈ ws L, w h p * evenPeaks h p

lemma g_long (L h : ℕ) (hl : L < h) : g L h = 0 :=
  Finset.sum_eq_zero fun p hp => w_long h p (by rwa [(mem_ws L p).1 hp])

lemma T_long (L h : ℕ) (hl : L < h) : T L h = 0 :=
  Finset.sum_eq_zero fun p hp => by rw [w_long h p (by rwa [(mem_ws L p).1 hp]), zero_mul]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = g L (h + 2) + g L h := by
  simp only [g, sum_ws, w_U, w_D]

lemma g_zero (L : ℕ) : g (L + 2) 0 = g (L + 1) 1 - g L 0 := by
  simp only [g, sum_ws, w_UU, w_UD, w_D0, w_D, Finset.sum_const_zero, add_zero]
  ring

lemma T_zero (L : ℕ) : T (L + 2) 0 = T (L + 1) 1 - T L 0 := by
  simp only [T, sum_ws, w_UU, w_UD, w_D0, w_D, e_UU, e_D, zero_mul, Finset.sum_const_zero, add_zero]
  ring

lemma T_succ (L h : ℕ) :
    T (L + 1) (h + 1) = T L (h + 2) + ev (h + 2) * g (L - 1) (h + 1) + T L h := by
  cases L with
  | zero =>
    simp only [T, sum_ws]
    simp [g, ws, w_long, evenPeaks]
  | succ L =>
    simp only [T, g, sum_ws, w_U, w_D, e_UD, e_UU, e_D, Nat.add_sub_cancel]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring

noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := mk fun m => g (2 * m + h) h
noncomputable def Θ (h : ℕ) : ℚ⟦X⟧ := mk fun m => T (2 * m + h) h

lemma Φ_zero : Φ 0 = 1 + X * (Φ 1 - Φ 0) := by
  ext (_ | n)
  · simp [Φ, g, ws]
    exact if_pos ⟨rfl, trivial⟩
  · simp [Φ, mul_add, g_zero]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = Φ h + X * Φ (h + 2) := by
  ext (_ | n)
  · simp (disch := omega) [Φ, g_succ, g_long]
  · simp only [Φ, map_add, coeff_succ_X_mul, coeff_mk]
    rw [show 2 * (n + 1) + (h + 1) = 2 * (n + 1) + h + 1 by ring, g_succ,
      show 2 * n + (h + 2) = 2 * (n + 1) + h by ring, add_comm]

lemma Θ_zero : Θ 0 = X * (Θ 1 - Θ 0) := by
  ext (_ | n)
  · simp [Θ, T, ws, evenPeaks]
  · simp [Θ, mul_add, T_zero]

lemma uniq (D : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * (D 1 - D 0))
    (hs : ∀ h, D (h + 1) = D h + X * D (h + 2)) (h : ℕ) : D h = 0 := by
  have hd : ∀ n h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ']
      induction h with
      | zero => rw [h0]; exact mul_dvd_mul_left X (dvd_sub (ih 1) (ih 0))
      | succ h e => rw [hs]; exact dvd_add e (mul_dvd_mul_left X (ih _))
  ext n
  simpa using X_pow_dvd_iff.1 (hd (n + 1) h) n n.lt_succ_self

/-- The Catalan series. -/
noncomputable def Cc : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma hq : X * Cc ^ 2 - Cc + 1 = 0 := by
  have h : Cc ^ 2 * X + 1 = Cc := by
    simpa [Cc] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  linear_combination h

noncomputable def F : ℚ⟦X⟧ := (1 - X * (Cc - 1))⁻¹
noncomputable def K : ℚ⟦X⟧ := (1 - X ^ 2 * Cc ^ 4)⁻¹

lemma hF : F * (1 - X * (Cc - 1)) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK : K * (1 - X ^ 2 * Cc ^ 4) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

lemma Φ_eq (h : ℕ) : Φ h = F * Cc ^ h :=
  sub_eq_zero.1 <| uniq (fun h => Φ h - F * Cc ^ h) (by linear_combination Φ_zero - hF)
    (fun h => by linear_combination Φ_succ h + F * Cc ^ h * hq) h

/-- The peaks at even levels per path, by height. -/
noncomputable def β : ℕ → ℚ⟦X⟧
  | 0 => X ^ 2 * Cc ^ 2 * F * K
  | h + 1 => if Even h then X * Cc * K else X ^ 2 * Cc ^ 3 * K

noncomputable def σ : ℕ → ℚ⟦X⟧
  | 0 => β 0
  | h + 1 => σ h + β (h + 1)

lemma D_rel (h : ℕ) : β (h + 1) = X * Cc * (β (h + 2) * Cc + C (ev (h + 2))) := by
  by_cases e : Even h <;> simp only [β, ev, Nat.even_add_one, e, not_true_eq_false,
    not_false_eq_true, if_true, if_false, map_one, map_zero, add_zero]
  · linear_combination X * Cc * hK
  · ring

lemma Θ_succ (h : ℕ) :
    Θ (h + 1) = Θ h + X * Θ (h + 2) + C (ev (h + 2)) * X * (F * Cc ^ (h + 1)) := by
  rw [← Φ_eq]
  ext (_ | n)
  · simp (disch := omega) [Θ, T_succ, T_long, g_long, mul_assoc]
  · simp [Θ, Φ, mul_assoc, show 2 * (n + 1) + h = 2 * n + (h + 2) by ring, ← add_assoc, T_succ]
    ring

lemma Θ_eq (h : ℕ) : Θ h = F * Cc ^ h * σ h := by
  refine sub_eq_zero.1 (uniq (fun h => Θ h - F * Cc ^ h * σ h) ?_ (fun h => ?_) h)
  · simp only [σ, β, Even.zero, if_true]
    linear_combination Θ_zero - X ^ 2 * Cc ^ 2 * F * K * hF
  · simp only [σ]
    linear_combination Θ_succ h - F * Cc ^ h * D_rel h + F * Cc ^ h * (σ h + β (h + 1)) * hq

lemma S_sq : S ^ 2 = 1 - 4 * X := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  exact add_sub_cancel _ _

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have h := constantCoeff_subst_eq_zero hR (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  rw [subst_sub (.of_constantCoeff_zero' hR), ← coe_substAlgHom (.of_constantCoeff_zero' hR),
    map_one, map_sub, map_one, sub_eq_zero, coe_substAlgHom] at h
  exact h

lemma S_eq : S = 1 - 2 * X * Cc := by
  have h : S ^ 2 = (1 - 2 * X * Cc) ^ 2 := by rw [S_sq]; linear_combination -4 * X * hq
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun e => ?_
  have := congrArg constantCoeff e
  norm_num [S_const] at this

lemma G_eq : G = F * β 0 := by
  refine ((PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2 ?_).symm
  have h2 : K * (Cc ^ 2 * S) = 1 := by
    rw [S_eq]; linear_combination hK + K * (X * Cc ^ 2 - Cc - 1) * hq
  have h3 : (X + 2) * F = 1 + Cc := by linear_combination (1 + Cc) * hF + F * hq
  simp only [β]
  linear_combination 2 * X * S * hq + (1 + 2 * X) * S * S_eq
    - (1 + 2 * X + 2 * X ^ 2 * Cc ^ 2 * K * ((X + 2) * F) ^ 2) * S_sq
    + 2 * X ^ 2 * S * ((X + 2) * F + 1 + Cc) * h3 + 2 * X ^ 2 * S * ((X + 2) * F) ^ 2 * h2

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  classical
  rw [G_eq, a, Nat.subtype_card
    ((((ws (2 * (n + 2))).filter fun p => IsDyck 0 p ∧ HillFree 0 p).sigma
      fun p => Finset.range (evenPeaks 0 p)).map (Equiv.sigmaEquivProd _ _).toEmbedding),
    Finset.card_map, Finset.card_sigma, Finset.sum_filter]
  · have h := congrArg (coeff (n + 2)) (Θ_eq 0)
    simpa [Θ, T, w, σ] using h
  · simp [mem_ws, and_assoc]

end OMA.P_oeis_a114590_c2

open OMA.S_oeis_a114590_c2 OMA.P_oeis_a114590_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114590_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a_eq_coeff, G]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) S_sq
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (8*X - 28*X^2 - 56*X^4 - 32*X^5)*d⁄dX ℚ G + (-8*X - 72*X^2 + 96*X^3 - 16*X^4)*G = 16*X^2 - 16*X^3 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (2 - 7*X - 4*X^2 : ℚ⟦X⟧) ≠ 0) (by
    linear_combination X*((2 - 8*X + 4*X^2 - 16*X^3)*h2 - (-4 + 8*X - 40*X^2)*hG + (1 + 2*X^2)^2*(S*h1 - 2*d⁄dX ℚ S*S_sq)))
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
