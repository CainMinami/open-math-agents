import OMAStatements.S_oeis_a171849_c2
import Mathlib

namespace OMA.P_oeis_a171849_c2

open OMA.S_oeis_a171849_c2 PowerSeries

instance : Fintype Step := ⟨{.U, .H, .D}, by rintro ⟨⟩ <;> simp⟩

/-- The sum of `f` over all step lists of length `n`. -/
def SW (f : List Step → ℚ) (n : ℕ) : ℚ := ∑ v : Fin n → Step, f (.ofFn v)

lemma SW_zero (f : List Step → ℚ) : SW f 0 = f [] := by simp [SW]

lemma SW_succ (f : List Step → ℚ) (n : ℕ) : SW f (n + 1) =
    SW (fun p => f (.U :: p)) n + SW (fun p => f (.H :: p)) n + SW (fun p => f (.D :: p)) n := by
  rw [SW, ← (Fin.consEquiv fun _ => Step).sum_comp, Fintype.sum_prod_type]
  show ∑ x ∈ ({.U, .H, .D} : Finset Step), _ = _
  simp [SW, add_assoc]

open Classical in
/-- The weighted generating function of the peakless paths from height `h`. -/
noncomputable def F (w : ℕ → List Step → ℚ) (h : ℕ) : ℚ⟦X⟧ :=
  mk fun m => SW (fun p => if IsMotzkin h p ∧ NoPeak p then w h p else 0) m

open Classical in
/-- The first step decomposition. -/
lemma F_rec (w : ℕ → List Step → ℚ) (hU : ∀ h p, w h (.U :: p) = w (h + 1) p)
    (hD : ∀ h p, w (h + 1) (.D :: p) = w h p) (h : ℕ) :
    F w h = C (if h = 0 then w 0 [] else 0) + X * (F w (h + 1) + F (fun h p => w h (.H :: p)) h +
      (if h = 0 then 0 else F w (h - 1)) - X * F w h) := by
  ext (_ | _ | n) <;> cases h <;> simp [F, SW_zero, SW_succ, IsMotzkin, NoPeak, hU, hD] <;> simp [SW] <;> ring!

/-- Counting the paths. -/
noncomputable def Φ := F fun _ _ => 1

/-- The total areas. -/
noncomputable def A := F fun h p => levelArea h p

lemma A_rec (h : ℕ) : A h = X * (A (h + 1) + ((h : ℚ⟦X⟧) * Φ h + A h) +
    (if h = 0 then 0 else A (h - 1)) - X * A h) := by
  have e : F (fun h p => levelArea h (.H :: p)) h = ↑h * Φ h + A h := by
    ext n
    simp only [F, Φ, A, SW, coeff_mk, map_add, ← map_natCast C, coeff_C_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [levelArea]
  rw [← e]
  simpa [levelArea, A] using F_rec (fun h p => levelArea h p) (fun _ _ => rfl) (fun _ _ => rfl) h

lemma zero_of_dvd (D : ℚ⟦X⟧) (h : ∀ n, X ^ n ∣ D) : D = 0 := by
  ext n
  simpa using X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self

lemma Φ_eq (P : ℚ⟦X⟧) (hP : P = 1 + X * P + X ^ 2 * P * (P - 1)) (h : ℕ) :
    Φ h = P * (X * P) ^ h := by
  refine sub_eq_zero.1 (zero_of_dvd _ fun n => ?_)
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have e : Φ h - P * (X * P) ^ h = X * (Φ (h + 1) - P * (X * P) ^ (h + 1) +
        (Φ h - P * (X * P) ^ h) + (if h = 0 then 0 else Φ (h - 1) - P * (X * P) ^ (h - 1)) -
        X * (Φ h - P * (X * P) ^ h)) := by
      have := F_rec (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ => rfl) h
      rcases h with _ | k <;> simp [Φ] at this ⊢
      · linear_combination this - hP
      · linear_combination this - (X * P) ^ (k + 1) * hP
    rw [e, pow_succ']
    refine mul_dvd_mul_left X (dvd_sub (dvd_add (dvd_add (ih _) (ih _)) ?_) ((ih _).mul_left _))
    split_ifs
    exacts [dvd_zero _, ih _]

/-- Green's identity for the two systems, with the geometric sum done. -/
lemma green (P : ℚ⟦X⟧) (hP : P = 1 + X * P + X ^ 2 * P * (P - 1)) (n : ℕ) :
    (1 - (X * P) ^ 2) ^ 2 * A 0 - X ^ 3 * P ^ 4 = (X * P) ^ n *
      (X * (1 - (X * P) ^ 2) ^ 2 * P * (A (n + 1) - X * P * A n) -
        X ^ 3 * P ^ 4 * (X * P) ^ n * ((n : ℚ⟦X⟧) + 1 - (n : ℚ⟦X⟧) * (X * P) ^ 2)) := by
  induction n with
  | zero =>
    have e := A_rec 0
    simp at e ⊢
    linear_combination (1 - (X * P) ^ 2) ^ 2 * (P * e - A 0 * hP)
  | succ n ih =>
    have e := A_rec (n + 1)
    rw [Φ_eq P hP] at e
    simp at e ⊢
    linear_combination ih + (X * P) ^ n * (1 - (X * P) ^ 2) ^ 2 * X * P * (P * e - A (n + 1) * hP)

end OMA.P_oeis_a171849_c2

open OMA.S_oeis_a171849_c2 OMA.P_oeis_a171849_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a171849_c2.main := by
  intro T G hT hG
  have g : (1 - (X * T) ^ 2) ^ 2 * A 0 - X ^ 3 * T ^ 4 = 0 := zero_of_dvd _ fun n => by
    rw [green T hT n]
    exact (pow_dvd_pow_of_dvd (dvd_mul_right X T) n).mul_right _
  have eG : G = A 0 := by
    refine mul_right_cancel₀ (b := (1 - (X * T) ^ 2) ^ 2)
      (fun e => by simpa using congrArg constantCoeff e) ?_
    linear_combination T ^ 2 * hG - g - G * (1 + X ^ 2 * T ^ 2 + T * (1 - X + X ^ 2)) * hT
  have ha : ∀ n, (a n : ℚ) = coeff n G := by
    intro n
    rw [a, show {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} =
        .ofFn '' {v : Fin n → Step | IsMotzkin 0 (.ofFn v) ∧ NoPeak (.ofFn v)} from ?_,
      finsum_mem_image List.ofFn_injective.injOn, finsum_mem_def, finsum_eq_sum_of_fintype]
    · classical simp [eG, A, F, SW, Set.indicator_apply]
    ext p
    refine ⟨fun ⟨h, hp⟩ => ?_, fun ⟨v, hv, e⟩ => e ▸ ⟨List.length_ofFn .., hv⟩⟩
    subst h
    exact ⟨p.get, by simpa using hp, List.ofFn_get p⟩
  refine ⟨ha, fun n hn => ?_⟩
  simp only [ha]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- A first order differential equation for G, from those for the two hypotheses.
  have d := congrArg (d⁄dX ℚ) hG
  have e := congrArg (d⁄dX ℚ) hT
  simp [← map_ofNat C] at d e
  simp only [map_ofNat] at d e
  let B : ℚ⟦X⟧ := 1-X+X^2
  let R : ℚ⟦X⟧ := 1-2*X-X^2-2*X^3+X^4
  have key : d⁄dX ℚ G*(X*B*R^2) + G*(R*(1-3*X-2*X^2-3*X^3+6*X^4-3*X^5+X^6)) = 4*X^3-4*X^5 := by
    linear_combination X*B*R*d + (1-X-2*X^2+3*X^3-2*X^4+7*X^5-3*X^6)*hG +
      X^3*((8*X^2*B*T^2+4*(1-X^2)*(B*T+1)+8*X^3*B*T*d⁄dX ℚ T)*hT - 2*X*B*T*(2*X^2*T-B)*e)
  simp only [B, R] at key
  ring_nf at key
  have h := congrArg (coeff (m+10)) key
  rcases m with _|m <;>
  simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow_mul', coeff_X_pow, coeff_succ_mul_X,
    coeff_succ_X_mul, coeff_derivative] at h ⊢ <;>
  linarith
