import OMAStatements.S_oeis_a186740_c2
import Mathlib

/-!
The polynomials D satisfy D(n+2) = D(n+1) - X D(n).
Interpolation at zero and the reciprocal squared cosine nodes factors
D(2q). Its logarithmic derivative then gives the column identity.
Cassini's identity shows that the second difference of the columns
vanishes to order 2q+1, so each row has an eventually zero second difference.
-/

open PowerSeries OMA.S_oeis_a186740_c2
namespace Array186740
noncomputable section

private abbrev R := PowerSeries ℝ
private def D : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => D (n+1) - Polynomial.X * D n

private theorem dc (n k : ℕ) :
    (D n).coeff k = (-1:ℝ)^k * (Nat.choose (n-k) k : ℝ) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k <;> simp [D,Polynomial.coeff_one]
  | one =>
    cases k with
    | zero => simp [D]
    | succ k => simp [D, Polynomial.coeff_one, show 1 - (k+1) = 0 by omega]
  | more n ih jh =>
    rw [D,Polynomial.coeff_sub,jh]
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul,ih]
      by_cases h : k ≤ n
      · rw [show n+2-(k+1) = (n-k).succ by omega, Nat.choose_succ_succ,
            show n+1-(k+1) = n-k by omega, pow_succ]
        push_cast
        ring
      · rw [show n+2-(k+1) = 0 by omega, show n+1-(k+1) = 0 by omega,
            show n-k = 0 by omega,Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
        simp

private theorem dg (q : ℕ) : (D (2*q)).natDegree ≤ q := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [dc,Nat.choose_eq_zero_of_lt (by omega)]
  simp

private theorem cd (q k : ℕ) : coeff k (den q) = (D (2*q)).coeff k := by
  rw [den,algebraMap_eq,map_sum]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,dc]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem coeD (q : ℕ) : (D (2*q) : R) = den q := by
  ext k
  rw [Polynomial.coeff_coe,cd]

private def z (q j : ℕ) : ℝ := j * Real.pi / (2*(q:ℝ)+1)
private def b (q j : ℕ) := (2 * Real.cos (z q j))^2

private theorem bounds {q j : ℕ} (hj : j ∈ Finset.Icc 1 q) :
    0 < z q j ∧ z q j < Real.pi / 2 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have hp : (0:ℝ) < j := by exact_mod_cast hl
  have hq : (j:ℝ) ≤ q := by exact_mod_cast hu
  unfold z
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by nlinarith [Real.pi_pos])⟩

private theorem trig (t : ℝ) (ht : 0 < Real.cos t) (n : ℕ) :
    (D n).eval (((2*Real.cos t)^2)⁻¹) * (2*Real.cos t)^n * Real.sin t =
    Real.sin (((n:ℝ)+1)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D]
  | one =>
    simp only [D,Polynomial.eval_one,one_mul,pow_one,Nat.cast_one,one_add_one_eq_two,
      Real.sin_two_mul]
    ring
  | more n ih jh =>
    have h := Real.sin_add_sin (((n:ℝ)+3)*t) (((n:ℝ)+1)*t)
    rw [show (((n:ℝ)+3)*t+((n:ℝ)+1)*t)/2 = (n+1+1)*t by ring,
        show (((n:ℝ)+3)*t-((n:ℝ)+1)*t)/2 = t by ring] at h
    push_cast at jh ⊢
    rw [show ((n:ℝ)+2+1)*t = (n+3)*t by ring, eq_sub_of_add_eq h, ← jh, ← ih,
        D,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X, pow_add _ n 2, pow_succ _ n]
    field_simp

private theorem pos {q j : ℕ} (hj : j ∈ Finset.Icc 1 q) : 0 < Real.cos (z q j) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(bounds hj).1,Real.pi_pos], (bounds hj).2⟩

private theorem root {q j : ℕ} (hj : j ∈ Finset.Icc 1 q) :
    (D (2*q)).eval (b q j)⁻¹ = 0 := by
  have h := trig _ (pos hj) (2*q)
  push_cast at h
  have he : (2*(q:ℝ)+1)*z q j = j * Real.pi := by
    unfold z
    field_simp
  rw [he, Real.sin_nat_mul_pi] at h
  have hp := Real.sin_pos_of_pos_of_lt_pi (bounds hj).1 (by linarith [(bounds hj).2,Real.pi_pos])
  have hc := pos hj
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')).resolve_right (by positivity)

private def factor (w : ℝ) : Polynomial ℝ := 1 - Polynomial.C w * Polynomial.X

private theorem splitD (q : ℕ) :
    D (2*q) = ∏ j ∈ Finset.Icc 1 q, factor (b q j) := by
  classical
  let s := Finset.Icc 1 q
  let g := fun j => (b q j)⁻¹
  have gn {j : ℕ} (h : j ∈ s) : b q j ≠ 0 := by
    have := pos h
    unfold b
    positivity
  have inj : Set.InjOn g s := by
    have step {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (h : i < j) : b q j < b q i := by
      have hh : z q i < z q j := by
        unfold z
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos)
          (by positivity)
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (bounds hi).1.le
        (by linarith [(bounds hj).2,Real.pi_pos]) hh
      unfold b
      nlinarith [pos hj]
    intro i hi j hj he
    have e : b q i = b q j := inv_injective he
    rcases lt_trichotomy i j with h|h|h
    · exact ((step hi hj h).ne e.symm).elim
    · exact h
    · exact ((step hj hi h).ne e).elim
  have card : (insert 0 (s.image g)).card = q+1 := by
    have h : 0 ∉ s.image g := by
      intro hx
      obtain ⟨j,hj,hz⟩ := Finset.mem_image.mp hx
      exact inv_ne_zero (gn hj) hz
    rw [Finset.card_insert_of_notMem h, Finset.card_image_iff.mpr inj]
    simp [s,Nat.card_Icc]
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (insert 0 (s.image g))
  · rw [card]
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (dg q)) (by exact_mod_cast Nat.lt_succ_self q)
  · have h : (∏ j ∈ s, factor (b q j)).natDegree ≤ q := by
      apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _j ∈ s, (1:ℕ) := by
          refine Finset.sum_le_sum fun j _ => (Polynomial.natDegree_sub_le _ _).trans ?_
          simp only [Polynomial.natDegree_one, max_le_iff]
          exact ⟨by decide,(Polynomial.natDegree_mul_le.trans (by simp))⟩
        _ = q := by simp [s,Nat.card_Icc]
    rw [card]
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le h) (by exact_mod_cast Nat.lt_succ_self q)
  · intro x hx
    rw [Polynomial.eval_prod]
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rw [← Polynomial.coeff_zero_eq_eval_zero,dc]
      simp [factor]
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      rw [show (D (2*q)).eval (g j) = 0 from root hj]
      exact (Finset.prod_eq_zero hj (by simp [factor,g,gn hj])).symm

private theorem splitSeries (q : ℕ) :
    den q = ∏ j ∈ Finset.Icc 1 q, (1 - C (b q j) * X) := by
  rw [← coeD,splitD,← Polynomial.coeToPowerSeries.ringHom_apply,map_prod]
  simp [factor,Polynomial.coeToPowerSeries.ringHom_apply]

private def th (f : R) : R := X * derivative ℝ f
private def geo (w : ℝ) : R := mk fun i => w^i
private def col (q : ℕ) : R := mk fun n => T n q

private theorem invGeo (w : ℝ) : geo w * (1-C w*X) = 1 := by
  rw [mul_sub,mul_one,← mul_assoc,mul_comm (geo w)]
  ext n
  cases n with
  | zero => simp [geo]
  | succ n =>
    rw [map_sub,coeff_succ_mul_X,coeff_C_mul,geo,coeff_mk,coeff_mk,coeff_one,
      if_neg (by omega),pow_succ]
    ring

private theorem thmul (f g : R) : th (f*g) = th f*g + f*th g := by
  simp only [th,Derivation.leibniz,smul_eq_mul]
  ring

private theorem thcoeff (f : R) (n : ℕ) : coeff n (th f) = (n:ℝ)*coeff n f := by
  cases n with
  | zero => simp [th]
  | succ n => rw [th,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

private theorem logProd (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ s, geo (w j)) * (∏ j ∈ s, (1-C (w j)*X)) =
    C (s.card:ℝ) * (∏ j ∈ s, (1-C (w j)*X)) - th (∏ j ∈ s, (1-C (w j)*X)) := by
  induction s using Finset.induction_on with
  | empty => simp [th]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj,Finset.card_insert_of_notMem hj,
        Nat.cast_add,Nat.cast_one,map_add,map_one,thmul]
    have h : th (1 - C (w j)*X) = -(C (w j)*X) := by
      simp [th,Derivation.leibniz,mul_comm]
    rw [h]
    linear_combination (∏ i ∈ s, (1-C (w i)*X)) * invGeo (w j) + (1-C (w j)*X)*ih

private theorem logD (q : ℕ) : col q * den q = C (q:ℝ)*den q - th (den q) := by
  have he : col q = ∑ j ∈ Finset.Icc 1 q, geo (b q j) := by
    ext n
    rw [col,coeff_mk,T,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geo,coeff_mk,b,← pow_mul,mul_pow]
    rfl
  rw [he,splitSeries,logProd]
  simp [Nat.card_Icc]

private theorem column (q : ℕ) : col q * den q = num q := by
  rw [logD]
  ext n
  rw [map_sub,coeff_C_mul,thcoeff,cd,dc,num,algebraMap_eq,map_sum]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · ring
  · by_cases hn : n = q
    · subst n; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      ring

private theorem step (q : ℕ) :
    den (q+2) = (1-2*X)*den (q+1) - X^2*den q := by
  have he (n : ℕ) : D (n+4) = (1-2*Polynomial.X)*D (n+2) - Polynomial.X^2*D n := by
    have recD (m : ℕ) : D (m+2) = D (m+1) - Polynomial.X * D m := by rw [D]
    rw [recD (n+2),recD (n+1),recD n]
    ring
  rw [← coeD,← coeD,← coeD,show 2*(q+2) = 2*q+4 by omega,he,
      show 2*(q+1) = 2*q+2 by omega]
  simp [two_mul]

/-- Cassini's identity for the even subsequence. -/
private theorem det (q : ℕ) : den (q+2)*den q - den (q+1)^2 = -X^(2*q+1) := by
  induction q with
  | zero =>
    have h0 : den 0 = 1 := by rw [← coeD]; simp [D]
    have h1 : den 1 = 1-X := by rw [← coeD]; norm_num [D]
    rw [step,h0,h1]
    ring
  | succ q ih =>
    rw [step (q+1), show 2*(q+1)+1 = (2*q+1)+2 by omega,pow_add]
    linear_combination X^2*ih - den (q+2)*step q

private theorem unitD (q : ℕ) : IsUnit (den q) := by
  rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply,cd,dc]
  simp

private theorem diff (q : ℕ) :
    X^(2*q+1) ∣ col (q+2) + col q - 2*col (q+1) := by
  let f := col (q+2) + col q - 2*col (q+1)
  let g := C ((q:ℝ)+1) - col (q+1)
  have he : f * (den (q+2)*den q) =
      2*g*(den (q+2)*den q - den (q+1)^2) - th (den (q+2)*den q - den (q+1)^2) := by
    have ts (u v : R) : th (u-v) = th u - th v := by rw [th,map_sub,mul_sub]; rfl
    rw [ts,thmul,pow_two,thmul]
    unfold f g
    have a := logD (q+2)
    have b := logD (q+1)
    have c := logD q
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,map_add,map_ofNat,map_one] at a b ⊢
    linear_combination den q * a + den (q+2) * c - 2*den (q+1)*b
  have hd : X^(2*q+1) ∣ f * (den (q+2)*den q) := by
    rw [he,det]
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_refl _)) _
    · apply X_pow_dvd_iff.mpr
      intro i hi
      rw [thcoeff,map_neg,coeff_X_pow,if_neg (by omega),neg_zero,mul_zero]
  obtain ⟨r,hr⟩ := ((unitD (q+2)).mul (unitD q)).exists_right_inv
  have hh := dvd_mul_of_dvd_left hd r
  rwa [mul_assoc,hr,mul_one] at hh

private theorem row (n : ℕ) :
    ∃ H : Polynomial ℝ, mk (fun k => T n (k+1)) * (1-X)^2 = (H : R) := by
  let r : R := mk fun k => T n (k+1)
  let f := r * (1-X)^2
  refine ⟨trunc (n+2) f, ?_⟩
  change f = _
  ext m
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
    have h := X_pow_dvd_iff.mp (diff (k+1)) n (by omega)
    rw [show (2:R)*col (k+1+1) = col (k+1+1)+col (k+1+1) by ring,
      map_sub,map_add,map_add,col,col,col,coeff_mk,coeff_mk,coeff_mk] at h
    rw [show f = r + (r * X) * X - (r * X + r * X) by unfold f; ring,
      map_sub,map_add,map_add,coeff_succ_mul_X,coeff_succ_mul_X,coeff_succ_mul_X]
    unfold r
    simp only [coeff_mk]
    linear_combination h

end
end Array186740

open Array186740

theorem OMA.solution : type_of% @OMA.S_oeis_a186740_c2.main := by
  exact ⟨fun q _ => column q, row⟩
