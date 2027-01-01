import OMAStatements.S_oeis_a136092_c2
import Mathlib

namespace OMA_Helpers
open PowerSeries

/-- scaled one-dimensional walk numbers -/
noncomputable def w : ℕ → ℤ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | (m+1), k => (w m (k-1) + w m (k+1)) / ((m:ℚ)+1)

lemma w_succ (m : ℕ) (k : ℤ) : ((m:ℚ)+1) * w (m+1) k = w m (k-1) + w m (k+1) := by
  have : ((m:ℚ)+1) ≠ 0 := by positivity
  rw [w]; field_simp

lemma w_neg (m : ℕ) : ∀ k : ℤ, w m (-k) = w m k := by
  induction m with
  | zero => intro k; simp [w]
  | succ m ih =>
    intro k
    rw [w, w, show -k - 1 = -(k+1) by ring, show -k + 1 = -(k-1) by ring, ih, ih, add_comm]

lemma w_rel (m : ℕ) : ∀ k : ℤ, (k:ℚ) * w (m+1) k = w m (k-1) - w m (k+1) := by
  induction m with
  | zero =>
    intro k
    simp only [w]
    by_cases h1 : k = 1
    · subst h1; norm_num
    by_cases h2 : k = -1
    · subst h2; norm_num
    have h3 : k - 1 ≠ 0 := by omega
    have h4 : k + 1 ≠ 0 := by omega
    simp [h3, h4]
  | succ m ih =>
    intro k
    have a1 := w_succ (m+1) k
    have a2 := ih (k-1)
    have a3 := ih (k+1)
    have a4 := w_succ m (k-1)
    have a5 := w_succ m (k+1)
    have hne : ((m:ℚ)+1+1) ≠ 0 := by positivity
    rw [show k - 1 + 1 = k by ring] at a2 a4
    rw [show k + 1 - 1 = k by ring] at a3 a5
    push_cast at a1 a2 a3 a4 a5
    apply mul_left_cancel₀ hne
    linear_combination (k:ℚ) * a1 + a2 + a3 - a4 + a5

noncomputable def I (k : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun m => w m k

lemma I_neg (k : ℤ) : I (-k) = I k := by
  ext m; simp [I, w_neg]

lemma dI (k : ℤ) : derivative ℚ (I k) = I (k-1) + I (k+1) := by
  ext m
  rw [coeff_derivative]
  simp only [I, map_add, coeff_mk]
  rw [← w_succ]; ring

lemma relI (k : ℤ) : (k : ℚ⟦X⟧) * I k = X * (I (k-1) - I (k+1)) := by
  have hc : (k : ℚ⟦X⟧) = C (k:ℚ) := by simp
  rw [hc]
  ext m
  rw [coeff_C_mul]
  cases m with
  | zero =>
    simp only [I, coeff_mk, w, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    split_ifs with h
    · simp [h]
    · simp
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [I, coeff_mk, map_sub]
    exact w_rel m k

noncomputable def B (q j : ℤ) : ℚ⟦X⟧ := I (q - j) - I (q + j)

lemma dB (q j : ℤ) : derivative ℚ (B q j) = B (q-1) j + B (q+1) j := by
  simp only [B, map_sub, dI]
  rw [show q - j - 1 = q - 1 - j by ring, show q - j + 1 = q + 1 - j by ring,
    show q + j - 1 = q - 1 + j by ring, show q + j + 1 = q + 1 + j by ring]
  ring

lemma B_zero (j : ℤ) : B 0 j = 0 := by
  simp [B, I_neg]

/-- the reflection determinant -/
noncomputable def Dl (a b c : ℤ) : ℚ⟦X⟧ :=
  B a 1 * (B b 3 * B c 2 - B b 2 * B c 3) - B a 2 * (B b 3 * B c 1 - B b 1 * B c 3)
    + B a 3 * (B b 2 * B c 1 - B b 1 * B c 2)

lemma dDl (a b c : ℤ) : derivative ℚ (Dl a b c) =
    Dl (a-1) b c + Dl (a+1) b c + (Dl a (b-1) c + Dl a (b+1) c)
      + (Dl a b (c-1) + Dl a b (c+1)) := by
  simp only [Dl, map_sub, map_add, Derivation.leibniz, dB, smul_eq_mul]
  ring

lemma Dl_wall1 (a c : ℤ) : Dl a a c = 0 := by simp only [Dl]; ring
lemma Dl_wall2 (a b : ℤ) : Dl a b b = 0 := by simp only [Dl]; ring
lemma Dl_wall3 (a b : ℤ) : Dl a b 0 = 0 := by simp only [Dl, B_zero]; ring

lemma Dl_succ (m : ℕ) (a b c : ℤ) : ((m:ℚ)+1) * coeff (m+1) (Dl a b c) =
    coeff m (Dl (a-1) b c) + coeff m (Dl (a+1) b c) + (coeff m (Dl a (b-1) c)
      + coeff m (Dl a (b+1) c)) + (coeff m (Dl a b (c-1)) + coeff m (Dl a b (c+1))) := by
  have h := congrArg (coeff m) (dDl a b c)
  rw [coeff_derivative] at h
  simp only [map_add] at h
  rw [← h]; ring

lemma I_const (k : ℤ) : constantCoeff (I k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [I, w]

lemma B_const (q j : ℤ) (hq : 0 < q) (hj : 0 < j) :
    constantCoeff (B q j) = if q = j then 1 else 0 := by
  rw [B, map_sub, I_const, I_const, if_neg (by omega : ¬ (q + j = 0))]
  simp [sub_eq_zero]

lemma Dl_zero (a b c : ℤ) (h1 : b < a) (h2 : c < b) (h3 : 0 < c) :
    coeff 0 (Dl a b c) = if a = 3 ∧ b = 2 ∧ c = 1 then 1 else 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp only [Dl, map_sub, map_add, map_mul]
  rw [B_const a 1 (by omega) (by omega), B_const a 2 (by omega) (by omega),
    B_const a 3 (by omega) (by omega), B_const b 1 (by omega) (by omega),
    B_const b 2 (by omega) (by omega), B_const b 3 (by omega) (by omega),
    B_const c 1 (by omega) (by omega), B_const c 2 (by omega) (by omega),
    B_const c 3 (by omega) (by omega)]
  have e1 : ¬ a = 1 := by omega
  have e2 : ¬ a = 2 := by omega
  have e3 : ¬ b = 1 := by omega
  by_cases ha : a = 3
  · have e4 : ¬ b = 3 := by omega
    by_cases hb : b = 2
    · have e5 : c = 1 := by omega
      simp [ha, hb, e5]
    · simp [e3, e4, hb]
  · simp [e1, e2, ha]

/-- field identity -/
lemma field_id {K : Type*} [Field K] [CharZero K] (x u v i2 i3 i4 i5 i6 : K) (hx : x ≠ 0)
    (h1 : v = x * (u - i2)) (h2 : 2 * i2 = x * (v - i3)) (h3 : 3 * i3 = x * (i2 - i4))
    (h4 : 4 * i4 = x * (i3 - i5)) (h5 : 5 * i5 = x * (i4 - i6)) :
    x^9 * ((u - i2) * ((u - i4) * (u - i6) - (v - i5) * (v - i5))
      - (v - i3) * ((v - i3) * (u - i6) - (v - i5) * (i2 - i4))
      + (i2 - i4) * ((v - i3) * (v - i5) - (u - i4) * (i2 - i4))) =
    24*v^3 + x*(72*u*v^2) + x^2*(168*v^3 - 216*u^2*v) + x^3*(-72*u*v^2 + 120*u^3)
      + x^4*(96*v^3 - 96*u^2*v) := by
  have e2 : i2 = u - v / x := by field_simp; linear_combination h1
  have e3 : i3 = v - 2 * i2 / x := by field_simp; linear_combination h2
  have e4 : i4 = i2 - 3 * i3 / x := by field_simp; linear_combination h3
  have e5 : i5 = i3 - 4 * i4 / x := by field_simp; linear_combination h4
  have e6 : i6 = i4 - 5 * i5 / x := by field_simp; linear_combination h5
  rw [e6, e5, e4, e3, e2]
  field_simp
  ring

noncomputable def E0 (u v : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  24*v^3 + X*(72*u*v^2) + X^2*(168*v^3 - 216*u^2*v) + X^3*(-72*u*v^2 + 120*u^3)
      + X^4*(96*v^3 - 96*u^2*v)

lemma Dl_E : X^9 * Dl 3 2 1 = E0 (I 0) (I 1) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ⟦X⟧ →+* FractionRing ℚ⟦X⟧, φ = algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧) :=
    ⟨_, rfl⟩
  have hinj : Function.Injective φ := by rw [hφ]; exact IsFractionRing.injective _ _
  have hx : φ X ≠ 0 := by
    intro h; exact X_ne_zero (hinj (by rw [h, map_zero]))
  have hn : ∀ (n : ℕ) [n.AtLeastTwo], φ (OfNat.ofNat n) = OfNat.ofNat n := fun n _ => map_ofNat φ n
  have h1 := congrArg φ (relI 1)
  have h2 := congrArg φ (relI 2)
  have h3 := congrArg φ (relI 3)
  have h4 := congrArg φ (relI 4)
  have h5 := congrArg φ (relI 5)
  norm_num [hn] at h1 h2 h3 h4 h5
  haveI : CharZero (FractionRing ℚ⟦X⟧) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (FractionRing ℚ⟦X⟧)).injective
  have := field_id (φ X) (φ (I 0)) (φ (I 1)) (φ (I 2)) (φ (I 3)) (φ (I 4)) (φ (I 5)) (φ (I 6))
    hx h1 h2 h3 h4 h5
  apply hinj
  have n1 : I (-1) = I 1 := I_neg 1
  have n2 : I (-2) = I 2 := I_neg 2
  simp only [Dl, B, E0]
  norm_num [n1, n2, hn]
  linear_combination this

/-- the Euler operator -/
noncomputable def T : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

lemma T_apply (f : ℚ⟦X⟧) : T f = X * derivative ℚ f := rfl

lemma T_coeff (m : ℕ) (f : ℚ⟦X⟧) : coeff m (T f) = m * coeff m f := by
  rw [T_apply]
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma T_X : T X = X := by rw [T_apply]; simp
lemma T_u : T (I 0) = 2 * X * I 1 := by
  rw [T_apply, dI, show (0:ℤ) - 1 = -1 by norm_num, I_neg]; norm_num; ring
lemma T_v : T (I 1) = 2 * X * I 0 - I 1 := by
  rw [T_apply, dI]
  have := relI 1
  norm_num at this ⊢
  linear_combination this
lemma T_ofNat (n : ℕ) [n.AtLeastTwo] : T (ofNat(n) : ℚ⟦X⟧) = 0 := by
  have h : (ofNat(n) : ℚ⟦X⟧) = ((n:ℕ):ℚ⟦X⟧) := (Nat.cast_ofNat).symm
  rw [h]; exact T.map_natCast n

noncomputable def E1 (u v : ℚ⟦X⟧) : ℚ⟦X⟧ := (-72*v^3) + X^1*(72*u*v^2) + X^2*(-24*v^3 + 72*u^2*v) + X^3*(72*u*v^2 - 72*u^3) + X^4*(-48*v^3 + 144*u^2*v) + X^5*(192*u*v^2 - 192*u^3)
noncomputable def E2 (u v : ℚ⟦X⟧) : ℚ⟦X⟧ := (216*v^3) + X^1*(-504*u*v^2) + X^2*(168*v^3 + 360*u^2*v) + X^3*(216*u*v^2 - 72*u^3) + X^4*(96*v^3 + 288*u^2*v) + X^5*(864*u*v^2 - 672*u^3) + X^6*(384*v^3 - 384*u^2*v)
noncomputable def E3 (u v : ℚ⟦X⟧) : ℚ⟦X⟧ := (-648*v^3) + X^1*(1800*u*v^2) + X^2*(-1176*v^3 - 1656*u^2*v) + X^3*(2664*u*v^2 + 504*u^3) + X^4*(528*v^3 + 1296*u^2*v) + X^5*(4320*u*v^2 - 2784*u^3) + X^6*(2880*v^3 - 2496*u^2*v) + X^7*(768*u*v^2 - 768*u^3)
noncomputable def E4 (u v : ℚ⟦X⟧) : ℚ⟦X⟧ := (1944*v^3) + X^1*(-5688*u*v^2) + X^2*(4776*v^3 + 5544*u^2*v) + X^3*(-11016*u*v^2 - 1800*u^3) + X^4*(5856*v^3 + 17568*u^2*v) + X^5*(21312*u*v^2 - 11328*u^3) + X^6*(17280*v^3 - 11904*u^2*v) + X^7*(11136*u*v^2 - 10368*u^3) + X^8*(1536*v^3 - 1536*u^2*v)

lemma TE0 : T (E0 (I 0) (I 1)) = E1 (I 0) (I 1) := by
  simp only [E0, E1, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, T_ofNat, T_X, T_u, T_v, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring
lemma TE1 : T (E1 (I 0) (I 1)) = E2 (I 0) (I 1) := by
  simp only [E1, E2, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, T_ofNat, T_X, T_u, T_v, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring
lemma TE2 : T (E2 (I 0) (I 1)) = E3 (I 0) (I 1) := by
  simp only [E2, E3, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, T_ofNat, T_X, T_u, T_v, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring
lemma TE3 : T (E3 (I 0) (I 1)) = E4 (I 0) (I 1) := by
  simp only [E3, E4, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, T_ofNat, T_X, T_u, T_v, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- the differential equation for `F = X^9 D` -/
lemma ode (F : ℚ⟦X⟧) (hF : F = E0 (I 0) (I 1)) :
    X^4 * (144 * F) - X^2 * (40 * T (T F) - 208 * T F - 24 * F)
      + (T (T (T (T F))) - 8 * T (T (T F)) - 18 * T (T F) + 72 * T F + 81 * F) = 0 := by
  subst hF
  rw [TE0, TE1, TE2, TE3]
  simp only [E0, E1, E2, E3, E4]
  ring

noncomputable def c (m : ℕ) : ℚ := coeff m (Dl 3 2 1)

lemma c_rec (m : ℕ) : 144 * c m - 8 * (5 * ((m:ℚ)+4)^2 + 44 * ((m:ℚ)+4) + 60) * c (m+2)
    + ((m:ℚ)+4) * ((m:ℚ)+10) * ((m:ℚ)+14) * ((m:ℚ)+16) * c (m+4) = 0 := by
  set F := X^9 * Dl 3 2 1 with hF
  have hc : ∀ k, coeff (k+9) F = c k := by
    intro k; rw [hF, coeff_X_pow_mul]; rfl
  have h := congrArg (coeff (m+4+9)) (ode F Dl_E)
  have n1 : ∀ (r : ℕ) (f : ℚ⟦X⟧) (k : ℕ) [r.AtLeastTwo], coeff k ((ofNat(r) : ℚ⟦X⟧) * f) = (ofNat(r) : ℚ) * coeff k f := by
    intro r f k _
    have : (ofNat(r) : ℚ⟦X⟧) = C (ofNat(r) : ℚ) := (map_ofNat C r).symm
    rw [this, coeff_C_mul]
  simp only [map_add, map_sub, map_zero] at h
  rw [show coeff (m+4+9) (X^4 * (144 * F)) = coeff (m+9) (144 * F) from coeff_X_pow_mul _ 4 (m+9)] at h
  have h2 : coeff (m+4+9) (X^2 * (40 * T (T F) - 208 * T F - 24 * F)) = coeff (m+2+9) (40 * T (T F) - 208 * T F - 24 * F) := coeff_X_pow_mul _ 2 (m+2+9)
  simp only [map_sub] at h2
  rw [h2] at h
  simp only [n1, T_coeff, hc] at h
  push_cast at h
  linear_combination h

open OMA.S_oeis_a136092_c2

/-- walks from the origin to `p` in the chamber, recursively -/
def F : ℕ → ℤ × ℤ × ℤ → ℕ
  | 0, p => if p = 0 then 1 else 0
  | (m+1), p => if InChamber p then ∑ s ∈ steps, F m (p - s) else 0

def W (m : ℕ) (p : ℤ × ℤ × ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => steps).filter (fun s =>
    (∀ k ≤ m, InChamber (∑ i : Fin m with i.val < k, s i)) ∧ ∑ i : Fin m, s i = p)).card

lemma psum_full {m : ℕ} (s : Fin m → ℤ × ℤ × ℤ) (k : ℕ) (hk : m ≤ k) :
    ∑ i : Fin m with i.val < k, s i = ∑ i, s i := by
  rw [Finset.filter_true_of_mem]
  intro i _; have := i.2; omega

lemma psum_succ {m : ℕ} (s : Fin m → ℤ × ℤ × ℤ) (x : ℤ × ℤ × ℤ) (k : ℕ) (hk : k ≤ m) :
    ∑ i : Fin (m+1) with i.val < k, (Fin.snoc s x : Fin (m+1) → ℤ × ℤ × ℤ) i
      = ∑ i : Fin m with i.val < k, s i := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Nat.not_lt.mpr hk]

lemma W_succ (m : ℕ) (p : ℤ × ℤ × ℤ) :
    W (m+1) p = if InChamber p then ∑ s ∈ steps, W m (p - s) else 0 := by
  split_ifs with hp
  · unfold W
    rw [← Finset.card_sigma]
    symm
    apply Finset.card_bij' (fun (y : (_ : ℤ × ℤ × ℤ) × (Fin m → ℤ × ℤ × ℤ)) _ =>
        (Fin.snoc y.2 y.1 : Fin (m+1) → ℤ × ℤ × ℤ))
      (fun s _ => ⟨s (Fin.last m), Fin.init s⟩)
    · rintro ⟨x, s⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
      obtain ⟨hx, hs, hc, ht⟩ := h
      have hsum : ∑ i, (Fin.snoc s x : Fin (m+1) → ℤ × ℤ × ℤ) i = p := by
        rw [Fin.sum_univ_castSucc]; simp [ht]
      refine ⟨?_, ?_, hsum⟩
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hx
        · simpa using hs i
      · intro k hk
        rcases Nat.lt_or_ge m k with h | h
        · rw [psum_full _ k h, hsum]; exact hp
        · rw [psum_succ s x k h]; exact hc k h
    · intro s h
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
      obtain ⟨hs, hc, ht⟩ := h
      refine ⟨hs _, fun i => hs _, ?_, ?_⟩
      · intro k hk
        have := hc k (by omega)
        rw [← Fin.snoc_init_self s, psum_succ _ _ k hk] at this
        exact this
      · rw [Fin.sum_univ_castSucc] at ht
        rw [← ht]; simp [Fin.init]
    · rintro ⟨x, s⟩ h
      simp
    · intro s h
      simp
  · unfold W
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s _ ⟨hc, ht⟩
    have := hc (m+1) le_rfl
    rw [psum_full _ _ le_rfl, ht] at this
    exact hp this

lemma W_eq_F (m : ℕ) : ∀ p, W m p = F m p := by
  induction m with
  | zero =>
    intro p
    by_cases h : p = 0
    · subst h; simp [W, F, InChamber]
    · simp [W, F, h, Ne.symm h]
  | succ m ih =>
    intro p
    rw [W_succ, F]
    simp only [ih]

lemma walks_eq (m : ℕ) : walks m = F m 0 := by rw [← W_eq_F]; rfl

lemma a0 : a 0 = 1 := by rw [a, walks_eq]; decide
lemma a1 : a 1 = 1 := by rw [a, walks_eq]; decide

lemma F_out (m : ℕ) (p : ℤ × ℤ × ℤ) (h : ¬ InChamber p) : F m p = 0 := by
  cases m with
  | zero =>
    rw [F, if_neg]
    rintro rfl
    exact h (by simp [InChamber])
  | succ m => rw [F, if_neg h]

lemma sum_steps (f : ℤ × ℤ × ℤ → ℕ) : ∑ s ∈ steps, f s =
    f (1,0,0) + f (-1,0,0) + (f (0,1,0) + f (0,-1,0)) + (f (0,0,1) + f (0,0,-1)) := by
  unfold steps
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma F_Dl (m : ℕ) : ∀ x y z : ℤ, y ≤ x + 1 → z ≤ y + 1 → 0 ≤ z + 1 →
    (F m (x, y, z) : ℚ) = (Nat.factorial m : ℚ) * coeff m (Dl (x+3) (y+2) (z+1)) := by
  induction m with
  | zero =>
    intro x y z h1 h2 h3
    by_cases hp : InChamber (x, y, z)
    · have hp' := hp
      simp only [InChamber] at hp'
      rw [Dl_zero _ _ _ (by omega) (by omega) (by omega), F]
      have : ((x, y, z) = (0 : ℤ × ℤ × ℤ)) ↔ (x + 3 = 3 ∧ y + 2 = 2 ∧ z + 1 = 1) := by
        rw [Prod.ext_iff, Prod.ext_iff]; simp
      simp [this]
    · rw [F_out _ _ hp]
      simp only [InChamber] at hp
      by_cases c1 : y = x + 1
      · subst c1; rw [show x + 1 + 2 = x + 3 by ring, Dl_wall1]; simp
      by_cases c2 : z = y + 1
      · subst c2; rw [show y + 1 + 1 = y + 2 by ring, Dl_wall2]; simp
      have c3 : z + 1 = 0 := by omega
      rw [c3, Dl_wall3]; simp
  | succ m ih =>
    intro x y z h1 h2 h3
    by_cases hp : InChamber (x, y, z)
    · have hp' := hp
      simp only [InChamber] at hp'
      rw [F, if_pos hp, sum_steps, Nat.factorial_succ]
      simp only [Prod.mk_sub_mk, sub_zero, sub_neg_eq_add]
      push_cast
      rw [ih _ _ _ (by omega) (by omega) (by omega), ih _ _ _ (by omega) (by omega) (by omega),
        ih _ _ _ (by omega) (by omega) (by omega), ih _ _ _ (by omega) (by omega) (by omega),
        ih _ _ _ (by omega) (by omega) (by omega), ih _ _ _ (by omega) (by omega) (by omega)]
      have h := Dl_succ m (x+3) (y+2) (z+1)
      rw [show x + 3 - 1 = x - 1 + 3 by ring, show x + 3 + 1 = x + 1 + 3 by ring,
        show y + 2 - 1 = y - 1 + 2 by ring, show y + 2 + 1 = y + 1 + 2 by ring,
        show z + 1 - 1 = z - 1 + 1 by ring] at h
      linear_combination (-(Nat.factorial m : ℚ)) * h
    · rw [F_out _ _ hp]
      simp only [InChamber] at hp
      by_cases c1 : y = x + 1
      · subst c1; rw [show x + 1 + 2 = x + 3 by ring, Dl_wall1]; simp
      by_cases c2 : z = y + 1
      · subst c2; rw [show y + 1 + 1 = y + 2 by ring, Dl_wall2]; simp
      have c3 : z + 1 = 0 := by omega
      rw [c3, Dl_wall3]; simp

lemma a_eq (n : ℕ) : (a n : ℚ) = (Nat.factorial (2*n) : ℚ) * c (2*n) := by
  rw [a, walks_eq]
  have := F_Dl (2*n) 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this
  exact this

/-- summand -/
noncomputable def t (N j : ℕ) : ℚ :=
  (Nat.factorial (2*j+2) : ℚ) / ((Nat.factorial j : ℚ) * (Nat.factorial (j + 1) : ℚ) * (Nat.factorial (j + 2) : ℚ) *
            (Nat.factorial (j + 4) : ℚ) * (Nat.factorial (N + 1 - j) : ℚ) *
            (Nat.factorial (N + 3 - j) : ℚ))

lemma t_down (N j : ℕ) (h : j ≤ N + 1) :
    t N j = ((N:ℚ) + 2 - j) * ((N:ℚ) + 4 - j) * t (N+1) j := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  have hN : (N:ℚ) + 1 = j + r := by exact_mod_cast hr
  unfold t
  rw [show N + 1 - j = r by omega, show N + 3 - j = r + 2 by omega,
    show N + 1 + 1 - j = r + 1 by omega, show N + 1 + 3 - j = (r + 2) + 1 by omega,
    Nat.factorial_succ r, Nat.factorial_succ (r+2)]
  have e1 : (N:ℚ) + 2 - j = r + 1 := by linarith
  have e2 : (N:ℚ) + 4 - j = r + 3 := by linarith
  rw [e1, e2]
  push_cast
  field_simp
  ring

lemma t_right (N j : ℕ) (h : j ≤ N) :
    ((j:ℚ)+1) * (j+3) * (j+5) * t N (j+1) = 2 * (2*j+3) * ((N:ℚ)+1-j) * ((N:ℚ)+3-j) * t N j := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  have hN : (N:ℚ) = j + r := by exact_mod_cast hr
  have hj2 : Nat.factorial (j+2) = (j+2) * ((j+1) * Nat.factorial j) := by
    rw [Nat.factorial_succ (j+1), Nat.factorial_succ j]
  unfold t
  rw [show N + 1 - j = r + 1 by omega, show N + 3 - j = r + 2 + 1 by omega,
    show N + 1 - (j + 1) = r by omega, show N + 3 - (j+1) = r + 2 by omega,
    show 2 * (j+1) + 2 = 2*j+2+1+1 by ring, show j + 1 + 1 = j + 2 by ring,
    show j + 1 + 2 = j + 2 + 1 by ring, show j + 1 + 4 = j + 4 + 1 by ring,
    Nat.factorial_succ r, Nat.factorial_succ (r+2), Nat.factorial_succ (2*j+2+1),
    Nat.factorial_succ (2*j+2), Nat.factorial_succ (j+4), Nat.factorial_succ (j+2), hj2,
    show Nat.factorial (j+1) = (j+1) * Nat.factorial j from Nat.factorial_succ j]
  rw [hN]
  push_cast
  field_simp
  ring

noncomputable def S (N : ℕ) : ℚ := ∑ j ∈ Finset.range (N+2), t N j * (2*(N:ℚ) - 3*(j:ℚ) + 2)

lemma lift (K : ℕ) (g : ℕ → ℚ) : ∑ j ∈ Finset.range (K+2), t K j * g j =
    ∑ j ∈ Finset.range (K+1+2), t (K+1) j * (((K:ℚ)+2-j) * ((K:ℚ)+4-j) * g j) := by
  rw [show K + 1 + 2 = (K+2) + 1 by ring, Finset.sum_range_succ _ (K+2)]
  have : ((K:ℚ) + 2 - ((K+2 : ℕ):ℚ)) = 0 := by push_cast; ring
  rw [this]
  simp only [zero_mul, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [t_down K j (by have := Finset.mem_range.mp hj; omega)]
  ring

/-- telescoping certificate -/
noncomputable def q (n j : ℚ) : ℚ := (64*n^3 + 336*n^2 + 536*n + 294)
  + (32*n^3 - 12*n^2 - 360*n - 356) * j + (-88*n^2 - 160*n - 4) * j^2 + (72*n + 84) * j^3 - 18 * j^4

noncomputable def P (n j : ℚ) : ℚ :=
  (-2*n^6 - 40*n^5 - 310*n^4 - 1160*n^3 - 2088*n^2 - 1440*n) * (2*n-3*j+2)
  + (22*n^4 + 228*n^3 + 802*n^2 + 1068*n + 400) * ((n+1-j)*(n+3-j)*(2*n-3*j))
  + (-38*n^2 - 156*n - 136) * ((n+1-j)*(n-j)*(n+3-j)*(n+2-j)*(2*n-3*j-2))
  + 18 * ((n+1-j)*(n-j)*(n-1-j)*(n+3-j)*(n+2-j)*(n+1-j)*(2*n-3*j-4))

lemma cert (n j : ℚ) :
    P n j = 2*(2*j+3)*(n+1-j)*(n+3-j)*q n (j+1) - j*(j+2)*(j+4)*q n j := by
  unfold P q; ring

lemma tele (N : ℕ) : ∀ J : ℕ, J ≤ N + 1 → ∑ j ∈ Finset.range J, t N j * P N j =
    t N J * ((J:ℚ) * (J+2) * (J+4) * q N J) := by
  intro J
  induction J with
  | zero => intro _; simp
  | succ J ih =>
    intro hJ
    rw [Finset.sum_range_succ, ih (by omega), cert]
    have := t_right N J (by omega)
    push_cast
    linear_combination (-(q N (J+1))) * this

lemma tele_full (N : ℕ) : ∑ j ∈ Finset.range (N+2), t N j * P N j = 0 := by
  rw [Finset.sum_range_succ, tele N (N+1) le_rfl, cert]
  push_cast
  ring

noncomputable def e (M : ℕ) : ℚ := 18 * S M - 4*(5*((M:ℚ)+2)^2 + 22*((M:ℚ)+2) + 15) * S (M+1)
  + 2*((M:ℚ)+2)*((M:ℚ)+5)*((M:ℚ)+7)*((M:ℚ)+8) * S (M+2)

lemma e_rec (M : ℕ) : ((M:ℚ)+5)*((M:ℚ)+7) * e (M+1) = e M := by
  have h := tele_full (M+3)
  have s0 : S M = ∑ j ∈ Finset.range (M+3+2), t (M+3) j * (((M:ℚ)+4-j) * ((M:ℚ)+6-j) * (((M:ℚ)+3-j) * ((M:ℚ)+5-j) * (((M:ℚ)+2-j) * ((M:ℚ)+4-j) * (2*(M:ℚ) - 3*(j:ℚ) + 2)))) := by
    unfold S
    rw [lift, lift, lift]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; ring
  have s1 : S (M+1) = ∑ j ∈ Finset.range (M+3+2), t (M+3) j * (((M:ℚ)+4-j) * ((M:ℚ)+6-j) * (((M:ℚ)+3-j) * ((M:ℚ)+5-j) * (2*((M:ℚ)+1) - 3*(j:ℚ) + 2))) := by
    unfold S
    rw [lift, lift]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; ring
  have s2 : S (M+2) = ∑ j ∈ Finset.range (M+3+2), t (M+3) j * (((M:ℚ)+4-j) * ((M:ℚ)+6-j) * (2*((M:ℚ)+2) - 3*(j:ℚ) + 2)) := by
    unfold S
    rw [lift]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; ring
  have s3 : S (M+3) = ∑ j ∈ Finset.range (M+3+2), t (M+3) j * (2*((M:ℚ)+3) - 3*(j:ℚ) + 2) := by
    unfold S
    push_cast; rfl
  have key : e M - ((M:ℚ)+5)*((M:ℚ)+7) * e (M+1) = 0 := by
    rw [← h]
    unfold e
    rw [show M + 1 + 1 = M + 2 by ring, show M + 1 + 2 = M + 3 by ring, s0, s1, s2, s3]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold P
    push_cast; ring
  linarith

lemma S0 : S 0 = 1/180 := by
  simp [S, t, Finset.sum_range_succ, Nat.factorial]; norm_num
lemma S1 : S 1 = 1/360 := by
  simp [S, t, Finset.sum_range_succ, Nat.factorial]; norm_num
lemma S2 : S 2 = 1/1440 := by
  simp [S, t, Finset.sum_range_succ, Nat.factorial]; norm_num

lemma e_zero (M : ℕ) : e M = 0 := by
  induction M with
  | zero => simp only [e, zero_add, S0, S1, S2]; norm_num
  | succ M ih =>
    have h := e_rec M
    rw [ih] at h
    have : ((M:ℚ)+5)*((M:ℚ)+7) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left this

lemma c_rec2 (k : ℕ) : 18 * c (2*k) - 4*(5*((k:ℚ)+2)^2 + 22*((k:ℚ)+2) + 15) * c (2*(k+1))
  + 2*((k:ℚ)+2)*((k:ℚ)+5)*((k:ℚ)+7)*((k:ℚ)+8) * c (2*(k+2)) = 0 := by
  have h := c_rec (2*k)
  rw [show 2*k+2 = 2*(k+1) by ring, show 2*k+4 = 2*(k+2) by ring] at h
  push_cast at h
  linear_combination h/8

lemma c_S (n : ℕ) : c (2*n) = 180 * S n ∧ c (2*(n+1)) = 180 * S (n+1) := by
  induction n with
  | zero =>
    have h0 := a_eq 0
    have h1 := a_eq 1
    rw [a0] at h0
    rw [a1] at h1
    norm_num [Nat.factorial] at h0 h1
    constructor
    · rw [S0]; norm_num; linarith
    · rw [show 0 + 1 = 1 from rfl, S1]; norm_num; linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := c_rec2 n
    have h2 := e_zero n
    unfold e at h2
    rw [ih.1, ih.2] at h1
    have hne : 2*((n:ℚ)+2)*((n:ℚ)+5)*((n:ℚ)+7)*((n:ℚ)+8) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [show n + 1 + 1 = n + 2 by ring]
    linear_combination h1 - 180 * h2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a136092_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n
    rw [a_eq, (c_S n).1, S, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold t
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
    have h := c_rec2 k
    have f1 : (Nat.factorial (2*(k+1)) : ℚ) = (2*k+2)*(2*k+1)*(Nat.factorial (2*k) : ℚ) := by
      rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f2 : (Nat.factorial (2*(k+2)) : ℚ) = (2*k+4)*(2*k+3)*(Nat.factorial (2*(k+1)) : ℚ) := by
      rw [show 2*(k+2) = 2*(k+1)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have g0 := a_eq k
    have g1 := a_eq (k+1)
    have g2 := a_eq (k+2)
    rw [f2, f1] at g2
    rw [f1] at g1
    have goal : (36 * (((k:ℚ)+2) - 1) * (2 * ((k:ℚ)+2) - 1) * (2 * ((k:ℚ)+2) - 3) * (OMA.S_oeis_a136092_c2.a k : ℚ) -
        4 * (2 * ((k:ℚ)+2) - 1) * (5 * ((k:ℚ)+2) ^ 2 + 22 * ((k:ℚ)+2) + 15) * (OMA.S_oeis_a136092_c2.a (k+1) : ℚ) +
        (((k:ℚ)+2) + 3) * (((k:ℚ)+2) + 5) * (((k:ℚ)+2) + 6) * (OMA.S_oeis_a136092_c2.a (k+2) : ℚ)) = 0 := by
      rw [g0, g1, g2]
      linear_combination ((2*(k:ℚ)+3)*(2*k+2)*(2*k+1)*(Nat.factorial (2*k) : ℚ)) * h
    have : ((k + 2 : ℕ) : ℤ) = (k:ℤ) + 2 := by push_cast; ring
    rw [this]
    exact_mod_cast goal
