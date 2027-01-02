import OMAStatements.S_oeis_a182960

/-! For B = 1 + X B³ the functional equation identifies A(X²) with
B(X) B(-X). The integral coefficients of B^p give an alternating
convolution. The carry test below eliminates every index except
0, p and 2p modulo p³. At those three indices it suffices to compute
binomial coefficients of the form (mp-1 choose p-1). The earlier proof
used general Jacobsthal lemmas adapted from proofs/oeis-a375180.R1.H4.lean.
-/

namespace A182960P

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]

/-- The product vanishes on the nonzero residues. Comparing the coefficient
of X³ in X times this product shows that its quadratic coefficient is a
multiple of p. Evaluating at p then determines its linear term modulo p². -/
lemma binom (h5 : 5 ≤ p) (m : ℕ) (hm : 0 < m) :
    (m*p-1).choose (p-1) ≡ 1 [MOD p^3] := by
  let F : ℤ[X] := ∏ i ∈ range (p-1), (X-C ((i:ℤ)+1))
  have hf (n : ℕ) (hn : 0<n) :
      F.eval ((n:ℤ)*p) = ((p-1).factorial * (n*p-1).choose (p-1) : ℕ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, eval_prod]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have := Nat.le_mul_of_pos_left p hn
    simp [Nat.cast_sub (by omega : i ≤ n*p-1), Nat.cast_sub (by omega : 1 ≤ n*p)]
    ring
  have hz : F.eval 0 = ((p-1).factorial : ℤ) := by
    simp only [F, eval_prod, eval_sub, eval_X, eval_C, zero_sub, prod_neg, card_range,
      (show Even (p-1) by have ⟨k,h⟩ := hp.out.odd_of_ne_two (by omega); exact ⟨k,by omega⟩).neg_one_pow, one_mul]
    exact_mod_cast prod_range_add_one_eq_factorial (p-1)
  have h2 : (p : ℤ) ∣ F.coeff 2 := by
    let f := Int.castRingHom (ZMod p)
    have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hr
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (monic_X_pow_sub (p := (X : (ZMod p)[X])) (n:=p) (by simp [hp.out.one_lt]))
      (by rw [hr, ← card_def, card_univ, ZMod.card,
        FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt])
    rw [hr] at h
    change ∏ i : ZMod p, (X-C i) = _ at h
    have u : (∏ i ∈ range (p-1+1), (X-C (i : ZMod p))) = X^p-X := by
      rw [Nat.sub_add_cancel hp.out.pos, ← h]
      refine prod_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i hi j hj e
        simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
          ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val e
      · exact fun a _ => ⟨a.val,mem_range.mpr a.val_lt,ZMod.natCast_zmod_val a⟩
    rw [prod_range_succ'] at u
    have e : F.map f * X = X^p-X := by
      simpa [F, f, Polynomial.map_prod] using u
    have t := congrArg (fun g => g.coeff 3) e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [Polynomial.coeff_map, f, coeff_X_pow, coeff_X, show 3 ≠ p by omega] using t
  obtain ⟨k,hk⟩ := h2
  let E := F.divX.divX.divX
  have h (x : ℤ) : F.eval x = F.eval 0 + x*F.coeff 1 + x^2*p*k + x^3*E.eval x := by
    have step (P : ℤ[X]) := congrArg (eval x) P.divX_mul_X_add
    simp only [eval_add, eval_mul, eval_X, eval_C] at step
    rw [← coeff_zero_eq_eval_zero, mul_assoc (x^2), ← hk]
    unfold E
    have a := step F.divX
    have b := step F.divX.divX
    simp only [coeff_divX] at a b
    linear_combination -step F - x*a - x^2*b
  have b := h ((m:ℤ)*p)
  have c := h (((1:ℕ):ℤ)*p)
  rw [hf 1 (by decide), hz] at c
  rw [hf m hm, hz] at b
  apply Nat.ModEq.cancel_left_of_coprime
    ((hp.out.coprime_factorial_of_lt (by omega : p-1 < p)).pow_left 3)
  rw [Nat.modEq_iff_dvd]
  refine ⟨(m-(m:ℤ)^2)*k + m*E.eval (p:ℤ) - (m:ℤ)^3*E.eval ((m:ℤ)*p), ?_⟩
  simp only [Nat.cast_one, one_mul, Nat.choose_self, mul_one, Nat.cast_mul, Nat.cast_pow] at b c ⊢
  linear_combination (m:ℤ)*c - b

end A182960P

namespace A182960P

abbrev PS := PowerSeries
open PowerSeries Finset OMA.S_oeis_a182960

def eta (n m : ℕ) : ℤ := (Nat.choose (3 * m + n) m : ℤ)

def beta (n m : ℕ) : ℤ := if m = 0 then 1 else eta n m - 3 * eta (n + 2) (m - 1)

lemma eta_pascal (n m : ℕ) : eta (n + 1) (m + 1) = eta n (m + 1) + eta (n + 3) m := by
  unfold eta
  have h1 : 3 * (m + 1) + (n + 1) = (3 * (m + 1) + n) + 1 := by ring
  have h2 : 3 * m + (n + 3) = 3 * (m + 1) + n := by ring
  rw [h1, h2, Nat.choose_succ_succ', add_comm (Nat.choose _ m)]
  push_cast; ring

lemma beta_rec (n m : ℕ) : beta (n+1) (m+1) = beta n (m+1) + beta (n+3) m := by
  cases m with
  | zero => simp [beta,eta]
  | succ k =>
    simp only [beta, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    linear_combination eta_pascal n (k+1) - 3*eta_pascal (n+2) k

lemma triple (n : ℕ) (hn : 1 ≤ n) : (3*n).choose n = 3 * (3*n-1).choose (n-1) := by
  have h := Nat.add_one_mul_choose_eq (3*n-1) (n-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hn] at h
  apply mul_right_cancel₀ (show n ≠ 0 by omega)
  rw [← h]
  ring

noncomputable def Qs (n : ℕ) : PS ℚ := mk fun m => (beta n m : ℚ)
noncomputable def Gs (n : ℕ) : PS ℚ := mk fun m => (eta n m : ℚ)

def IsRec (F : ℕ → PS ℚ) : Prop := ∀ n, F (n + 1) = F n + X * F (n + 3)

lemma Qs_rec : IsRec Qs := by
  intro n; ext m
  rcases m with _ | k
  · simp [Qs, beta]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Qs, coeff_mk]
    rw [beta_rec]; push_cast; ring

lemma Gs_rec : IsRec Gs := by
  intro n; ext m
  rcases m with _ | k
  · simp [Gs, eta]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Gs, coeff_mk]
    rw [eta_pascal]; push_cast; ring

lemma rec_unique (F G : ℕ → PS ℚ) (hF : IsRec F) (hG : IsRec G) (h0 : F 0 = G 0) :
    ∀ n, F n = G n := by
  intro n
  ext m
  induction m generalizing n <;> induction n
  all_goals first | rw [h0] | rw [hF, hG]; simp_all

lemma Qs_zero : Qs 0 = 1 := by
  ext (_ | k)
  · simp [Qs,beta]
  simp [Qs,beta,eta,coeff_one,triple (k+1) (by omega),
    show 3*(k+1)-1 = 3*k+2 by omega]

noncomputable def B : PS ℚ := Qs 1
noncomputable def H : PS ℚ := Gs 0

lemma Qs_pow (n : ℕ) : Qs n = B ^ n := by
  have hs := rec_unique (fun n => Qs (n+1)) (fun n => Qs n * B)
    (fun n => Qs_rec (n+1)) (by intro k; simp only; rw [Qs_rec]; ring)
    (by simp [Qs_zero,B])
  induction n with
  | zero => simp [Qs_zero]
  | succ n ih => rw [hs, ih, pow_succ, B]

lemma B_eq : B = 1 + X * B ^ 3 := by
  have h := Qs_rec 0
  rw [Qs_zero, Qs_pow 3] at h
  exact h

lemma Gs_eq (n : ℕ) : Gs n = H * B ^ n := by
  have := rec_unique Gs (fun n => Gs 0 * Qs n) Gs_rec
    (by intro n; simp only; rw [Qs_rec]; ring) (by simp [Qs_zero])
  rw [this n, Qs_pow, H]

lemma H_eq : H * (1 - 3 * X * B ^ 2) = 1 := by
  have h : Qs 0 = Gs 0 - 3 * X * Gs 2 := by
    ext m
    rcases m with _ | k
    · simp [Qs, Gs, beta, eta]
    · rw [map_sub, show (3 : PS ℚ) * X * Gs 2 = X * (C (3 : ℚ) * Gs 2) by
          rw [map_ofNat]; ring, coeff_succ_X_mul, coeff_C_mul]
      simp only [Qs, Gs, coeff_mk, beta, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      push_cast; ring
  rw [Qs_zero, Gs_eq 2, ← H] at h
  linear_combination -h

/-! theta = X d/dX -/

noncomputable def th (f : PS ℚ) : PS ℚ := X * d⁄dX ℚ f

lemma coeff_th (f : PS ℚ) (m : ℕ) : coeff m (th f) = (m : ℚ) * coeff m f := by
  rcases m with _ | k
  · simp [th]
  · rw [th, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma th_mul (f g : PS ℚ) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

lemma th_add (f g : PS ℚ) : th (f + g) = th f + th g := by
  simp only [th, map_add]; ring

lemma th_X : th X = X := by simp [th]

lemma th_one : th 1 = 0 := by simp [th]

lemma th_B : th B = (B - 1) * H := by
  have h1 : th B = X * B ^ 3 + 3 * X * B ^ 2 * th B := by
    conv_lhs => rw [B_eq]
    rw [th_add, th_one, th_mul, th_X, pow_succ, pow_two, th_mul, th_mul]
    ring
  have h2 := H_eq
  have h3 := B_eq
  linear_combination H * h1 - th B * h2 - H * h3

lemma th_B3 : 3 * th B = B * (H - 1) := by
  rw [th_B]
  have h2 := H_eq
  have h3 := B_eq
  linear_combination (-B) * h2 + (3 * H) * h3

noncomputable def sg : PS ℚ →+* PS ℚ := rescale (-1 : ℚ)

lemma th_sg (f : PS ℚ) : th (sg f) = sg (th f) := by
  ext m; simp only [sg, coeff_th, coeff_rescale]; ring

noncomputable def P : PS ℚ := B * sg B

lemma th_P : 3 * th P = P * (H + sg H - 2) := by
  rw [P, th_mul, th_sg]
  have h1 := th_B3
  have h2 : 3 * sg (th B) = sg B * (sg H - 1) := by
    have := congrArg sg h1
    simpa [map_mul, map_sub, map_one, map_ofNat] using this
  linear_combination sg B * h1 + B * h2

/-- the series sum_{n>=1} C(6n-1,2n-1) x^n -/
noncomputable def Cs : PS ℚ := mk fun n => match n with
  | 0 => 0
  | k + 1 => ((Nat.choose (6 * k + 5) (2 * k + 1) : ℕ) : ℚ)

lemma choose_six (k : ℕ) :
    ((Nat.choose (6 * k + 6) (2 * k + 2) : ℕ) : ℚ) = 3 * ((Nat.choose (6 * k + 5) (2 * k + 1) : ℕ) : ℚ) := by
  have h := triple (2*k+2) (by omega)
  rw [show 3*(2*k+2) = 6*k+6 by ring] at h
  exact_mod_cast h

lemma W_eq : H + sg H - 2 = 6 * expand 2 (by norm_num) Cs := by
  ext m
  rw [map_sub, map_add, show (6 : PS ℚ) = C (6 : ℚ) by rw [map_ofNat], coeff_C_mul,
    coeff_expand, show (2 : PS ℚ) = C (2 : ℚ) by rw [map_ofNat], coeff_C]
  simp only [H, sg, Gs, coeff_rescale, coeff_mk, eta]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases k with _ | j
    · subst hk; simp [Cs]; norm_num
    · have hm : m = 2 * (j + 1) := by omega
      subst hm
      have hd : 2 * (j + 1) / 2 = j + 1 := by omega
      rw [if_pos (dvd_mul_right 2 _), hd, if_neg (by omega)]
      simp only [Cs, coeff_mk]
      have e : 3 * (2 * (j + 1)) + 0 = 6 * j + 6 := by ring
      have e2 : 2 * (j + 1) = 2 * j + 2 := by ring
      have hpow : ((-1 : ℚ)) ^ (2 * j + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
      rw [e, e2, hpow]
      push_cast
      rw [choose_six]
      ring
  · have hm : ¬ 2 ∣ m := by omega
    rw [if_neg hm, if_neg (by omega), hk, pow_succ, pow_mul]
    norm_num

lemma th_P' : th P = P * (2 * expand 2 (by norm_num) Cs) := by
  have h := th_P
  rw [W_eq] at h
  apply mul_left_cancel₀ (show (3 : PS ℚ) ≠ 0 from fun z => by
    simpa [← map_ofNat (C (R:=ℚ))] using congrArg constantCoeff z)
  linear_combination h

/-! the generating function of the statement -/

lemma th_A : th A = A * Cs := by
  ext m
  rw [coeff_th, mul_comm A Cs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i Cs * coeff j A)]
  rcases m with _ | n
  · simp [Cs]
  · rw [Finset.sum_range_succ']
    simp only [A, Cs, coeff_mk]
    rw [a]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((Nat.choose (6 * k + 5) (2 * k + 1) : ℕ) : ℚ) *
      a (n - k)) (n + 1)]
    simp only [Nat.add_sub_add_right, zero_mul, add_zero]
    push_cast
    field_simp


/-! ### integrality -/

lemma coeff_zero_mul' (f g : PS ℚ) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

lemma ode_unique (F G V : PS ℚ) (hF : th F = F * V) (hG : th G = G * V)
    (hF0 : coeff 0 F = 1) (hG0 : coeff 0 G = 1) (hV : coeff 0 V = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n; rw [hF0,hG0]
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr h)
    rw [← coeff_th, ← coeff_th, hF, hG, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx' : x.1 < n
    · rw [ih _ hx']
    · rw [show x.2 = 0 by omega, hV, mul_zero, mul_zero]

lemma th_expand (f : PS ℚ) :
    th (expand 2 (by norm_num) f) = 2 * expand 2 (by norm_num) (th f) := by
  ext m
  rw [show (2 : PS ℚ) = C (2 : ℚ) by rw [map_ofNat], coeff_C_mul, coeff_th,
    coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by norm_num), coeff_th]
    push_cast; ring
  · simp

lemma coeff_A (n : ℕ) : coeff n A = a n := by
  simp [A]

lemma a_zero : a 0 = 1 := by
  rw [a]

lemma E_eq_P : expand 2 (by norm_num) A = P := by
  apply ode_unique _ _ (2 * expand 2 (by norm_num) Cs)
  · rw [th_expand, th_A, map_mul]; ring
  · exact th_P'
  · simp [coeff_expand, coeff_A, a_zero]
  · rw [P, coeff_zero_mul', sg, coeff_rescale, B, Qs, coeff_mk]; simp [beta]
  · simp [coeff_expand, Cs, ← map_ofNat (C (R:=ℚ))]

/-! Work with the convolution of the two rescaled series directly.
At indices i+j=2p the terms off 0,p,2p have two visible factors of p.
A carry in at least one of 3i or 3j supplies the third. -/

open Finset
variable {p : ℕ} [hp : Fact p.Prime]

def total (n : ℕ) : ℤ :=
  ∑ i ∈ range (2*n+1), beta n i * ((-1)^(2*n-i)*beta n (2*n-i))

lemma b_total (n : ℕ) : b n = (total n : ℚ) := by
  have h : b n = coeff (2*n) (P^n) := by
    rw [← E_eq_P, ← map_pow, coeff_expand, if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide)]
    rfl
  rw [h, P, mul_pow, ← map_pow, ← Qs_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [total, sg, Qs, coeff_rescale]

omit hp in
lemma beta_id (p i : ℕ) (hi : 0 < i) :
    (i:ℤ)*beta p i = p * ((3*i+p-1).choose (i-1) : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (3*i+p-1) (i-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hi] at h
  have c := congrArg (Nat.cast : ℕ → ℤ) h
  rw [beta, if_neg (by omega), eta, eta, show 3*(i-1)+(p+2) = 3*i+p-1 by omega]
  push_cast at c
  linear_combination -c

lemma unit {k : ℕ} (h : ¬p ∣ k) : IsUnit (k : ZMod (p^3)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((hp.out.coprime_iff_not_dvd.mpr h).symm.pow_right 3)

lemma middle (h5 : 5 ≤ p) :
    (beta p p : ZMod (p^3)) = 1 ∧ (beta p (2*p) : ZMod (p^3)) = 3 := by
  have e (m : ℕ) (h : 0 < m) : ((m*p-1).choose (p-1) : ZMod (p^3)) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (binom h5 m h)
  have pp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · have a := mul_left_cancel₀ pp (beta_id p p hp.out.pos)
    rw [a, show 3*p+p = 4*p by omega, Int.cast_natCast]
    exact e _ (by decide)
  · have t : 2*beta p (2*p) = ((7*p-1).choose (2*p-1) : ℤ) := by
      apply mul_left_cancel₀ pp
      have v := beta_id p (2*p) (by omega)
      rw [show 3*(2*p)+p = 7*p by omega] at v
      push_cast at v
      linear_combination v
    have a := Nat.choose_mul (n:=7*p-1) (k:=2*p-1) (s:=p-1) (by omega)
    rw [show 7*p-1-(p-1) = 6*p by omega, show 2*p-1-(p-1) = p by omega,
      Nat.choose_mul_right hp.out.ne_zero] at a
    have v := congrArg (Nat.cast : ℕ → ZMod (p^3)) a
    have w := congrArg (Int.cast : ℤ → ZMod (p^3)) t
    push_cast at v w
    rw [e 2 (by decide), e 6 (by decide), e 7 (by decide)] at v
    apply (unit (p:=p) (k:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).mul_left_cancel
    push_cast
    linear_combination v+w

lemma carry {a b : ℕ} (h : p ≤ a%p + b%p) : p ∣ (a+b).choose a := by
  have u := Nat.mod_lt a hp.out.pos
  have v := Nat.mod_lt b hp.out.pos
  have l : (a+b)%p < a%p := by
    rw [Nat.add_mod, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  have t := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=a+b) (k:=a) (p:=p)
  rw [Nat.choose_eq_zero_of_lt l, zero_mul] at t
  exact Nat.modEq_zero_iff_dvd.mp t

lemma pair_mod {i j : ℕ} (hi : ¬p ∣ i) (h : p ∣ i+j) : i%p + j%p = p := by
  have x := Nat.mod_lt i hp.out.pos
  have y := Nat.mod_lt j hp.out.pos
  have z := Nat.pos_of_ne_zero (fun e => hi (Nat.dvd_of_mod_eq_zero e))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h
  rcases lt_or_ge (i%p+j%p) p with a | a
  · rw [Nat.mod_eq_of_lt a] at h; omega
  · rw [Nat.mod_eq_sub_mod a, Nat.mod_eq_of_lt (by omega)] at h; omega

lemma off_diag (h5 : 5 ≤ p) (i j : ℕ) (h : i+j = 2*p) (hi : ¬p ∣ i) :
    (beta p i : ZMod (p^3)) * beta p j = 0 := by
  have hj : ¬p ∣ j := fun d => hi ((Nat.dvd_add_left d).mp (by rw [h]; simp))
  have nd {k t : ℕ} (ht : 0<t) (ht' : t<p) (hk : ¬p ∣ k) : ¬p ∣ t*k := by
    rw [hp.out.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt ht ht',hk⟩
  have dv (k : ℕ) (hc : p ≤ k%p+(2*k)%p) : p ∣ (3*k+p).choose k := by
    rw [show 3*k+p = k+(2*k+p) by omega]
    apply carry
    simpa using hc
  have d : p ∣ (3*i+p).choose i * (3*j+p).choose j := by
    have u := pair_mod (j:=j) hi (by rw [h]; simp)
    have v := pair_mod (j:=2*j) (nd (t:=2) (by decide) (by omega) hi) ⟨4,by omega⟩
    rw [hp.out.dvd_mul]
    exact (le_or_gt p (i%p+(2*i)%p)).imp (dv i) (fun h => dv j (by omega))
  have rel (k : ℕ) (hk : ¬p ∣ k) :
      ((3*k+p : ℕ) : ZMod (p^3))*beta p k = (p : ZMod (p^3))*(3*k+p).choose k := by
    have a : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    have t := beta_id p k (by omega)
    have b : ((3*k+p : ℕ):ℤ)*beta p k = (p:ℤ)*(3*k+p).choose k := by
      rw [beta, if_neg a, eta, eta, show 3*(k-1)+(p+2)=3*k+p-1 by omega] at t ⊢
      push_cast
      linear_combination 3*t
    simpa using congrArg (Int.cast : ℤ → ZMod (p^3)) b
  have u (k : ℕ) (hk : ¬p ∣ k) : IsUnit ((3*k+p : ℕ) : ZMod (p^3)) :=
    unit (by rw [Nat.dvd_add_left (dvd_refl p)]; exact nd (by decide) (by omega) hk)
  apply ((u i hi).mul (u j hj)).mul_left_cancel
  rw [mul_mul_mul_comm, rel i hi, rel j hj, mul_zero, mul_mul_mul_comm,
    ← Nat.cast_mul ((3*i+p).choose i)]
  obtain ⟨z,hz⟩ := d
  rw [hz, Nat.cast_mul, ← mul_assoc, ← pow_two, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

lemma total_mod (h5 : 5 ≤ p) : (total p : ZMod (p^3)) = 5 := by
  obtain ⟨a,b⟩ := middle h5
  have odd := hp.out.odd_of_ne_two (by omega)
  rw [total, Int.cast_sum]
  trans ∑ i ∈ range (2*p+1), ((if i=0 then 3 else 0) +
    (if i=p then -1 else 0) + (if i=2*p then 3 else 0) : ZMod (p^3))
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have z : beta p 0 = 1 := by simp [beta]
    by_cases d : p ∣ i
    · obtain ⟨k,rfl⟩ := d
      have hk : k ≤ 2 := le_of_mul_le_mul_left (by rw [mul_comm p 2]; omega) hp.out.pos
      interval_cases k <;>
        simp [mul_comm p 2, hp.out.ne_zero, show 2*p ≠ p by omega, show p ≠ 2*p by omega,
          Ne.symm hp.out.ne_zero, show 2*p-p = p by omega, z, a, b, odd.neg_one_pow, (even_two_mul p).neg_one_pow]
    · have e := off_diag h5 i (2*p-i) (by omega) d
      push_cast
      rw [if_neg (by rintro rfl; simp at d), if_neg (by rintro rfl; simp at d),
        if_neg (by rintro rfl; simp at d)]
      linear_combination (-1 : ZMod (p^3))^(2*p-i)*e
  · simp [sum_add_distrib, show p < 2*p+1 by omega]
    ring

end A182960P

open A182960P OMA.S_oeis_a182960
theorem OMA.solution : type_of% @OMA.S_oeis_a182960.main := by
  intro p h h5
  have := Fact.mk h
  have z : b 1 = 5 := by rw [b,pow_one,coeff_A,a]; simp [a_zero]
  rw [b_total p,z]
  have t : (p:ℤ)^3 ∣ total p - 5 := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [total_mod h5, sub_self]
  obtain ⟨c,hc⟩ := t
  refine ⟨c, ?_⟩
  simpa using congrArg (Int.cast (R:=ℚ)) hc
