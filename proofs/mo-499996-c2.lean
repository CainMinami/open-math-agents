import OMAStatements.S_mo_499996_c2

namespace OMA.P_499996

open scoped BigOperators
open OMA.S_mo_499996_c2

private lemma parent_part (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (a b : F) :
    KaehlerDifferential.D ℤ F (b + a ^ p) = KaehlerDifferential.D ℤ F b := by
  rw [map_add, Derivation.leibniz_pow]
  rw [← Nat.cast_smul_eq_nsmul F p, CharP.cast_eq_zero F p, zero_smul, add_zero]

private lemma p_pow_eq_zero_trunc (p m : ℕ) [Fact p.Prime] (F : Type) [CommRing F] [CharP F p] :
    (p : TruncatedWittVector p m F) ^ m = 0 := by
  ext i
  rw [show (p : TruncatedWittVector p m F) ^ m =
    WittVector.truncate m ((1 : WittVector p F) * (p : WittVector p F) ^ m) by
      simp [map_pow, map_natCast]]
  rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
  exact WittVector.mul_pow_charP_coeff_zero (1 : WittVector p F) i.isLt

private lemma teichmullerTrunc_coeff (p m : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (a : F)
    (i : Fin m) :
    (teichmullerTrunc p m a).coeff i = if i.val = 0 then a else 0 := by
  unfold teichmullerTrunc
  rw [WittVector.coeff_truncate]
  split_ifs with h
  · rw [h, WittVector.teichmuller_coeff_zero]
  · exact WittVector.teichmuller_coeff_pos p a i.val (Nat.pos_of_ne_zero h)

private lemma D_teichmuller_pow_eq_zero (p m : ℕ) [Fact p.Prime] (F : Type) [CommRing F] [CharP F p]
    (a : F) :
    KaehlerDifferential.D ℤ (TruncatedWittVector p m F) (teichmullerTrunc p m (a ^ p ^ m)) = 0 := by
  have hpow : teichmullerTrunc p m (a ^ p ^ m) = (teichmullerTrunc p m a) ^ p ^ m := by
    unfold teichmullerTrunc
    rw [map_pow, map_pow]
  rw [hpow, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (TruncatedWittVector p m F) (p ^ m),
    Nat.cast_pow, p_pow_eq_zero_trunc p m F, zero_smul]

private lemma add_teichmuller_coeff_one_univ (p : ℕ) [Fact p.Prime] :
    ((WittVector.teichmuller p (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) +
      WittVector.teichmuller p (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)).coeff 1) =
    -∑ k ∈ Finset.Ioo 0 p,
      ((p.choose k / p : ℕ) : MvPolynomial (Fin 2) ℤ) *
        MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k) := by
  set R := MvPolynomial (Fin 2) ℤ
  set x : WittVector p R := WittVector.teichmuller p (MvPolynomial.X 0)
  set y : WittVector p R := WittVector.teichmuller p (MvPolynomial.X 1)
  have hp : p.Prime := Fact.out
  have hgc_xy : WittVector.ghostComponent 1 (x + y) =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : R) ^ p + (p : R) * (x + y).coeff 1 := by
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
      Nat.sub_zero, Nat.sub_self, one_mul, map_natCast,
      WittVector.add_coeff_zero, x, y, WittVector.teichmuller_coeff_zero]
  have hgc_sum : WittVector.ghostComponent 1 (x + y) =
      (MvPolynomial.X 0 : R) ^ p + (MvPolynomial.X 1 : R) ^ p := by
    rw [map_add, WittVector.ghostComponent_apply, WittVector.ghostComponent_apply]
    simp [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ, x, y,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos]
  have hbin : (MvPolynomial.X 0 + MvPolynomial.X 1 : R) ^ p =
      (MvPolynomial.X 0 : R) ^ p + (MvPolynomial.X 1 : R) ^ p +
      ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k) := by
    rw [add_pow, Finset.sum_range_succ]
    have hsplit : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      have := hp.pos; ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.choose_self, Nat.sub_self, mul_one]
    have hcomm : ∑ k ∈ Finset.Ioo 0 p, (MvPolynomial.X 0 : R) ^ k * MvPolynomial.X 1 ^ (p - k) * (p.choose k : R) =
        ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hcomm]; ring
  have hdvd : (p : R) * ∑ k ∈ Finset.Ioo 0 p,
      ((p.choose k / p : ℕ) : R) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k) =
      ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ioo.mp hk
    have hd : p ∣ p.choose k := hp.dvd_choose_self hk'.1.ne' hk'.2
    have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd
    have hmulR : (p : R) * ((p.choose k / p : ℕ) : R) = (p.choose k : R) := by
      exact_mod_cast hmul
    linear_combination hmulR * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k)
  have hmul_eq : (p : R) * (x + y).coeff 1 =
      (p : R) * (-∑ k ∈ Finset.Ioo 0 p,
        ((p.choose k / p : ℕ) : R) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k)) := by
    rw [mul_neg, hdvd]
    have h1 := hgc_xy.symm.trans hgc_sum
    rw [hbin] at h1
    linear_combination h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hmul_eq

private lemma teichmullerTrunc_add_eq (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (x y : F) :
    teichmullerTrunc p 2 x + teichmullerTrunc p 2 y =
      TruncatedWittVector.mk p ![x + y, s1Carry p x y] := by
  ext i
  have h0 : (teichmullerTrunc p 2 x + teichmullerTrunc p 2 y).coeff 0 = x + y := by
    unfold teichmullerTrunc
    rw [← map_add, WittVector.coeff_truncate, Fin.val_zero, WittVector.add_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  have h1 : (teichmullerTrunc p 2 x + teichmullerTrunc p 2 y).coeff 1 = s1Carry p x y := by
    set φ : MvPolynomial (Fin 2) ℤ →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) ![x, y]
    have hmap : WittVector.map φ
        (WittVector.teichmuller p (MvPolynomial.X 0) + WittVector.teichmuller p (MvPolynomial.X 1)) =
        WittVector.teichmuller p x + WittVector.teichmuller p y := by
      rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller]
      simp [φ]
    unfold teichmullerTrunc
    rw [← map_add, WittVector.coeff_truncate]
    change (WittVector.teichmuller p x + WittVector.teichmuller p y).coeff 1 = s1Carry p x y
    rw [← hmap, WittVector.map_coeff, add_teichmuller_coeff_one_univ p]
    simp only [s1Carry, map_neg, map_sum, map_mul, map_pow, map_natCast, φ,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i
  · simpa using h0
  · simpa using h1

private def mkV2 (p : ℕ) {F : Type} [CommRing F] (u : F) : TruncatedWittVector p 2 F :=
  TruncatedWittVector.mk p ![0, u]

private lemma mkV2_eq_verschiebung (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (u : F) :
    mkV2 p u = WittVector.truncate 2 (WittVector.verschiebung (WittVector.teichmuller p u)) := by
  ext i
  fin_cases i
  · simp [mkV2, WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
  · simp [mkV2, WittVector.coeff_truncate, WittVector.teichmuller_coeff_zero]

private lemma mkV2_add (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (u v : F) :
    mkV2 p (u + v) = mkV2 p u + mkV2 p v := by
  ext i
  rw [mkV2_eq_verschiebung, mkV2_eq_verschiebung, mkV2_eq_verschiebung, ← map_add]
  fin_cases i
  · change (WittVector.verschiebung (WittVector.teichmuller p (u + v))).coeff 0 = (WittVector.verschiebung (WittVector.teichmuller p u) + WittVector.verschiebung (WittVector.teichmuller p v)).coeff 0
    rw [WittVector.add_coeff_zero, WittVector.verschiebung_coeff_zero, WittVector.verschiebung_coeff_zero, WittVector.verschiebung_coeff_zero, add_zero]
  · change (WittVector.verschiebung (WittVector.teichmuller p (u + v))).coeff 1 =
      (WittVector.verschiebung (WittVector.teichmuller p u) +
        WittVector.verschiebung (WittVector.teichmuller p v)).coeff 1
    rw [← map_add, WittVector.verschiebung_coeff_add_one, WittVector.verschiebung_coeff_add_one,
      WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]

private lemma mkV2_zero (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] :
    mkV2 p (0 : F) = 0 := by
  ext i; fin_cases i <;> simp [mkV2]

private lemma mkV2_neg (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (u : F) :
    mkV2 p (-u) = -mkV2 p u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mkV2_add, neg_add_cancel, mkV2_zero]

private lemma mkV2_sum {ι : Type*} (s : Finset ι) (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F]
    (f : ι → F) :
    mkV2 p (∑ k ∈ s, f k) = ∑ k ∈ s, mkV2 p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mkV2_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, mkV2_add, ih, Finset.sum_insert ha]

private lemma mkV2_nsmul (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (n : ℕ) (u : F) :
    mkV2 p ((n : F) * u) = n • mkV2 p u := by
  induction n with
  | zero => simp [mkV2_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, mkV2_add, ih, succ_nsmul]

private lemma mkV2_mul_teich (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] [CharP F p]
    (u c : F) :
    mkV2 p u * teichmullerTrunc p 2 c = mkV2 p (u * c ^ p) := by
  rw [mkV2_eq_verschiebung, mkV2_eq_verschiebung]
  unfold teichmullerTrunc
  rw [← map_mul, ← WittVector.verschiebung_mul_frobenius]
  ext i
  fin_cases i
  · simp [WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    change (WittVector.verschiebung (WittVector.teichmuller p u * WittVector.frobenius (WittVector.teichmuller p c))).coeff 1 =
      (WittVector.verschiebung (WittVector.teichmuller p (u * c ^ p))).coeff 1
    rw [WittVector.verschiebung_coeff_add_one, WittVector.verschiebung_coeff_add_one,
      WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
    congr 1
    rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero]

private lemma mkV2_mul_p (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] [CharP F p] (u : F) :
    mkV2 p u * (p : TruncatedWittVector p 2 F) = 0 := by
  rw [mkV2_eq_verschiebung, show (p : TruncatedWittVector p 2 F) =
    WittVector.truncate 2 (p : WittVector p F) by simp, ← map_mul]
  ext i
  have hp' : p.Prime := Fact.out
  fin_cases i
  · rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    change (WittVector.verschiebung (WittVector.teichmuller p u) * (p : WittVector p F)).coeff 0 = 0
    exact WittVector.mul_charP_coeff_zero _
  · rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    change (WittVector.verschiebung (WittVector.teichmuller p u) * (p : WittVector p F)).coeff 1 = 0
    rw [WittVector.mul_charP_coeff_succ, WittVector.verschiebung_coeff_zero, zero_pow hp'.ne_zero]

private lemma mk_eq_add_mkV2 (p : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (u v : F) :
    TruncatedWittVector.mk p ![u, v] = teichmullerTrunc p 2 u + mkV2 p v := by
  ext i
  fin_cases i
  · rw [TruncatedWittVector.coeff_mk]
    unfold teichmullerTrunc; rw [mkV2_eq_verschiebung, ← map_add, WittVector.coeff_truncate,
      WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.verschiebung_coeff_zero, add_zero]; rfl
  · rw [TruncatedWittVector.coeff_mk]
    unfold teichmullerTrunc; rw [mkV2_eq_verschiebung, ← map_add, WittVector.coeff_truncate]
    rw [WittVector.coeff_add_of_disjoint 1]
    · simp [WittVector.teichmuller_coeff_pos, WittVector.teichmuller_coeff_zero]
    · intro k
      cases k with
      | zero => right; exact WittVector.verschiebung_coeff_zero _
      | succ k => left; exact WittVector.teichmuller_coeff_pos p u (k + 1) (Nat.succ_pos k)

private lemma m2_part (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (a b : F) :
    teichmullerTrunc p 2 b + teichmullerTrunc p 2 (a ^ p ^ 2) =
      TruncatedWittVector.mk p ![b + a ^ p ^ 2, s1Carry p b (a ^ p ^ 2)] ∧
    KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F) (teichmullerTrunc p 2 (b + a ^ p ^ 2)) -
      KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F) (teichmullerTrunc p 2 b) =
      ∑ k ∈ Finset.Ioo 0 p,
        (p.choose k / p : ℕ) •
          (teichmullerTrunc p 2 (a ^ (p * (p - k))) •
            KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F)
              (TruncatedWittVector.mk p ![0, b ^ k])) := by
  have hsum := teichmullerTrunc_add_eq p b (a ^ p ^ 2)
  refine ⟨hsum, ?_⟩
  have hadd : teichmullerTrunc p 2 (b + a ^ p ^ 2) + mkV2 p (s1Carry p b (a ^ p ^ 2)) =
      teichmullerTrunc p 2 b + teichmullerTrunc p 2 (a ^ p ^ 2) := by
    rw [← mk_eq_add_mkV2, hsum]
  have hD := congrArg (KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F)) hadd
  rw [map_add, map_add, D_teichmuller_pow_eq_zero p 2 F a, add_zero] at hD
  have hdiff : KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F)
        (teichmullerTrunc p 2 (b + a ^ p ^ 2)) -
      KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F) (teichmullerTrunc p 2 b) =
      KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F) (mkV2 p (-s1Carry p b (a ^ p ^ 2))) := by
    rw [mkV2_neg, map_neg, eq_sub_of_add_eq hD]; abel
  rw [hdiff]
  unfold s1Carry
  rw [neg_neg, mkV2_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mkV2_nsmul, map_nsmul]
  congr 1
  have hexp : (a ^ p ^ 2) ^ (p - k) = (a ^ (p * (p - k))) ^ p := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [hexp, ← mkV2_mul_teich, Derivation.leibniz]
  have hkill : mkV2 p (b ^ k) • KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F)
      (teichmullerTrunc p 2 (a ^ (p * (p - k)))) = 0 := by
    have hteich_p : teichmullerTrunc p 2 (a ^ (p * (p - k))) =
        (teichmullerTrunc p 2 (a ^ (p - k))) ^ p := by
      unfold teichmullerTrunc; rw [← map_pow, ← map_pow]; congr 2; rw [← pow_mul]; congr 1; ring
    rw [hteich_p, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (TruncatedWittVector p 2 F) p,
      smul_smul, smul_smul, mkV2_mul_p, zero_mul, zero_smul]
  rw [hkill, zero_add]; rfl

private noncomputable def mapTrunc2 (p : ℕ) [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : TruncatedWittVector p 2 R →+* TruncatedWittVector p 2 S where
  toFun x := WittVector.truncate 2 (WittVector.map f (TruncatedWittVector.out x))
  map_one' := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.map_coeff, TruncatedWittVector.coeff_out]
    have h1 := congrArg (TruncatedWittVector.coeff i) (map_one (WittVector.truncate (p := p) (R := R) 2))
    have h2 := congrArg (TruncatedWittVector.coeff i) (map_one (WittVector.truncate (p := p) (R := S) 2))
    rw [WittVector.coeff_truncate] at h1 h2
    rw [← h1, ← h2, ← WittVector.map_coeff f (1 : WittVector p R) i.val, map_one]
  map_zero' := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.map_coeff, TruncatedWittVector.coeff_out,
      TruncatedWittVector.coeff_zero, TruncatedWittVector.coeff_zero, map_zero]
  map_add' x y := by
    ext i
    rw [WittVector.coeff_truncate, ← map_add, WittVector.coeff_truncate,
      ← map_add, WittVector.map_coeff, WittVector.map_coeff, TruncatedWittVector.coeff_out]
    congr 1
  map_mul' x y := by
    ext i
    rw [WittVector.coeff_truncate, ← map_mul, WittVector.coeff_truncate,
      ← map_mul, WittVector.map_coeff, WittVector.map_coeff, TruncatedWittVector.coeff_out]
    congr 1

private lemma mapTrunc2_coeff (p : ℕ) [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
    (h : R →+* S) (x : TruncatedWittVector p 2 R) (i : Fin 2) :
    (mapTrunc2 p h x).coeff i = h (x.coeff i) := by
  unfold mapTrunc2
  change (WittVector.truncate 2 (WittVector.map h (TruncatedWittVector.out x))).coeff i = h (x.coeff i)
  rw [WittVector.coeff_truncate, WittVector.map_coeff, TruncatedWittVector.coeff_out]

private lemma ker_mapTrunc2_fst_sq (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p]
    [CharP (DualNumber F) p]
    (x y : TruncatedWittVector p 2 (DualNumber F))
    (hx : mapTrunc2 p (TrivSqZeroExt.fstHom F F F).toRingHom x = 0)
    (hy : mapTrunc2 p (TrivSqZeroExt.fstHom F F F).toRingHom y = 0) :
    x * y = 0 := by
  have hp : p.Prime := Fact.out
  have hx0 : (x.coeff 0).fst = 0 := by
    have := congrArg (TruncatedWittVector.coeff 0) hx
    rw [mapTrunc2_coeff, TruncatedWittVector.coeff_zero] at this; exact this
  have hx1 : (x.coeff 1).fst = 0 := by
    have := congrArg (TruncatedWittVector.coeff 1) hx
    rw [mapTrunc2_coeff, TruncatedWittVector.coeff_zero] at this; exact this
  have hy0 : (y.coeff 0).fst = 0 := by
    have := congrArg (TruncatedWittVector.coeff 0) hy
    rw [mapTrunc2_coeff, TruncatedWittVector.coeff_zero] at this; exact this
  have hy1 : (y.coeff 1).fst = 0 := by
    have := congrArg (TruncatedWittVector.coeff 1) hy
    rw [mapTrunc2_coeff, TruncatedWittVector.coeff_zero] at this; exact this
  have hmul0 : ∀ u v : DualNumber F, u.fst = 0 → v.fst = 0 → u * v = 0 := by
    intro u v hu hv; ext <;> simp [hu, hv]
  have hpow0 : ∀ u : DualNumber F, u.fst = 0 → u ^ p = 0 := by
    intro u hu
    obtain ⟨t, ht⟩ : ∃ t, p = t + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    have hup : u ^ p = u ^ (t + 2) := congrArg (fun k => u ^ k) ht
    rw [hup, pow_add, pow_two, hmul0 u u hu hu, mul_zero]
  apply TruncatedWittVector.ext; intro i
  rw [TruncatedWittVector.coeff_zero]
  have hxy0 : (x * y).coeff 0 = 0 := by
    have hx_t : WittVector.truncate 2 (TruncatedWittVector.out x) = x := TruncatedWittVector.truncateFun_out x
    have hy_t : WittVector.truncate 2 (TruncatedWittVector.out y) = y := TruncatedWittVector.truncateFun_out y
    have hmul := congrArg (TruncatedWittVector.coeff 0) (by rw [map_mul, hx_t, hy_t] :
      WittVector.truncate 2 (TruncatedWittVector.out x * TruncatedWittVector.out y) = x * y)
    rw [WittVector.coeff_truncate] at hmul
    have hco : ∀ z : TruncatedWittVector p 2 (DualNumber F), (TruncatedWittVector.out z).coeff 0 = z.coeff 0 :=
      fun z => TruncatedWittVector.coeff_out z 0
    rw [← hmul]; change (TruncatedWittVector.out x * TruncatedWittVector.out y).coeff 0 = 0
    rw [WittVector.mul_coeff_zero, hco x, hco y]
    exact hmul0 _ _ hx0 hy0
  fin_cases i
  · exact hxy0
  · have hx0p : (x.coeff 0) ^ p = 0 := hpow0 _ hx0
    have hy0p : (y.coeff 0) ^ p = 0 := hpow0 _ hy0
    have hdecomp : ∀ z : TruncatedWittVector p 2 (DualNumber F),
        z = teichmullerTrunc p 2 (z.coeff 0) + mkV2 p (z.coeff 1) := by
      intro z; rw [← mk_eq_add_mkV2]; apply TruncatedWittVector.ext; intro j; fin_cases j <;> simp
    have hxy1 : (x * y).coeff 1 =
        (x.coeff 0) ^ p * y.coeff 1 + (y.coeff 0) ^ p * x.coeff 1 := by
      conv_lhs => rw [hdecomp x, hdecomp y]
      rw [add_mul, mul_add, mul_add]
      have hvv : mkV2 p (x.coeff 1) * mkV2 p (y.coeff 1) = 0 := by
        rw [mkV2_eq_verschiebung, mkV2_eq_verschiebung, ← map_mul,
          ← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung]
        apply TruncatedWittVector.ext; intro j
        rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
        fin_cases j
        · change (WittVector.verschiebung _).coeff 0 = 0; exact WittVector.verschiebung_coeff_zero _
        · change (WittVector.verschiebung (WittVector.teichmuller p (x.coeff 1) *
            (WittVector.teichmuller p (y.coeff 1) * (p : WittVector p (DualNumber F))))).coeff 1 = 0
          rw [WittVector.verschiebung_coeff_add_one, WittVector.mul_coeff_zero,
            WittVector.mul_charP_coeff_zero, mul_zero]
      have hv1 : mkV2 p (x.coeff 1) * teichmullerTrunc p 2 (y.coeff 0) =
          mkV2 p (x.coeff 1 * (y.coeff 0) ^ p) := mkV2_mul_teich p _ _
      have hv2 : teichmullerTrunc p 2 (x.coeff 0) * mkV2 p (y.coeff 1) =
          mkV2 p (y.coeff 1 * (x.coeff 0) ^ p) := by rw [mul_comm]; exact mkV2_mul_teich p _ _
      have htt : teichmullerTrunc p 2 (x.coeff 0) * teichmullerTrunc p 2 (y.coeff 0) =
          teichmullerTrunc p 2 (x.coeff 0 * y.coeff 0) := by
        unfold teichmullerTrunc; rw [← map_mul, ← map_mul]
      rw [htt, hv1, hv2, hvv, add_zero, add_assoc, ← mkV2_add, ← mk_eq_add_mkV2]
      rw [TruncatedWittVector.coeff_mk]; change _ = _; simp [mul_comm, add_comm]
    exact hxy1.trans (by rw [hx0p, hy0p]; simp)

private lemma exists_ratfunc_deriv (p : ℕ) [Fact p.Prime] :
    ∃ f : RatFunc (ZMod p) →+* DualNumber (RatFunc (ZMod p)),
      (TrivSqZeroExt.fstHom (RatFunc (ZMod p)) (RatFunc (ZMod p)) (RatFunc (ZMod p))).toRingHom.comp f =
        RingHom.id (RatFunc (ZMod p)) ∧
      ∀ q : Polynomial (ZMod p),
        (f (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) q)).snd =
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) q.derivative := by
  set K := Polynomial (ZMod p)
  set F := RatFunc (ZMod p)
  let g : K →+* DualNumber F :=
    Polynomial.eval₂RingHom ((TrivSqZeroExt.inlHom F F).comp (algebraMap (ZMod p) F))
      (TrivSqZeroExt.inl RatFunc.X + DualNumber.eps)
  have hgC : ∀ c : ZMod p, g (Polynomial.C c) = TrivSqZeroExt.inl (algebraMap (ZMod p) F c) := fun c => by
    change Polynomial.eval₂ ((TrivSqZeroExt.inlHom F F).comp (algebraMap (ZMod p) F))
      (TrivSqZeroExt.inl RatFunc.X + DualNumber.eps) (Polynomial.C c) = _
    rw [Polynomial.eval₂_C]; rfl
  have hgX : g Polynomial.X = TrivSqZeroExt.inl RatFunc.X + DualNumber.eps := by
    change Polynomial.eval₂ ((TrivSqZeroExt.inlHom F F).comp (algebraMap (ZMod p) F))
      (TrivSqZeroExt.inl RatFunc.X + DualNumber.eps) Polynomial.X = _
    rw [Polynomial.eval₂_X]
  have hgst_fst : ∀ q : K, (g q).fst = algebraMap K F q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 => rw [map_add, map_add, TrivSqZeroExt.fst_add, h1, h2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        hgC, hgX, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, DualNumber.fst_eps, add_zero, TrivSqZeroExt.fst_inl]
      rw [show algebraMap K F (Polynomial.C c) = algebraMap (ZMod p) F c from
        (IsScalarTower.algebraMap_apply (ZMod p) K F c).symm]
      rfl
  have hXpow : ∀ m : ℕ, (TrivSqZeroExt.inl RatFunc.X + (DualNumber.eps : DualNumber F)) ^ m =
      TrivSqZeroExt.inl (RatFunc.X ^ m) + TrivSqZeroExt.inr ((m : F) * RatFunc.X ^ (m - 1)) := by
    intro m
    induction m with
    | zero => apply TrivSqZeroExt.ext <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      cases m with
      | zero => apply TrivSqZeroExt.ext <;> simp
      | succ m =>
        apply TrivSqZeroExt.ext
        · simp [pow_succ]
        · simp [pow_succ, Nat.cast_succ]; ring
  have hgst_snd : ∀ q : K, (g q).snd = algebraMap K F q.derivative := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 =>
      rw [map_add, map_add, TrivSqZeroExt.snd_add, map_add, h1, h2]
    | monomial n c =>
      rw [Polynomial.derivative_monomial]
      have haCn : algebraMap K F (Polynomial.C (c * (n : ZMod p))) =
          algebraMap (ZMod p) F c * (n : F) := by
        change algebraMap K F (algebraMap (ZMod p) K (c * (n : ZMod p))) = _
        rw [← IsScalarTower.algebraMap_apply (ZMod p) K F (c * (n : ZMod p)), map_mul, map_natCast]
      have haX : algebraMap K F Polynomial.X = RatFunc.X := rfl
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      rw [map_mul g, map_pow g, map_mul (algebraMap K F), map_pow (algebraMap K F),
        hgC, hgX, hXpow, haCn, haX]
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, smul_zero, zero_add]
      ring
  have hgu : ∀ q : nonZeroDivisors K, IsUnit (g q) := by
    intro q
    have hqne : (q : K) ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hne : algebraMap K F (q : K) ≠ 0 :=
      (map_zero (algebraMap K F) ▸ (IsFractionRing.injective K F).ne hqne)
    have hfst : (g (q : K)).fst ≠ 0 := by rw [hgst_fst]; exact hne
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hfst)
  let f : F →+* DualNumber F := IsLocalization.lift (M := nonZeroDivisors K) (g := g) hgu
  have hf_alg : ∀ q : K, f (algebraMap K F q) = g q := fun q => IsLocalization.lift_eq hgu q
  refine ⟨f, ?_, fun q => by rw [hf_alg, hgst_snd]⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors K)
  apply Polynomial.ringHom_ext
  · intro c
    change (f (algebraMap K F (Polynomial.C c))).fst = algebraMap K F (Polynomial.C c)
    rw [hf_alg, hgst_fst]
  · change (f (algebraMap K F Polynomial.X)).fst = algebraMap K F Polynomial.X
    rw [hf_alg, hgst_fst]

private lemma leibniz_of_sq_zero {R S : Type} [CommRing R] [CommRing S]
    (ψ₁ ψ₀ : R →+* S) (hsq : ∀ x y : R, (ψ₁ x - ψ₀ x) * (ψ₁ y - ψ₀ y) = 0) (x y : R) :
    ψ₁ (x * y) - ψ₀ (x * y) = ψ₀ x * (ψ₁ y - ψ₀ y) + ψ₀ y * (ψ₁ x - ψ₀ x) := by
  have h := hsq x y
  rw [map_mul, map_mul]
  linear_combination h

private lemma witness_part (p : ℕ) [Fact p.Prime] :
    KaehlerDifferential.D ℤ (TruncatedWittVector p 2 (RatFunc (ZMod p)))
      (teichmullerTrunc p 2 (RatFunc.X + (1 : RatFunc (ZMod p)) ^ p ^ 2)) ≠
    KaehlerDifferential.D ℤ (TruncatedWittVector p 2 (RatFunc (ZMod p)))
      (teichmullerTrunc p 2 RatFunc.X) := by
  have hp : p.Prime := Fact.out
  let K := Polynomial (ZMod p)
  let F := RatFunc (ZMod p)
  let W := TruncatedWittVector p 2 F
  let WD := TruncatedWittVector p 2 (DualNumber F)
  have : CharP (DualNumber F) p :=
    charP_of_injective_ringHom (f := (TrivSqZeroExt.inlHom F F : F →+* DualNumber F))
      (fun a b h => by simpa using congrArg TrivSqZeroExt.fst h) p
  obtain ⟨f, hfst_f, hf_snd⟩ := exists_ratfunc_deriv p
  let ψ₁ : W →+* WD := mapTrunc2 p f
  let ψ₀ : W →+* WD := mapTrunc2 p (TrivSqZeroExt.inlHom F F)
  let π : WD →+* W := mapTrunc2 p (TrivSqZeroExt.fstHom F F F).toRingHom
  have hπψ₁ : ∀ x : W, π (ψ₁ x) = x := fun x => by
    ext i; rw [mapTrunc2_coeff, mapTrunc2_coeff]
    exact RingHom.congr_fun hfst_f (x.coeff i)
  have hπψ₀ : ∀ x : W, π (ψ₀ x) = x := fun x => by
    ext i; rw [mapTrunc2_coeff, mapTrunc2_coeff]; rfl
  let : Algebra W WD := ψ₀.toAlgebra
  have hsq : ∀ x y : W, (ψ₁ x - ψ₀ x) * (ψ₁ y - ψ₀ y) = 0 := fun x y =>
    ker_mapTrunc2_fst_sq p F _ _
      (by rw [map_sub, hπψ₁, hπψ₀, sub_self])
      (by rw [map_sub, hπψ₁, hπψ₀, sub_self])
  let I : Submodule W WD :=
    { carrier := {x : WD | π x = 0}
      add_mem' := fun hx hy => by show π (_ + _) = 0; rw [map_add, hx, hy, add_zero]
      zero_mem' := by show π 0 = 0; exact map_zero π
      smul_mem' := fun r x hx => by
        show π (ψ₀ r * x) = 0; rw [map_mul, hx, mul_zero] }
  let der : Derivation ℤ W I :=
    { toFun := fun x => ⟨ψ₁ x - ψ₀ x, by show π (ψ₁ x - ψ₀ x) = 0; rw [map_sub, hπψ₁, hπψ₀, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by
        change ψ₁ (x + y) - ψ₀ (x + y) = (ψ₁ x - ψ₀ x) + (ψ₁ y - ψ₀ y)
        rw [map_add, map_add]; abel)
      map_smul' := fun r x => Subtype.ext (by
        change ψ₁ (r • x) - ψ₀ (r • x) = r • (ψ₁ x - ψ₀ x)
        rw [map_zsmul, map_zsmul, smul_sub])
      map_one_eq_zero' := Subtype.ext (by
        change ψ₁ 1 - ψ₀ 1 = 0
        rw [map_one, map_one, sub_self])
      leibniz' := fun x y => Subtype.ext (leibniz_of_sq_zero ψ₁ ψ₀ hsq x y) }
  intro hEq
  have hzero : KaehlerDifferential.D ℤ W (mkV2 p (-s1Carry p RatFunc.X (1 ^ p ^ 2))) = 0 := by
    have hsub : KaehlerDifferential.D ℤ W (teichmullerTrunc p 2 (RatFunc.X + (1 : F) ^ p ^ 2)) -
        KaehlerDifferential.D ℤ W (teichmullerTrunc p 2 RatFunc.X) = 0 := sub_eq_zero.mpr hEq
    have hadd : teichmullerTrunc p 2 (RatFunc.X + (1 : F) ^ p ^ 2) +
        mkV2 p (s1Carry p RatFunc.X ((1 : F) ^ p ^ 2)) =
        teichmullerTrunc p 2 RatFunc.X + teichmullerTrunc p 2 ((1 : F) ^ p ^ 2) := by
      rw [← mk_eq_add_mkV2, teichmullerTrunc_add_eq]
    have hD := congrArg (KaehlerDifferential.D ℤ W) hadd
    rw [map_add, map_add, D_teichmuller_pow_eq_zero p 2 F 1, add_zero] at hD
    rw [mkV2_neg, map_neg]
    have h1 := eq_sub_of_add_eq hD
    rw [h1, sub_right_comm, sub_self, zero_sub] at hsub
    exact hsub
  have hlin : der.liftKaehlerDifferential
      (KaehlerDifferential.D ℤ W (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2)))) = (0 : I) := by
    rw [hzero, map_zero]
  rw [Derivation.liftKaehlerDifferential_comp_D] at hlin
  have hval : ψ₁ (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2))) -
      ψ₀ (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2))) = 0 :=
    congrArg Subtype.val hlin
  have happ : ((ψ₁ (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2))) -
      ψ₀ (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2)))).coeff 1).snd = 0 := by
    rw [hval, TruncatedWittVector.coeff_zero, TrivSqZeroExt.snd_zero]
  have hc1 : (ψ₁ (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2))) -
      ψ₀ (mkV2 p (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2)))).coeff 1 =
      f (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2)) -
      TrivSqZeroExt.inl (-s1Carry p RatFunc.X ((1 : F) ^ p ^ 2)) := by
    have hsub : ∀ u v : WD, u.coeff 0 = 0 → v.coeff 0 = 0 → (u - v).coeff 1 = u.coeff 1 - v.coeff 1 := by
      intro u v hu hv
      have hu_e : u = mkV2 p (u.coeff 1) := by apply TruncatedWittVector.ext; intro j; fin_cases j <;> simp [mkV2, hu]
      have hv_e : v = mkV2 p (v.coeff 1) := by apply TruncatedWittVector.ext; intro j; fin_cases j <;> simp [mkV2, hv]
      rw [hu_e, hv_e, sub_eq_add_neg, ← mkV2_neg, ← mkV2_add, ← sub_eq_add_neg]
      rfl
    rw [hsub]
    · rw [mapTrunc2_coeff, mapTrunc2_coeff]; rfl
    · rw [mapTrunc2_coeff]; simp [mkV2]
    · rw [mapTrunc2_coeff]; simp [mkV2]
  rw [hc1, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, sub_zero] at happ
  let P : K := ∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : K) * Polynomial.X ^ k
  have hP_eq : -s1Carry p RatFunc.X ((1 : F) ^ p ^ 2) = algebraMap K F P := by
    simp only [s1Carry, neg_neg, one_pow, mul_one, P, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_natCast]; rfl
  rw [hP_eq, hf_snd] at happ
  have hder0 : P.derivative = 0 := (IsFractionRing.injective K F) (by rw [map_zero]; exact happ)
  have hcoeff0 : P.derivative.coeff 0 = 1 := by
    rw [Polynomial.coeff_derivative]; simp only [Nat.cast_zero, zero_add, mul_one]
    change Polynomial.coeff (∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : K) * Polynomial.X ^ k) 1 = 1
    rw [Polynomial.finsetSum_coeff]
    have h1mem : 1 ∈ Finset.Ioo 0 p := Finset.mem_Ioo.mpr ⟨Nat.one_pos, hp.one_lt⟩
    rw [Finset.sum_eq_single 1]
    · rw [Nat.choose_one_right, Nat.div_self hp.pos, pow_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_one]; simp
    · intro k _ hk
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [Ne.symm hk]
    · intro h; exact absurd h1mem h
  rw [hder0, Polynomial.coeff_zero] at hcoeff0
  exact zero_ne_one hcoeff0

end OMA.P_499996

theorem OMA.solution : type_of% @OMA.S_mo_499996_c2.main :=
  ⟨OMA.P_499996.parent_part,
   fun p _ F _ _ m hm a b =>
     ⟨OMA.P_499996.teichmullerTrunc_coeff p m a,
      OMA.P_499996.D_teichmuller_pow_eq_zero p m F a,
      by rw [map_add, OMA.P_499996.D_teichmuller_pow_eq_zero p m F a, add_zero]⟩,
   OMA.P_499996.m2_part,
   OMA.P_499996.witness_part⟩
