import OMAReductions.R_positivity_order_6_R2

-- Step positivity-order-6.R2.H1: hypothesis H1 of reduction positivity-order-6.R2
-- Credit: @PythonProgrammer77

namespace PositivityOrder6R2H1

open OMA.S_positivity_order_6

/-! ### Primrec helpers on `ℤ` -/

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  simp [Nat.bit]

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat]

private lemma primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp <| Primrec.nat_double.of_eq fun n => (encode_int_ofNat n).symm

private lemma primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp <| Primrec.nat_double_succ.of_eq fun n => (encode_int_negSucc n).symm

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have h : Primrec fun z : ℤ =>
      cond (Nat.bodd (Encodable.encode z))
        (Nat.div2 (Encodable.encode z) + 1)
        (Nat.div2 (Encodable.encode z)) :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
      (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
      (Primrec.nat_div2.comp Primrec.encode)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    simp [Nat.bodd_mul, Nat.div2_val]
  | negSucc n =>
    rw [encode_int_negSucc]
    simp [Nat.bodd_succ, Nat.bodd_mul, Nat.div2_val]

private lemma primrec_int_toNat : Primrec Int.toNat := by
  have h : Primrec fun z : ℤ =>
      cond (Nat.bodd (Encodable.encode z)) 0 (Nat.div2 (Encodable.encode z)) :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
      (Primrec.const 0)
      (Primrec.nat_div2.comp Primrec.encode)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    simp [Nat.bodd_mul, Nat.div2_val]
  | negSucc n =>
    rw [encode_int_negSucc]
    simp [Nat.bodd_succ, Nat.bodd_mul]

private lemma primrec_int_neg_toNat : Primrec fun z : ℤ => (-z).toNat := by
  have h : Primrec fun z : ℤ =>
      cond (Nat.bodd (Encodable.encode z)) (Nat.div2 (Encodable.encode z) + 1) 0 :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
      (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
      (Primrec.const 0)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    simp [Nat.bodd_mul]
  | negSucc n =>
    rw [encode_int_negSucc]
    simp [Nat.bodd_succ, Nat.bodd_mul, Nat.div2_val]

private lemma primrec_int_subNatNat : Primrec₂ Int.subNatNat := by
  have h : Primrec fun p : ℕ × ℕ =>
      if p.2 ≤ p.1 then Int.ofNat (p.1 - p.2) else Int.negSucc (p.2 - p.1 - 1) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine h.of_eq fun p => ?_
  rcases p with ⟨m, n⟩
  by_cases hle : n ≤ m
  · simp [hle, Int.subNatNat_eq_coe]
  · simp [hle, Int.subNatNat_eq_coe]
    omega

private lemma int_decomp (z : ℤ) : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) := by
  omega

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec fun p : ℤ × ℤ =>
      Int.subNatNat (p.1.toNat + p.2.toNat) ((-p.1).toNat + (-p.2).toNat) :=
    primrec_int_subNatNat.comp
      (Primrec.nat_add.comp (primrec_int_toNat.comp Primrec.fst) (primrec_int_toNat.comp Primrec.snd))
      (Primrec.nat_add.comp (primrec_int_neg_toNat.comp Primrec.fst) (primrec_int_neg_toNat.comp Primrec.snd))
  refine h.of_eq fun p => ?_
  dsimp only
  rw [Int.subNatNat_eq_coe]
  omega

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec fun p : ℤ × ℤ =>
      Int.subNatNat (p.1.toNat + (-p.2).toNat) ((-p.1).toNat + p.2.toNat) :=
    primrec_int_subNatNat.comp
      (Primrec.nat_add.comp (primrec_int_toNat.comp Primrec.fst) (primrec_int_neg_toNat.comp Primrec.snd))
      (Primrec.nat_add.comp (primrec_int_neg_toNat.comp Primrec.fst) (primrec_int_toNat.comp Primrec.snd))
  refine h.of_eq fun p => ?_
  dsimp only
  rw [Int.subNatNat_eq_coe]
  omega

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec fun p : ℤ × ℤ =>
      Int.subNatNat
        (p.1.toNat * p.2.toNat + (-p.1).toNat * (-p.2).toNat)
        (p.1.toNat * (-p.2).toNat + (-p.1).toNat * p.2.toNat) :=
    primrec_int_subNatNat.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (primrec_int_toNat.comp Primrec.fst) (primrec_int_toNat.comp Primrec.snd))
        (Primrec.nat_mul.comp (primrec_int_neg_toNat.comp Primrec.fst) (primrec_int_neg_toNat.comp Primrec.snd)))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (primrec_int_toNat.comp Primrec.fst) (primrec_int_neg_toNat.comp Primrec.snd))
        (Primrec.nat_mul.comp (primrec_int_neg_toNat.comp Primrec.fst) (primrec_int_toNat.comp Primrec.snd)))
  refine h.of_eq fun p => ?_
  rw [Int.subNatNat_eq_coe]
  have h1 := int_decomp p.1
  have h2 := int_decomp p.2
  push_cast
  nlinarith

/-! ### Explicit computable map `D` -/

private def coeffC (c : List ℤ) : ℕ :=
  1 + (c.getD 0 0).natAbs + (c.getD 1 0).natAbs + (c.getD 2 0).natAbs +
    (c.getD 3 0).natAbs + (c.getD 4 0).natAbs + (c.getD 5 0).natAbs

private def radZ (c : List ℤ) : ℤ :=
  Int.ofNat (2 * coeffC c + 1)

private def denZ (c : List ℤ) : ℤ :=
  let r := radZ c
  let r2 := r * r
  let r3 := r2 * r
  let r4 := r3 * r
  let r5 := r4 * r
  let r6 := r5 * r
  r6 - c.getD 0 0 * r5 - c.getD 1 0 * r4 - c.getD 2 0 * r3 -
    c.getD 3 0 * r2 - c.getD 4 0 * r - c.getD 5 0

private def numZ (c u : List ℤ) : ℤ :=
  let r := radZ c
  let r2 := r * r
  let r3 := r2 * r
  let r4 := r3 * r
  let r5 := r4 * r
  let r6 := r5 * r
  let c0 := c.getD 0 0
  let c1 := c.getD 1 0
  let c2 := c.getD 2 0
  let c3 := c.getD 3 0
  let c4 := c.getD 4 0
  let u0 := u.getD 0 0
  let u1 := u.getD 1 0
  let u2 := u.getD 2 0
  let u3 := u.getD 3 0
  let u4 := u.getD 4 0
  let u5 := u.getD 5 0
  u0 * r6 + (u1 - c0 * u0) * r5 + (u2 - c0 * u1 - c1 * u0) * r4 +
    (u3 - c0 * u2 - c1 * u1 - c2 * u0) * r3 +
    (u4 - c0 * u3 - c1 * u2 - c2 * u1 - c3 * u0) * r2 +
    (u5 - c0 * u4 - c1 * u3 - c2 * u2 - c3 * u1 - c4 * u0) * r

private def discountD (x : List ℤ × List ℤ) : ℕ × ℤ × ℕ :=
  (2 * coeffC x.1, numZ x.1 x.2, (denZ x.1).toNat - 1)

private lemma primrec_getZ (k : ℕ) : Primrec fun l : List ℤ => l.getD k 0 :=
  (Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const k)

private lemma primrec_coeffC : Primrec coeffC := by
  unfold coeffC
  have h0 : Primrec fun c : List ℤ => (c.getD 0 0).natAbs := primrec_int_natAbs.comp (primrec_getZ 0)
  have h1 : Primrec fun c : List ℤ => (c.getD 1 0).natAbs := primrec_int_natAbs.comp (primrec_getZ 1)
  have h2 : Primrec fun c : List ℤ => (c.getD 2 0).natAbs := primrec_int_natAbs.comp (primrec_getZ 2)
  have h3 : Primrec fun c : List ℤ => (c.getD 3 0).natAbs := primrec_int_natAbs.comp (primrec_getZ 3)
  have h4 : Primrec fun c : List ℤ => (c.getD 4 0).natAbs := primrec_int_natAbs.comp (primrec_getZ 4)
  have h5 : Primrec fun c : List ℤ => (c.getD 5 0).natAbs := primrec_int_natAbs.comp (primrec_getZ 5)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.const 1) h0) h1) h2) h3) h4) h5

private lemma primrec_radZ : Primrec radZ :=
  primrec_int_ofNat.comp (Primrec.nat_double_succ.comp primrec_coeffC)

private lemma primrec_denZ : Primrec denZ := by
  unfold denZ
  have hr : Primrec radZ := primrec_radZ
  have hr2 : Primrec fun c => radZ c * radZ c := primrec_int_mul.comp hr hr
  have hr3 : Primrec fun c => radZ c * radZ c * radZ c := primrec_int_mul.comp hr2 hr
  have hr4 : Primrec fun c => radZ c * radZ c * radZ c * radZ c := primrec_int_mul.comp hr3 hr
  have hr5 : Primrec fun c => radZ c * radZ c * radZ c * radZ c * radZ c := primrec_int_mul.comp hr4 hr
  have hr6 : Primrec fun c => radZ c * radZ c * radZ c * radZ c * radZ c * radZ c := primrec_int_mul.comp hr5 hr
  exact primrec_int_sub.comp
    (primrec_int_sub.comp
      (primrec_int_sub.comp
        (primrec_int_sub.comp
          (primrec_int_sub.comp
            (primrec_int_sub.comp hr6
              (primrec_int_mul.comp (primrec_getZ 0) hr5))
            (primrec_int_mul.comp (primrec_getZ 1) hr4))
          (primrec_int_mul.comp (primrec_getZ 2) hr3))
        (primrec_int_mul.comp (primrec_getZ 3) hr2))
      (primrec_int_mul.comp (primrec_getZ 4) hr))
    (primrec_getZ 5)

private lemma primrec_numZ : Primrec fun x : List ℤ × List ℤ => numZ x.1 x.2 := by
  unfold numZ
  have hr : Primrec fun x : List ℤ × List ℤ => radZ x.1 := primrec_radZ.comp Primrec.fst
  have hr2 : Primrec fun x : List ℤ × List ℤ => radZ x.1 * radZ x.1 := primrec_int_mul.comp hr hr
  have hr3 : Primrec fun x : List ℤ × List ℤ => radZ x.1 * radZ x.1 * radZ x.1 := primrec_int_mul.comp hr2 hr
  have hr4 : Primrec fun x : List ℤ × List ℤ => radZ x.1 * radZ x.1 * radZ x.1 * radZ x.1 := primrec_int_mul.comp hr3 hr
  have hr5 : Primrec fun x : List ℤ × List ℤ => radZ x.1 * radZ x.1 * radZ x.1 * radZ x.1 * radZ x.1 := primrec_int_mul.comp hr4 hr
  have hr6 : Primrec fun x : List ℤ × List ℤ => radZ x.1 * radZ x.1 * radZ x.1 * radZ x.1 * radZ x.1 * radZ x.1 := primrec_int_mul.comp hr5 hr
  have hc0 : Primrec fun x : List ℤ × List ℤ => x.1.getD 0 0 := (primrec_getZ 0).comp Primrec.fst
  have hc1 : Primrec fun x : List ℤ × List ℤ => x.1.getD 1 0 := (primrec_getZ 1).comp Primrec.fst
  have hc2 : Primrec fun x : List ℤ × List ℤ => x.1.getD 2 0 := (primrec_getZ 2).comp Primrec.fst
  have hc3 : Primrec fun x : List ℤ × List ℤ => x.1.getD 3 0 := (primrec_getZ 3).comp Primrec.fst
  have hc4 : Primrec fun x : List ℤ × List ℤ => x.1.getD 4 0 := (primrec_getZ 4).comp Primrec.fst
  have hu0 : Primrec fun x : List ℤ × List ℤ => x.2.getD 0 0 := (primrec_getZ 0).comp Primrec.snd
  have hu1 : Primrec fun x : List ℤ × List ℤ => x.2.getD 1 0 := (primrec_getZ 1).comp Primrec.snd
  have hu2 : Primrec fun x : List ℤ × List ℤ => x.2.getD 2 0 := (primrec_getZ 2).comp Primrec.snd
  have hu3 : Primrec fun x : List ℤ × List ℤ => x.2.getD 3 0 := (primrec_getZ 3).comp Primrec.snd
  have hu4 : Primrec fun x : List ℤ × List ℤ => x.2.getD 4 0 := (primrec_getZ 4).comp Primrec.snd
  have hu5 : Primrec fun x : List ℤ × List ℤ => x.2.getD 5 0 := (primrec_getZ 5).comp Primrec.snd
  have t0 := primrec_int_mul.comp hu0 hr6
  have t1 := primrec_int_mul.comp (primrec_int_sub.comp hu1 (primrec_int_mul.comp hc0 hu0)) hr5
  have t2 := primrec_int_mul.comp
    (primrec_int_sub.comp (primrec_int_sub.comp hu2 (primrec_int_mul.comp hc0 hu1))
      (primrec_int_mul.comp hc1 hu0)) hr4
  have t3 := primrec_int_mul.comp
    (primrec_int_sub.comp
      (primrec_int_sub.comp (primrec_int_sub.comp hu3 (primrec_int_mul.comp hc0 hu2))
        (primrec_int_mul.comp hc1 hu1))
      (primrec_int_mul.comp hc2 hu0)) hr3
  have t4 := primrec_int_mul.comp
    (primrec_int_sub.comp
      (primrec_int_sub.comp
        (primrec_int_sub.comp (primrec_int_sub.comp hu4 (primrec_int_mul.comp hc0 hu3))
          (primrec_int_mul.comp hc1 hu2))
        (primrec_int_mul.comp hc2 hu1))
      (primrec_int_mul.comp hc3 hu0)) hr2
  have t5 := primrec_int_mul.comp
    (primrec_int_sub.comp
      (primrec_int_sub.comp
        (primrec_int_sub.comp
          (primrec_int_sub.comp (primrec_int_sub.comp hu5 (primrec_int_mul.comp hc0 hu4))
            (primrec_int_mul.comp hc1 hu3))
          (primrec_int_mul.comp hc2 hu2))
        (primrec_int_mul.comp hc3 hu1))
      (primrec_int_mul.comp hc4 hu0)) hr
  exact primrec_int_add.comp
    (primrec_int_add.comp
      (primrec_int_add.comp
        (primrec_int_add.comp
          (primrec_int_add.comp t0 t1) t2) t3) t4) t5

private lemma computable_discountD : Computable discountD := by
  refine Primrec.to_comp ?_
  unfold discountD
  refine Primrec.pair (Primrec.nat_double.comp (primrec_coeffC.comp Primrec.fst)) ?_
  exact Primrec.pair primrec_numZ
    (Primrec.nat_sub.comp (primrec_int_toNat.comp (primrec_denZ.comp Primrec.fst)) (Primrec.const 1))

/-! ### Recurrence unfolding, growth bound, and generating function identity -/

private lemma list_len6 (l : List ℤ) (hl : l.length = 6) :
    l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp_all [List.getD]

private lemma step_len6 (c w : List ℤ) (hw : w.length = 6) :
    (step c w).length = 6 := by
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp_all [step]

private lemma iterate_step_len6 (c u : List ℤ) (hu : u.length = 6) (n : ℕ) :
    ((step c)^[n] u).length = 6 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_len6 c _ ih

private lemma step_explicit (c : List ℤ) (hc : c.length = 6) (a0 a1 a2 a3 a4 a5 : ℤ) :
    step c [a0, a1, a2, a3, a4, a5] =
      [a1, a2, a3, a4, a5,
        c.getD 0 0 * a5 + c.getD 1 0 * a4 + c.getD 2 0 * a3 +
        c.getD 3 0 * a2 + c.getD 4 0 * a1 + c.getD 5 0 * a0] := by
  have hc' := list_len6 c hc
  conv_lhs => rw [hc']
  simp [step, add_assoc]

private lemma term_initial (c u : List ℤ) (hc : c.length = 6) (hu : u.length = 6) :
    term c u 0 = u.getD 0 0 ∧ term c u 1 = u.getD 1 0 ∧ term c u 2 = u.getD 2 0 ∧
    term c u 3 = u.getD 3 0 ∧ term c u 4 = u.getD 4 0 ∧ term c u 5 = u.getD 5 0 := by
  have hu' := list_len6 u hu
  simp only [term]
  rw [hu']
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [step_explicit c hc]
  · simp [Function.iterate_succ_apply, step_explicit c hc]
  · simp [Function.iterate_succ_apply, step_explicit c hc]
  · simp [Function.iterate_succ_apply, step_explicit c hc]
  · simp [Function.iterate_succ_apply, step_explicit c hc]

private lemma term_recurrence (c u : List ℤ) (hc : c.length = 6) (hu : u.length = 6) (n : ℕ) :
    term c u (n + 6) =
      c.getD 0 0 * term c u (n + 5) + c.getD 1 0 * term c u (n + 4) +
      c.getD 2 0 * term c u (n + 3) + c.getD 3 0 * term c u (n + 2) +
      c.getD 4 0 * term c u (n + 1) + c.getD 5 0 * term c u n := by
  have hw := iterate_step_len6 c u hu n
  set w := (step c)^[n] u
  have hw6 := list_len6 w hw
  have hshift (k : ℕ) : term c u (n + k) = ((step c)^[k] w).headD 0 := by
    simp only [term, w, Nat.add_comm n k, Function.iterate_add_apply]
  rw [hshift 6, hshift 5, hshift 4, hshift 3, hshift 2, hshift 1,
    show term c u n = w.headD 0 from rfl, hw6]
  simp [Function.iterate_succ_apply, step_explicit c hc]

private lemma term_natAbs_bound (c u : List ℤ) (hc : c.length = 6) (hu : u.length = 6) :
    let U := (u.getD 0 0).natAbs + (u.getD 1 0).natAbs + (u.getD 2 0).natAbs +
      (u.getD 3 0).natAbs + (u.getD 4 0).natAbs + (u.getD 5 0).natAbs
    ∀ n : ℕ, (term c u n).natAbs ≤ U * coeffC c ^ n := by
  intro U n
  have hC1 : 1 ≤ coeffC c := by unfold coeffC; omega
  have hinit := term_initial c u hc hu
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · have hpow : 1 ≤ coeffC c ^ n := Nat.one_le_pow n (coeffC c) (by omega)
      have hle : (term c u n).natAbs ≤ U := by
        interval_cases n <;> simp [hinit, U] <;> omega
      exact hle.trans (Nat.le_mul_of_pos_right U hpow)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [term_recurrence c u hc hu m]
      have b5 : (term c u (m + 5)).natAbs ≤ U * coeffC c ^ (m + 5) := ih (m + 5) (by omega)
      have b4 : (term c u (m + 4)).natAbs ≤ U * coeffC c ^ (m + 5) :=
        (ih (m + 4) (by omega)).trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by omega) (by omega)))
      have b3 : (term c u (m + 3)).natAbs ≤ U * coeffC c ^ (m + 5) :=
        (ih (m + 3) (by omega)).trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by omega) (by omega)))
      have b2 : (term c u (m + 2)).natAbs ≤ U * coeffC c ^ (m + 5) :=
        (ih (m + 2) (by omega)).trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by omega) (by omega)))
      have b1 : (term c u (m + 1)).natAbs ≤ U * coeffC c ^ (m + 5) :=
        (ih (m + 1) (by omega)).trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by omega) (by omega)))
      have b0 : (term c u m).natAbs ≤ U * coeffC c ^ (m + 5) :=
        (ih m (by omega)).trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by omega) (by omega)))
      have htri :
          (c.getD 0 0 * term c u (m + 5) + c.getD 1 0 * term c u (m + 4) +
            c.getD 2 0 * term c u (m + 3) + c.getD 3 0 * term c u (m + 2) +
            c.getD 4 0 * term c u (m + 1) + c.getD 5 0 * term c u m).natAbs ≤
          (c.getD 0 0).natAbs * (term c u (m + 5)).natAbs +
          (c.getD 1 0).natAbs * (term c u (m + 4)).natAbs +
          (c.getD 2 0).natAbs * (term c u (m + 3)).natAbs +
          (c.getD 3 0).natAbs * (term c u (m + 2)).natAbs +
          (c.getD 4 0).natAbs * (term c u (m + 1)).natAbs +
          (c.getD 5 0).natAbs * (term c u m).natAbs := by
        calc _ ≤ (c.getD 0 0 * term c u (m + 5) + c.getD 1 0 * term c u (m + 4) +
              c.getD 2 0 * term c u (m + 3) + c.getD 3 0 * term c u (m + 2) +
              c.getD 4 0 * term c u (m + 1)).natAbs + (c.getD 5 0 * term c u m).natAbs :=
            Int.natAbs_add_le _ _
          _ ≤ (c.getD 0 0 * term c u (m + 5) + c.getD 1 0 * term c u (m + 4) +
              c.getD 2 0 * term c u (m + 3) + c.getD 3 0 * term c u (m + 2)).natAbs +
              (c.getD 4 0 * term c u (m + 1)).natAbs + (c.getD 5 0 * term c u m).natAbs :=
            Nat.add_le_add_right (Int.natAbs_add_le _ _) _
          _ ≤ (c.getD 0 0 * term c u (m + 5) + c.getD 1 0 * term c u (m + 4) +
              c.getD 2 0 * term c u (m + 3)).natAbs +
              (c.getD 3 0 * term c u (m + 2)).natAbs +
              (c.getD 4 0 * term c u (m + 1)).natAbs + (c.getD 5 0 * term c u m).natAbs :=
            Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
          _ ≤ (c.getD 0 0 * term c u (m + 5) + c.getD 1 0 * term c u (m + 4)).natAbs +
              (c.getD 2 0 * term c u (m + 3)).natAbs +
              (c.getD 3 0 * term c u (m + 2)).natAbs +
              (c.getD 4 0 * term c u (m + 1)).natAbs + (c.getD 5 0 * term c u m).natAbs :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _) _
          _ ≤ (c.getD 0 0 * term c u (m + 5)).natAbs + (c.getD 1 0 * term c u (m + 4)).natAbs +
              (c.getD 2 0 * term c u (m + 3)).natAbs +
              (c.getD 3 0 * term c u (m + 2)).natAbs +
              (c.getD 4 0 * term c u (m + 1)).natAbs + (c.getD 5 0 * term c u m).natAbs :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _) _) _
          _ = _ := by simp [Int.natAbs_mul]
      have hstep :
          (c.getD 0 0).natAbs * (term c u (m + 5)).natAbs +
          (c.getD 1 0).natAbs * (term c u (m + 4)).natAbs +
          (c.getD 2 0).natAbs * (term c u (m + 3)).natAbs +
          (c.getD 3 0).natAbs * (term c u (m + 2)).natAbs +
          (c.getD 4 0).natAbs * (term c u (m + 1)).natAbs +
          (c.getD 5 0).natAbs * (term c u m).natAbs ≤
          coeffC c * (U * coeffC c ^ (m + 5)) := by
        have hsum :
            (c.getD 0 0).natAbs + (c.getD 1 0).natAbs + (c.getD 2 0).natAbs +
            (c.getD 3 0).natAbs + (c.getD 4 0).natAbs + (c.getD 5 0).natAbs ≤ coeffC c := by
          unfold coeffC; omega
        have h1 :
            (c.getD 0 0).natAbs * (term c u (m + 5)).natAbs +
            (c.getD 1 0).natAbs * (term c u (m + 4)).natAbs +
            (c.getD 2 0).natAbs * (term c u (m + 3)).natAbs +
            (c.getD 3 0).natAbs * (term c u (m + 2)).natAbs +
            (c.getD 4 0).natAbs * (term c u (m + 1)).natAbs +
            (c.getD 5 0).natAbs * (term c u m).natAbs ≤
            (c.getD 0 0).natAbs * (U * coeffC c ^ (m + 5)) +
            (c.getD 1 0).natAbs * (U * coeffC c ^ (m + 5)) +
            (c.getD 2 0).natAbs * (U * coeffC c ^ (m + 5)) +
            (c.getD 3 0).natAbs * (U * coeffC c ^ (m + 5)) +
            (c.getD 4 0).natAbs * (U * coeffC c ^ (m + 5)) +
            (c.getD 5 0).natAbs * (U * coeffC c ^ (m + 5)) := by gcongr
        calc _ ≤ (c.getD 0 0).natAbs * (U * coeffC c ^ (m + 5)) +
              (c.getD 1 0).natAbs * (U * coeffC c ^ (m + 5)) +
              (c.getD 2 0).natAbs * (U * coeffC c ^ (m + 5)) +
              (c.getD 3 0).natAbs * (U * coeffC c ^ (m + 5)) +
              (c.getD 4 0).natAbs * (U * coeffC c ^ (m + 5)) +
              (c.getD 5 0).natAbs * (U * coeffC c ^ (m + 5)) := h1
          _ = ((c.getD 0 0).natAbs + (c.getD 1 0).natAbs + (c.getD 2 0).natAbs +
              (c.getD 3 0).natAbs + (c.getD 4 0).natAbs + (c.getD 5 0).natAbs) *
              (U * coeffC c ^ (m + 5)) := by ring
          _ ≤ coeffC c * (U * coeffC c ^ (m + 5)) := Nat.mul_le_mul_right _ hsum
      calc _ ≤ coeffC c * (U * coeffC c ^ (m + 5)) := htri.trans hstep
        _ = U * coeffC c ^ (m + 6) := by rw [pow_succ]; ring

private lemma denZ_pos (c : List ℤ) : 1 ≤ denZ c := by
  unfold denZ radZ
  set C : ℕ := coeffC c
  set r : ℤ := Int.ofNat (2 * C + 1)
  have hC1 : (1 : ℤ) ≤ C := by
    have : 1 ≤ coeffC c := by unfold coeffC; omega
    exact_mod_cast this
  have hr : (3 : ℤ) ≤ r := by
    change (3 : ℤ) ≤ (2 * C + 1 : ℕ)
    omega
  have hrp : (0 : ℤ) < r := by omega
  have hr2 : 1 ≤ r * r := by nlinarith
  have hr3 : 1 ≤ r * r * r := by nlinarith
  have hr4 : 1 ≤ r * r * r * r := by nlinarith
  have hr5 : 1 ≤ r * r * r * r * r := by nlinarith
  have hpow1 : r ≤ r * r * r * r * r := by nlinarith
  have hpow2 : r * r ≤ r * r * r * r * r := by nlinarith
  have hpow3 : r * r * r ≤ r * r * r * r * r := by nlinarith
  have hpow4 : r * r * r * r ≤ r * r * r * r * r := by nlinarith
  have ha (k : ℕ) : c.getD k 0 ≤ ((c.getD k 0).natAbs : ℤ) := Int.le_natAbs
  have h0 : c.getD 0 0 * (r * r * r * r * r) ≤ ((c.getD 0 0).natAbs : ℤ) * (r * r * r * r * r) :=
    mul_le_mul_of_nonneg_right (ha 0) (by linarith)
  have h1 : c.getD 1 0 * (r * r * r * r) ≤ ((c.getD 1 0).natAbs : ℤ) * (r * r * r * r * r) :=
    (mul_le_mul_of_nonneg_right (ha 1) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hpow4 (Nat.cast_nonneg _))
  have h2 : c.getD 2 0 * (r * r * r) ≤ ((c.getD 2 0).natAbs : ℤ) * (r * r * r * r * r) :=
    (mul_le_mul_of_nonneg_right (ha 2) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hpow3 (Nat.cast_nonneg _))
  have h3 : c.getD 3 0 * (r * r) ≤ ((c.getD 3 0).natAbs : ℤ) * (r * r * r * r * r) :=
    (mul_le_mul_of_nonneg_right (ha 3) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _))
  have h4 : c.getD 4 0 * r ≤ ((c.getD 4 0).natAbs : ℤ) * (r * r * r * r * r) :=
    (mul_le_mul_of_nonneg_right (ha 4) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _))
  have h5 : c.getD 5 0 ≤ ((c.getD 5 0).natAbs : ℤ) * (r * r * r * r * r) :=
    (ha 5).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr5)
  have hsum :
      ((c.getD 0 0).natAbs : ℤ) + (c.getD 1 0).natAbs + (c.getD 2 0).natAbs +
      (c.getD 3 0).natAbs + (c.getD 4 0).natAbs + (c.getD 5 0).natAbs = (C : ℤ) - 1 := by
    have hCeq : 1 + (c.getD 0 0).natAbs + (c.getD 1 0).natAbs + (c.getD 2 0).natAbs +
        (c.getD 3 0).natAbs + (c.getD 4 0).natAbs + (c.getD 5 0).natAbs = C := rfl
    have hCeqZ : (1 : ℤ) + (c.getD 0 0).natAbs + (c.getD 1 0).natAbs + (c.getD 2 0).natAbs +
        (c.getD 3 0).natAbs + (c.getD 4 0).natAbs + (c.getD 5 0).natAbs = (C : ℤ) := by
      exact_mod_cast hCeq
    linarith
  have hrdef : r = 2 * (C : ℤ) + 1 := by
    change ((2 * C + 1 : ℕ) : ℤ) = 2 * (C : ℤ) + 1
    push_cast
    ring
  have hC_lt : (C : ℤ) - 1 + 1 ≤ r := by linarith
  nlinarith

private lemma spec_discountD (x : List ℤ × List ℤ) (hc : x.1.length = 6) (hu : x.2.length = 6) :
    let d := discountD x
    let f := fun n : ℕ => (term x.1 x.2 n : ℝ) / ((d.1 : ℝ) + 1) ^ n
    Summable (fun n => |f n|) ∧ HasSum f ((d.2.1 : ℝ) / ((d.2.2 : ℝ) + 1)) := by
  intro d f
  set c := x.1
  set u := x.2
  set C := coeffC c
  set r : ℝ := ((2 * C : ℕ) : ℝ) + 1
  have hr_eq : ((d.1 : ℝ) + 1) = r := rfl
  have hr_pos : 0 < r := by positivity
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hC_pos : (0 : ℝ) < C := by
    have : 1 ≤ C := by unfold C coeffC; omega
    exact_mod_cast (by omega : 0 < C)
  have hCr_lt : (C : ℝ) / r < 1 := by
    rw [div_lt_one hr_pos]
    change (C : ℝ) < ((2 * C : ℕ) : ℝ) + 1
    push_cast
    linarith
  have habs_summable : Summable (fun n => |f n|) := by
    set U := (u.getD 0 0).natAbs + (u.getD 1 0).natAbs + (u.getD 2 0).natAbs +
      (u.getD 3 0).natAbs + (u.getD 4 0).natAbs + (u.getD 5 0).natAbs
    have hgeom : Summable fun n : ℕ => (U : ℝ) * ((C : ℝ) / r) ^ n :=
      (summable_geometric_of_lt_one (by positivity) hCr_lt).mul_left (U : ℝ)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hgeom
    change |(term c u n : ℝ) / r ^ n| ≤ (U : ℝ) * ((C : ℝ) / r) ^ n
    rw [abs_div, abs_of_pos (pow_pos hr_pos n), div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_pos hr_pos n).le
    have hb := term_natAbs_bound c u hc hu n
    have hcast : ((term c u n).natAbs : ℝ) ≤ (U : ℝ) * (C : ℝ) ^ n := by
      exact_mod_cast hb
    simpa [Int.cast_abs] using hcast
  have hf_summable : Summable f := habs_summable.of_abs
  refine ⟨habs_summable, ?_⟩
  set S := ∑' n, f n
  have hS : HasSum f S := hf_summable.hasSum
  have hshift (k : ℕ) : ∑' n, f (n + k) = S - ∑ i ∈ Finset.range k, f i := by
    have h := hf_summable.sum_add_tsum_nat_add k
    linarith
  have hterm_eq (n : ℕ) :
      f (n + 6) =
        ((c.getD 0 0 : ℝ) / r) * f (n + 5) +
        ((c.getD 1 0 : ℝ) / r ^ 2) * f (n + 4) +
        ((c.getD 2 0 : ℝ) / r ^ 3) * f (n + 3) +
        ((c.getD 3 0 : ℝ) / r ^ 4) * f (n + 2) +
        ((c.getD 4 0 : ℝ) / r ^ 5) * f (n + 1) +
        ((c.getD 5 0 : ℝ) / r ^ 6) * f n := by
    change (term c u (n + 6) : ℝ) / r ^ (n + 6) = _
    rw [term_recurrence c u hc hu n]
    simp only [f, hr_eq, Int.cast_add, Int.cast_mul]
    field_simp [hr_ne]
    ring
  have hs (k : ℕ) : Summable fun n => f (n + k) :=
    (summable_nat_add_iff k).mpr hf_summable
  have htsum_eq :
      (∑' n, f (n + 6)) =
        ((c.getD 0 0 : ℝ) / r) * (∑' n, f (n + 5)) +
        ((c.getD 1 0 : ℝ) / r ^ 2) * (∑' n, f (n + 4)) +
        ((c.getD 2 0 : ℝ) / r ^ 3) * (∑' n, f (n + 3)) +
        ((c.getD 3 0 : ℝ) / r ^ 4) * (∑' n, f (n + 2)) +
        ((c.getD 4 0 : ℝ) / r ^ 5) * (∑' n, f (n + 1)) +
        ((c.getD 5 0 : ℝ) / r ^ 6) * (∑' n, f n) := by
    have heq : (∑' n, f (n + 6)) =
        ∑' n, (((c.getD 0 0 : ℝ) / r) * f (n + 5) +
          ((c.getD 1 0 : ℝ) / r ^ 2) * f (n + 4) +
          ((c.getD 2 0 : ℝ) / r ^ 3) * f (n + 3) +
          ((c.getD 3 0 : ℝ) / r ^ 4) * f (n + 2) +
          ((c.getD 4 0 : ℝ) / r ^ 5) * f (n + 1) +
          ((c.getD 5 0 : ℝ) / r ^ 6) * f n) := tsum_congr hterm_eq
    rw [heq]
    have s5 := (hs 5).mul_left ((c.getD 0 0 : ℝ) / r)
    have s4 := (hs 4).mul_left ((c.getD 1 0 : ℝ) / r ^ 2)
    have s3 := (hs 3).mul_left ((c.getD 2 0 : ℝ) / r ^ 3)
    have s2 := (hs 2).mul_left ((c.getD 3 0 : ℝ) / r ^ 4)
    have s1 := (hs 1).mul_left ((c.getD 4 0 : ℝ) / r ^ 5)
    have s0 := hf_summable.mul_left ((c.getD 5 0 : ℝ) / r ^ 6)
    rw [Summable.tsum_add (s5.add s4 |>.add s3 |>.add s2 |>.add s1) s0,
      Summable.tsum_add (s5.add s4 |>.add s3 |>.add s2) s1,
      Summable.tsum_add (s5.add s4 |>.add s3) s2,
      Summable.tsum_add (s5.add s4) s3,
      Summable.tsum_add s5 s4,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rw [hshift 6, hshift 5, hshift 4, hshift 3, hshift 2, hshift 1] at htsum_eq
  have hinit := term_initial c u hc hu
  have hf0 : f 0 = (u.getD 0 0 : ℝ) := by
    change (term c u 0 : ℝ) / r ^ 0 = _
    rw [hinit.1]; simp
  have hf1 : f 1 = (u.getD 1 0 : ℝ) / r := by
    change (term c u 1 : ℝ) / r ^ 1 = _
    rw [hinit.2.1]; simp
  have hf2 : f 2 = (u.getD 2 0 : ℝ) / r ^ 2 := by
    change (term c u 2 : ℝ) / r ^ 2 = _
    rw [hinit.2.2.1]
  have hf3 : f 3 = (u.getD 3 0 : ℝ) / r ^ 3 := by
    change (term c u 3 : ℝ) / r ^ 3 = _
    rw [hinit.2.2.2.1]
  have hf4 : f 4 = (u.getD 4 0 : ℝ) / r ^ 4 := by
    change (term c u 4 : ℝ) / r ^ 4 = _
    rw [hinit.2.2.2.2.1]
  have hf5 : f 5 = (u.getD 5 0 : ℝ) / r ^ 5 := by
    change (term c u 5 : ℝ) / r ^ 5 = _
    rw [hinit.2.2.2.2.2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hf0, hf1, hf2, hf3, hf4, hf5] at htsum_eq
  have hden_pos : 1 ≤ denZ c := denZ_pos c
  have hden_cast : (((d.2.2 : ℕ) : ℝ) + 1) = (denZ c : ℝ) := by
    have hnat : ((denZ c).toNat - 1 : ℕ) + 1 = (denZ c).toNat := by omega
    have hint : (((denZ c).toNat : ℕ) : ℤ) = denZ c := Int.toNat_of_nonneg (by omega)
    have hr1 : ((d.2.2 : ℕ) : ℝ) + 1 = ((d.2.2 + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hr1]
    change (((denZ c).toNat - 1 + 1 : ℕ) : ℝ) = (denZ c : ℝ)
    rw [hnat]
    exact_mod_cast hint
  have hrad_cast : (radZ c : ℝ) = r := by
    unfold radZ
    change ((2 * C + 1 : ℕ) : ℝ) = ((2 * C : ℕ) : ℝ) + 1
    push_cast
    ring
  have hden_real : (denZ c : ℝ) =
      r ^ 6 - (c.getD 0 0 : ℝ) * r ^ 5 - (c.getD 1 0 : ℝ) * r ^ 4 -
      (c.getD 2 0 : ℝ) * r ^ 3 - (c.getD 3 0 : ℝ) * r ^ 2 -
      (c.getD 4 0 : ℝ) * r - (c.getD 5 0 : ℝ) := by
    unfold denZ
    push_cast
    rw [hrad_cast]
    ring
  have hnum_real : (d.2.1 : ℝ) =
      (u.getD 0 0 : ℝ) * r ^ 6 +
      ((u.getD 1 0 : ℝ) - (c.getD 0 0 : ℝ) * (u.getD 0 0 : ℝ)) * r ^ 5 +
      ((u.getD 2 0 : ℝ) - (c.getD 0 0 : ℝ) * (u.getD 1 0 : ℝ) - (c.getD 1 0 : ℝ) * (u.getD 0 0 : ℝ)) * r ^ 4 +
      ((u.getD 3 0 : ℝ) - (c.getD 0 0 : ℝ) * (u.getD 2 0 : ℝ) - (c.getD 1 0 : ℝ) * (u.getD 1 0 : ℝ) -
        (c.getD 2 0 : ℝ) * (u.getD 0 0 : ℝ)) * r ^ 3 +
      ((u.getD 4 0 : ℝ) - (c.getD 0 0 : ℝ) * (u.getD 3 0 : ℝ) - (c.getD 1 0 : ℝ) * (u.getD 2 0 : ℝ) -
        (c.getD 2 0 : ℝ) * (u.getD 1 0 : ℝ) - (c.getD 3 0 : ℝ) * (u.getD 0 0 : ℝ)) * r ^ 2 +
      ((u.getD 5 0 : ℝ) - (c.getD 0 0 : ℝ) * (u.getD 4 0 : ℝ) - (c.getD 1 0 : ℝ) * (u.getD 3 0 : ℝ) -
        (c.getD 2 0 : ℝ) * (u.getD 2 0 : ℝ) - (c.getD 3 0 : ℝ) * (u.getD 1 0 : ℝ) -
        (c.getD 4 0 : ℝ) * (u.getD 0 0 : ℝ)) * r := by
    change (numZ c u : ℝ) = _
    unfold numZ
    push_cast
    rw [hrad_cast]
    ring
  have hden_ne : (denZ c : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (denZ c : ℝ) := by exact_mod_cast hden_pos
    linarith
  have hmul : (denZ c : ℝ) * S = (d.2.1 : ℝ) := by
    have hmul_r6 : r ^ 6 * (S - ((u.getD 0 0 : ℝ) + (u.getD 1 0 : ℝ) / r +
        (u.getD 2 0 : ℝ) / r ^ 2 + (u.getD 3 0 : ℝ) / r ^ 3 +
        (u.getD 4 0 : ℝ) / r ^ 4 + (u.getD 5 0 : ℝ) / r ^ 5)) =
      r ^ 6 * (((c.getD 0 0 : ℝ) / r) * (S - ((u.getD 0 0 : ℝ) + (u.getD 1 0 : ℝ) / r +
        (u.getD 2 0 : ℝ) / r ^ 2 + (u.getD 3 0 : ℝ) / r ^ 3 + (u.getD 4 0 : ℝ) / r ^ 4)) +
        ((c.getD 1 0 : ℝ) / r ^ 2) * (S - ((u.getD 0 0 : ℝ) + (u.getD 1 0 : ℝ) / r +
          (u.getD 2 0 : ℝ) / r ^ 2 + (u.getD 3 0 : ℝ) / r ^ 3)) +
        ((c.getD 2 0 : ℝ) / r ^ 3) * (S - ((u.getD 0 0 : ℝ) + (u.getD 1 0 : ℝ) / r +
          (u.getD 2 0 : ℝ) / r ^ 2)) +
        ((c.getD 3 0 : ℝ) / r ^ 4) * (S - ((u.getD 0 0 : ℝ) + (u.getD 1 0 : ℝ) / r)) +
        ((c.getD 4 0 : ℝ) / r ^ 5) * (S - (u.getD 0 0 : ℝ)) +
        ((c.getD 5 0 : ℝ) / r ^ 6) * S) := congrArg (r ^ 6 * ·) htsum_eq
    rw [hden_real, hnum_real]
    field_simp [hr_ne] at hmul_r6
    linarith
  have hS_eq : S = (d.2.1 : ℝ) / ((d.2.2 : ℝ) + 1) := by
    rw [hden_cast]
    exact eq_div_of_mul_eq hden_ne (by linarith)
  rwa [hS_eq] at hS

end PositivityOrder6R2H1

theorem OMA.solution : OMA.R_positivity_order_6_R2.H1 :=
  ⟨PositivityOrder6R2H1.discountD, PositivityOrder6R2H1.computable_discountD,
    PositivityOrder6R2H1.spec_discountD⟩
