import OMAStatements.S_mo_469941_c2

/-!
We use the Jacobi sum of a character of order three. On a three-element
orbit of x ↦ 1/(1-x), the three summands agree, and their common value
is the character of the product of X²-X+1 over that orbit. This keeps
track of the coefficient of ω divided by three, modulo three.
-/

namespace CubicCriterion
open Finset

variable {F : Type} [Field F] [Fintype F]

private lemma cube_iff (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {a : F} (ha : a ≠ 0) : (∃ x : F, x ^ 3 = a) ↔ χ a = 1 := by
  have hpow : χ ^ 3 = 1 := ho ▸ pow_orderOf_eq_one χ
  have hc (x : F) (hx : x ≠ 0) : χ x ^ 3 = 1 := by
    rw [← χ.pow_apply' (by decide : 3 ≠ 0), hpow, MulChar.one_apply hx.isUnit]
  constructor
  · rintro ⟨x, rfl⟩
    rw [map_pow, hc x (by aesop)]
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
    have hgen (b : Fˣ) : ∃ n : ℕ, (g : F) ^ n = b := by
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg b)
      exact ⟨n, by simp⟩
    have hne : χ g ≠ 1 := by
      intro he
      have ht : χ = 1 := by
        apply MulChar.ext
        intro b
        obtain ⟨m, hm⟩ := hgen b
        rw [MulChar.one_apply_coe, ← hm, map_pow, he, one_pow]
      simp [ht] at ho
    have hord : orderOf (χ g) = 3 := orderOf_eq_prime (hc _ g.ne_zero) hne
    obtain ⟨n, hn⟩ := hgen (Units.mk0 a ha)
    change (g : F) ^ n = a at hn
    have hd : 3 ∣ n := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one, ← map_pow, hn, h]
    obtain ⟨k, rfl⟩ := hd
    exact ⟨(g : F) ^ k, by rw [← pow_mul, mul_comm, hn]⟩

variable [DecidableEq F]

/-- Replace zeros by 1 to take products over the nonzero values only. -/
private def nz (x : F) := if x = 0 then (1 : F) else x
private def q (x : F) := x ^ 2 - x + 1

private lemma prod_linear (a : F) :
    (∏ x : F, nz (x - a)) = ∏ x : F, nz x :=
  Fintype.prod_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

private lemma prod_square : (∏ x : F, nz x) * (∏ x : F, nz x) = 1 := by
  have hi : (∏ x : F, nz x⁻¹) = ∏ x : F, nz x :=
    Fintype.prod_equiv (Equiv.inv F) _ _ (fun _ => rfl)
  conv_lhs => rhs; rw [← hi]
  rw [← prod_mul_distrib]
  exact prod_eq_one fun x _ => by by_cases h : x = 0 <;> simp [nz, h]

/-- The product of the nonzero values of X²-X+1 is 1/3. Splitting into
linear factors introduces the two extra factors r-s and s-r. -/
private lemma prod_quad (hd : 3 ∣ Fintype.card F - 1) (h3 : (3 : F) ≠ 0) :
    (∏ x : F, nz (q x)) * 3 = 1 := by
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3
    (by rw [Fintype.card_units]; exact hd)
  obtain ⟨hu3, hu1⟩ := orderOf_eq_prime_iff.mp hu
  have hu' : (u : F) ^ 3 = 1 := by
    simpa using congrArg (fun v : Fˣ => (v : F)) hu3
  have hu'' : (u : F) ≠ 1 := fun h => hu1 (Units.ext h)
  let r := -(u : F)
  let s := 1 - r
  have hr : q r = 0 := by
    apply (mul_eq_zero.mp (show ((u : F) - 1) * q r = 0 by
      unfold q r
      linear_combination hu')).resolve_left (sub_ne_zero.mpr hu'')
  have hfac (x : F) : q x = (x - r) * (x - s) := by
    unfold s
    unfold q at *
    linear_combination hr
  have hrs : (r - s) * (s - r) = 3 := by
    unfold s
    unfold q at hr
    linear_combination -4 * hr
  have hne : r ≠ s := by
    intro e
    rw [e, sub_self, zero_mul] at hrs
    exact h3 hrs.symm
  have aux (x : F) : nz (x - r) * nz (x - s) =
      nz (q x) * (if x = r then r - s else 1) * (if x = s then s - r else 1) := by
    rw [hfac]
    by_cases h : x = r
    · subst x
      simp [nz, hne, sub_ne_zero.mpr hne]
    by_cases k : x = s
    · subst x
      simp [nz, h, sub_ne_zero.mpr h]
    simp [nz, h, k, sub_ne_zero.mpr h, sub_ne_zero.mpr k,
      mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr k)]
  calc
    _ = (∏ x : F, nz (x - r)) * (∏ x : F, nz (x - s)) := by
      rw [← prod_mul_distrib]
      simp_rw [aux]
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_assoc, hrs]
    _ = 1 := by rw [prod_linear, prod_linear, prod_square]

private def T (x : F) := (1 - x)⁻¹
private def d (x : F) := x * (1 - x)

section
omit [Fintype F] [DecidableEq F]

private lemma tmem {x : F} (h : x ≠ 0 ∧ x ≠ 1) : T x ≠ 0 ∧ T x ≠ 1 := by
  simp [T, sub_ne_zero.mpr (Ne.symm h.2), h.1]

private lemma t2 {x : F} (h : x ≠ 0 ∧ x ≠ 1) :
    T (T x) = (x - 1) / x := by
  have h1 := sub_ne_zero.mpr (Ne.symm h.2)
  have h0 := h.1
  have h2 := sub_ne_zero.mpr h.2
  unfold T
  rw [inv_eq_iff_eq_inv, inv_div]
  field_simp
  ring

private lemma t3 {x : F} (h : x ≠ 0 ∧ x ≠ 1) : T (T (T x)) = x := by
  rw [t2 h]
  have h0 := h.1
  unfold T
  rw [inv_eq_iff_eq_inv]
  field_simp
  ring

end

omit [DecidableEq F] in
private lemma d_const (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {x : F} (h : x ≠ 0 ∧ x ≠ 1) : χ (d (T x)) = χ (d x) := by
  have h1 := sub_ne_zero.mpr (Ne.symm h.2)
  have he : d (T x) = d x * (-(1 - x)⁻¹) ^ 3 := by
    unfold T d
    field_simp
    ring
  rw [he, map_mul, (cube_iff χ ho (pow_ne_zero 3 (neg_ne_zero.mpr (inv_ne_zero h1)))).mp
    ⟨_, rfl⟩, mul_one]

private lemma q_prod (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {x : F} (h : x ≠ 0 ∧ x ≠ 1) (hq : q x ≠ 0) :
    χ (nz (q x) * (nz (q (T x)) * nz (q (T (T x))))) = χ (d x) := by
  have h1 := sub_ne_zero.mpr (Ne.symm h.2)
  have h0 := h.1
  have hd : d x ≠ 0 := mul_ne_zero h0 h1
  have he : q x * (q (T x) * q (T (T x))) = d x * (q x / d x) ^ 3 := by
    rw [t2 h]
    unfold T q d
    field_simp
    ring
  have hn := mul_ne_zero hd (pow_ne_zero 3 (div_ne_zero hq hd))
  rw [← he] at hn
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2
  simp only [nz, if_neg hq, if_neg hy, if_neg hz, he, map_mul,
    (cube_iff χ ho (pow_ne_zero 3 (div_ne_zero hq hd))).mp ⟨_, rfl⟩, mul_one]

/-- Track the Jacobi sum, its conjugate, and the residue of B through
the character of the product of the nonzero quadratic values. -/
private def OrbitFormula (χ : MulChar F ℂ) (w : ℂ) (s : Finset F) : Prop :=
  ∃ A B : ℤ, (∑ x ∈ s, χ (d x)) = A + 3 * (B : ℂ) * w ∧
    (∑ x ∈ s, χ (d x) ^ 2) = A + 3 * (B : ℂ) * w ^ 2 ∧
    χ (∏ x ∈ s, nz (q x)) = w ^ B

omit [Fintype F] in
private lemma formula_add {χ : MulChar F ℂ} {w : ℂ} (hw : IsPrimitiveRoot w 3)
    {s t : Finset F} (ht : t ⊆ s) (h₁ : OrbitFormula χ w (s \ t)) (htp : OrbitFormula χ w t) :
    OrbitFormula χ w s := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h₁
  obtain ⟨c,e,k₁,k₂,k₃⟩ := htp
  refine ⟨a+c,b+e,?_,?_,?_⟩
  · rw [← sum_sdiff ht, h₁, k₁]
    push_cast
    ring
  · rw [← sum_sdiff ht, h₂, k₂]
    push_cast
    ring
  · rw [← prod_sdiff ht, map_mul, h₃, k₃, zpow_add₀ (hw.ne_zero (by decide))]

private lemma formula_three (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) {x : F} (h : x ≠ 0 ∧ x ≠ 1)
    (hq : q x ≠ 0) (hxy : x ≠ T x) (hxz : x ≠ T (T x)) (hyz : T x ≠ T (T x)) :
    OrbitFormula χ w {x, T x, T (T x)} := by
  have hx : x ∉ ({T x, T (T x)} : Finset F) := by simp [hxy,hxz]
  have hy : T x ∉ ({T (T x)} : Finset F) := by simp [hyz]
  have hd : d x ≠ 0 := mul_ne_zero h.1 (sub_ne_zero.mpr (Ne.symm h.2))
  have hpow : χ ^ 3 = 1 := ho ▸ pow_orderOf_eq_one χ
  obtain ⟨k, hk, he⟩ := MulChar.exists_apply_eq_pow hpow hw hd
  have hsum := hw.geom_sum_eq_zero (by decide)
  norm_num [sum_range_succ] at hsum
  unfold OrbitFormula
  simp only [sum_insert hx, sum_insert hy, sum_singleton, prod_insert hx, prod_insert hy,
    prod_singleton, q_prod χ ho h hq, d_const χ ho (tmem h), d_const χ ho h, he]
  interval_cases k
  · exact ⟨3,0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0,1, by norm_num; ring, by norm_num; ring, by norm_num⟩
  · refine ⟨-3,-1,?_,?_,?_⟩
    · push_cast
      linear_combination 3 * hsum
    · push_cast
      linear_combination 3 * w * hw.pow_eq_one + 3 * hsum
    · rw [zpow_neg, zpow_one]
      have hw0 := hw.ne_zero (by decide)
      field_simp
      exact hw.pow_eq_one

private lemma formula_orbit (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) {x : F} (h : x ≠ 0 ∧ x ≠ 1) :
    OrbitFormula χ w {x, T x, T (T x)} := by
  have h1 := sub_ne_zero.mpr (Ne.symm h.2)
  by_cases he : x = T x
  · have hd : d x = 1 := by
      unfold T at he
      unfold d
      field_simp at he
      exact he
    have hq : q x = 0 := by unfold d at hd; unfold q; linear_combination -hd
    rw [show T (T x) = x by rw [← he, ← he], ← he]
    refine ⟨1,0,?_,?_,?_⟩ <;> simp [hd,hq,nz]
  have hq : q x ≠ 0 := by
    intro hh
    apply he
    unfold T
    field_simp
    unfold q at hh
    linear_combination -hh
  apply formula_three χ ho hw h hq he
  · intro e
    exact he ((t3 h).symm.trans (congrArg T e.symm))
  · intro e
    exact he ((t3 h).symm.trans ((congrArg T e).symm.trans e.symm))

private lemma formula_stable (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) (s : Finset F)
    (hs : ∀ x ∈ s, (x ≠ 0 ∧ x ≠ 1) ∧ T x ∈ s) : OrbitFormula χ w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨0,0,by simp,by simp,by simp⟩
    obtain ⟨h,hTx⟩ := hs x hx
    have hTT := (hs _ hTx).2
    let t : Finset F := {x,T x,T (T x)}
    have ht : t ⊆ s := by
      intro a ha
      simp only [t, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have hss : s \ t ⊂ s := by
      exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,hx,by simp [t]⟩
    refine formula_add hw ht (ih _ hss ?_) (formula_orbit χ ho hw h)
    intro a ha
    obtain ⟨ha,hat⟩ := mem_sdiff.mp ha
    obtain ⟨ha',hta⟩ := hs a ha
    refine ⟨ha',mem_sdiff.mpr ⟨hta,?_⟩⟩
    intro he
    apply hat
    rw [← t3 ha']
    simp only [t, mem_insert, mem_singleton] at he ⊢
    rcases he with e | e | e <;> rw [e] <;> simp [t3 h]

private lemma formula_all (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) : OrbitFormula χ w univ := by
  let s : Finset F := (univ.erase 0).erase 1
  have hs (x : F) : x ∈ s ↔ x ≠ 0 ∧ x ≠ 1 := by simp [s, and_comm]
  have hst : ∀ x ∈ s, (x ≠ 0 ∧ x ≠ 1) ∧ T x ∈ s := fun x hx =>
    ⟨(hs x).mp hx, (hs _).mpr (tmem ((hs _).mp hx))⟩
  obtain ⟨a,b,h₁,h₂,h₃⟩ := formula_stable χ ho hw s hst
  have extra (x : F) (hx : x ∉ s) : d x = 0 ∧ nz (q x) = 1 := by
    rw [hs, not_and_or, not_not, not_not] at hx
    rcases hx with rfl | rfl <;> simp [d,nz,q]
  refine ⟨a,b,?_,?_,?_⟩
  · rw [← sum_subset (subset_univ s) (fun x _ hx => by rw [(extra x hx).1, χ.map_zero])]
    exact h₁
  · rw [← sum_subset (subset_univ s) (fun x _ hx => by simp [(extra x hx).1, χ.map_zero])]
    exact h₂
  · rw [← prod_subset (subset_univ s) (fun x _ hx => (extra x hx).2)]
    exact h₃

omit [DecidableEq F] in
/-- The two Jacobi sums are conjugate. Their product gives an integral
representation with second coordinate B. -/
private lemma norm_eq (χ : MulChar F ℂ) (ho : orderOf χ = 3)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) (hc : ringChar ℂ ≠ ringChar F)
    {A B : ℤ} (h₁ : (∑ x : F, χ (d x)) = A + 3 * (B : ℂ) * w)
    (h₂ : (∑ x : F, χ (d x) ^ 2) = A + 3 * (B : ℂ) * w ^ 2) :
    (2 * A - 3 * B) ^ 2 + 27 * B ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have hn : χ ≠ 1 := fun h => by simp [h] at ho
  have hn₂ : χ * χ ≠ 1 := by
    rw [← sq]
    exact pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have hi : χ⁻¹ = χ ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']
    change χ ^ 3 = 1
    exact ho ▸ pow_orderOf_eq_one χ
  have hj := jacobiSum_mul_jacobiSum_inv hc hn hn hn₂
  have hj₁ : jacobiSum χ χ = A + 3 * (B : ℂ) * w := by
    simpa only [jacobiSum, d, map_mul] using h₁
  have hj₂ : jacobiSum χ⁻¹ χ⁻¹ = A + 3 * (B : ℂ) * w ^ 2 := by
    rw [hi]
    simpa only [jacobiSum, d, map_mul, mul_pow, MulChar.pow_apply' _ two_ne_zero] using h₂
  rw [hj₁, hj₂] at hj
  have hsum := hw.geom_sum_eq_zero (by decide)
  norm_num [sum_range_succ] at hsum
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination 4 * hj - 12 * (A : ℂ) * B * hsum - 36 * (B : ℂ)^2 * hw.pow_eq_one

/-- A determinant divisible by p must vanish, since its square is at most
16p²/27. Either sign of the second coordinate is possible. -/
private lemma det_zero {p L M U V : ℤ} (hp : 0 < p)
    (h : L ^ 2 + 27 * M ^ 2 = 4 * p) (k : U ^ 2 + 27 * V ^ 2 = 4 * p)
    (hd : p ∣ L * V - U * M) : L * V - U * M = 0 := by
  have he : (L * U + 27 * M * V) ^ 2 + 27 * (L * V - U * M) ^ 2 = 16 * p ^ 2 := by
    linear_combination (U ^ 2 + 27 * V ^ 2) * h + 4 * p * k
  obtain ⟨n, hn⟩ := hd
  rw [hn, mul_pow] at he
  by_cases h0 : n = 0
  · simpa [h0] using hn
  have h1 : 1 ≤ n ^ 2 := by
    have : 0 < n ^ 2 := sq_pos_of_ne_zero h0
    omega
  nlinarith [sq_nonneg (L * U + 27 * M * V), sq_pos_of_pos hp,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg p)]

private lemma same_square {p : ℕ} (hp : p.Prime) {L M U V : ℤ}
    (h : L ^ 2 + 27 * M ^ 2 = 4 * (p : ℤ)) (k : U ^ 2 + 27 * V ^ 2 = 4 * (p : ℤ)) :
    M ^ 2 = V ^ 2 := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have he : (L * V - U * M) * (L * V + U * M) = (p : ℤ) * (4 * (V ^ 2 - M ^ 2)) := by
    linear_combination V ^ 2 * h - M ^ 2 * k
  have hd : (p : ℤ) ∣ (L * V - U * M) * (L * V + U * M) := ⟨_,he⟩
  have hz : (L * V - U * M) * (L * V + U * M) = 0 := by
    rcases hp'.dvd_or_dvd hd with hd | hd
    · rw [det_zero hpos h k hd, zero_mul]
    · have kn : (-U) ^ 2 + 27 * V ^ 2 = 4 * (p : ℤ) := by simpa using k
      have hn : (p : ℤ) ∣ L * V - -U * M := by simpa using hd
      have e := det_zero hpos h kn hn
      rw [show L * V + U * M = 0 by simpa using e, mul_zero]
  have := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hpos.ne'
  linarith

end CubicCriterion

open CubicCriterion in
theorem OMA.solution : type_of% @OMA.S_mo_469941_c2.main := by
  intro p hp hp3 L M h
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hgt : 3 < p := by have := hp.two_le; omega
    have hn : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hgt
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp hn)
  have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.pos.ne
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨χ, ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd hw
  obtain ⟨A,B,h₁,h₂,h₃⟩ := formula_all χ ho hw
  have hk := norm_eq χ ho hw hc h₁ h₂
  rw [ZMod.card] at hk
  have hsq := same_square hp h hk
  have hm : (3 : ℤ) ∣ M ↔ 3 ∣ B := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e <;> simp [e]
  have hx := congrArg χ (prod_quad hd h3)
  rw [map_mul, h₃, map_one] at hx
  rw [cube_iff χ ho h3, hm, ← show ((3 : ℕ) : ℤ) = 3 by norm_num,
    ← hw.zpow_eq_one_iff_dvd]
  constructor
  · intro e
    rw [e, mul_one] at hx
    exact hx
  · intro e
    rw [e, one_mul] at hx
    exact hx


