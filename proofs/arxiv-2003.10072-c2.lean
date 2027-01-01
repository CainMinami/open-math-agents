import OMAStatements.S_arxiv_2003_10072_c2
import Mathlib

namespace PRFx
open Polynomial OMA.S_arxiv_2003_10072_c2

variable {K : Type} [Field K]

open Classical in
/-- `y ↦ a + 1 / y` on the projective line. -/
noncomputable def mob (a : K) : Option K → Option K
  | none => some a
  | some y => if y = 0 then none else some (a + y⁻¹)

theorem mob_bij (a : K) : Function.Bijective (mob a) := by
  constructor
  · rintro (_ | x) (_ | y) h
    · rfl
    · by_cases hy : y = 0 <;> simp [mob, hy] at h
    · by_cases hx : x = 0 <;> simp [mob, hx] at h
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [mob, hx, hy] at h ⊢
      exact h
  · rintro (_ | y)
    · exact ⟨some 0, by simp [mob]⟩
    · by_cases h : y = a
      · exact ⟨none, by simp [mob, h]⟩
      · refine ⟨some (y - a)⁻¹, ?_⟩
        have : y - a ≠ 0 := sub_ne_zero.2 h
        simp [mob, this]

theorem finPRF [Finite K] (v u : ℕ) : Finite {p : K[X] × K[X] // IsPRF v u p} := by
  refine Finite.of_injective (β := (Fin (v + 1) → K) × (Fin (u + 1) → K))
    (fun p => (fun i => p.1.1.coeff i, fun i => p.1.2.coeff i)) ?_
  rintro ⟨⟨V, U⟩, hV⟩ ⟨⟨V', U'⟩, hV'⟩ h
  simp only [Prod.mk.injEq] at h
  have e1 : V = V' := by
    ext i
    by_cases hi : i < v + 1
    · exact congrFun h.1 ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hV.2.1; simp only at this; omega),
        coeff_eq_zero_of_natDegree_lt (by have := hV'.2.1; simp only at this; omega)]
  have e2 : U = U' := by
    ext i
    by_cases hi : i < u + 1
    · exact congrFun h.2 ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hV.2.2.2.1; simp only at this; omega),
        coeff_eq_zero_of_natDegree_lt (by have := hV'.2.2.2.1; simp only at this; omega)]
  simp [e1, e2]

theorem pm0 {V U : K[X]} {x : K} (h : U.eval x = 0) : projMap V U (some x) = none := by
  simp [projMap, h]

theorem pm1 {V U : K[X]} {x : K} (h : U.eval x ≠ 0) :
    projMap V U (some x) = some (V.eval x / U.eval x) := by
  simp [projMap, h]

/-- `a + U / V`, normalised. -/
noncomputable def fwd (a : K) (p : K[X] × K[X]) : K[X] × K[X] :=
  (C p.1.leadingCoeff⁻¹ * (C a * p.1 + p.2), C p.1.leadingCoeff⁻¹ * p.1)

section
variable {a : K} (ha : a ≠ 0) {V U : K[X]} (hV : V ≠ 0) (hlt : U.natDegree < V.natDegree)
include ha hV hlt

theorem natDeg1 : (C V.leadingCoeff⁻¹ * (C a * V + U)).natDegree = V.natDegree := by
  have hl : V.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hV)
  rw [natDegree_C_mul hl, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha]
  rwa [natDegree_C_mul ha]

omit ha hlt in
theorem natDeg2 : (C V.leadingCoeff⁻¹ * V).natDegree = V.natDegree :=
  natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hV))

omit ha in
theorem coeffn : (C V.leadingCoeff⁻¹ * (C a * V + U)).coeff V.natDegree = a := by
  have hl : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hV
  rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hlt, add_zero,
    coeff_natDegree]
  field_simp

theorem projMap_fwd (hc : IsCoprime V U) :
    projMap (fwd a (V, U)).1 (fwd a (V, U)).2 = mob a ∘ projMap V U := by
  have hl : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hV
  funext x
  rcases x with _ | x
  · simp only [fwd, projMap, Function.comp_apply, natDeg1 ha hV hlt, natDeg2 hV, lt_irrefl, if_false,
      coeffn hV hlt, if_pos hlt, mob]
  · have hli := inv_ne_zero hl
    have e1 : eval x (fwd a (V, U)).2 = V.leadingCoeff⁻¹ * eval x V := by simp [fwd]
    have e2 : eval x (fwd a (V, U)).1 = V.leadingCoeff⁻¹ * (a * eval x V + eval x U) := by simp [fwd]
    rw [Function.comp_apply]
    by_cases h1 : V.eval x = 0
    · have h2 : U.eval x ≠ 0 := by
        intro h2
        obtain ⟨r, s, hrs⟩ := hc
        have := congrArg (eval x) hrs
        simp [h1, h2] at this
      rw [pm0 (by rw [e1, h1, mul_zero]), pm1 h2]
      simp [h1, mob]
    · rw [pm1 (by rw [e1]; exact mul_ne_zero hli h1), e1, e2]
      by_cases h2 : U.eval x = 0
      · rw [pm0 h2, h2]
        show some _ = some a
        congr 1; field_simp; ring
      · rw [pm1 h2]
        simp only [mob, div_eq_zero_iff, h1, h2, or_self, if_false]
        congr 1; field_simp

theorem coprime_fwd : IsCoprime (fwd a (V, U)).1 (fwd a (V, U)).2 ↔ IsCoprime V U := by
  have hl : IsUnit (C V.leadingCoeff⁻¹) :=
    isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hV)))
  simp only [fwd]
  rw [isCoprime_mul_unit_left hl, isCoprime_comm, mul_comm, add_comm,
    IsCoprime.add_mul_left_right_iff]

theorem prf_fwd {n : ℕ} (hn : V.natDegree = n) (hU : U.Monic) :
    IsPRF n n (fwd a (V, U)) ↔ IsPRF n U.natDegree (V, U) := by
  have hl : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hV
  have hm : (C V.leadingCoeff⁻¹ * V).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]
  have h0 : C V.leadingCoeff⁻¹ * (C a * V + U) ≠ 0 := by
    intro h
    have := coeffn (a := a) hV hlt
    rw [h] at this; exact ha (by simpa using this.symm)
  constructor
  · rintro ⟨-, -, -, -, hc, hb⟩
    have hc' := (coprime_fwd ha hV hlt).1 hc
    rw [projMap_fwd ha hV hlt hc'] at hb
    exact ⟨hV, hn, hU, rfl, hc', ((mob_bij a).of_comp_iff' _).1 hb⟩
  · rintro ⟨-, -, -, -, hc, hb⟩
    refine ⟨h0, (natDeg1 ha hV hlt).trans hn, hm, (natDeg2 hV).trans hn,
      (coprime_fwd ha hV hlt).2 hc, ?_⟩
    rw [projMap_fwd ha hV hlt hc]
    exact (mob_bij a).comp hb

end

theorem count [Finite K] (n : ℕ) (hn : 1 ≤ n) :
    N K n n = (Nat.card K - 1) * ∑ u ∈ Finset.range n, N K n u := by
  haveI := fun u => finPRF (K := K) n u
  rw [Finset.sum_range, ← Nat.card_units]
  unfold N
  rw [← Nat.card_sigma, ← Nat.card_prod]
  symm
  have hmem : ∀ (b : Kˣ × (Σ u : Fin n, {p : K[X] × K[X] // IsPRF n u p})),
      IsPRF n n (fwd (b.1 : K) b.2.2.1) := by
    rintro ⟨a, u, ⟨⟨V, U⟩, h⟩⟩
    have h' := h
    obtain ⟨h1, h2, h3, h4, -, -⟩ := h'
    simp only at h1 h2 h3 h4
    have hu := u.2
    refine (prf_fwd a.ne_zero h1 (by omega) h2 h3).2 ?_
    rw [h4]; exact h
  refine Nat.card_congr (Equiv.ofBijective
    (fun b => (⟨_, hmem b⟩ : {p : K[X] × K[X] // IsPRF n n p})) ⟨?_, ?_⟩)
  · rintro ⟨a, u, ⟨⟨V, U⟩, h⟩⟩ ⟨a', u', ⟨⟨V', U'⟩, h'⟩⟩ heq
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1; have h4 := h.2.2.2.1
    have h1' := h'.1; have h2' := h'.2.1; have h3' := h'.2.2.1; have h4' := h'.2.2.2.1
    simp only at h1 h2 h3 h4 h1' h2' h3' h4'
    have hu := u.2
    have hu' := u'.2
    have e0 := congrArg Subtype.val heq
    simp only [fwd, Prod.mk.injEq] at e0
    obtain ⟨e1, e2⟩ := e0
    have ea : (a : K) = a' := by
      have c1 := coeffn (a := (a : K)) (U := U) h1 (by omega)
      have c2 := coeffn (a := (a' : K)) (U := U') h1' (by omega)
      rw [← c1, ← c2, e1, h2, h2']
    have e3 : C V.leadingCoeff⁻¹ * U = C V'.leadingCoeff⁻¹ * U' := by
      have l : C V.leadingCoeff⁻¹ * U =
          C V.leadingCoeff⁻¹ * (C (a : K) * V + U) - C (a : K) * (C V.leadingCoeff⁻¹ * V) := by ring
      have r : C V'.leadingCoeff⁻¹ * U' =
          C V'.leadingCoeff⁻¹ * (C (a' : K) * V' + U') - C (a' : K) * (C V'.leadingCoeff⁻¹ * V') := by ring
      rw [l, r, e1, e2, ea]
    have e4 : V.leadingCoeff⁻¹ = V'.leadingCoeff⁻¹ := by
      have := congrArg leadingCoeff e3
      simpa [leadingCoeff_mul, h3.leadingCoeff, h3'.leadingCoeff] using this
    have hne : C V'.leadingCoeff⁻¹ ≠ 0 := C_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 h1'))
    rw [e4] at e2 e3
    have eV : V = V' := mul_left_cancel₀ hne e2
    have eU : U = U' := mul_left_cancel₀ hne e3
    subst eV; subst eU
    have eu : u = u' := Fin.ext (h4.symm.trans h4')
    subst eu
    rw [Units.ext ea]
  · rintro ⟨⟨V', U'⟩, h⟩
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1; have h4 := h.2.2.2.1; have h5 := h.2.2.2.2.1
    simp only at h1 h2 h3 h4 h5
    set a := V'.leadingCoeff with ha
    have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 h1
    set W := V' - C a * U' with hW
    have hW0 : W ≠ 0 := by
      intro h0
      rw [hW, sub_eq_zero] at h0
      rw [h0] at h5
      have : IsUnit U' := h5.isUnit_of_dvd' (Dvd.intro_left _ rfl) dvd_rfl
      have := natDegree_eq_zero_of_isUnit this
      omega
    have hWd : W.natDegree < n := by
      have hd : (C a * U').natDegree = n := by rw [natDegree_C_mul ha0, h4]
      have : W.degree < V'.degree := by
        refine degree_sub_lt ?_ h1 ?_
        · rw [degree_eq_natDegree h1, degree_eq_natDegree (mul_ne_zero (C_ne_zero.2 ha0) h3.ne_zero), h2, hd]
        · rw [leadingCoeff_mul, leadingCoeff_C, h3.leadingCoeff, mul_one]
      have := natDegree_lt_natDegree hW0 this
      omega
    set w := W.leadingCoeff with hw
    have hw0 : w ≠ 0 := leadingCoeff_ne_zero.2 hW0
    have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw0
    let U := C w⁻¹ * W
    let V := C w⁻¹ * U'
    have hV : V ≠ 0 := mul_ne_zero (C_ne_zero.2 hwi) h3.ne_zero
    have hVd : V.natDegree = n := by rw [natDegree_C_mul hwi, h4]
    have hUd : U.natDegree = W.natDegree := natDegree_C_mul hwi
    have hUm : U.Monic := by
      show (C w⁻¹ * W).leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C, ← hw, inv_mul_cancel₀ hw0]
    have hVl : V.leadingCoeff⁻¹ = w := by
      show (C w⁻¹ * U').leadingCoeff⁻¹ = w
      rw [leadingCoeff_mul, leadingCoeff_C, h3.leadingCoeff, mul_one, inv_inv]
    have hCC : C w * C w⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hw0, C_1]
    have hf : fwd a (V, U) = (V', U') := by
      simp only [fwd, hVl]
      refine Prod.ext ?_ ?_
      · show C w * (C a * (C w⁻¹ * U') + C w⁻¹ * W) = V'
        rw [hW]; linear_combination V' * hCC
      · show C w * (C w⁻¹ * U') = U'
        rw [← mul_assoc, hCC, one_mul]
    have hp : IsPRF n U.natDegree (V, U) :=
      (prf_fwd ha0 hV (by omega) hVd hUm).1 (by rw [hf]; exact h)
    exact ⟨⟨Units.mk0 a ha0, ⟨⟨U.natDegree, by omega⟩, ⟨(V, U), hp⟩⟩⟩, Subtype.ext hf⟩

theorem poly_prf {V : K[X]} {n : ℕ} (hn : 1 ≤ n) (hV : V.natDegree = n)
    (hb : Function.Bijective (fun x => V.eval x)) : IsPRF n 0 (V, 1) := by
  refine ⟨by rintro h; simp only at h; rw [h] at hV; simp at hV; omega, hV, monic_one, natDegree_one, isCoprime_one_right, ?_⟩
  have : projMap V 1 = Option.map (fun x => V.eval x) := by
    funext x
    rcases x with _ | x
    · simp [projMap, hV]; omega
    · simp [projMap]
  rw [this]
  exact ⟨Option.map_injective hb.1, fun y => by
    rcases y with _ | y
    · exact ⟨none, rfl⟩
    · obtain ⟨x, rfl⟩ := hb.2 y
      exact ⟨some x, rfl⟩⟩

theorem contra [Finite K] (V : K[X]) (hV : V.natDegree = 4)
    (hb : Function.Bijective (fun x => V.eval x)) : ¬ (Conj18 K ∧ Conj20 K) := by
  rintro ⟨h1, h2⟩
  unfold Conj18 at h1
  unfold Conj20 at h2
  have h3 := count (K := K) 4 (by norm_num)
  have h4 : 0 < N K 4 0 := by
    haveI := finPRF (K := K) 4 0
    haveI : Nonempty {p : K[X] × K[X] // IsPRF 4 0 p} := ⟨⟨_, poly_prf (by norm_num) hV hb⟩⟩
    exact Nat.card_pos
  have hq : 1 < Nat.card K := Finite.one_lt_card
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h3
  have h5 : 3 * N K 4 4 = (Nat.card K - 1) * (3 * N K 4 3) := by rw [h1, h2]; ring
  rw [h3] at h5
  have h6 : 0 < Nat.card K - 1 := by omega
  have h7 : 3 * (N K 4 0 + N K 4 1 + N K 4 2 + N K 4 3) = 3 * N K 4 3 :=
    Nat.eq_of_mul_eq_mul_left h6 (by rw [← h5]; ring)
  omega

theorem even_case [Finite K] (h : 2 ∣ Nat.card K) : ¬ (Conj18 K ∧ Conj20 K) := by
  haveI := Fintype.ofFinite K
  obtain ⟨p, m, hp, hpm⟩ := FiniteField.card' K
  rw [Nat.card_eq_fintype_card, hpm.2] at h
  have h2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpm.1).1 (Nat.prime_two.dvd_of_dvd_pow h)).symm
  subst h2
  refine contra (X ^ 4) (natDegree_X_pow 4) (Finite.injective_iff_bijective.1 fun x y hxy => ?_)
  simp only [eval_pow, eval_X] at hxy
  have h0 : (2 : K) = 0 := CharTwo.two_eq_zero
  have : (x - y) ^ 4 = 0 := by
    linear_combination hxy + (-2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 - 2 * x * y ^ 3 + y ^ 4) * h0
  exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)

theorem seven [Finite K] (h : Nat.card K = 7) : ¬ (Conj18 K ∧ Conj20 K) := by
  have := Fintype.ofFinite K
  let e : ZMod 7 ≃+* K := ZMod.ringEquivOfPrime K (by norm_num) (by rw [← Nat.card_eq_fintype_card, h])
  refine contra (X ^ 4 + C 3 * X) (by compute_degree!) (Finite.injective_iff_bijective.1 ?_)
  intro x y hxy
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hxy
  have h2 := congrArg e.symm hxy
  simp only [map_add, map_mul, map_pow, map_ofNat] at h2
  have h3 : Function.Injective fun x : ZMod 7 => x ^ 4 + 3 * x := by decide
  exact e.symm.injective (h3 h2)

end PRFx

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10072_c2.main :=
  ⟨fun _ _ _ n hn => PRFx.count n hn, fun _ _ _ h => PRFx.even_case h, fun _ _ _ h => PRFx.seven h⟩
