import OMAStatements.S_arxiv_2111_10976_c2
import Mathlib

open OMA.S_arxiv_2111_10976_c2 MvPolynomial

namespace CubicLines

variable {F : Type} [Field F]

lemma indep {p q : Fin 5 → F} (hd : ∀ i, p i * q i = 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    LinearIndependent F ![p, q] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
  have hi' : p i ≠ 0 := hi
  have hj' : q j ≠ 0 := hj
  have h1 := congrFun h i
  have h2 := congrFun h j
  have qi : q i = 0 := (mul_eq_zero.1 (hd i)).resolve_left hi'
  have pj : p j = 0 := (mul_eq_zero.1 (hd j)).resolve_right hj'
  simp [qi, hi'] at h1
  simp [pj, hj'] at h2
  exact ⟨h1, h2⟩

lemma line_of_points (a p q : Fin 5 → F) (hd : ∀ i, p i * q i = 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (h1 : ∑ i, a i * p i ^ 3 = 0) (h2 : ∑ i, a i * q i ^ 3 = 0) : ContainsLine (diagonal a) := by
  refine ⟨p, q, indep hd hp hq, ?_⟩
  have key : ∀ i, C (a i) * (C (p i) * X 0 + C (q i) * X 1) ^ 3
      = (C (a i * p i ^ 3) * X 0 ^ 3 + C (a i * q i ^ 3) * X 1 ^ 3 : MvPolynomial (Fin 2) F) := by
    intro i
    rcases mul_eq_zero.1 (hd i) with h | h <;> simp [h] <;> ring
  simp only [diagonal, map_sum, map_mul, map_pow, bind₁_X_right, bind₁_C_right, key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1' := congrArg (C : F → MvPolynomial (Fin 2) F) h1
  have h2' := congrArg (C : F → MvPolynomial (Fin 2) F) h2
  simp only [map_sum, map_mul, map_pow, map_zero] at h1' h2' ⊢
  rw [h1', h2']
  simp

lemma smooth_ne (a : Fin 5 → F) (h : IsSmooth (diagonal a)) (i : Fin 5) : a i ≠ 0 := by
  intro hi
  have := h (Pi.single i 1) (by
      simp only [diagonal, map_sum, map_mul, map_pow, aeval_X, aeval_C]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]) (by
      intro k
      simp only [diagonal, map_sum, map_mul, aeval_C, pderiv_C_mul,
        Derivation.leibniz_pow, pderiv_X]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj])
  have h1 := congrFun this i
  simp at h1

lemma line_of_perm (a : Fin 5 → F) (σ : Equiv.Perm (Fin 5)) (x y z w v : F)
    (hx : x ≠ 0) (hz : z ≠ 0) (h1 : a (σ 0) * x ^ 3 + a (σ 1) * y ^ 3 = 0)
    (h2 : a (σ 2) * z ^ 3 + a (σ 3) * w ^ 3 + a (σ 4) * v ^ 3 = 0) :
    ContainsLine (diagonal a) := by
  refine line_of_points a (fun i => ![x, y, 0, 0, 0] (σ.symm i))
    (fun i => ![0, 0, z, w, v] (σ.symm i)) ?_ ?_ ?_ ?_ ?_
  · intro i
    generalize σ.symm i = j
    fin_cases j <;> simp
  · intro h
    have := congrFun h (σ 0)
    simp at this
    exact hx this
  · intro h
    have := congrFun h (σ 2)
    simp at this
    exact hz this
  · rw [← Equiv.sum_comp σ]
    simp [Fin.sum_univ_five]
    exact h1
  · rw [← Equiv.sum_comp σ]
    simp [Fin.sum_univ_five]
    exact h2

lemma cubeclass : ∀ a : ZMod 7, a ≠ 0 → ∃ (u : Fin 3) (c : ZMod 7), c ≠ 0 ∧
    a * c ^ 3 = (u.val : ZMod 7) + 1 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
lemma pigeon : ∀ u0 u1 u2 u3 u4 : Fin 3, ∃ i j k l m : Fin 5,
    (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) ∧
    ![u0, u1, u2, u3, u4] i = ![u0, u1, u2, u3, u4] j ∧
    (![u0, u1, u2, u3, u4] k = ![u0, u1, u2, u3, u4] l ∨
      (![u0, u1, u2, u3, u4] k = 0 ∧ ![u0, u1, u2, u3, u4] l = 1 ∧
        ![u0, u1, u2, u3, u4] m = 2)) := by
  decide +kernel

lemma cubeclass' (h7 : Nat.card F = 7) (a : F) (ha : a ≠ 0) :
    (7 : F) = 0 ∧ ∃ (u : Fin 3) (c : F), c ≠ 0 ∧ a * c ^ 3 = (u.val : F) + 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 7 := by rw [← Nat.card_eq_fintype_card]; exact h7
  let e : ZMod 7 ≃+* F := ZMod.ringEquivOfPrime F (by norm_num) hc
  have h : (7 : ZMod 7) = 0 := by decide
  refine ⟨by have := congrArg e h; rwa [map_zero, map_ofNat] at this, ?_⟩
  obtain ⟨u, c, hc0, hcu⟩ := cubeclass (e.symm a) (by simpa using ha)
  refine ⟨u, e c, by simpa using hc0, ?_⟩
  have := congrArg e hcu
  simpa using this

lemma seven (h7 : Nat.card F = 7) (a : Fin 5 → F) (ha : ∀ i, a i ≠ 0) :
    ContainsLine (diagonal a) := by
  have h70 : (7 : F) = 0 := (cubeclass' h7 (a 0) (ha 0)).1
  choose u c hc hu using fun i => (cubeclass' h7 (a i) (ha i)).2
  obtain ⟨i, j, k, l, m, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hij, hk⟩ :=
    pigeon (u 0) (u 1) (u 2) (u 3) (u 4)
  have hv : ∀ i, ![u 0, u 1, u 2, u 3, u 4] i = u i := by intro i; fin_cases i <;> rfl
  simp only [hv] at hij hk
  have hinj : Function.Injective ![i, j, k, l, m] := by
    intro s t hst
    fin_cases s <;> fin_cases t <;> simp_all
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have s0 : σ 0 = i := rfl
  have s1 : σ 1 = j := rfl
  have s2 : σ 2 = k := rfl
  have s3 : σ 3 = l := rfl
  have s4 : σ 4 = m := rfl
  have e1 : a (σ 0) * (c i) ^ 3 + a (σ 1) * (-c j) ^ 3 = 0 := by
    rw [s0, s1]
    have hi := hu i
    have hj := hu j
    rw [hij] at hi
    linear_combination hi - hj
  rcases hk with hk | ⟨hk, hl, hm⟩
  · refine line_of_perm a σ (c i) (-c j) (c k) (-c l) 0 (hc i) (hc k) e1 ?_
    rw [s2, s3]
    have hi := hu k
    have hj := hu l
    rw [hk] at hi
    linear_combination hi - hj
  · refine line_of_perm a σ (c i) (-c j) (c k) (c l) (3 * c m) (hc i) (hc k) e1 ?_
    rw [s2, s3, s4]
    have hi := hu k
    have hj := hu l
    have hn := hu m
    rw [hk] at hi
    rw [hl] at hj
    rw [hm] at hn
    simp at hi hj hn
    linear_combination hi + hj + 27 * hn + 12 * h70

lemma eight (h8 : Nat.card F = 8) (a : Fin 5 → F) (ha : ∀ i, a i ≠ 0) :
    ContainsLine (diagonal a) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 8 := by rw [← Nat.card_eq_fintype_card]; exact h8
  have hr : ∀ x : F, (x ^ 5) ^ 3 = x := by
    intro x
    have h : x ^ 8 = x := by rw [← hc]; exact FiniteField.pow_card x
    calc (x ^ 5) ^ 3 = x ^ 8 * x ^ 7 := by ring
      _ = x * x ^ 7 := by rw [h]
      _ = x ^ 8 := by ring
      _ = x := h
  refine line_of_perm a (Equiv.refl _) (a 1 ^ 5) (-(a 0) ^ 5) (a 3 ^ 5) (-(a 2) ^ 5) 0
    (pow_ne_zero _ (ha 1)) (pow_ne_zero _ (ha 3)) ?_ ?_
  · have h0 := hr (a 0)
    have h1 := hr (a 1)
    simp only [Equiv.refl_apply]
    linear_combination a 0 * h1 - a 1 * h0
  · have h0 := hr (a 2)
    have h1 := hr (a 3)
    simp only [Equiv.refl_apply]
    linear_combination a 2 * h1 - a 3 * h0

lemma cyclic_line (a : Fin 5 → F) : ContainsLine (cyclic a) := by
  refine ⟨![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], indep ?_ ?_ ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro h; simpa using congrFun h 0
  · intro h; simpa using congrFun h 2
  · have e1 : (1 : Fin 5) + 1 = 2 := rfl
    have e2 : (2 : Fin 5) + 1 = 3 := rfl
    have e3 : (3 : Fin 5) + 1 = 4 := rfl
    have e4 : (4 : Fin 5) + 1 = 0 := rfl
    simp [cyclic, Fin.sum_univ_five, e1, e2, e3, e4]

lemma cyclic_smooth (h9 : Nat.card F = 9) (a : Fin 5 → F) (ha : ∀ i, a i ≠ 0) :
    IsSmooth (cyclic a) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have h3F : (3 : F) = 0 := by
    have h : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
    rw [← Nat.card_eq_fintype_card, h9] at h
    have h' : (3 : F) * 3 = 0 := by
      have : ((9 : ℕ) : F) = 3 * 3 := by norm_num
      rw [← this]; exact h
    exact mul_self_eq_zero.1 h'
  have h3 : (3 : AlgebraicClosure F) = 0 := by
    have := congrArg (algebraMap F (AlgebraicClosure F)) h3F
    rwa [map_zero, map_ofNat] at this
  intro x hx hd
  have e1 : (1 : Fin 5) + 1 = 2 := rfl
  have e2 : (2 : Fin 5) + 1 = 3 := rfl
  have e3 : (3 : Fin 5) + 1 = 4 := rfl
  have e4 : (4 : Fin 5) + 1 = 0 := rfl
  have hb0 : ∀ i, algebraMap F (AlgebraicClosure F) (a i) ≠ 0 := fun i => by simpa using ha i
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  have d4 := hd 4
  simp [cyclic, Fin.sum_univ_five, e1, e2, e3, e4, pderiv_X, Derivation.leibniz_pow] at hx d0 d1 d2 d3 d4
  have hm : ∀ m0 m1 m2 m3 m4 : AlgebraicClosure F, m0 + m1 + m2 + m3 + m4 = 0 →
      2 * m0 + m4 = 0 → 2 * m1 + m0 = 0 → 2 * m2 + m1 = 0 → 2 * m3 + m2 = 0 →
      2 * m4 + m3 = 0 → m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0 := by
    intro m0 m1 m2 m3 m4 h h0 h1 h2 h3' h4
    have k0 : m4 = m0 := by linear_combination h0 - m0 * h3
    have k1 : m0 = m1 := by linear_combination h1 - m1 * h3
    have k2 : m1 = m2 := by linear_combination h2 - m2 * h3
    have k3 : m2 = m3 := by linear_combination h3' - m3 * h3
    have z : m0 = 0 := by
      have e1' : m1 = m0 := k1.symm
      have e2' : m2 = m0 := by rw [← k2, e1']
      have e3' : m3 = m0 := by rw [← k3, e2']
      rw [e1', e2', e3', k0] at h
      linear_combination 2 * m0 * h3 - h
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · rw [← k1, z]
    · rw [← k2, ← k1, z]
    · rw [← k3, ← k2, ← k1, z]
    · rw [k0, z]
  obtain ⟨m0, m1, m2, m3, m4⟩ := hm _ _ _ _ _ hx (by linear_combination x 0 * d0)
    (by linear_combination x 1 * d1) (by linear_combination x 2 * d2)
    (by linear_combination x 3 * d3) (by linear_combination x 4 * d4)
  have fin : ∀ (c c' u v w : AlgebraicClosure F), c ≠ 0 → c' ≠ 0 → c * u ^ 2 * v = 0 →
      v * (c * (2 * u)) + c' * w ^ 2 = 0 → w = 0 := by
    intro c c' u v w hc hc' h h'
    have huv : u = 0 ∨ v = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · left
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h hc
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      · exact Or.inr h
    have hw : c' * w ^ 2 = 0 := by
      rcases huv with h | h <;> simpa [h] using h'
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 hw).resolve_left hc')
  have z4 := fin _ _ _ _ _ (hb0 0) (hb0 4) m0 d0
  have z0 := fin _ _ _ _ (x 0) (hb0 1) (hb0 0) m1 (by linear_combination d1)
  have z1 := fin _ _ _ _ (x 1) (hb0 2) (hb0 1) m2 (by linear_combination d2)
  have z2 := fin _ _ _ _ (x 2) (hb0 3) (hb0 2) m3 (by linear_combination d3)
  have z3 := fin _ _ _ _ (x 3) (hb0 4) (hb0 3) m4 (by linear_combination d4)
  funext i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4

end CubicLines

open CubicLines in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10976_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ h7 a h
    exact seven h7 a (smooth_ne a h)
  · intro F _ h8 a h
    exact eight h8 a (smooth_ne a h)
  · intro F _ h9 a ha
    exact ⟨cyclic_smooth h9 a ha, cyclic_line a⟩
