import OMAStatements.S_arxiv_2010_09708_c2
import Mathlib

/-!
Proof of arxiv-2010.09708-c2. The value is the one conjectured by Cachazo, He and Yuan and proved by Dolan and Goddard
(https://arxiv.org/abs/1311.5200) through Feynman diagrams; see Cachazo and Early, https://arxiv.org/abs/2010.09708.
The argument here is direct and does not use diagrams. A scattering equation says that consecutive cross ratios agree
(the k = 2 analogue of the cross ratio form that Cachazo and Early derive for k = 3 and k = 4 in their Section 9),
so a solution is the orbit of a Moebius map of finite order, that is the image of the powers of an n-th root of unity
w different from 1 and -1 (the cyclic fixed points of Cachazo and Early); w and its inverse give the same
configuration. At such a point the Hessian is a circulant matrix up to a diagonal congruence, its reduced minors are
products of eigenvalues, and the solution contributes (2 - w - 1/w) (2 + w + 1/w)^(n-2) / n. Summing over all roots of
unity extracts binomial(2n-4,n-2) - binomial(2n-4,n-3), the Catalan number.
-/

open Finset
open OMA.S_arxiv_2010_09708_c2


lemma exists_perm3 {ι : Type*} [Fintype ι] [DecidableEq ι] (t z : Fin 3 → ι) (ht : Function.Injective t)
    (hz : Function.Injective z) : ∃ σ : Equiv.Perm ι, ∀ b, σ (t b) = z b := by
  classical
  let e : {x // x ∈ Set.range t} ≃ {x // x ∈ Set.range z} :=
    (Equiv.ofInjective t ht).symm.trans (Equiv.ofInjective z hz)
  refine ⟨e.extendSubtype, fun b => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (t b) ⟨b, rfl⟩]
  have : (Equiv.ofInjective t ht).symm ⟨t b, ⟨b, rfl⟩⟩ = b := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [e, Equiv.trans_apply, this]
  rfl

lemma minor_lemma {ι : Type*} [Fintype ι] [DecidableEq ι] (C F G : Matrix ι ι ℂ) (l : ι → ℂ)
    (hFG : F * G = 1) (hC : C * F = F * Matrix.diagonal l) (p : ι → Prop) [DecidablePred p]
    (hl : ∀ i, p i → l i = 0) :
    (C.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι)).det =
      (F.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)).det *
      (G.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)).det *
      ∏ i : {i // ¬ p i}, l i := by
  have hGF : G * F = 1 := mul_eq_one_comm.mp hFG
  have hdet : F.det * G.det = 1 := by rw [← Matrix.det_mul, hFG, Matrix.det_one]
  -- first factorisation
  let C' : Matrix ι ι ℂ := Matrix.of fun i j => if p i then (1 : Matrix ι ι ℂ) i j else C i j
  let Q : Matrix ι ι ℂ := Matrix.of fun i j => if p i then F i j else F i j * l j
  have e1 : C' * F = Q := by
    ext i j
    by_cases h : p i
    · simp [C', Q, h, Matrix.mul_apply, Matrix.one_apply]
    · have := congrFun (congrFun hC i) j
      rw [Matrix.mul_diagonal] at this
      simp only [Matrix.mul_apply, C', Q, h, if_false, Matrix.of_apply] at this ⊢
      exact this
  have d1 : C'.det = (C.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι)).det := by
    rw [Matrix.twoBlockTriangular_det' C' p]
    · have h1 : Matrix.toSquareBlockProp C' p = 1 := by
        ext i j
        simp [Matrix.toSquareBlockProp, C', i.2, Matrix.one_apply, Subtype.ext_iff]
      have h2 : Matrix.toSquareBlockProp C' (fun i => ¬ p i) =
          C.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι) := by
        ext i j
        simp [Matrix.toSquareBlockProp, C', i.2]
      rw [h1, h2, Matrix.det_one, one_mul]
    · intro i hi j hj
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [C', hi, Matrix.one_apply, this]
  have d2 : Q.det = (F.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)).det *
      ((∏ i : {i // ¬ p i}, l i) *
        (F.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι)).det) := by
    rw [Matrix.twoBlockTriangular_det Q p]
    · congr 1
      · congr 1
        ext i j
        simp [Matrix.toSquareBlockProp, Q, i.2]
      · rw [← Matrix.det_mul_row]
        congr 1
        ext i j
        simp [Matrix.toSquareBlockProp, Q, i.2, mul_comm]
    · intro i hi j hj
      simp [Q, hi, hl j hj]
  -- second factorisation
  let H : Matrix ι ι ℂ := Matrix.of fun i j => if p j then (1 : Matrix ι ι ℂ) i j else F i j
  let J : Matrix ι ι ℂ := Matrix.of fun i j => if p j then G i j else (1 : Matrix ι ι ℂ) i j
  have e2 : G * H = J := by
    ext i j
    by_cases h : p j
    · simp [H, J, h, Matrix.mul_apply, Matrix.one_apply]
    · have := congrFun (congrFun hGF i) j
      simp only [Matrix.mul_apply, H, J, h, if_false, Matrix.of_apply] at this ⊢
      exact this
  have d3 : H.det = (F.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι)).det := by
    rw [Matrix.twoBlockTriangular_det H p]
    · have h1 : Matrix.toSquareBlockProp H p = 1 := by
        ext i j
        simp [Matrix.toSquareBlockProp, H, j.2, Matrix.one_apply, Subtype.ext_iff]
      have h2 : Matrix.toSquareBlockProp H (fun i => ¬ p i) =
          F.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι) := by
        ext i j
        simp [Matrix.toSquareBlockProp, H, j.2]
      rw [h1, h2, Matrix.det_one, one_mul]
    · intro i hi j hj
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [H, hj, Matrix.one_apply, this]
  have d4 : J.det = (G.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)).det := by
    rw [Matrix.twoBlockTriangular_det' J p]
    · have h1 : Matrix.toSquareBlockProp J (fun i => ¬ p i) = 1 := by
        ext i j
        simp [Matrix.toSquareBlockProp, J, j.2, Matrix.one_apply, Subtype.ext_iff]
      have h2 : Matrix.toSquareBlockProp J p =
          G.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι) := by
        ext i j
        simp [Matrix.toSquareBlockProp, J, j.2]
      rw [h1, h2, Matrix.det_one, mul_one]
    · intro i hi j hj
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [J, hj, Matrix.one_apply, this]
  have E1 := congrArg Matrix.det e1
  have E2 := congrArg Matrix.det e2
  rw [Matrix.det_mul, d1, d2] at E1
  rw [Matrix.det_mul, d3, d4] at E2
  rw [← E2]
  linear_combination G.det * E1 - (C.submatrix (Subtype.val : {i // ¬ p i} → ι)
    (Subtype.val : {i // ¬ p i} → ι)).det * hdet

section
variable {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ)

lemma chi_pow (m : ZMod n) (j : ℕ) : χ (m * (j : ZMod n)) = χ m ^ j := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

lemma chi_pow_n (m : ZMod n) : χ m ^ n = 1 := by
  rw [← chi_pow]; simp

lemma prim_root (hχ : Function.Injective χ) : IsPrimitiveRoot (χ 1) n := by
  refine ⟨chi_pow_n χ 1, fun l hl => ?_⟩
  rw [← chi_pow, one_mul, ← AddChar.map_zero_eq_one χ] at hl
  exact (ZMod.natCast_eq_zero_iff _ _).1 (hχ hl)

lemma prod_one_sub (hχ : Function.Injective χ) : ∏ k ∈ univ.erase (0 : ZMod n), (1 - χ k) = n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have h := (prim_root χ hχ).prod_one_sub_pow_eq_order
  push_cast
  rw [← h]
  refine Finset.prod_nbij' (fun k => k.val - 1) (fun j => ((j + 1 : ℕ) : ZMod (N + 1))) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have h1 := ZMod.val_lt k
    have h2 : k.val ≠ 0 := by simpa [ZMod.val_eq_zero] using (mem_erase.1 hk).1
    simp only [mem_range]; omega
  · intro j hj
    have hj := mem_range.1 hj
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  · intro k hk
    have h2 : k.val ≠ 0 := by simpa [ZMod.val_eq_zero] using (mem_erase.1 hk).1
    have : k.val - 1 + 1 = k.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · intro j hj
    have hj := mem_range.1 hj
    rw [ZMod.val_natCast_of_lt (by omega)]; omega
  · intro k hk
    have h2 : k.val ≠ 0 := by simpa [ZMod.val_eq_zero] using (mem_erase.1 hk).1
    have : k.val - 1 + 1 = k.val := by omega
    rw [this, ← chi_pow, one_mul, ZMod.natCast_zmod_val]

lemma prod_one_sub_equiv (hχ : Function.Injective χ) (e : Equiv.Perm (ZMod n)) (c : ZMod n) (hc : e c = 0) :
    ∏ k ∈ univ.erase c, (1 - χ (e k)) = n := by
  rw [← prod_one_sub χ hχ]
  refine Finset.prod_equiv e ?_ (fun _ _ => rfl)
  intro k
  simp [← hc]

/-- product over the complement of three points -/
lemma prod_K (f : ZMod n → ℂ) (a b c : ZMod n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f b * f c * ∏ k ∈ univ.filter (fun k => k ≠ a ∧ k ≠ b ∧ k ≠ c), f k = ∏ k ∈ univ.erase a, f k := by
  have h : univ.filter (fun k => k ≠ a ∧ k ≠ b ∧ k ≠ c) = ((univ.erase a).erase b).erase c := by
    ext k; simp; tauto
  rw [h, mul_assoc, mul_prod_erase ((univ.erase a).erase b) f (by simp [hac.symm, hbc.symm]),
    mul_prod_erase (univ.erase a) f (by simp [hab.symm])]

lemma prod_lambda (hχ : Function.Injective χ) (hn : 3 ≤ n) (m : ZMod n) (h1 : χ m ≠ 1) (h2 : χ m ≠ -1) :
    (∏ k ∈ univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m),
      ((χ k + χ (-k) - 2) * ((χ m + χ (-m)) - (χ k + χ (-k))))) *
      ((2 - (χ m + χ (-m))) ^ 3 * (4 - (χ m + χ (-m)) ^ 2)) = (-1) ^ (n - 3) * (n : ℂ) ^ 4 := by
  have g0 : χ m ≠ 0 := (AddChar.val_isUnit χ m).ne_zero
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hneg : χ (-m) = (χ m)⁻¹ := AddChar.map_neg_eq_inv χ m
  have hmm : m ≠ -m := by
    intro h
    have h3 : χ m * χ m = 1 := by
      nth_rw 2 [h]; rw [hneg, mul_inv_cancel₀ g0]
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact h1 h
    · exact h2 h
  have hm0' : -m ≠ 0 := neg_ne_zero.2 hm0
  set K := univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m) with hK
  have P1 := prod_K (fun k => 1 - χ k) 0 m (-m) hm0.symm hm0'.symm hmm
  rw [prod_one_sub χ hχ] at P1
  have P2 := prod_K (fun k => 1 - χ (Equiv.neg _ k)) 0 m (-m) hm0.symm hm0'.symm hmm
  rw [prod_one_sub_equiv χ hχ (Equiv.neg _) 0 (by simp)] at P2
  have P3 := prod_K (fun k => 1 - χ (Equiv.subRight m k)) m 0 (-m) hm0 hmm hm0'.symm
  rw [prod_one_sub_equiv χ hχ (Equiv.subRight m) m (by simp)] at P3
  have P4 := prod_K (fun k => 1 - χ (((Equiv.addRight m).trans (Equiv.neg _)) k)) (-m) 0 m hm0' hmm.symm hm0.symm
  rw [prod_one_sub_equiv χ hχ ((Equiv.addRight m).trans (Equiv.neg _)) (-m) (by simp)] at P4
  have K3 : univ.filter (fun k : ZMod n => k ≠ m ∧ k ≠ 0 ∧ k ≠ -m) = K := by
    ext k; simp [hK]; tauto
  have K4 : univ.filter (fun k : ZMod n => k ≠ -m ∧ k ≠ 0 ∧ k ≠ m) = K := by
    ext k; simp [hK]; tauto
  rw [K3] at P3
  rw [K4] at P4
  have hcard : K.card = n - 3 := by
    have h : K = ((univ.erase 0).erase m).erase (-m) := by
      ext k; simp [hK]; tauto
    rw [h, card_erase_of_mem (by simp [hm0, hmm.symm]), card_erase_of_mem (by simp [hm0]),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have hfac : ∀ k : ZMod n, (χ k + χ (-k) - 2) * ((χ m + χ (-m)) - (χ k + χ (-k))) =
      (-χ m) * ((1 - χ k) * (1 - χ (Equiv.neg _ k)) * (1 - χ (Equiv.subRight m k)) *
        (1 - χ (((Equiv.addRight m).trans (Equiv.neg _)) k))) := by
    intro k
    have k0 : χ k ≠ 0 := (AddChar.val_isUnit χ k).ne_zero
    simp only [Equiv.neg_apply, Equiv.subRight_apply, Equiv.trans_apply, Equiv.coe_addRight, sub_eq_add_neg k m,
      neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun k _ => hfac k), prod_mul_distrib, prod_const, hcard, prod_mul_distrib,
    prod_mul_distrib, prod_mul_distrib]
  simp only [Equiv.neg_apply, Equiv.subRight_apply, Equiv.trans_apply, Equiv.coe_addRight, sub_eq_add_neg,
      neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, neg_neg, zero_add, neg_zero, AddChar.map_zero_eq_one,
      one_mul, add_zero, inv_inv] at P1 P2 P3 P4 ⊢
  set g := χ m
  set p1 := ∏ k ∈ K, (1 + -χ k)
  set p2 := ∏ k ∈ K, (1 + -(χ k)⁻¹)
  set p3 := ∏ k ∈ K, (1 + -(χ k * g⁻¹))
  set p4 := ∏ k ∈ K, (1 + -((χ k)⁻¹ * g⁻¹))
  have hg : g ^ 3 * (-g) ^ (n - 3) = (-1) ^ (n - 3) := by
    rw [neg_pow, mul_left_comm, ← pow_add, show 3 + (n - 3) = n by omega, chi_pow_n, mul_one]
  have key : (2 + (-g + -g⁻¹)) ^ 3 * (4 + -(g + g⁻¹) ^ 2) =
      g ^ 3 * (((1 + -g) * (1 + -g⁻¹)) * ((1 + -g⁻¹) * (1 + -g)) * ((1 + -g⁻¹) * (1 + -(g⁻¹ * g⁻¹))) *
        ((1 + -g⁻¹) * (1 + -(g⁻¹ * g⁻¹)))) := by
    field_simp
    ring
  rw [key]
  calc _ = (g ^ 3 * (-g) ^ (n - 3)) * (((1 + -g) * (1 + -g⁻¹)) * p1) * (((1 + -g⁻¹) * (1 + -g)) * p2) *
        (((1 + -g⁻¹) * (1 + -(g⁻¹ * g⁻¹))) * p3) * (((1 + -g⁻¹) * (1 + -(g⁻¹ * g⁻¹))) * p4) := by ring
    _ = _ := by rw [P1, P2, P3, P4, hg]; ring

lemma sum_cat (hp : χ.IsPrimitive) (N : ℕ) (hN : 1 ≤ N) (hn : n = N + 2) :
    ∑ m : ZMod n, (2 - (χ m + χ (-m))) * (2 + (χ m + χ (-m))) ^ N = 2 * n * catalan N := by
  have hs : ∀ a : ZMod n, ∑ m : ZMod n, χ (m * a) = if a = 0 then (n : ℂ) else 0 := by
    intro a
    rw [AddChar.sum_mulShift a hp, ZMod.card]
    split_ifs <;> simp
  have hexp : ∀ m : ZMod n, (2 - (χ m + χ (-m))) * (2 + (χ m + χ (-m))) ^ N =
      ∑ j ∈ range (2 * N + 1), ((2 * N).choose j : ℂ) *
        (2 * χ (m * ((j : ZMod n) - N)) - χ (m * ((j + 1 : ℕ) - (N : ZMod n))) - χ (m * ((j : ZMod n) - (N + 1 : ℕ)))) := by
    intro m
    have g0 : χ m ≠ 0 := (AddChar.val_isUnit χ m).ne_zero
    have h1 : (2 + (χ m + χ (-m))) ^ N = (χ m + 1) ^ (2 * N) * ((χ m) ^ N)⁻¹ := by
      rw [AddChar.map_neg_eq_inv, pow_mul, ← inv_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    rw [h1, add_pow, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sub, AddChar.map_sub_eq_div, chi_pow, AddChar.map_neg_eq_inv, one_pow]
    field_simp
    ring
  rw [sum_congr rfl fun m _ => hexp m, sum_comm]
  simp only [← mul_sum, sum_sub_distrib, hs]
  have c1 : ∀ j ∈ range (2 * N + 1), (((j : ZMod n) - N = 0) ↔ j = N) := by
    intro j hj
    have := mem_range.1 hj
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    constructor
    · intro h
      have := (Nat.modEq_iff_dvd.1 h)
      obtain ⟨c, hc⟩ := this
      have : c = 0 := by
        have h1 : c < 1 := by by_contra h'; rw [not_lt] at h'; nlinarith
        have h2 : -1 < c := by by_contra h'; rw [not_lt] at h'; nlinarith
        omega
      subst this; omega
    · rintro rfl; rfl
  have c2 : ∀ j ∈ range (2 * N + 1), ((((j + 1 : ℕ) : ZMod n) - N = 0) ↔ j = N - 1) := by
    intro j hj
    have := mem_range.1 hj
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    constructor
    · intro h
      have := (Nat.modEq_iff_dvd.1 h)
      obtain ⟨c, hc⟩ := this
      push_cast at hc
      have : c = 0 := by
        have h1 : c < 1 := by by_contra h'; rw [not_lt] at h'; nlinarith
        have h2 : -1 < c := by by_contra h'; rw [not_lt] at h'; nlinarith
        omega
      subst this; omega
    · rintro rfl; congr 1; omega
  have c3 : ∀ j ∈ range (2 * N + 1), (((j : ZMod n) - (N + 1 : ℕ) = 0) ↔ j = N + 1) := by
    intro j hj
    have := mem_range.1 hj
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    constructor
    · intro h
      have := (Nat.modEq_iff_dvd.1 h)
      obtain ⟨c, hc⟩ := this
      push_cast at hc
      have : c = 0 := by
        have h1 : c < 1 := by by_contra h'; rw [not_lt] at h'; nlinarith
        have h2 : -1 < c := by by_contra h'; rw [not_lt] at h'; nlinarith
        omega
      subst this; omega
    · rintro rfl; rfl
  have hsum : ∑ j ∈ range (2 * N + 1), ((2 * N).choose j : ℂ) *
      (2 * (if (j : ZMod n) - N = 0 then (n : ℂ) else 0) - (if ((j + 1 : ℕ) : ZMod n) - N = 0 then (n : ℂ) else 0)
        - (if (j : ZMod n) - (N + 1 : ℕ) = 0 then (n : ℂ) else 0)) =
      ∑ j ∈ range (2 * N + 1), ((if j = N then 2 * (n : ℂ) * (2 * N).choose j else 0) -
        (if j = N - 1 then (n : ℂ) * (2 * N).choose j else 0) - (if j = N + 1 then (n : ℂ) * (2 * N).choose j else 0)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [if_congr (c1 j hj) rfl rfl, if_congr (c2 j hj) rfl rfl, if_congr (c3 j hj) rfl rfl]
    split_ifs <;> ring
  rw [hsum, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq',
    if_pos (by simp; omega), if_pos (by simp; omega), if_pos (by simp; omega)]
  have hsym : (2 * N).choose (N - 1) = (2 * N).choose (N + 1) := by
    rw [← Nat.choose_symm (by omega : N - 1 ≤ 2 * N)]; congr 1; omega
  have hr := Nat.choose_succ_right_eq (2 * N) N
  rw [show 2 * N - N = N by omega] at hr
  have hcat := succ_mul_catalan_eq_centralBinom N
  rw [Nat.centralBinom] at hcat
  have hr' : ((2 * N).choose (N + 1) : ℂ) * (N + 1) = (2 * N).choose N * N := by exact_mod_cast hr
  have hcat' : ((N : ℂ) + 1) * catalan N = (2 * N).choose N := by exact_mod_cast hcat
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [hsym]
  apply mul_left_cancel₀ hN1
  linear_combination (-2 * (n : ℂ)) * hr' - 2 * n * hcat'
end

lemma mob_step (α β γ δ u y0 y1 y2 y3 z0 z1 z2 z3 : ℂ) (hD : α * δ - β * γ ≠ 0)
    (g0 : γ * y0 + δ ≠ 0) (g1 : γ * y1 + δ ≠ 0) (g2 : γ * y2 + δ ≠ 0)
    (h0 : α * y0 + β = z0 * (γ * y0 + δ)) (h1 : α * y1 + β = z1 * (γ * y1 + δ))
    (h2 : α * y2 + β = z2 * (γ * y2 + δ))
    (ey : (y1 - y0) * (y3 - y2) = u * ((y2 - y0) * (y3 - y1)))
    (ez : (z1 - z0) * (z3 - z2) = u * ((z2 - z0) * (z3 - z1)))
    (z01 : z0 ≠ z1) (z12 : z1 ≠ z2) :
    γ * y3 + δ ≠ 0 ∧ α * y3 + β = z3 * (γ * y3 + δ) := by
  have d : ∀ a b za zb : ℂ, α * a + β = za * (γ * a + δ) → α * b + β = zb * (γ * b + δ) →
      (zb - za) * ((γ * a + δ) * (γ * b + δ)) = (α * δ - β * γ) * (b - a) := by
    intro a b za zb ha hb
    linear_combination (γ * b + δ) * ha - (γ * a + δ) * hb
  have d01 := d _ _ _ _ h0 h1
  have d02 := d _ _ _ _ h0 h2
  have key : ((α * y3 + β) - z3 * (γ * y3 + δ)) * ((z1 - z0) * (z2 - z1)) = 0 := by
    have e : ((α * y3 + β) - z3 * (γ * y3 + δ)) *
        ((α * δ - β * γ) * ((y1 - y0) * (γ * y2 + δ) - u * ((y2 - y0) * (γ * y1 + δ)))) = 0 := by
      have q : ∀ a za : ℂ, α * a + β = za * (γ * a + δ) →
          (z3 - za) * ((γ * a + δ) * (γ * y3 + δ)) = (α * δ - β * γ) * (y3 - a) -
            (γ * a + δ) * ((α * y3 + β) - z3 * (γ * y3 + δ)) := by
        intro a za ha
        linear_combination (γ * y3 + δ) * ha
      have q1 := q _ _ h1
      have q2 := q _ _ h2
      linear_combination (α * δ - β * γ) ^ 2 * ey
        - (γ * y0 + δ) * (γ * y1 + δ) * (γ * y2 + δ) * (γ * y3 + δ) * ez
        + (z3 - z2) * ((γ * y2 + δ) * (γ * y3 + δ)) * d01 + (α * δ - β * γ) * (y1 - y0) * q2
        - u * ((z3 - z1) * ((γ * y1 + δ) * (γ * y3 + δ)) * d02 + (α * δ - β * γ) * (y2 - y0) * q1)
    rcases mul_eq_zero.1 e with e | e
    · rw [e, zero_mul]
    · exfalso
      have e' : ((γ * y0 + δ) * (γ * y1 + δ) * (γ * y2 + δ)) * ((z1 - z0) - u * (z2 - z0)) = 0 := by
        linear_combination e + (γ * y2 + δ) * d01 - u * (γ * y1 + δ) * d02
      rcases mul_eq_zero.1 e' with e' | e'
      · exact mul_ne_zero (mul_ne_zero g0 g1) g2 e'
      · have : (z1 - z0) * (z1 - z2) = 0 := by linear_combination ez - (z3 - z1) * e'
        rcases mul_eq_zero.1 this with h | h
        · exact z01 (sub_eq_zero.1 h).symm
        · exact z12 (sub_eq_zero.1 h)
  have hE : α * y3 + β = z3 * (γ * y3 + δ) := by
    rcases mul_eq_zero.1 key with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      rcases mul_eq_zero.1 h with h | h
      · exact z01 (sub_eq_zero.1 h).symm
      · exact z12 (sub_eq_zero.1 h).symm
  refine ⟨fun h => hD ?_, hE⟩
  rw [h, mul_zero] at hE
  by_cases hγ : γ = 0
  · have hδ : δ = 0 := by simpa [hγ] using h
    rw [hγ, hδ]; ring
  · apply mul_left_cancel₀ hγ
    linear_combination α * γ * h - γ ^ 2 * hE

lemma transfer (y z : ℕ → ℂ) (u : ℂ) (hy : ∀ i, y i ≠ y (i + 1) ∧ y i ≠ y (i + 2))
    (hz : ∀ i, z i ≠ z (i + 1) ∧ z i ≠ z (i + 2))
    (ey : ∀ i, (y (i + 1) - y i) * (y (i + 3) - y (i + 2)) = u * ((y (i + 2) - y i) * (y (i + 3) - y (i + 1))))
    (ez : ∀ i, (z (i + 1) - z i) * (z (i + 3) - z (i + 2)) = u * ((z (i + 2) - z i) * (z (i + 3) - z (i + 1)))) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧ ∀ i, γ * y i + δ ≠ 0 ∧ α * y i + β = z i * (γ * y i + δ) := by
  have a01 := sub_ne_zero.2 (hy 0).1
  have a02 := sub_ne_zero.2 (hy 0).2
  have a12 := sub_ne_zero.2 (hy 1).1
  have b01 := sub_ne_zero.2 (hz 0).1
  have b02 := sub_ne_zero.2 (hz 0).2
  have b12 := sub_ne_zero.2 (hz 1).1
  norm_num at a01 a02 a12 b01 b02 b12
  -- scale factors
  set l0 := (z 1 - z 2) / (y 1 - y 2) with hl0
  set l1 := (z 0 - z 2) / (y 0 - y 2) with hl1
  set l2 := (z 0 - z 1) / (y 0 - y 1) with hl2
  have l0n : l0 ≠ 0 := div_ne_zero b12 a12
  have l1n : l1 ≠ 0 := div_ne_zero b02 a02
  have l2n : l2 ≠ 0 := div_ne_zero b01 a01
  set γ := (l0 - l1) / (y 0 - y 1) with hγ
  set δ := l0 - γ * y 0 with hδ
  set α := (l0 * z 0 - l1 * z 1) / (y 0 - y 1) with hα
  set β := l0 * z 0 - α * y 0 with hβ
  have g0 : γ * y 0 + δ = l0 := by rw [hδ]; ring
  have g1 : γ * y 1 + δ = l1 := by rw [hδ, hγ]; field_simp; ring
  have g2 : γ * y 2 + δ = l2 := by rw [hδ, hγ, hl0, hl1, hl2]; field_simp; ring
  have h0 : α * y 0 + β = z 0 * (γ * y 0 + δ) := by rw [g0, hβ]; ring
  have h1 : α * y 1 + β = z 1 * (γ * y 1 + δ) := by rw [g1, hβ, hα]; field_simp; ring
  have h2 : α * y 2 + β = z 2 * (γ * y 2 + δ) := by
    rw [g2, hβ, hα, hl0, hl1, hl2]; field_simp; ring
  have hD : α * δ - β * γ ≠ 0 := by
    intro h
    have : (z 1 - z 0) * ((γ * y 0 + δ) * (γ * y 1 + δ)) = 0 := by
      linear_combination (γ * y 1 + δ) * h0 - (γ * y 0 + δ) * h1 + (y 1 - y 0) * h
    rw [g0, g1] at this
    rcases mul_eq_zero.1 this with h | h
    · exact b01 (by linear_combination -h)
    · exact mul_ne_zero l0n l1n h
  refine ⟨α, β, γ, δ, hD, ?_⟩
  have main : ∀ i, (γ * y i + δ ≠ 0 ∧ α * y i + β = z i * (γ * y i + δ)) ∧
      (γ * y (i + 1) + δ ≠ 0 ∧ α * y (i + 1) + β = z (i + 1) * (γ * y (i + 1) + δ)) ∧
      (γ * y (i + 2) + δ ≠ 0 ∧ α * y (i + 2) + β = z (i + 2) * (γ * y (i + 2) + δ)) := by
    intro i
    induction i with
    | zero => exact ⟨⟨by rw [g0]; exact l0n, h0⟩, ⟨by rw [g1]; exact l1n, h1⟩, ⟨by rw [g2]; exact l2n, h2⟩⟩
    | succ i ih =>
      obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := ih
      exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, mob_step α β γ δ u _ _ _ _ _ _ _ _ hD a0 a1 a2 b0 b1 b2 (ey i) (ez i)
        (hz i).1 (hz (i + 1)).1⟩
  exact fun i => (main i).1

/-- one scattering equation says that two consecutive cross ratios agree -/
lemma cross_eq (z0 z1 z2 z3 z4 : ℂ) (h01 : z0 ≠ z1) (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h34 : z3 ≠ z4)
    (h02 : z0 ≠ z2) (h13 : z1 ≠ z3) (h24 : z2 ≠ z4)
    (h : 1 / (z2 - z3) + 1 / (z2 - z1) - 1 / (z2 - z4) - 1 / (z2 - z0) = 0) :
    (z2 - z1) * (z4 - z3) / ((z3 - z1) * (z4 - z2)) = (z1 - z0) * (z3 - z2) / ((z2 - z0) * (z3 - z1)) := by
  have a1 := sub_ne_zero.2 h23
  have a2 := sub_ne_zero.2 h12.symm
  have a3 := sub_ne_zero.2 h24
  have a4 := sub_ne_zero.2 h02.symm
  have a5 := sub_ne_zero.2 h13.symm
  have a6 := sub_ne_zero.2 h24.symm
  have h' : (z2 - z1) * (z4 - z3) * (z2 - z0) = (z1 - z0) * (z3 - z2) * (z4 - z2) := by
    have : (1 / (z2 - z3) + 1 / (z2 - z1) - 1 / (z2 - z4) - 1 / (z2 - z0)) *
        ((z2 - z3) * (z2 - z1) * (z2 - z4) * (z2 - z0)) =
        -((z2 - z1) * (z4 - z3) * (z2 - z0)) + (z1 - z0) * (z3 - z2) * (z4 - z2) := by
      field_simp
      ring
    rw [h, zero_mul] at this
    linear_combination this
  rw [div_eq_div_iff (mul_ne_zero a5 a6) (mul_ne_zero a4 a5)]
  linear_combination (z3 - z1) * h'

/-- a periodic sequence with constant cross ratio is a Moebius image of the powers of a root of unity -/
lemma classify_seq (n : ℕ) (hn : 0 < n) (z : ℕ → ℂ) (u : ℂ) (hz : ∀ i, z i ≠ z (i + 1) ∧ z i ≠ z (i + 2))
    (ez : ∀ i, (z (i + 1) - z i) * (z (i + 3) - z (i + 2)) = u * ((z (i + 2) - z i) * (z (i + 3) - z (i + 1))))
    (hper : z n = z 0) :
    ∃ ω : ℂ, ω ^ n = 1 ∧ ω ≠ 1 ∧ ω ≠ -1 ∧ ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ i : ℕ, γ * ω ^ i + δ ≠ 0 ∧ α * ω ^ i + β = z i * (γ * ω ^ i + δ) := by
  have hu : u ≠ 0 := by
    rintro rfl
    have := ez 0
    rw [zero_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact (hz 0).1 (sub_eq_zero.1 h).symm
    · exact (hz 2).1 (sub_eq_zero.1 h).symm
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((2 - 1 / u) ^ 2 - 4) (n := 2) (by norm_num)
  set ω := (-(2 - 1 / u) + s) / 2 with hω
  have hq : ω = u * (ω + 1) ^ 2 := by
    have : ω ^ 2 + (2 - 1 / u) * ω + 1 = 0 := by rw [hω]; linear_combination hs / 4
    have h2 : u * (ω ^ 2 + (2 - 1 / u) * ω + 1) = u * (ω + 1) ^ 2 - ω := by field_simp; ring
    rw [this, mul_zero] at h2
    linear_combination h2
  have h0 : ω ≠ 0 := by
    intro h; rw [h] at hq; apply hu; linear_combination -hq
  have hm1 : ω ≠ -1 := by
    intro h; rw [h] at hq; norm_num at hq
  have finish : ∀ y : ℕ → ℂ, (∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ i, γ * y i + δ ≠ 0 ∧ α * y i + β = z i * (γ * y i + δ)) → y n = y 0 := by
    rintro y ⟨α, β, γ, δ, hD, h⟩
    have a := (h n).2
    have b := (h 0).2
    rw [hper] at a
    have : (α * δ - β * γ) * (y n - y 0) = 0 := by
      linear_combination (γ * y 0 + δ) * a - (γ * y n + δ) * b
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD
    · exact sub_eq_zero.1 h
  by_cases h1 : ω = 1
  · exfalso
    have hu4 : 4 * u = 1 := by rw [h1] at hq; linear_combination -hq
    have T := transfer (fun i => (i : ℂ)) z u (fun i => ⟨by simp, by simp⟩) hz
      (fun i => by push_cast; linear_combination -hu4) ez
    have := finish _ T
    simp at this
    omega
  · have hs1 : ω - 1 ≠ 0 := sub_ne_zero.2 h1
    have hs2 : ω ^ 2 - 1 ≠ 0 := by
      intro h
      have : (ω - 1) * (ω + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hs1 h
      · exact hm1 (eq_neg_of_add_eq_zero_left h)
    have T := transfer (fun i => ω ^ i) z u (fun i => by
        have hi := pow_ne_zero i h0
        refine ⟨fun h => mul_ne_zero hi hs1 ?_, fun h => mul_ne_zero hi hs2 ?_⟩
        · simp only [pow_succ] at h; linear_combination -h
        · simp only [pow_succ] at h; linear_combination -h) hz
      (fun i => by
        simp only [pow_succ]
        linear_combination (ω ^ i) ^ 2 * ω * (ω - 1) ^ 2 * hq) ez
    have := finish _ T
    simp only [pow_zero] at this
    exact ⟨ω, this, h1, hm1, T⟩
section
variable {n : ℕ} [NeZero n]

lemma cast_ne (hn : 4 ≤ n) (k : ℕ) (hk : 0 < k) (hk' : k < 4) : (k : ZMod n) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).1 h)
  omega

lemma sum_pk (f : ZMod n → ℂ) (a : ZMod n) :
    ∑ b, planarKinematics n a b * f b = f (a + 1) + f (a - 1) - f (a + 2) - f (a - 2) := by
  have e1 : ∀ b : ZMod n, (a = b + 1) = (b = a - 1) := fun b =>
    propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have e2 : ∀ b : ZMod n, (a = b + 2) = (b = a - 2) := fun b =>
    propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  simp only [planarKinematics, e1, e2, sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_add_distrib, sum_ite_eq', sum_ite_eq, mem_univ, if_true]

lemma sol_iff (hn : 4 ≤ n) (z : ZMod n → ℂ) : IsSolution (planarKinematics n) z ↔
    (∀ i, z i ≠ z (i + 1) ∧ z i ≠ z (i + 2)) ∧
    ∀ a, 1 / (z a - z (a + 1)) + 1 / (z a - z (a - 1)) - 1 / (z a - z (a + 2)) - 1 / (z a - z (a - 2)) = 0 := by
  have n1 : (1 : ZMod n) ≠ 0 := by simpa using cast_ne hn 1 (by norm_num) (by norm_num)
  have n2 : (2 : ZMod n) ≠ 0 := by simpa using cast_ne hn 2 (by norm_num) (by norm_num)
  have n3 : (3 : ZMod n) ≠ 0 := by simpa using cast_ne hn 3 (by norm_num) (by norm_num)
  unfold IsSolution
  have hs : ∀ a, ∑ b, planarKinematics n a b / (z a - z b) =
      1 / (z a - z (a + 1)) + 1 / (z a - z (a - 1)) - 1 / (z a - z (a + 2)) - 1 / (z a - z (a - 2)) := by
    intro a
    rw [← sum_pk (fun b => 1 / (z a - z b)) a]
    exact sum_congr rfl fun b _ => by rw [mul_one_div]
  simp only [hs]
  refine and_congr_left fun _ => ⟨fun h i => ⟨h _ _ ?_, h _ _ ?_⟩, fun h a b hab => ?_⟩
  · have a1 : ¬ (i = i + 1 + 1) := fun h => n2 (by linear_combination -h)
    have a2 : ¬ (i + 1 = i + 2) := fun h => n1 (by linear_combination -h)
    have a3 : ¬ (i = i + 1 + 2) := fun h => n3 (by linear_combination -h)
    simp [planarKinematics, a1, a2, a3]
  · have a1 : ¬ (i + 2 = i + 1) := fun h => n1 (by linear_combination h)
    have a2 : ¬ (i = i + 2 + 1) := fun h => n3 (by linear_combination -h)
    simp only [planarKinematics, a1, a2, if_false, if_true]
    split_ifs <;> norm_num
  · by_contra hz
    apply hab
    have b1 : ¬ (b = a + 1) := by rintro rfl; exact (h a).1 hz
    have b2 : ¬ (b = a + 2) := by rintro rfl; exact (h a).2 hz
    have b3 : ¬ (a = b + 1) := by rintro rfl; exact (h b).1 hz.symm
    have b4 : ¬ (a = b + 2) := by rintro rfl; exact (h b).2 hz.symm
    simp [planarKinematics, b1, b2, b3, b4]

lemma same_symm {y z : ZMod n → ℂ} (h : SameConfiguration y z) : SameConfiguration z y := by
  obtain ⟨α, β, γ, δ, hD, H⟩ := h
  refine ⟨δ, -β, -γ, α, by intro h; apply hD; linear_combination h, fun i => ?_⟩
  obtain ⟨g, hz⟩ := H i
  have e : -γ * z i + α = (α * δ - β * γ) / (γ * y i + δ) := by
    rw [hz]; field_simp; ring
  have e' : δ * z i + -β = (α * δ - β * γ) * y i / (γ * y i + δ) := by
    rw [hz, eq_div_iff g]
    linear_combination δ * (div_mul_cancel₀ (α * y i + β) g)
  refine ⟨by rw [e]; exact div_ne_zero hD g, ?_⟩
  rw [e, e', div_div_div_cancel_right₀ g, mul_div_cancel_left₀ _ hD]

lemma same_trans {x y z : ZMod n → ℂ} (h : SameConfiguration x y) (h' : SameConfiguration y z) :
    SameConfiguration x z := by
  obtain ⟨α, β, γ, δ, hD, H⟩ := h
  obtain ⟨α', β', γ', δ', hD', H'⟩ := h'
  refine ⟨α' * α + β' * γ, α' * β + β' * δ, γ' * α + δ' * γ, γ' * β + δ' * δ, ?_, fun i => ?_⟩
  · intro h
    exact mul_ne_zero hD hD' (by linear_combination h)
  · obtain ⟨g, hy⟩ := H i
    obtain ⟨g', hz⟩ := H' i
    have e : (γ' * α + δ' * γ) * x i + (γ' * β + δ' * δ) = (γ' * y i + δ') * (γ * x i + δ) := by
      rw [hy]; field_simp; ring
    have e' : (α' * α + β' * γ) * x i + (α' * β + β' * δ) = (α' * y i + β') * (γ * x i + δ) := by
      rw [hy]; field_simp; ring
    refine ⟨by rw [e]; exact mul_ne_zero g' g, ?_⟩
    rw [e, e', hz, mul_div_mul_right _ _ g]

variable (χ : AddChar (ZMod n) ℂ)

lemma Y_sol (hn : 4 ≤ n) (m : ZMod n) (h1 : χ m ≠ 1) (h2 : χ m ≠ -1) :
    IsSolution (planarKinematics n) (fun i => χ (m * i)) := by
  have g0 : χ m ≠ 0 := (AddChar.val_isUnit χ m).ne_zero
  have s1 : 1 - χ m ≠ 0 := sub_ne_zero.2 h1.symm
  have s1' : χ m - 1 ≠ 0 := sub_ne_zero.2 h1
  have s2 : 1 + χ m ≠ 0 := fun h => h2 (by linear_combination h)
  rw [sol_iff hn]
  have E1 : ∀ i, χ (m * (i + 1)) = χ (m * i) * χ m := fun i => by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have E2 : ∀ i, χ (m * (i + 2)) = χ (m * i) * (χ m * χ m) := fun i => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  have E3 : ∀ i, χ (m * (i - 1)) = χ (m * i) / χ m := fun i => by rw [← AddChar.map_sub_eq_div]; congr 1; ring
  have E4 : ∀ i, χ (m * (i - 2)) = χ (m * i) / (χ m * χ m) := fun i => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_sub_eq_div]; congr 1; ring
  refine ⟨fun i => ?_, fun a => ?_⟩
  · have y0 : χ (m * i) ≠ 0 := (AddChar.val_isUnit χ _).ne_zero
    simp only [E1, E2]
    refine ⟨fun h => mul_ne_zero y0 s1 (by linear_combination h),
      fun h => mul_ne_zero y0 (mul_ne_zero s1 s2) (by linear_combination h)⟩
  · have y0 : χ (m * a) ≠ 0 := (AddChar.val_isUnit χ _).ne_zero
    simp only [E1, E2, E3, E4]
    have r1 : χ (m * a) - χ (m * a) * χ m = χ (m * a) * (1 - χ m) := by ring
    have r2 : χ (m * a) - χ (m * a) / χ m = -(χ (m * a) * (1 - χ m) / χ m) := by field_simp; ring
    have r3 : χ (m * a) - χ (m * a) * (χ m * χ m) = χ (m * a) * ((1 - χ m) * (1 + χ m)) := by ring
    have r4 : χ (m * a) - χ (m * a) / (χ m * χ m) = -(χ (m * a) * ((1 - χ m) * (1 + χ m)) / (χ m * χ m)) := by
      field_simp; ring
    rw [r1, r2, r3, r4]
    field_simp
    ring

lemma classify (hχ : Function.Injective χ) (hn : 4 ≤ n) (z : ZMod n → ℂ) (hz : IsSolution (planarKinematics n) z) :
    ∃ m, χ m ≠ 1 ∧ χ m ≠ -1 ∧ SameConfiguration (fun i => χ (m * i)) z := by
  rw [sol_iff hn] at hz
  obtain ⟨hne, hsc⟩ := hz
  let Z : ℕ → ℂ := fun i => z (i : ZMod n)
  have hZ : ∀ i, Z i ≠ Z (i + 1) ∧ Z i ≠ Z (i + 2) := fun i => by simpa [Z] using hne (i : ZMod n)
  have d : ∀ i, (Z (i + 2) - Z i) * (Z (i + 3) - Z (i + 1)) ≠ 0 := fun i =>
    mul_ne_zero (sub_ne_zero.2 (hZ i).2.symm) (sub_ne_zero.2 (hZ (i + 1)).2.symm)
  let r : ℕ → ℂ := fun i => (Z (i + 1) - Z i) * (Z (i + 3) - Z (i + 2)) / ((Z (i + 2) - Z i) * (Z (i + 3) - Z (i + 1)))
  have hr : ∀ i, r (i + 1) = r i := by
    intro i
    refine cross_eq (Z i) (Z (i + 1)) (Z (i + 2)) (Z (i + 3)) (Z (i + 4)) (hZ i).1 (hZ (i + 1)).1 (hZ (i + 2)).1
      (hZ (i + 3)).1 (hZ i).2 (hZ (i + 1)).2 (hZ (i + 2)).2 ?_
    have h := hsc ((i : ZMod n) + 2)
    have a1 : (i : ZMod n) + 2 + 1 = ((i + 3 : ℕ) : ZMod n) := by push_cast; ring
    have a2 : (i : ZMod n) + 2 - 1 = ((i + 1 : ℕ) : ZMod n) := by push_cast; ring
    have a3 : (i : ZMod n) + 2 + 2 = ((i + 4 : ℕ) : ZMod n) := by push_cast; ring
    have a4 : (i : ZMod n) + 2 - 2 = ((i : ℕ) : ZMod n) := by push_cast; ring
    have a5 : (i : ZMod n) + 2 = ((i + 2 : ℕ) : ZMod n) := by push_cast; ring
    rw [a1, a2, a3, a4, a5] at h
    exact h
  have hr0 : ∀ i, r i = r 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hr, ih]
  obtain ⟨ω, hω, h1, h2, α, β, γ, δ, hD, H⟩ := classify_seq n (by omega) Z (r 0) hZ
    (fun i => by rw [← hr0 i]; exact (div_mul_cancel₀ _ (d i)).symm) (by simp [Z])
  obtain ⟨j, -, hj⟩ := (prim_root χ hχ).eq_pow_of_pow_eq_one hω
  have hm : χ (j : ZMod n) = ω := by rw [← hj, ← chi_pow, one_mul]
  refine ⟨(j : ZMod n), by rw [hm]; exact h1, by rw [hm]; exact h2, α, β, γ, δ, hD, fun i => ?_⟩
  have h := H i.val
  have e : χ ((j : ZMod n) * i) = ω ^ i.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i]
    rw [chi_pow, hm]
  simp only [e]
  refine ⟨h.1, ?_⟩
  rw [eq_div_iff h.1, h.2]
  simp [Z]

lemma Y_unique (hχ : Function.Injective χ) (m m' : ZMod n) (h1' : χ m' ≠ 1)
    (h : SameConfiguration (fun i => χ (m * i)) (fun i => χ (m' * i))) : m' = m ∨ m' = -m := by
  obtain ⟨α, β, γ, δ, hD, H⟩ := h
  have g0 : χ m ≠ 0 := (AddChar.val_isUnit χ m).ne_zero
  have g0' : χ m' ≠ 0 := (AddChar.val_isUnit χ m').ne_zero
  have H' : ∀ j : ℕ, γ * χ m ^ j + δ ≠ 0 ∧ α * χ m ^ j + β = χ m' ^ j * (γ * χ m ^ j + δ) := by
    intro j
    have := H (j : ZMod n)
    simp only [chi_pow] at this
    exact ⟨this.1, by rw [this.2, div_mul_cancel₀ _ this.1]⟩
  set g := χ m
  set g' := χ m'
  obtain ⟨n0, e0⟩ := H' 0
  obtain ⟨n1, e1⟩ := H' 1
  obtain ⟨n2, e2⟩ := H' 2
  obtain ⟨n3, e3⟩ := H' 3
  have dd : ∀ a b za zb : ℂ, α * a + β = za * (γ * a + δ) → α * b + β = zb * (γ * b + δ) →
      (zb - za) * ((γ * a + δ) * (γ * b + δ)) = (α * δ - β * γ) * (b - a) := by
    intro a b za zb ha hb
    linear_combination (γ * b + δ) * ha - (γ * a + δ) * hb
  have d01 := dd _ _ _ _ e0 e1
  have d23 := dd _ _ _ _ e2 e3
  have d02 := dd _ _ _ _ e0 e2
  have d13 := dd _ _ _ _ e1 e3
  set G0 := γ * g ^ 0 + δ
  set G1 := γ * g ^ 1 + δ
  set G2 := γ * g ^ 2 + δ
  set G3 := γ * g ^ 3 + δ
  have A : ((g' ^ 1 - g' ^ 0) * (g' ^ 3 - g' ^ 2)) * (G0 * G1 * G2 * G3) =
      (α * δ - β * γ) ^ 2 * ((g ^ 1 - g ^ 0) * (g ^ 3 - g ^ 2)) := by
    linear_combination ((g' ^ 3 - g' ^ 2) * (G2 * G3)) * d01 + ((α * δ - β * γ) * (g ^ 1 - g ^ 0)) * d23
  have B : ((g' ^ 2 - g' ^ 0) * (g' ^ 3 - g' ^ 1)) * (G0 * G1 * G2 * G3) =
      (α * δ - β * γ) ^ 2 * ((g ^ 2 - g ^ 0) * (g ^ 3 - g ^ 1)) := by
    linear_combination ((g' ^ 3 - g' ^ 1) * (G1 * G3)) * d02 + ((α * δ - β * γ) * (g ^ 2 - g ^ 0)) * d13
  have hG : G0 * G1 * G2 * G3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) n3
  have key : (g' * (g' - 1) ^ 2) * (G0 * G1 * G2 * G3) * ((g' - g) * (1 - g * g')) = 0 := by
    linear_combination (g + 1) ^ 2 * A - g * B
  have hs : g' - 1 ≠ 0 := sub_ne_zero.2 h1'
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero g0' (pow_ne_zero 2 hs)) hG)
  rcases mul_eq_zero.1 h with h | h
  · left; exact hχ (sub_eq_zero.1 h)
  · right
    apply hχ
    rw [AddChar.map_neg_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)

lemma Y_neg (m : ZMod n) : SameConfiguration (fun i => χ (m * i)) (fun i => χ (-m * i)) := by
  refine ⟨0, 1, 1, 0, by norm_num, fun i => ?_⟩
  have y0 : χ (m * i) ≠ 0 := (AddChar.val_isUnit χ _).ne_zero
  refine ⟨by simpa using y0, ?_⟩
  simp only [neg_mul, AddChar.map_neg_eq_inv]
  simp
end
section
variable {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ)

/-- the circulant matrix behind the Hessian -/
def circ (n : ℕ) (C1 C2 : ℂ) (a b : ZMod n) : ℂ :=
  (if b = a + 1 then C1 else 0) + (if a = b + 1 then C1 else 0) + (if b = a + 2 then C2 else 0)
    + (if a = b + 2 then C2 else 0) + (if b = a then -2 * (C1 + C2) else 0)

lemma circ_mul (C1 C2 : ℂ) (a k : ZMod n) : ∑ b, circ n C1 C2 a b * χ (b * k) =
    χ (a * k) * (C1 * (χ k + χ (-k)) + C2 * ((χ k + χ (-k)) ^ 2 - 2) - 2 * (C1 + C2)) := by
  have k0 : χ k ≠ 0 := (AddChar.val_isUnit χ k).ne_zero
  have e1 : ∀ b : ZMod n, (a = b + 1) = (b = a - 1) := fun b =>
    propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have e2 : ∀ b : ZMod n, (a = b + 2) = (b = a - 2) := fun b =>
    propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  simp only [circ, e1, e2, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have E1 : χ ((a + 1) * k) = χ (a * k) * χ k := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have E2 : χ ((a + 2) * k) = χ (a * k) * (χ k * χ k) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  have E3 : χ ((a - 1) * k) = χ (a * k) / χ k := by rw [← AddChar.map_sub_eq_div]; congr 1; ring
  have E4 : χ ((a - 2) * k) = χ (a * k) / (χ k * χ k) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_sub_eq_div]; congr 1; ring
  rw [← add_mul a 1 k, ← add_mul a 2 k, E1, E2, E3, E4, AddChar.map_neg_eq_inv]
  field_simp
  ring

/-- the reduced minor of the circulant matrix -/
lemma circ_minor (hχ : Function.Injective χ) (hp : χ.IsPrimitive) (m : ZMod n) (h1 : χ m ≠ 1) (h2 : χ m ≠ -1)
    (C1 C2 L : ℂ) (hL : ∀ x : ℂ, C1 * x + C2 * (x ^ 2 - 2) - 2 * (C1 + C2) =
      (x - 2) * ((χ m + χ (-m)) - x) * L)
    (t : Fin 3 → ZMod n) (ht : Function.Injective t) :
    (Matrix.of fun i j : {i // ¬ i ∈ univ.image t} => circ n C1 C2 i.1 j.1).det * (n : ℂ) ^ 3 =
      -((χ (m * t 0) / χ (m * t 1) + χ (m * t 1) / χ (m * t 0) - 2) *
        (χ (m * t 0) / χ (m * t 2) + χ (m * t 2) / χ (m * t 0) - 2) *
        (χ (m * t 1) / χ (m * t 2) + χ (m * t 2) / χ (m * t 1) - 2)) *
      ∏ k ∈ univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m),
        ((χ k + χ (-k) - 2) * ((χ m + χ (-m)) - (χ k + χ (-k))) * L) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have g0 : χ m ≠ 0 := (AddChar.val_isUnit χ m).ne_zero
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hneg : χ (-m) = (χ m)⁻¹ := AddChar.map_neg_eq_inv χ m
  have hmm : m ≠ -m := by
    intro h
    have h3 : χ m * χ m = 1 := by
      nth_rw 2 [h]; rw [hneg, mul_inv_cancel₀ g0]
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact h1 h
    · exact h2 h
  have hm0' : -m ≠ 0 := neg_ne_zero.2 hm0
  let z : Fin 3 → ZMod n := ![0, m, -m]
  have hz : Function.Injective z := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [z]
  obtain ⟨σ, hσ⟩ := exists_perm3 t z ht hz
  have hs : ∀ a : ZMod n, ∑ m : ZMod n, χ (m * a) = if a = 0 then (n : ℂ) else 0 := by
    intro a
    rw [AddChar.sum_mulShift a hp, ZMod.card]
    split_ifs <;> simp
  let F : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun i k => χ (i * σ k)
  let G : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun k j => χ (-(σ k * j)) / n
  let l : ZMod n → ℂ := fun k => (χ k + χ (-k) - 2) * ((χ m + χ (-m)) - (χ k + χ (-k))) * L
  have hFG : F * G = 1 := by
    ext i j
    have : ∀ k, χ (i * σ k) * (χ (-(σ k * j)) / n) = χ (σ k * (i - j)) / n := by
      intro k
      rw [← mul_div_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
    simp only [Matrix.mul_apply, F, G, Matrix.of_apply, this, ← sum_div]
    rw [Equiv.sum_comp σ (fun k => χ (k * (i - j))), hs, Matrix.one_apply]
    by_cases h : i = j
    · simp [h, hn0]
    · simp [h, sub_eq_zero]
  have hCF : (Matrix.of fun i j => circ n C1 C2 i j) * F = F * Matrix.diagonal (fun k => l (σ k)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, F, Matrix.of_apply, l]
    rw [circ_mul, hL]
  have hl : ∀ i, i ∈ univ.image t → l (σ i) = 0 := by
    intro i hi
    obtain ⟨b, -, rfl⟩ := mem_image.1 hi
    rw [hσ]
    fin_cases b <;> simp [z, l]
    · left; left; norm_num
    · left; right; ring
  have M := minor_lemma _ F G (fun k => l (σ k)) hFG hCF (fun i => i ∈ univ.image t) hl
  let e : Fin 3 ≃ {i // i ∈ univ.image t} := Equiv.ofBijective (fun b => ⟨t b, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun a b h => ht (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
      obtain ⟨b, -, rfl⟩ := mem_image.1 hi
      exact ⟨b, rfl⟩⟩
  have he : ∀ b, (e b).1 = t b := fun b => rfl
  have y0 : ∀ i, χ (m * i) ≠ 0 := fun i => (AddChar.val_isUnit χ _).ne_zero
  have hF : ∀ (_ : Fintype {i // i ∈ univ.image t}), (F.submatrix (Subtype.val : {i // i ∈ univ.image t} → ZMod n) Subtype.val).det =
      (Matrix.of fun a b : Fin 3 => χ (t a * z b)).det := by
    intro _
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext a b
    simp [F, he, hσ]
  have hG : ∀ (_ : Fintype {i // i ∈ univ.image t}), (G.submatrix (Subtype.val : {i // i ∈ univ.image t} → ZMod n) Subtype.val).det =
      (Matrix.of fun a b : Fin 3 => χ (-(z a * t b)) / n).det := by
    intro _
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext a b
    simp [G, he, hσ]
  have hP : ∏ i : {i // ¬ i ∈ univ.image t}, l (σ i) =
      ∏ k ∈ univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m), l k := by
    rw [← Finset.prod_subtype (univ.filter fun i => ¬ i ∈ univ.image t) (by simp) (fun i => l (σ i))]
    refine Finset.prod_equiv σ ?_ (fun _ _ => rfl)
    intro i
    have q : ∀ b, σ i = z b ↔ i = t b := fun b => by rw [← hσ b, σ.injective.eq_iff]
    have q0 : σ i = 0 ↔ i = t 0 := q 0
    have q1 : σ i = m ↔ i = t 1 := q 1
    have q2 : σ i = -m ↔ i = t 2 := q 2
    simp only [mem_filter, mem_univ, true_and, mem_image, Fin.exists_fin_succ, Ne, q0, q1, q2]
    simp [eq_comm]
  have c1 : ∀ a, χ (t a * m) = χ (m * t a) := fun a => by rw [mul_comm]
  have c2 : ∀ a, χ (t a * -m) = (χ (m * t a))⁻¹ := fun a => by
    rw [← AddChar.map_neg_eq_inv]; congr 1; ring
  have c3 : ∀ a, χ (-(m * t a)) = (χ (m * t a))⁻¹ := fun a => AddChar.map_neg_eq_inv _ _
  have c4 : ∀ a, χ (-(-m * t a)) = χ (m * t a) := fun a => by congr 1; ring
  have hM : (Matrix.of fun i j : {i // ¬ i ∈ univ.image t} => circ n C1 C2 i.1 j.1).det =
      ((Matrix.of fun i j => circ n C1 C2 i j).submatrix (Subtype.val : {i // ¬ i ∈ univ.image t} → ZMod n)
        Subtype.val).det := rfl
  have z0 : z 0 = 0 := rfl
  have z1 : z 1 = m := rfl
  have z2 : z 2 = -m := rfl
  rw [hM, M, hF, hG, hP, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, z0, z1, z2, mul_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, c1, c2, c3, c4, l]
  have a0 := y0 (t 0)
  have a1 := y0 (t 1)
  have a2 := y0 (t 2)
  rw [mul_right_comm]
  congr 1
  field_simp
  ring

lemma card_K (hn : 3 ≤ n) (m : ZMod n) (hm0 : m ≠ 0) (hmm : m ≠ -m) :
    (univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m)).card = n - 3 := by
  have h : univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m) = ((univ.erase 0).erase m).erase (-m) := by
    ext k; simp; tauto
  rw [h, card_erase_of_mem (by simp [hm0, hmm.symm]), card_erase_of_mem (by simp [hm0]),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

lemma final_alg (n : ℕ) (hn : 4 ≤ n) (g L C1 Hh Λ P PT Rd : ℂ) (g0 : g ≠ 0) (s1 : g - 1 ≠ 0) (s2 : g + 1 ≠ 0)
    (hLdef : L = g ^ 2 / ((g - 1) ^ 2 * (g + 1) ^ 2)) (Hh0 : Hh ≠ 0)
    (hPT : P ^ 2 * Hh ^ 2 = ((g - 1) ^ 2 / g) ^ n)
    (hred : Rd * (n : ℂ) ^ 3 = -(Hh ^ 2 * (Λ * L ^ (n - 3))))
    (hlam : Λ * ((2 - (g + g⁻¹)) ^ 3 * (4 - (g + g⁻¹) ^ 2)) = (-1) ^ (n - 3) * (n : ℂ) ^ 4)
    (hpt0 : PT = P⁻¹) :
    Rd ≠ 0 ∧ (-1) ^ (n - 3) * (PT ^ 2 / Rd) * n = (2 - (g + g⁻¹)) * (2 + (g + g⁻¹)) ^ (n - 2) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  rw [show N + 3 - 3 = N by omega] at hred hlam ⊢
  rw [show N + 3 - 2 = N + 1 by omega]
  have L0 : L ≠ 0 := by
    rw [hLdef]; exact div_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero (pow_ne_zero 2 s1) (pow_ne_zero 2 s2))
  have hsgn : ((-1 : ℂ)) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  have Λ0 : Λ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hlam
    exact mul_ne_zero (pow_ne_zero N (by norm_num)) (pow_ne_zero 4 hn0) hlam.symm
  have red0 : Rd ≠ 0 := by
    intro h
    rw [h, zero_mul] at hred
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 Hh0) (mul_ne_zero Λ0 (pow_ne_zero N L0))) hred.symm
  refine ⟨red0, ?_⟩
  have hP0 : P ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hPT
    exact pow_ne_zero _ (div_ne_zero (pow_ne_zero 2 s1) g0) hPT.symm
  have hpt : PT ^ 2 = 1 / P ^ 2 := by rw [hpt0, inv_pow, one_div]
  rw [hpt, div_div, mul_one_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hP0 red0)]
  apply mul_right_cancel₀ (pow_ne_zero 3 hn0)
  have e1 : ((2 - (g + g⁻¹)) * (2 + (g + g⁻¹)) ^ (N + 1)) * (((g - 1) ^ 2 / g) ^ (N + 3) * L ^ N) =
      (2 - (g + g⁻¹)) ^ 3 * (4 - (g + g⁻¹) ^ 2) * (-1) := by
    have a1 : 2 + (g + g⁻¹) = (g + 1) ^ 2 / g := by field_simp; ring
    have a2 : 2 - (g + g⁻¹) = -((g - 1) ^ 2 / g) := by field_simp; ring
    have a3 : 4 - (g + g⁻¹) ^ 2 = -((g - 1) ^ 2 / g * ((g + 1) ^ 2 / g)) := by field_simp; ring
    have a4 : L * ((g - 1) ^ 2 / g * ((g + 1) ^ 2 / g)) = 1 := by rw [hLdef]; field_simp
    have a5 : L ^ N * (((g - 1) ^ 2 / g) ^ N * ((g + 1) ^ 2 / g) ^ N) = 1 := by
      rw [← mul_pow, ← mul_pow, a4, one_pow]
    rw [a1, a2, a3]
    generalize (g - 1) ^ 2 / g = A at *
    generalize (g + 1) ^ 2 / g = B at *
    linear_combination (-A ^ 4 * B) * a5
  calc (-1) ^ N * ((N + 3 : ℕ) : ℂ) * ((N + 3 : ℕ) : ℂ) ^ 3
      = (-1) ^ N * ((N + 3 : ℕ) : ℂ) ^ 4 := by ring
    _ = Λ * ((2 - (g + g⁻¹)) ^ 3 * (4 - (g + g⁻¹) ^ 2)) := hlam.symm
    _ = -(Λ * (((2 - (g + g⁻¹)) * (2 + (g + g⁻¹)) ^ (N + 1)) * (((g - 1) ^ 2 / g) ^ (N + 3) * L ^ N))) := by
        rw [e1]; ring
    _ = -(Λ * (((2 - (g + g⁻¹)) * (2 + (g + g⁻¹)) ^ (N + 1)) * ((P ^ 2 * Hh ^ 2) * L ^ N))) := by rw [hPT]
    _ = (2 - (g + g⁻¹)) * (2 + (g + g⁻¹)) ^ (N + 1) * (P ^ 2) * (-(Hh ^ 2 * (Λ * L ^ N))) := by ring
    _ = _ := by rw [← hred]; ring

set_option maxHeartbeats 2000000 in
lemma value (hχ : Function.Injective χ) (hp : χ.IsPrimitive) (hn : 4 ≤ n) (m : ZMod n) (h1 : χ m ≠ 1)
    (h2 : χ m ≠ -1) (z : ZMod n → ℂ) (hz : SameConfiguration (fun i => χ (m * i)) z) (t : Fin 3 → ZMod n)
    (ht : frameVandermonde z t ≠ 0) :
    reducedDet (planarKinematics n) z t ≠ 0 ∧
    (-1) ^ (n - 3) * (parkeTaylor z ^ 2 / reducedDet (planarKinematics n) z t) * n =
      (2 - (χ m + χ (-m))) * (2 + (χ m + χ (-m))) ^ (n - 2) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have n1 : (1 : ZMod n) ≠ 0 := by simpa using cast_ne hn 1 (by norm_num) (by norm_num)
  have n2 : (2 : ZMod n) ≠ 0 := by simpa using cast_ne hn 2 (by norm_num) (by norm_num)
  have g0 : χ m ≠ 0 := (AddChar.val_isUnit χ m).ne_zero
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hneg : χ (-m) = (χ m)⁻¹ := AddChar.map_neg_eq_inv χ m
  have hmm : m ≠ -m := by
    intro h
    have h3 : χ m * χ m = 1 := by
      nth_rw 2 [h]; rw [hneg, mul_inv_cancel₀ g0]
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact h1 h
    · exact h2 h
  have s1 : χ m - 1 ≠ 0 := sub_ne_zero.2 h1
  have s2 : χ m + 1 ≠ 0 := fun h => h2 (by linear_combination h)
  obtain ⟨α, β, γ, δ, hD, H⟩ := hz
  simp only at H
  have y0 : ∀ i, χ (m * i) ≠ 0 := fun i => (AddChar.val_isUnit χ _).ne_zero
  set D := α * δ - β * γ with hDdef
  let h : ZMod n → ℂ := fun i => (γ * χ (m * i) + δ) ^ 2 / (D * χ (m * i))
  have h0 : ∀ i, h i ≠ 0 := fun i => div_ne_zero (pow_ne_zero 2 (H i).1) (mul_ne_zero hD (y0 i))
  have hq : ∀ i j, (z i - z j) ^ 2 * (h i * h j) = χ (m * i) / χ (m * j) + χ (m * j) / χ (m * i) - 2 := by
    intro i j
    have gi := (H i).1
    have gj := (H j).1
    have : z i - z j = D * (χ (m * i) - χ (m * j)) / ((γ * χ (m * i) + δ) * (γ * χ (m * j) + δ)) := by
      rw [(H i).2, (H j).2, div_sub_div _ _ gi gj, hDdef]
      congr 1; ring
    have yi := y0 i
    have yj := y0 j
    rw [this]
    simp only [h]
    generalize γ * χ (m * i) + δ = A at gi ⊢
    generalize γ * χ (m * j) + δ = B at gj ⊢
    field_simp
    ring
  have E1 : ∀ i, χ (m * (i + 1)) = χ (m * i) * χ m := fun i => by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have E2 : ∀ i, χ (m * (i + 2)) = χ (m * i) * (χ m * χ m) := fun i => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  have E3 : ∀ i, χ (m * (i - 1)) = χ (m * i) / χ m := fun i => by rw [← AddChar.map_sub_eq_div]; congr 1; ring
  have E4 : ∀ i, χ (m * (i - 2)) = χ (m * i) / (χ m * χ m) := fun i => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_sub_eq_div]; congr 1; ring
  set g := χ m with hg
  let C1 : ℂ := g / (g - 1) ^ 2
  let L : ℂ := g ^ 2 / ((g - 1) ^ 2 * (g + 1) ^ 2)
  have q1 : ∀ i, (z i - z (i + 1)) ^ 2 * (h i * h (i + 1)) = (g - 1) ^ 2 / g := by
    intro i
    have yi := y0 i
    rw [hq, E1]; field_simp; ring
  have q2 : ∀ i, (z i - z (i + 2)) ^ 2 * (h i * h (i + 2)) = (g - 1) ^ 2 * (g + 1) ^ 2 / g ^ 2 := by
    intro i
    have yi := y0 i
    rw [hq, E2]; field_simp; ring
  have inv_of : ∀ x y q : ℂ, q ≠ 0 → x * y = q → 1 / x = y / q := by
    intro x y q hq0 hxy
    have hx : x ≠ 0 := by rintro rfl; simp at hxy; exact hq0 hxy.symm
    rw [div_eq_div_iff hx hq0, ← hxy]; ring
  have r1 : ∀ i, 1 / (z i - z (i + 1)) ^ 2 = h i * C1 * h (i + 1) := by
    intro i
    rw [inv_of _ _ _ (div_ne_zero (pow_ne_zero 2 s1) g0) (q1 i)]
    simp only [C1]; field_simp
  have r2 : ∀ i, 1 / (z i - z (i + 2)) ^ 2 = h i * L * h (i + 2) := by
    intro i
    rw [inv_of _ _ _ (div_ne_zero (mul_ne_zero (pow_ne_zero 2 s1) (pow_ne_zero 2 s2)) (pow_ne_zero 2 g0)) (q2 i)]
    simp only [L]; field_simp
  have r1' : ∀ i, 1 / (z (i + 1) - z i) ^ 2 = h (i + 1) * C1 * h i := by
    intro i
    rw [show (z (i + 1) - z i) ^ 2 = (z i - z (i + 1)) ^ 2 by ring, r1]; ring
  have r2' : ∀ i, 1 / (z (i + 2) - z i) ^ 2 = h (i + 2) * L * h i := by
    intro i
    rw [show (z (i + 2) - z i) ^ 2 = (z i - z (i + 2)) ^ 2 by ring, r2]; ring
  have hess : ∀ a b, hessian (planarKinematics n) z a b = h a * (h b * circ n C1 (-L) a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have b1 : ¬ (a = a + 1) := fun h => n1 (by linear_combination -h)
      have b2 : ¬ (a = a + 2) := fun h => n2 (by linear_combination -h)
      have hc : circ n C1 (-L) a a = -2 * (C1 + -L) := by simp [circ, b1, b2]
      rw [hc]
      simp only [hessian, Matrix.of_apply, if_true]
      have : ∑ c, planarKinematics n a c / (z a - z c) ^ 2 =
          ∑ c, planarKinematics n a c * (1 / (z a - z c) ^ 2) := sum_congr rfl fun c _ => by rw [mul_one_div]
      rw [this, sum_pk (fun c => 1 / (z a - z c) ^ 2) a, r1, r2]
      have t1 := r1' (a - 1)
      have t2 := r2' (a - 2)
      rw [sub_add_cancel] at t1 t2
      rw [t1, t2]
      have ya := y0 a
      have key : h (a + 1) * C1 + C1 * h (a - 1) - L * h (a + 2) - L * h (a - 2) = 2 * (C1 - L) * h a := by
        simp only [h, C1, L, E1, E2, E3, E4]
        field_simp
        ring
      linear_combination (-h a) * key
    · simp only [hessian, Matrix.of_apply, if_neg hab, planarKinematics, circ, if_neg (Ne.symm hab)]
      have t1 : (if b = a + 1 then (1 : ℂ) else 0) / (z a - z b) ^ 2 = h a * (h b * (if b = a + 1 then C1 else 0)) := by
        split_ifs with hh
        · rw [hh, r1]; ring
        · simp
      have t2 : (if a = b + 1 then (1 : ℂ) else 0) / (z a - z b) ^ 2 = h a * (h b * (if a = b + 1 then C1 else 0)) := by
        split_ifs with hh
        · rw [hh, r1']; ring
        · simp
      have t3 : (if b = a + 2 then (1 : ℂ) else 0) / (z a - z b) ^ 2 = -(h a * (h b * (if b = a + 2 then -L else 0))) := by
        split_ifs with hh
        · rw [hh, r2]; ring
        · simp
      have t4 : (if a = b + 2 then (1 : ℂ) else 0) / (z a - z b) ^ 2 = -(h a * (h b * (if a = b + 2 then -L else 0))) := by
        split_ifs with hh
        · rw [hh, r2']; ring
        · simp
      rw [sub_div, sub_div, add_div, t1, t2, t3, t4]
      ring
  have tinj : Function.Injective t := by
    unfold frameVandermonde at ht
    have c1 : t 0 ≠ t 1 := by intro h; apply ht; rw [h]; ring
    have c2 : t 0 ≠ t 2 := by intro h; apply ht; rw [h]; ring
    have c3 : t 1 ≠ t 2 := by intro h; apply ht; rw [h]; ring
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hL : ∀ x : ℂ, C1 * x + -L * (x ^ 2 - 2) - 2 * (C1 + -L) = (x - 2) * ((g + χ (-m)) - x) * L := by
    intro x
    rw [hneg]
    simp only [C1, L]
    field_simp
    ring
  have hLdef : L = g ^ 2 / ((g - 1) ^ 2 * (g + 1) ^ 2) := rfl
  clear_value L C1 h
  have hminor := circ_minor χ hχ hp m h1 h2 C1 (-L) L hL t tinj
  rw [← hg] at hminor
  rw [← hq, ← hq, ← hq, prod_mul_distrib, prod_const, card_K (by omega) m hm0 hmm] at hminor
  have hlam := prod_lambda χ hχ (by omega) m h1 h2
  rw [← hg, hneg] at hlam
  rw [hneg] at hminor ⊢
  set Λ := ∏ k ∈ univ.filter (fun k : ZMod n => k ≠ 0 ∧ k ≠ m ∧ k ≠ -m),
      ((χ k + χ (-k) - 2) * ((g + g⁻¹) - (χ k + χ (-k)))) with hΛ
  have hdet : ((hessian (planarKinematics n) z).submatrix (Subtype.val : {i // i ∉ univ.image t} → ZMod n)
      (Subtype.val : {i // i ∉ univ.image t} → ZMod n)).det =
      (∏ i : {i // ¬ i ∈ univ.image t}, h i) * ((∏ i : {i // ¬ i ∈ univ.image t}, h i) *
        (Matrix.of fun i j : {i // ¬ i ∈ univ.image t} => circ n C1 (-L) i.1 j.1).det) := by
    rw [← Matrix.det_mul_row, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp [hess]
  let e : Fin 3 ≃ {i // i ∈ univ.image t} := Equiv.ofBijective (fun b => ⟨t b, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun a b h => tinj (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
      obtain ⟨b, -, rfl⟩ := mem_image.1 hi
      exact ⟨b, rfl⟩⟩
  have hI : ∀ (_ : Fintype {i // i ∈ univ.image t}), ∏ i : {i // i ∈ univ.image t}, h i = h (t 0) * h (t 1) * h (t 2) := by
    intro _
    rw [← Equiv.prod_comp e, Fin.prod_univ_three]; rfl
  have hall := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ univ.image t) h
  rw [hI] at hall
  set hc := ∏ i : {i // ¬ i ∈ univ.image t}, h i with hhc
  set Hh := ∏ i, h i with hHh
  have Hh0 : Hh ≠ 0 := prod_ne_zero_iff.2 fun i _ => h0 i
  have hPT : (∏ i, (z (i + 1) - z i)) ^ 2 * Hh ^ 2 = ((g - 1) ^ 2 / g) ^ n := by
    have : ∏ i, h (i + 1) = Hh := Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) h
    calc _ = ∏ i, ((z i - z (i + 1)) ^ 2 * (h i * h (i + 1))) := by
          rw [prod_congr rfl (fun i _ => show (z i - z (i + 1)) ^ 2 * (h i * h (i + 1)) =
            (z (i + 1) - z i) ^ 2 * (h i * h (i + 1)) by ring), prod_mul_distrib, prod_mul_distrib, this, ← hHh,
            prod_pow, sq Hh]
      _ = _ := by rw [prod_congr rfl (fun i _ => q1 i), prod_const, card_univ, ZMod.card]
  have hred : reducedDet (planarKinematics n) z t * (n : ℂ) ^ 3 = -(Hh ^ 2 * (Λ * L ^ (n - 3))) := by
    unfold reducedDet
    rw [hdet, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 ht), ← hall]
    unfold frameVandermonde
    generalize (Matrix.of fun i j : {i // ¬ i ∈ univ.image t} => circ n C1 (-L) i.1 j.1).det = dd at hminor ⊢
    generalize Λ * L ^ (n - 3) = LL at hminor ⊢
    linear_combination hc ^ 2 * hminor
  exact final_alg n hn g L C1 Hh Λ (∏ i, (z (i + 1) - z i)) (parkeTaylor z) _ g0 s1 s2 hLdef Hh0 hPT hred hlam rfl
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708_c2.main := by
  intro n _ hn
  have hn3 : 3 ≤ n := by omega
  let χ : AddChar (ZMod n) ℂ := ZMod.stdAddChar
  have hχ : Function.Injective χ := ZMod.injective_stdAddChar
  have hp : χ.IsPrimitive := ZMod.isPrimitive_stdAddChar n
  let Y : ZMod n → ZMod n → ℂ := fun m i => χ (m * i)
  have hYn : ∀ m, SameConfiguration (Y m) (Y (-m)) := fun m => Y_neg χ m
  have good_neg : ∀ m, χ m ≠ 1 ∧ χ m ≠ -1 → χ (-m) ≠ 1 ∧ χ (-m) ≠ -1 := by
    intro m hm
    rw [AddChar.map_neg_eq_inv]
    refine ⟨fun h => hm.1 (inv_eq_one.1 h), fun h => hm.2 ?_⟩
    rw [← inv_inv (χ m), h]; norm_num
  refine ⟨?_, ?_⟩
  · -- existence of a set of representatives
    classical
    let κ : ZMod n → ZMod n := fun m => if m.val ≤ (-m).val then m else -m
    have κ1 : ∀ m, κ m = m ∨ κ m = -m := fun m => by
      simp only [κ]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have κ2 : ∀ m, κ (-m) = κ m := by
      intro m
      simp only [κ, neg_neg]
      split_ifs with h1 h2 h2
      · exact ZMod.val_injective n (le_antisymm h1 h2)
      · rfl
      · rfl
      · omega
    have κ3 : ∀ m, χ m ≠ 1 ∧ χ m ≠ -1 → χ (κ m) ≠ 1 ∧ χ (κ m) ≠ -1 := by
      intro m hm
      rcases κ1 m with h | h <;> rw [h]
      · exact hm
      · exact good_neg m hm
    have κ4 : ∀ m, SameConfiguration (Y m) (Y (κ m)) := by
      intro m
      rcases κ1 m with h | h <;> rw [h]
      · exact same_trans (hYn m) (same_symm (hYn m))
      · exact hYn m
    have κ5 : ∀ m m', κ m = m' ∨ κ m = -m' → κ m = κ m' := by
      intro m m' h
      have h' : κ (κ m) = κ m := by
        rcases κ1 m with h | h <;> rw [h]
        · exact h
        · rw [κ2, h]
      rcases h with h | h
      · rw [← h, h']
      · rw [← κ2 m', ← h, h']
    have Rsol : ∀ z ∈ (univ.filter (fun m => χ m ≠ 1 ∧ χ m ≠ -1)).image (fun m => Y (κ m)),
        IsSolution (planarKinematics n) z := by
      intro z hz
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hz
      have hm := κ3 m (mem_filter.1 hm).2
      exact Y_sol χ hn _ hm.1 hm.2
    refine ⟨(univ.filter (fun m => χ m ≠ 1 ∧ χ m ≠ -1)).image (fun m => Y (κ m)), ⟨Rsol, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨m, h1, h2, hm⟩ := classify χ hχ hn z hz
      refine ⟨Y (κ m), ⟨mem_image.2 ⟨m, mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩,
        same_trans (same_symm hm) (κ4 m)⟩, ?_⟩
      rintro r ⟨hr, hzr⟩
      obtain ⟨m', hm', rfl⟩ := mem_image.1 hr
      have hm' := κ3 m' (mem_filter.1 hm').2
      have := Y_unique χ hχ m (κ m') hm'.1 (same_trans hm hzr)
      show Y (κ m') = Y (κ m)
      rw [κ5 m' m this]
    · intro z hz
      have hz := ((sol_iff hn z).1 (Rsol z hz)).1
      have a0 := hz 0
      have a1 := hz 1
      rw [show (0 : ZMod n) + 1 = 1 by ring, show (0 : ZMod n) + 2 = 2 by ring] at a0
      rw [show (1 : ZMod n) + 1 = 2 by ring] at a1
      unfold frameVandermonde
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 a0.1.symm) (sub_ne_zero.2 a0.2.symm)) (sub_ne_zero.2 a1.1.symm)
  · intro R hR t ht
    classical
    obtain ⟨hRs, hRu⟩ := hR
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨m, h1, h2, hm⟩ := classify χ hχ hn z (hRs z hz)
      exact (value χ hχ hp hn m h1 h2 z hm (t z) (ht z hz)).1
    let val : ZMod n → ℂ := fun m => (2 - (χ m + χ (-m))) * (2 + (χ m + χ (-m))) ^ (n - 2)
    have val_neg : ∀ m, val (-m) = val m := by
      intro m; simp only [val, neg_neg]; rw [add_comm (χ (-m))]
    let S := univ.filter (fun m : ZMod n => χ m ≠ 1 ∧ χ m ≠ -1)
    have hex : ∀ m, ∃ r, (χ m ≠ 1 ∧ χ m ≠ -1) → (r ∈ R ∧ SameConfiguration (Y m) r) := by
      intro m
      by_cases hm : χ m ≠ 1 ∧ χ m ≠ -1
      · obtain ⟨r, hr, -⟩ := hRu (Y m) (Y_sol χ hn m hm.1 hm.2)
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose ρ hρ using hex
    have hfib : ∀ r ∈ R, ∑ m ∈ S with ρ m = r, val m =
        2 * (n * ((-1) ^ (n - 3) * (parkeTaylor r ^ 2 / reducedDet (planarKinematics n) r (t r)))) := by
      intro r hr
      obtain ⟨m, h1, h2, hm⟩ := classify χ hχ hn r (hRs r hr)
      have uniq : ∀ r', r' ∈ R → SameConfiguration (Y m) r' → r' = r := fun r' hr' hmr' =>
        (hRu (Y m) (Y_sol χ hn m h1 h2)).unique ⟨hr', hmr'⟩ ⟨hr, hm⟩
      have hmm : m ≠ -m := by
        intro h
        have h3 : χ m * χ m = 1 := by
          nth_rw 2 [h]; rw [AddChar.map_neg_eq_inv, mul_inv_cancel₀ (AddChar.val_isUnit χ m).ne_zero]
        rcases mul_self_eq_one_iff.1 h3 with h | h
        · exact h1 h
        · exact h2 h
      have hset : S.filter (fun m' => ρ m' = r) = {m, -m} := by
        ext m'
        simp only [S, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hm', rfl⟩
          exact Y_unique χ hχ m m' hm'.1 (same_trans hm (same_symm (hρ m' hm').2))
        · rintro (rfl | rfl)
          · exact ⟨⟨h1, h2⟩, uniq _ (hρ _ ⟨h1, h2⟩).1 (hρ _ ⟨h1, h2⟩).2⟩
          · have hm' := good_neg m ⟨h1, h2⟩
            exact ⟨hm', uniq _ (hρ _ hm').1 (same_trans (hYn m) (hρ _ hm').2)⟩
      rw [hset, sum_pair hmm, val_neg]
      have := (value χ hχ hp hn m h1 h2 r hm (t r) (ht r hr)).2
      simp only [val]
      rw [← this]; ring
    have hmaps : ∀ m ∈ S, ρ m ∈ R := fun m hm => (hρ m (mem_filter.1 hm).2).1
    have h1 := Finset.sum_fiberwise_of_maps_to hmaps val
    rw [sum_congr rfl hfib, ← mul_sum, ← mul_sum, ← mul_sum] at h1
    have h2 : ∑ m ∈ S, val m = ∑ m, val m := by
      refine sum_subset (subset_univ _) fun m _ hm => ?_
      have hm : χ m = 1 ∨ χ m = -1 := by
        by_contra h
        exact hm (mem_filter.2 ⟨mem_univ _, not_or.1 h⟩)
      simp only [val]
      rcases hm with h | h <;> rw [AddChar.map_neg_eq_inv, h]
      · norm_num
      · rw [show (2 : ℂ) + (-1 + (-1)⁻¹) = 0 by norm_num, zero_pow (by omega), mul_zero]
    rw [h2, show ∑ m, val m = 2 * n * catalan (n - 2) from
      sum_cat χ hp (n - 2) (by omega) (by omega)] at h1
    unfold biadjointAmplitude
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn0)
    linear_combination h1
