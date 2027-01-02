import OMAStatements.S_oeis_a139262_c2

/-!
# A139262: proof

Let N(n) be the number of ordered pairs of incomparable vertices over all forests with n vertices, so
N = 2a. Splitting off the first tree gives
N(n+1) = sum over i + j = n of N(i) C(j) + C(i) N(j) + 2 j (i+1) C(i) C(j), with C the Catalan numbers.
With power series C, R = sum binomial(2n,n) x^n and S = 1 - 2xC one has S^2 = 1 - 4x and R S = 1, and
the recursion becomes N S = 2x R (R - C). Hence N = (xR)' - R^2, which is Bergot's formula.
-/

namespace OMA.P_oeis_a139262_c2

open Finset OMA.S_oeis_a139262_c2

noncomputable instance fin : (t : BinaryTree Unit) → Fintype (V t)
  | .nil => inferInstanceAs (Fintype Empty)
  | .node _ c s =>
    letI := fin c
    letI := fin s
    inferInstanceAs (Fintype (Option (V c) ⊕ V s))

lemma card_V (t : BinaryTree Unit) : Fintype.card (V t) = t.numNodes := by
  induction t with
  | nil => rfl
  | node u c s hc hs =>
    show Fintype.card (Option (V c) ⊕ V s) = _
    rw [Fintype.card_sum, Fintype.card_option, hc, hs, BinaryTree.numNodes]; ring

open Classical in
/-- ordered pairs of incomparable vertices -/
noncomputable def P (t : BinaryTree Unit) : ℕ :=
  ∑ x : V t, ∑ y : V t, if ¬ Anc t x y ∧ ¬ Anc t y x then 1 else 0

lemma anc_refl (t : BinaryTree Unit) (x : V t) : Anc t x x := by
  induction t with
  | nil => trivial
  | node u c s hc hs =>
    rcases x with (_ | x) | x
    · trivial
    · exact hc x
    · exact hs x

lemma P_nil : P .nil = 0 := rfl

lemma P_node (u : Unit) (c s : BinaryTree Unit) :
    P (.node u c s) = P c + P s + 2 * (s.numNodes * (c.numNodes + 1)) := by
  classical
  have h : P (.node u c s) = ∑ x : Option (V c) ⊕ V s, ∑ y : Option (V c) ⊕ V s,
      if ¬ Anc (.node u c s) x y ∧ ¬ Anc (.node u c s) y x then 1 else 0 := rfl
  rw [h]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Anc, not_true, not_false_iff,
    and_false, and_true, if_false, if_true, sum_const_zero, zero_add, add_zero, sum_const,
    card_univ, smul_eq_mul, mul_one, sum_add_distrib, Fintype.card_option, card_V]
  unfold P
  ring_nf
  congr!

lemma two_antichains (t : BinaryTree Unit) : 2 * antichains t = P t := by
  classical
  let A : Finset (V t × V t) := univ.filter fun p => ¬ Anc t p.1 p.2 ∧ ¬ Anc t p.2 p.1
  have hP : P t = A.card := by
    rw [card_filter, ← univ_product_univ, sum_product]; rfl
  have hne : ∀ p ∈ A, p.1 ≠ p.2 := by
    intro p hp e
    have h := (mem_filter.1 hp).2.1
    rw [← e] at h
    exact h (anc_refl t _)
  let B : Finset (Set (V t)) := A.image fun p => {p.1, p.2}
  have hB : {s : Set (V t) | s.ncard = 2 ∧ IsAntichain (Anc t) s} = (B : Set (Set (V t))) := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_coe, B, mem_image]
    constructor
    · rintro ⟨h2, ha⟩
      obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 h2
      refine ⟨(x, y), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩
      · exact ha (by simp) (by simp) hxy
      · exact ha (by simp) (by simp) hxy.symm
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Set.ncard_pair (hne p hp), ?_⟩
      have h := (mem_filter.1 hp).2
      intro x hx y hy hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h.1
      · exact h.2
      · exact absurd rfl hxy
  unfold antichains
  rw [hB, Set.ncard_coe_finset, hP, card_eq_sum_card_image (fun p : V t × V t => ({p.1, p.2} : Set (V t))) A,
    sum_const_nat (m := 2), mul_comm]
  intro s hs
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
  have h := (mem_filter.1 hp).2
  have : A.filter (fun q => ({q.1, q.2} : Set (V t)) = {p.1, p.2}) = {(p.1, p.2), (p.2, p.1)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq, Set.pair_eq_pair_iff]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨mem_filter.2 ⟨mem_univ _, h.2, h.1⟩, Or.inr ⟨rfl, rfl⟩⟩
  rw [this, card_pair]
  intro e
  exact hne p hp (congrArg Prod.fst e)

/-! ### Recursion -/

noncomputable def N (n : ℕ) : ℕ := ∑ t ∈ BinaryTree.treesOfNumNodesEq n, P t

lemma two_a (n : ℕ) : 2 * a n = N n := by
  unfold a N
  rw [mul_sum]
  exact sum_congr rfl fun t _ => two_antichains t

lemma sum_trees (f : BinaryTree Unit → ℕ) (n : ℕ) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq (n + 1), f t =
      ∑ ij ∈ antidiagonal n, ∑ c ∈ BinaryTree.treesOfNumNodesEq ij.1,
        ∑ s ∈ BinaryTree.treesOfNumNodesEq ij.2, f (.node () c s) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    unfold BinaryTree.pairwiseNode
    rw [sum_map, sum_product]
    rfl
  · intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    unfold BinaryTree.pairwiseNode at h1 h2
    obtain ⟨⟨c, s⟩, h3, rfl⟩ := mem_map.1 h1
    obtain ⟨⟨c', s'⟩, h4, e⟩ := mem_map.1 h2
    have e' : BinaryTree.node () c' s' = BinaryTree.node () c s := e
    injection e' with _ e1 e2
    subst e1 e2
    simp only [mem_product, BinaryTree.mem_treesOfNumNodesEq] at h3 h4
    exact hij (Prod.ext (h3.1.symm.trans h4.1) (h3.2.symm.trans h4.2))

lemma N_zero : N 0 = 0 := by
  unfold N
  rw [BinaryTree.treesOfNumNodesEq_zero, sum_singleton, P_nil]

lemma N_succ (n : ℕ) : N (n + 1) = ∑ ij ∈ antidiagonal n,
    (N ij.1 * catalan ij.2 + catalan ij.1 * N ij.2 +
      2 * ((ij.1 + 1) * catalan ij.1 * (ij.2 * catalan ij.2))) := by
  unfold N
  rw [sum_trees]
  refine sum_congr rfl fun ij _ => ?_
  have h : ∀ c ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ s ∈ BinaryTree.treesOfNumNodesEq ij.2,
      P (.node () c s) = P c * catalan ij.2 + ∑ s ∈ BinaryTree.treesOfNumNodesEq ij.2, P s +
        catalan ij.2 * (2 * (ij.2 * (ij.1 + 1))) := by
    intro c hc
    rw [BinaryTree.mem_treesOfNumNodesEq] at hc
    have h2 : ∀ s ∈ BinaryTree.treesOfNumNodesEq ij.2,
        P (.node () c s) = P c + P s + 2 * (ij.2 * (ij.1 + 1)) := by
      intro s hs
      rw [BinaryTree.mem_treesOfNumNodesEq] at hs
      rw [P_node, hc, hs]
    rw [sum_congr rfl h2, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
      BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    simp only [smul_eq_mul]; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← sum_mul,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  simp only [smul_eq_mul]; ring

/-! ### Power series -/

open PowerSeries

noncomputable def cS : PowerSeries ℚ := PowerSeries.mk fun n => (catalan n : ℚ)
noncomputable def rS : PowerSeries ℚ := PowerSeries.mk fun n => (n.centralBinom : ℚ)
noncomputable def nS : PowerSeries ℚ := PowerSeries.mk fun n => (N n : ℚ)

lemma cat_mul (n : ℕ) : ((n : ℚ) + 1) * catalan n = n.centralBinom := by
  exact_mod_cast succ_mul_catalan_eq_centralBinom n

lemma cS_eq : cS = 1 + X * (cS * cS) := by
  ext n
  rcases n with _ | n
  · simp [cS]
  · rw [map_add, coeff_succ_X_mul, coeff_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
    simp only [cS, coeff_mk]
    rw [catalan_succ']
    push_cast; rfl

lemma d_xC : derivative ℚ (X * cS) = rS := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  simp only [cS, rS, coeff_mk]
  rw [← cat_mul]; ring

lemma d_xR : derivative ℚ (X * rS) = PowerSeries.mk fun n => ((n : ℚ) + 1) * n.centralBinom := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  simp only [rS, coeff_mk]; ring

lemma two_ne : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm] at this
  simp at this

lemma S_sq : (1 - 2 * (X * cS)) ^ 2 = 1 - 4 * X := by
  linear_combination (-4 * X) * cS_eq

lemma d_two : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C

lemma d_four : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C

lemma d_S : derivative ℚ (1 - 2 * (X * cS)) = -(2 * rS) := by
  rw [map_sub, derivative_one, Derivation.leibniz, d_xC, d_two]
  simp only [smul_eq_mul]; ring

lemma R_S : rS * (1 - 2 * (X * cS)) = 1 := by
  have h := congrArg (derivative ℚ) S_sq
  rw [pow_two, Derivation.leibniz, d_S, map_sub, Derivation.leibniz, d_four, derivative_X,
    derivative_one] at h
  simp only [smul_eq_mul] at h
  have h4 : (2 * 2 : PowerSeries ℚ) * (rS * (1 - 2 * (X * cS)) - 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd (mul_self_eq_zero.1 h5) two_ne
  · exact sub_eq_zero.1 h5

lemma R_sq : rS ^ 2 * (1 - 4 * X) = 1 := by
  rw [← S_sq, ← mul_pow, R_S, one_pow]

lemma R_sq_coeff : rS ^ 2 = PowerSeries.mk fun n => (4 : ℚ) ^ n := by
  have h : (PowerSeries.mk fun n => (4 : ℚ) ^ n) * (1 - 4 * X) = 1 := by
    have e : (PowerSeries.mk fun n => (4 : ℚ) ^ n) * (1 - 4 * X) =
        (PowerSeries.mk fun n => (4 : ℚ) ^ n) -
          C (4 : ℚ) * (X * PowerSeries.mk fun n => (4 : ℚ) ^ n) := by
      rw [show (C (4 : ℚ) : PowerSeries ℚ) = 4 from map_ofNat C 4]; ring
    rw [e]
    ext n
    rcases n with _ | n
    · simp
    · rw [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one,
        if_neg (Nat.succ_ne_zero n), pow_succ]; ring
  calc rS ^ 2 = rS ^ 2 * ((PowerSeries.mk fun n => (4 : ℚ) ^ n) * (1 - 4 * X)) := by rw [h, mul_one]
    _ = (rS ^ 2 * (1 - 4 * X)) * PowerSeries.mk fun n => (4 : ℚ) ^ n := by ring
    _ = _ := by rw [R_sq, one_mul]

lemma d_R : derivative ℚ rS = 2 * rS ^ 3 := by
  have h := congrArg (derivative ℚ) R_S
  rw [Derivation.leibniz, d_S, derivative_one] at h
  simp only [smul_eq_mul] at h
  linear_combination rS * h - (derivative ℚ rS) * R_S

lemma xdC : rS - cS = PowerSeries.mk fun n => (n : ℚ) * catalan n := by
  ext n
  rw [map_sub]
  simp only [cS, rS, coeff_mk]
  rw [← cat_mul]; ring

lemma nS_eq : nS = X * (nS * cS + cS * nS + 2 * (rS * (rS - cS))) := by
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm, xdC]
  ext n
  rcases n with _ | n
  · simp [nS, N_zero]
  · rw [coeff_succ_X_mul, map_add, map_add, coeff_C_mul, coeff_mul, coeff_mul, coeff_mul, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    simp only [nS, cS, rS, coeff_mk]
    rw [N_succ]
    push_cast
    refine sum_congr rfl fun ij _ => ?_
    rw [← cat_mul]

lemma nS_closed : nS = derivative ℚ (X * rS) - rS ^ 2 := by
  have h1 : derivative ℚ (X * rS) = rS + 2 * X * rS ^ 3 := by
    rw [Derivation.leibniz, d_R, derivative_X]
    simp only [smul_eq_mul]; ring
  rw [h1]
  linear_combination rS * nS_eq - (nS - rS) * R_S

lemma N_eq (n : ℕ) : (N n : ℚ) = ((n : ℚ) + 1) * n.centralBinom - 4 ^ n := by
  have h := congrArg (coeff n) nS_closed
  rw [map_sub, d_xR, R_sq_coeff] at h
  simpa only [nS, coeff_mk] using h

lemma bergot (n : ℕ) : 2 * (a n : ℤ) = ((n : ℤ) + 1) * (n.centralBinom : ℤ) - 4 ^ n := by
  have h := N_eq n
  rw [← two_a] at h
  exact_mod_cast h

end OMA.P_oeis_a139262_c2

open OMA.S_oeis_a139262_c2 OMA.P_oeis_a139262_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a139262_c2.main := by
  refine ⟨bergot, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have h0 := bergot m
  have h1 := bergot (m + 1)
  have h2 := bergot (m + 2)
  have c1 : ((m : ℤ) + 1) * ((m + 1).centralBinom : ℤ) = 2 * (2 * m + 1) * (m.centralBinom : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have c2 : ((m : ℤ) + 2) * ((m + 2).centralBinom : ℤ) =
      2 * (2 * m + 3) * ((m + 1).centralBinom : ℤ) := by
    have := Nat.succ_mul_centralBinom_succ (m + 1)
    have h : ((m : ℤ) + 1 + 1) * ((m + 1 + 1).centralBinom : ℤ) =
      2 * (2 * (m + 1) + 1) * ((m + 1).centralBinom : ℤ) := by exact_mod_cast this
    linear_combination h
  push_cast at h0 h1 h2 ⊢
  have goal2 : 2 * (((m : ℤ) + 2) * ((m : ℤ) + 2 - 2) * a (m + 2) +
      2 * (-4 * ((m : ℤ) + 2) ^ 2 + 9 * ((m : ℤ) + 2) - 3) * a (m + 1) +
      8 * ((m : ℤ) + 2 - 1) * (2 * ((m : ℤ) + 2) - 3) * a m) = 0 := by
    linear_combination ((m : ℤ) + 2) * m * h2 + 2 * (-4 * ((m : ℤ) + 2) ^ 2 + 9 * ((m : ℤ) + 2) - 3) * h1 +
      8 * ((m : ℤ) + 1) * (2 * m + 1) * h0 + (m : ℤ) * (m + 3) * c2 -
      4 * (m + 1) * (m + 1) * c1
  linarith
