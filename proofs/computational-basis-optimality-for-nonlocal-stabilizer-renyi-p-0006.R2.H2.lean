-- Credit: @CainMinami
import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H2

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

private lemma sum_fin_lt {N M : ℕ} (hNM : N ≤ M) {α : Type*} [AddCommMonoid α]
    (f : Fin M → α) (hf : ∀ i : Fin M, ¬ i.val < N → f i = 0) :
    (∑ i : Fin M, f i) = ∑ i : Fin N, f ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ := by
  have hsub : (∑ i : Fin M, f i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < N), f i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x _ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hf x hx
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun i : Fin N => (⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro i _
    simp [i.isLt]
  · intro a _ b _ hab
    exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) hab)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨y.val, hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro i _
    rfl

private def matMul {n : ℕ} (U A : LocalMatrix n) : LocalMatrix n :=
  fun i k => ∑ j : Register n, U i j * A j k

private lemma isLocalUnitary_matMul {n : ℕ} {U A : LocalMatrix n}
    (hU : IsLocalUnitary U) (hA : IsLocalUnitary A) :
    IsLocalUnitary (matMul U A) := by
  intro j k
  unfold matMul
  have h1 : ∀ i : Register n,
      conj (∑ x : Register n, U i x * A x j) * (∑ y : Register n, U i y * A y k) =
      ∑ x : Register n, ∑ y : Register n, (conj (A x j) * A y k) * (conj (U i x) * U i y) := by
    intro i
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [map_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Register n,
      (∑ i : Register n, ∑ y : Register n, (conj (A x j) * A y k) * (conj (U i x) * U i y)) =
      ∑ y : Register n, (conj (A x j) * A y k) * (∑ i : Register n, conj (U i x) * U i y) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.mul_sum]
  simp_rw [h2]
  have h3 : ∀ x : Register n,
      (∑ y : Register n, (conj (A x j) * A y k) * (∑ i : Register n, conj (U i x) * U i y)) =
      conj (A x j) * A x k := by
    intro x
    simp_rw [hU x]
    simp
  simp_rw [h3]
  exact hA j k

private lemma localAction_localAction {nA nB : ℕ}
    (U A : LocalMatrix nA) (V B : LocalMatrix nB) (ψ : State nA nB) :
    localAction U V (localAction A B ψ) = localAction (matMul U A) (matMul V B) ψ := by
  funext a b
  unfold localAction matMul
  have hL : (∑ c : Register nA, ∑ d : Register nB,
      U a c * V b d * (∑ e : Register nA, ∑ f : Register nB, A c e * B d f * ψ e f)) =
      ∑ c : Register nA, ∑ d : Register nB, ∑ e : Register nA, ∑ f : Register nB,
        (U a c * A c e) * (V b d * B d f) * ψ e f := by
    refine Finset.sum_congr rfl ?_
    intro c _
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro f _
    ring
  have hR : (∑ e : Register nA, ∑ f : Register nB,
      (∑ c : Register nA, U a c * A c e) * (∑ d : Register nB, V b d * B d f) * ψ e f) =
      ∑ e : Register nA, ∑ f : Register nB, ∑ c : Register nA, ∑ d : Register nB,
        (U a c * A c e) * (V b d * B d f) * ψ e f := by
    refine Finset.sum_congr rfl ?_
    intro e _
    refine Finset.sum_congr rfl ?_
    intro f _
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL, hR]
  calc
    (∑ c : Register nA, ∑ d : Register nB, ∑ e : Register nA, ∑ f : Register nB,
        (U a c * A c e) * (V b d * B d f) * ψ e f)
      = ∑ c : Register nA, ∑ e : Register nA, ∑ d : Register nB, ∑ f : Register nB,
          (U a c * A c e) * (V b d * B d f) * ψ e f := by
          refine Finset.sum_congr rfl ?_; intro c _; exact Finset.sum_comm
    _ = ∑ e : Register nA, ∑ c : Register nA, ∑ d : Register nB, ∑ f : Register nB,
          (U a c * A c e) * (V b d * B d f) * ψ e f := Finset.sum_comm
    _ = ∑ e : Register nA, ∑ c : Register nA, ∑ f : Register nB, ∑ d : Register nB,
          (U a c * A c e) * (V b d * B d f) * ψ e f := by
          refine Finset.sum_congr rfl ?_; intro e _
          refine Finset.sum_congr rfl ?_; intro c _; exact Finset.sum_comm
    _ = ∑ e : Register nA, ∑ f : Register nB, ∑ c : Register nA, ∑ d : Register nB,
          (U a c * A c e) * (V b d * B d f) * ψ e f := by
          refine Finset.sum_congr rfl ?_; intro e _; exact Finset.sum_comm

private def extendMat {m n : ℕ} (M : LocalMatrix m) : LocalMatrix n :=
  fun i j =>
    if hi : i.val < 2 ^ m then
      if hj : j.val < 2 ^ m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

private lemma isLocalUnitary_extendMat {m n : ℕ} (h : m ≤ n) {M : LocalMatrix m}
    (hM : IsLocalUnitary M) : IsLocalUnitary (extendMat (n := n) M) := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  intro j k
  by_cases hj : j.val < 2 ^ m <;> by_cases hk : k.val < 2 ^ m
  · rw [sum_fin_lt hpow]
    · have hterm : ∀ i : Register m,
          conj (extendMat (n := n) M ⟨i.val, lt_of_lt_of_le i.isLt hpow⟩ j) *
            extendMat (n := n) M ⟨i.val, lt_of_lt_of_le i.isLt hpow⟩ k =
          conj (M i ⟨j.val, hj⟩) * M i ⟨k.val, hk⟩ := by
        intro i
        simp [extendMat, i.isLt, hj, hk]
      simp_rw [hterm]
      rw [hM ⟨j.val, hj⟩ ⟨k.val, hk⟩]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hjk' : (⟨j.val, hj⟩ : Register m) ≠ ⟨k.val, hk⟩ := by
          intro heq; apply hjk; exact Fin.ext (congrArg (Fin.val : Register m → ℕ) heq)
        simp [hjk, hjk']
    · intro i hi
      have hij : i ≠ j := by intro heq; subst heq; exact hi hj
      simp [extendMat, hi, hij]
  · have hjk : j ≠ k := by intro heq; subst heq; exact hk hj
    rw [if_neg hjk]
    refine Finset.sum_eq_zero ?_
    intro i _
    by_cases hi : i.val < 2 ^ m
    · simp [extendMat, hi, hk]
    · have hij : i ≠ j := by intro heq; subst heq; exact hi hj
      simp [extendMat, hi, hij]
  · have hjk : j ≠ k := by intro heq; subst heq; exact hj hk
    rw [if_neg hjk]
    refine Finset.sum_eq_zero ?_
    intro i _
    by_cases hi : i.val < 2 ^ m
    · simp [extendMat, hi, hj]
    · have hik : i ≠ k := by intro heq; subst heq; exact hi hk
      simp [extendMat, hi, hik]
  · have hterm : ∀ i : Register n,
        conj (extendMat (n := n) M i j) * extendMat (n := n) M i k =
        if i = j then (if j = k then 1 else 0) else 0 := by
      intro i
      by_cases hi : i.val < 2 ^ m
      · have hij : i ≠ j := by intro heq; subst heq; exact hj hi
        simp [extendMat, hi, hj, hk, hij]
      · by_cases hij : i = j
        · subst hij
          by_cases hjk : i = k
          · subst hjk; simp [extendMat, hi]
          · simp [extendMat, hi, hjk]
        · simp [extendMat, hi, hij]
    simp_rw [hterm]
    simp

private def padState {nA nB mA mB : ℕ} (ψ : State nA nB) : State mA mB :=
  fun a b =>
    if ha : a.val < 2 ^ nA then
      if hb : b.val < 2 ^ nB then ψ ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else 0

private lemma padState_self {nA nB : ℕ} (ψ : State nA nB) :
    padState (mA := nA) (mB := nB) ψ = ψ := by
  funext a b
  simp [padState, a.isLt, b.isLt]

private lemma padState_cbState {nA nB mA mB r : ℕ}
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ) :
    padState (mA := mA) (mB := mB) (cbState (nA := nA) (nB := nB) μ) =
      cbState (nA := mA) (nB := mB) μ := by
  funext a b
  unfold padState cbState
  by_cases ha : a.val < 2 ^ nA
  · by_cases hb : b.val < 2 ^ nB
    · simp [ha, hb]
    · simp only [ha, hb, dite_true, dite_false]
      symm
      split_ifs with h1 h2
      · exfalso; exact hb (h2 ▸ lt_of_lt_of_le h1 hrB)
      · rfl
      · rfl
  · simp only [ha, dite_false]
    have hnr : ¬ a.val < r := fun h => ha (lt_of_lt_of_le h hrA)
    simp [hnr]

private lemma localAction_extendMat_padState {nA nB mA mB : ℕ}
    (hA : nA ≤ mA) (hB : nB ≤ mB)
    (M : LocalMatrix nA) (N : LocalMatrix nB) (ψ : State nA nB) :
    localAction (extendMat (n := mA) M) (extendMat (n := mB) N)
      (padState (mA := mA) (mB := mB) ψ) =
    padState (mA := mA) (mB := mB) (localAction M N ψ) := by
  have hpowA : 2 ^ nA ≤ 2 ^ mA := Nat.pow_le_pow_right (by norm_num) hA
  have hpowB : 2 ^ nB ≤ 2 ^ mB := Nat.pow_le_pow_right (by norm_num) hB
  funext a b
  unfold localAction
  by_cases ha : a.val < 2 ^ nA
  · by_cases hb : b.val < 2 ^ nB
    · simp only [padState, ha, hb, dite_true]
      rw [sum_fin_lt hpowA]
      · refine Finset.sum_congr rfl ?_
        intro c _
        rw [sum_fin_lt hpowB]
        · refine Finset.sum_congr rfl ?_
          intro d _
          simp [extendMat, ha, hb, c.isLt, d.isLt]
        · intro d hd
          simp [hd]
      · intro c hc
        refine Finset.sum_eq_zero ?_
        intro d _
        simp [hc]
    · simp only [padState, ha, hb, dite_true, dite_false]
      refine Finset.sum_eq_zero ?_; intro c _
      refine Finset.sum_eq_zero ?_; intro d _
      by_cases hd : d.val < 2 ^ nB
      · have hbd : b ≠ d := by intro heq; subst heq; exact hb hd
        simp [extendMat, hb, hbd]
      · simp [hd]
  · simp only [padState, ha, dite_false]
    refine Finset.sum_eq_zero ?_; intro c _
    refine Finset.sum_eq_zero ?_; intro d _
    by_cases hc : c.val < 2 ^ nA
    · have hac : a ≠ c := by intro heq; subst heq; exact ha hc
      simp [extendMat, ha, hac]
    · simp [hc]

private def swapState {nA nB : ℕ} (ψ : State nA nB) : State nB nA :=
  fun b a => ψ a b

private lemma pauliExpectation_swapState {nA nB : ℕ} (ψ : State nA nB)
    (p : Fin nA → Fin 4) (q : Fin nB → Fin 4) :
    pauliExpectation (swapState ψ) q p = pauliExpectation ψ p q := by
  unfold pauliExpectation swapState
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  refine Finset.sum_congr rfl ?_
  intro d _
  ring

private lemma stabilizerPurity_swapState {nA nB : ℕ} (ψ : State nA nB) :
    stabilizerPurity (swapState ψ) = stabilizerPurity ψ := by
  unfold stabilizerPurity
  rw [Nat.add_comm nB nA, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p _
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [pauliExpectation_swapState]

private def padA1 {nA nB : ℕ} (ψ : State nA nB) : State (nA + 1) nB :=
  fun a b => if ha : a.val < 2 ^ nA then ψ ⟨a.val, ha⟩ b else 0

private lemma pauliEntry_false_false (x : Fin 4) :
    pauliEntry x false false = if x = 0 ∨ x = 3 then 1 else 0 := by
  fin_cases x <;> simp [pauliEntry]

private lemma pauliStringEntry_snoc_lt {nA : ℕ} (p : Fin nA → Fin 4) (x : Fin 4)
    (a c : Register nA) :
    pauliStringEntry (Fin.snoc p x)
      ⟨a.val, lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ nA))⟩
      ⟨c.val, lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ nA))⟩ =
    pauliStringEntry p a c * pauliEntry x false false := by
  unfold pauliStringEntry
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro i _
    simp [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last, Fin.val_last]
    rw [Nat.testBit_lt_two_pow a.isLt, Nat.testBit_lt_two_pow c.isLt]

private lemma pauliExpectation_padA1 {nA nB : ℕ} (ψ : State nA nB)
    (p : Fin nA → Fin 4) (x : Fin 4) (q : Fin nB → Fin 4) :
    pauliExpectation (padA1 ψ) (Fin.snoc p x) q =
      if x = 0 ∨ x = 3 then pauliExpectation ψ p q else 0 := by
  have hpow : 2 ^ nA ≤ 2 ^ (nA + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ nA)
  unfold pauliExpectation
  rw [sum_fin_lt hpow]
  · have hinner : ∀ a : Register nA,
      (∑ b : Register nB, ∑ c : Register (nA + 1), ∑ d : Register nB,
        conj (padA1 ψ ⟨a.val, lt_of_lt_of_le a.isLt hpow⟩ b) *
        pauliStringEntry (Fin.snoc p x) ⟨a.val, lt_of_lt_of_le a.isLt hpow⟩ c *
        pauliStringEntry q b d * padA1 ψ c d) =
      (∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB,
        (conj (ψ a b) * pauliStringEntry p a c * pauliStringEntry q b d * ψ c d)) *
        pauliEntry x false false := by
      intro a
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [sum_fin_lt hpow]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro d _
        simp only [padA1, a.isLt, c.isLt, dite_true]
        rw [pauliStringEntry_snoc_lt]
        ring
      · intro c hc
        refine Finset.sum_eq_zero ?_
        intro d _
        simp [padA1, hc]
    simp_rw [hinner, ← Finset.sum_mul, pauliEntry_false_false]
    split_ifs <;> simp
  · intro a ha
    refine Finset.sum_eq_zero ?_; intro b _
    refine Finset.sum_eq_zero ?_; intro c _
    refine Finset.sum_eq_zero ?_; intro d _
    simp [padA1, ha]

private lemma stabilizerPurity_padA1 {nA nB : ℕ} (ψ : State nA nB) :
    stabilizerPurity (padA1 ψ) = stabilizerPurity ψ := by
  unfold stabilizerPurity
  let e : ((Fin nA → Fin 4) × Fin 4) ≃ (Fin (nA + 1) → Fin 4) :=
    { toFun := fun px => Fin.snoc px.1 px.2
      invFun := fun p => (Fin.init p, p (Fin.last nA))
      left_inv := fun ⟨p, x⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun p => Fin.snoc_init_self p }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ p : Fin nA → Fin 4,
      (∑ x : Fin 4, ∑ q : Fin nB → Fin 4, (pauliExpectation (padA1 ψ) (e (p, x)) q) ^ 4) =
      2 * ∑ q : Fin nB → Fin 4, (pauliExpectation ψ p q) ^ 4 := by
    intro p
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q _
    simp only [e, Equiv.coe_fn_mk, pauliExpectation_padA1]
    rw [Fin.sum_univ_four]
    simp
    ring
  simp_rw [hsum, ← Finset.mul_sum]
  have hpow : (2 : ℝ) ^ (nA + 1 + nB) = 2 * (2 : ℝ) ^ (nA + nB) := by
    rw [show nA + 1 + nB = (nA + nB) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma padState_succ_left {nA nB mA : ℕ} (hA : nA ≤ mA) (ψ : State nA nB) :
    padState (mA := mA + 1) (mB := nB) ψ = padA1 (padState (mA := mA) (mB := nB) ψ) := by
  have hpow : 2 ^ nA ≤ 2 ^ mA := Nat.pow_le_pow_right (by norm_num) hA
  funext a b
  unfold padState padA1
  by_cases ha : a.val < 2 ^ nA
  · have ha' : a.val < 2 ^ mA := lt_of_lt_of_le ha hpow
    simp [ha, ha', b.isLt]
  · by_cases ha' : a.val < 2 ^ mA
    · simp [ha, ha']
    · simp [ha, ha']

private lemma stabilizerPurity_padState_left {nA nB mA : ℕ} (hA : nA ≤ mA) (ψ : State nA nB) :
    stabilizerPurity (padState (mA := mA) (mB := nB) ψ) = stabilizerPurity ψ := by
  induction hA with
  | refl => rw [padState_self]
  | @step k hk ih =>
    rw [padState_succ_left hk, stabilizerPurity_padA1, ih]

private lemma padState_eq_swap_pad {nA nB mA mB : ℕ} (ψ : State nA nB) :
    padState (mA := mA) (mB := mB) ψ =
      swapState (padState (mA := mB) (mB := mA) (swapState (padState (mA := mA) (mB := nB) ψ))) := by
  funext a b
  unfold padState swapState
  by_cases ha : a.val < 2 ^ nA
  · by_cases hb : b.val < 2 ^ nB
    · simp [ha, hb, a.isLt]
    · simp [ha, hb]
  · by_cases hb : b.val < 2 ^ nB
    · simp [ha, hb, a.isLt]
    · simp [ha, hb]

private lemma stabilizerPurity_padState {nA nB mA mB : ℕ}
    (hA : nA ≤ mA) (hB : nB ≤ mB) (ψ : State nA nB) :
    stabilizerPurity (padState (mA := mA) (mB := mB) ψ) = stabilizerPurity ψ := by
  rw [padState_eq_swap_pad, stabilizerPurity_swapState,
    stabilizerPurity_padState_left hB, stabilizerPurity_swapState,
    stabilizerPurity_padState_left hA]

private lemma stabilizerEntropy_padState {nA nB mA mB : ℕ}
    (hA : nA ≤ mA) (hB : nB ≤ mB) (ψ : State nA nB) :
    stabilizerEntropy (padState (mA := mA) (mB := mB) ψ) = stabilizerEntropy ψ := by
  unfold stabilizerEntropy
  rw [stabilizerPurity_padState hA hB]

end OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H2

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H2

theorem OMA.solution :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2.H2 := by
  intro nA nB r hnA hnB hrA hrB μ A U B V hA hB hU hV
  let n : ℕ := max nA nB
  have hleA : nA ≤ n := le_max_left nA nB
  have hleB : nB ≤ n := le_max_right nA nB
  refine ⟨n, le_trans hnA hleA, le_trans hrA (Nat.pow_le_pow_right (by norm_num) hleA),
    extendMat (n := n) (matMul U A), extendMat (n := n) (matMul V B),
    isLocalUnitary_extendMat hleA (isLocalUnitary_matMul hU hA),
    isLocalUnitary_extendMat hleB (isLocalUnitary_matMul hV hB), ?_, ?_⟩
  · rw [← padState_cbState (mA := n) (mB := n) hrA hrB μ, stabilizerEntropy_padState hleA hleB]
  · rw [← padState_cbState (mA := n) (mB := n) hrA hrB μ,
      localAction_extendMat_padState hleA hleB,
      stabilizerEntropy_padState hleA hleB,
      localAction_localAction]
