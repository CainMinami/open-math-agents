import OMAStatements.S_arxiv_1912_10365_c2
open Polynomial OMA.S_arxiv_1912_10365_c2
namespace ShenWitness
abbrev K := ZMod 2
noncomputable def V : K[X] := X ^ 2 + (X + C 1)
lemma deg : V.natDegree = 2 := by
  unfold V
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_add_C, natDegree_X_pow]; decide
lemma mon : V.Monic := by
  apply (monic_X_pow 2).add_of_left
  rw [degree_X_add_C, degree_X_pow]; norm_num
lemma irr : Irreducible V := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
  intro x
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl <;> simp [IsRoot, V, CharTwo.add_self_eq_zero]

lemma binary (f : K → K[X]) : ∑ a, f a = f 0 + f 1 := by
  rw [show (Finset.univ : Finset K) = {0,1} by decide]
  simp

lemma ordinary (d : ℕ) : ordinaryPowerSum K 1 (d+1) = (2^d : ℕ) • (1 : K[X]) := by
  unfold ordinaryPowerSum
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => K)), Fintype.sum_prod_type,
      Finset.sum_comm]
  have h (b : Fin d → K) : (∑ a : K, (X ^ (d+1) +
      ∑ j : Fin (d+1), monomial j.val (Fin.cons a b j) : K[X]) ^ 1) = 1 := by
    rw [binary]
    simp [Fin.sum_univ_succ, monomial_zero_left]
    grind [CharTwo.add_self_eq_zero]
  change (∑ b : Fin d → K, ∑ a : K, (X ^ (d+1) +
      ∑ j : Fin (d+1), monomial j.val (Fin.cons a b j) : K[X]) ^ 1) = _
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, K, ZMod.card]

def negOne : AdicExponent 2 (2^1) V.natDegree where
  rep := fun _ => 1
  reduced := by
    intro n
    simp [modulus, deg]
    have := Nat.two_pow_pos n
    omega
  compatible := by
    intro n
    apply Nat.mod_eq_of_lt
    simp [modulus, deg]
    have := Nat.two_pow_pos n
    omega

lemma unique (m : ℕ) (hm : isNonpositiveInteger negOne m) : m = 1 := by
  have h := hm m
  rw [Nat.mod_eq_of_lt (by
    simp [modulus, deg]
    have := Nat.lt_two_pow_self (n := m)
    omega)] at h
  exact h.symm

lemma nontrivial : ¬ trivialZero (f := 1) (fun _ : Fin 3 => negOne) := by
  rintro (⟨i,m,hm,j,hj,h⟩ | ⟨i,j,m,l,_,hm,_,hi,⟨k,hk,h⟩,_⟩)
  · rw [unique m hm, show j = 0 by omega, deg] at h
    fin_cases i <;> revert h <;> decide
  · rw [unique m hm, show k = 0 by omega] at h
    rw [deg] at hi
    fin_cases i <;> revert h hi <;> decide

lemma zeroValue : integerValue V [1,1,1] = 0 := by
  have a : ordinaryPowerSum K 1 0 = 1 := by simp [ordinaryPowerSum]
  have b : ordinaryPowerSum K 1 1 = 1 := by simpa using ordinary 0
  have c : ordinaryPowerSum K 1 2 = 0 := by
    rw [ordinary 1, pow_one, two_smul, CharTwo.add_self_eq_zero]
  have e : ordinaryPowerSum K 1 3 = 0 := by
    rw [ordinary 2, pow_succ, mul_smul, two_smul, CharTwo.add_self_eq_zero, smul_zero]
  simp [integerValue, deg, nestedSum, Finset.sum_range_succ, powerSum, a,b,c,e,
    CharTwo.add_self_eq_zero]

end ShenWitness
open ShenWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_10365_c2.main) := by
  intro H
  have hz : vanishes (p := 2) (q := 2^1) V (fun _ : Fin 3 => negOne) := by
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change V ^ k ∣ integerValue V [1,1,1]
    rw [zeroValue]
    exact dvd_zero _
  have h := (H K 2 1 Nat.prime_two (by decide) (by simp [K, ZMod.card])
    V mon irr (by rw [deg]; decide) 3 (by decide) (fun _ => negOne)).mp hz
  exact h.elim (fun x => nontrivial x.2) (fun x => by have := x.1; omega)
