import OMAReductions.R_e_pm_nc_R1

-- Reduction e-pm-nc.R1.H2.R1 of step e-pm-nc.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_e_pm_nc_R1_H2_R1

open OMA.S_e_pm_nc
open scoped Classical Polynomial
open Polynomial

-- A signed form of Kronecker substitution. Rounding before reducing
-- modulo two prevents negative low coefficients from borrowing a bit.
private theorem base_bound (n : ℕ) : 2 * (n.factorial : ℤ) < 2^(n*n+2) := by
  have h : n.factorial ≤ 2^(n*n) :=
    (Nat.factorial_le_pow n).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le _)
  have hi : (n.factorial : ℤ) ≤ 2^(n*n) := by exact_mod_cast h
  rw [pow_add]
  have hp : 0 < (2:ℤ)^(n*n) := by positivity
  linarith

private theorem signed_round {α : Type*} [Fintype α] (s : α → ℤˣ) (P : α → Prop)
    (m : α → ℕ) (k : ℕ) (B : ℤ) (hb : 2 * (Fintype.card α : ℤ) < B) :
    let D := ∑ p, if P p then (s p : ℤ) * B^(m p) else 0
    (2*D + B^k) / (2*B^k) =
      ∑ p, if P p ∧ k ≤ m p then (s p : ℤ) * B^(m p - k) else 0 := by
  let a := fun p => if P p then (s p : ℤ) * B^(m p) else 0
  let q := fun p => if P p ∧ k ≤ m p then (s p : ℤ) * B^(m p - k) else 0
  have hpos : 0 < B := by omega
  have hex (p : α) (hp : k ≤ m p) : a p = q p * B^k := by
    by_cases h : P p
    · simp only [a, q, if_pos h, if_pos (And.intro h hp), mul_assoc, ← pow_add, Nat.sub_add_cancel hp]
    · simp [a,q,h]
  have hd : 2 * |(∑ p, a p) - (∑ p, q p)*B^k| < B^k := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    cases k with
    | zero =>
      have hz : ∀ p, a p - q p * B^0 = 0 := fun p => sub_eq_zero.mpr (hex p (Nat.zero_le _))
      simp only [hz, Finset.sum_const_zero]
      norm_num
    | succ j =>
      have ht (p : α) : |a p - q p * B^(j+1)| ≤ B^j := by
        by_cases he : j+1 ≤ m p
        · rw [hex p he, sub_self, abs_zero]
          positivity
        have hu : B^(m p) ≤ B^j := pow_le_pow_right₀ (by omega) (by omega)
        have hq : q p = 0 := if_neg (fun h => he h.2)
        rw [hq, zero_mul, sub_zero]
        by_cases h : P p
        · rw [show a p = (s p : ℤ) * B^(m p) from if_pos h, abs_mul]
          have h1 : |(s p : ℤ)| = 1 := by
            rcases Int.units_eq_one_or (s p) with h'|h' <;> simp [h']
          rw [h1, one_mul, abs_of_pos (by positivity)]
          exact hu
        · rw [show a p = 0 from if_neg h, abs_zero]
          positivity
      have hs := (Finset.abs_sum_le_sum_abs (fun p => a p - q p * B^(j+1)) Finset.univ).trans
        (Finset.sum_le_sum fun p _ => ht p)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      have hm := mul_lt_mul_of_pos_right hb (show 0 < B^j by positivity)
      rw [pow_succ B j] at hs ⊢
      linarith
  change (2 * (∑ p, a p) + B^k) / (2 * B^k) = ∑ p, q p
  rw [Int.ediv_eq_iff_of_pos (by positivity)]
  have h₁ := le_abs_self ((∑ p, a p) - (∑ p, q p)*B^k)
  have h₂ := neg_le_abs ((∑ p, a p) - (∑ p, q p)*B^k)
  constructor <;> linarith

private theorem signed_bit {α : Type*} [Fintype α] (s : α → ℤˣ) (P : α → Prop)
    (m : α → ℕ) (k : ℕ) (B : ℤ) (hb : 2 * (Fintype.card α : ℤ) < B)
    (heven : (B : ZMod 2) = 0) :
    let D := ∑ p, if P p then (s p : ℤ) * B^(m p) else 0
    (((2*D+B^k)/(2*B^k) : ℤ) : ZMod 2) =
      ∑ p, if P p ∧ k = m p then (1 : ZMod 2) else 0 := by
  refine (congrArg (fun z : ℤ => (z : ZMod 2)) (signed_round s P m k B hb)).trans ?_
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hs : ((s p : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (s p) with h|h
    · simp [h]
    · simp [h, ZMod.neg_eq_self_mod_two]
  by_cases h : P p ∧ k ≤ m p
  · rw [if_pos h, Int.cast_mul, hs, one_mul, Int.cast_pow, heven]
    rcases h.2.eq_or_lt with heq|hlt
    · simp [heq, h.1]
    · rw [zero_pow (by omega), if_neg (fun H => hlt.ne H.2)]
  · rw [if_neg h, if_neg (fun H => h ⟨H.1,H.2.le⟩), Int.cast_zero]

-- The bound only uses the number of permutation terms. No degree
-- bound or symmetry is needed for the recovery identity itself.
set_option maxHeartbeats 440000 in
theorem rounded_coeff {n : ℕ} (P : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℕ) (k : ℕ) :
    let B : ℤ := 2^(n*n+2)
    let D := Matrix.det (Matrix.of fun i j => if P i j then B^(w i j) else 0)
    (((2*D+B^k)/(2*B^k) : ℤ) : ZMod 2) =
      (Matrix.det (Matrix.of fun i j => if P i j then (X : (ZMod 2)[X])^(w i j) else 0)).coeff k := by
  intro B D
  let ok := fun p : Equiv.Perm (Fin n) => ∀ i, P (p i) i
  let m := fun p : Equiv.Perm (Fin n) => ∑ i, w (p i) i
  have he : D = ∑ p : Equiv.Perm (Fin n),
      @ite ℤ (ok p) (Classical.propDecidable _) ((Equiv.Perm.sign p : ℤ) * B^(m p)) 0 := by
    unfold D
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro p _
    simp only [Matrix.of_apply, Finset.prod_ite_zero, Finset.mem_univ, true_implies]
    by_cases h : ∀ i, P (p i) i
    · simp [ok, h, Finset.prod_pow_eq_pow_sum, m]
    · simp [ok, h]
  have hB : 2 * (Fintype.card (Equiv.Perm (Fin n)) : ℤ) < B := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact base_bound n
  have heven : (B : ZMod 2) = 0 := by
    change ((2^(n*n+2) : ℤ) : ZMod 2) = 0
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)]
  rw [he, OMA.R_e_pm_nc_R1.det_entry_coeff]
  refine (signed_bit (fun p => Equiv.Perm.sign p) ok m k B hB heven).trans ?_
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ok p ∧ k = m p
  · rw [if_pos h, if_pos (show (∀ i, P (p i) i) ∧ k = ∑ i, w (p i) i from h)]
  · rw [if_neg h, if_neg (show ¬ ((∀ i, P (p i) i) ∧ k = ∑ i, w (p i) i) from h)]

-- Source for the trial layout and the coefficient identity used above
-- https://github.com/lefttosolve2/open-math-agents/pull/420265 by @MonMothma1ABY
-- The stream uses a marker job (none) and coefficient jobs (k,E).
-- E i j = 0 masks an edge. A positive entry encodes exponent E i j - 1.
def H1 : Prop :=
  ∀ (W : ∀ n, List (Fin n → Fin n → ℕ)) (d : ℕ) (M : Machine) (b : ℕ),
  (∀ n, (W n).length ≤ (n+2)^d ∧
    (∀ w ∈ W n, ∀ i j, w i j = w j i ∧ w i j ≤ (n+2)^d) ∧
    ∃ t, let a := run M (List.replicate n true) t;
         a.halted = some true ∧ a.visited.card ≤ (b+1)*(Nat.log2 (n+2)+1) ∧
         a.output = (W n).flatMap fun w => true :: (List.finRange n).flatMap fun i =>
           (List.finRange n).flatMap fun j => codeNat (w i j)) →
  ∃ (J : ∀ n, List (Option (ℕ × (Fin n → Fin n → ℕ)))) (T : Machine) (c : ℕ),
    (∀ n, ∃ t, let a := run T (List.replicate n true) t;
       a.halted = some true ∧ a.visited.card ≤ (c+1)*(Nat.log2 (n+2)+1) ∧
       a.output.length ≤ (c+1)*(n+2)^c ∧
       a.output = (J n).flatMap fun
         | none => [false]
         | some (k,E) => true :: (codeNat k ++ (List.finRange n).flatMap fun i =>
             (List.finRange n).flatMap fun j => codeNat (E i j))) ∧
    ∀ n, let R := 2*(n+2)*((n+2)^d+1);
      J n = (W n).flatMap fun w =>
      (List.range R).flatMap fun s => (List.range R).flatMap fun x =>
      (List.range (R^3)).flatMap fun k => none :: (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => some (k, fun i j =>
        if (j = u → i = v) ∧ (i = u → j = v) then
          R^2 * w i j + (i.val*x^j.val + j.val*x^i.val) % (s+1) + 1 else 0)

-- Generic integer determinant circuit on any polynomial-length stream of
-- unary descriptions. The divisor is a power of two, including for k = 0.
def H2 : Prop :=
  ∀ (J : ∀ n, List (Option (ℕ × (Fin n → Fin n → ℕ)))) (T : Machine) (c : ℕ),
  (∀ n, ∃ t, let a := run T (List.replicate n true) t;
       a.halted = some true ∧ a.visited.card ≤ (c+1)*(Nat.log2 (n+2)+1) ∧
       a.output.length ≤ (c+1)*(n+2)^c ∧
       a.output = (J n).flatMap fun
         | none => [false]
         | some (k,E) => true :: (codeNat k ++ (List.finRange n).flatMap fun i =>
             (List.finRange n).flatMap fun j => codeNat (E i j))) →
  ∃ (D : ℕ → Circuit) (N : Machine) (B e l : ℕ), (∀ n, ∃ t, let a := run N (List.replicate n true) t;
            a.halted = some true ∧ a.output = encodeCircuit (D n) ∧
            a.visited.card ≤ (B+1)*(Nat.log2 (n+2)+1) ∧
            (D n).Valid (n*n) ∧ (D n).gates.length ≤ (B+1)*(n+2)^e ∧
            circuitDepth (D n) ≤ (B+1)*(Nat.log2 (n+2)+1)^l ∧
            (D n).outs.length ≤ (B+1)*(n+2)^e) ∧
  ∀ n (G : SimpleGraph (Fin n)),
    evalCircuit (D n) (adjBits G) = (J n).map fun
      | none => true
      | some (k,E) =>
        let b : ℤ := 2^(n*n+2)
        let z := Matrix.det (Matrix.of fun i j =>
          @ite _ (G.Adj j i ∧ 0 < E i j) (Classical.propDecidable _) (b^(E i j - 1)) 0)
        decide ((((2*z+b^k)/(2*b^k) : ℤ) : ZMod 2) = 1)

theorem main : H1 → H2 → OMA.R_e_pm_nc_R1.H2 := by
  intro stream evaluate W d M b hw
  obtain ⟨J,T,c,ht,hj⟩ := stream W d M b hw
  obtain ⟨D,N,B,e,l,hc,hd⟩ := evaluate J T c ht
  refine ⟨D,N,B,e,l,hc,?_⟩
  intro n G R
  rw [hd, hj]
  simp only [List.map_flatMap, List.map_cons, List.map_map]
  apply List.flatMap_congr
  intro w _
  apply List.flatMap_congr
  intro s _
  apply List.flatMap_congr
  intro x _
  apply List.flatMap_congr
  intro k _
  congr 1
  apply List.flatMap_congr
  intro u _
  apply List.map_congr_left
  intro v _
  let L := fun i j : Fin n => (j = u → i = v) ∧ (i = u → j = v)
  let m := fun i j : Fin n => R^2 * w i j + (i.val*x^j.val + j.val*x^i.val) % (s+1)
  let E := fun i j => if L i j then m i j + 1 else 0
  have he := rounded_coeff (fun i j => G.Adj j i ∧ 0 < E i j) (fun i j => E i j - 1) k
  have hm : (Matrix.of fun i j : Fin n =>
      @ite _ (G.Adj j i ∧ 0 < E i j) (Classical.propDecidable _)
        ((X : (ZMod 2)[X])^(E i j-1)) 0) =
      (Matrix.of fun i j : Fin n => @ite _ (G.Adj j i ∧ L i j) (Classical.propDecidable _)
        ((X : (ZMod 2)[X])^(m i j)) 0) := by
    ext i j
    by_cases h : L i j <;> simp [E,h]
  have hh := he.trans (congrArg (fun A => (Matrix.det A).coeff k) hm)
  exact decide_eq_decide.mpr (iff_of_eq (congrArg (fun z => z = 1) hh))

end OMA.R_e_pm_nc_R1_H2_R1
