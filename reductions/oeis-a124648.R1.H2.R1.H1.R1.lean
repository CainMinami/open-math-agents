import OMAReductions.R_oeis_a124648_R1_H2_R1
/-!
Count pairs with equal next seven-digit blocks. The sum of squared
fiber sizes counts ordered pairs, including the diagonal. Centering
the block counts and applying Cauchy-Schwarz twice controls the
entire weighted excess without any independence assumption.
-/

namespace OMA.R_oeis_a124648_R1_H2_R1_H1_R1
open Finset OMA.R_oeis_a124648_R1

private theorem block (x j : ℕ) :
    (∀ t : Fin (7*(j+1)), x/10^t.val%10 ≠ 0) ↔
      (∀ t : Fin (7*j), x/10^t.val%10 ≠ 0) ∧
      ∀ t : Fin 7, (x/10^(7*j)%10^7)/10^t.val%10 ≠ 0 := by
  have digit (y : ℕ) (t : Fin 7) : (y%10^7)/10^t.val%10 = y/10^t.val%10 := by
    have fac : 10^7 = 10^t.val * (10*10^(6-t.val)) := by
      rw [← pow_succ',← pow_add,show t.val+(6-t.val+1)=7 by omega]
    have e : y/10^t.val = (y%10^7)/10^t.val + 10*(10^(6-t.val)*(y/10^7)) := by
      conv => lhs; rw [← Nat.mod_add_div y (10^7)]
      rw [show 10^7 * (y/10^7) = 10^t.val * (10*(10^(6-t.val)*(y/10^7))) by
        rw [fac]; ring]
      rw [Nat.add_mul_div_left _ _ (by positivity)]
    rw [e,Nat.add_mul_mod_self_left]
  have eq (t : Fin 7) : (x/10^(7*j)%10^7)/10^t.val%10 = x/10^(7*j+t.val)%10 := by
    rw [digit,Nat.div_div_eq_div_mul,pow_add]
  constructor
  · intro h
    refine ⟨fun t => h ⟨t.val,by omega⟩,fun t => ?_⟩
    rw [eq]
    exact h ⟨7*j+t.val,by omega⟩
  · rintro ⟨l,r⟩ t
    by_cases lt : t.val < 7*j
    · exact l ⟨t.val,lt⟩
    have b := r ⟨t.val-7*j,by omega⟩
    rw [eq] at b
    simpa only [Nat.add_sub_of_le (le_of_not_gt lt)] using b

def H1 : Prop :=
  ∀ (k : ℕ) (I A : Finset ℕ), A ⊆ I → 2*A.card ≤ I.card →
    ∀ (B : ℕ → Finset ℕ) (b : ℕ → ℕ → ℕ),
    (∀ j n, b j n ∈ I) →
    (∀ j, B (j+1) = (B j).filter (fun n => b j n ∈ A)) →
    let f := fun j x => ((B j).filter fun n => b j n = x).card
    (∑ j ∈ range k, 2^j*(2*(B (j+1)).card-(B j).card))^2 ≤
      2^k * ∑ j ∈ range k, 2^j * (I.card * ∑ x ∈ I, (f j x)^2 - (B j).card^2)

def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let B := fun j : ℕ => (((Ico (100^k) (100^(k+1))).filter fun n =>
      ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1))).filter fun n =>
        ∀ t : Fin (7*j), n^7/10^t.val%10 ≠ 0).filter fun n => n.Coprime 10
    let b := fun (j n : ℕ) => (n^7 / 10^(7*j)) % 10^7
    let f := fun j x => ((B j).filter fun n => b j n = x).card
    16 * ∑ j ∈ range k, 2^j * (10^7 * ∑ x ∈ range (10^7), (f j x)^2 -
      (B j).card^2) ≤ 2^k

theorem main : H1 → H2 → OMA.R_oeis_a124648_R1_H2_R1.H1 := by
  rintro bound ⟨K,variance⟩
  refine ⟨K,fun k hk => ?_⟩
  let B := fun j : ℕ => (((Ico (100^k) (100^(k+1))).filter fun n =>
    ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1))).filter fun n =>
      ∀ t : Fin (7*j), n^7/10^t.val%10 ≠ 0).filter fun n => n.Coprime 10
  let b := fun (j n : ℕ) => (n^7 / 10^(7*j)) % 10^7
  let I := range (10^7)
  let A := I.filter fun x => ∀ t : Fin 7, x/10^t.val%10 ≠ 0
  have small : 2*A.card ≤ I.card := by
    have h : A.card = 9^7 := count_zeroless_blocks 7
    rw [h,show I.card = 10^7 from card_range _]
    decide
  have inside (j n : ℕ) : b j n ∈ I := mem_range.mpr (Nat.mod_lt _ (by decide))
  have step (j : ℕ) : B (j+1) = (B j).filter fun n => b j n ∈ A := by
    ext n
    simp only [B,A,mem_filter,inside j n,true_and,block (n^7) j]
    constructor
    · rintro ⟨⟨x,h,y⟩,cop⟩
      exact ⟨⟨⟨x,h⟩,cop⟩,y⟩
    · rintro ⟨⟨⟨x,h⟩,cop⟩,y⟩
      exact ⟨⟨x,h,y⟩,cop⟩
  have h := bound k I A (filter_subset _ _) small B b inside step
  rw [show I.card = 10^7 from card_range _] at h
  let E := ∑ j ∈ range k, 2^j*(2*(B (j+1)).card-(B j).card)
  change 4*E ≤ 2^k
  have le : (4*E)^2 ≤ (2^k)^2 := by
    rw [mul_pow,sq (2^k)]
    refine (Nat.mul_le_mul_left (4^2) h).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (variance k hk)
  by_contra! bad
  exact le.not_gt (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0))

end OMA.R_oeis_a124648_R1_H2_R1_H1_R1

