import OMAReductions.R_oeis_a124648_R1_H2_R1
/-!
For bases sharing a factor with ten, the seventh-power block may have
uneven frequencies. Cap each frequency at an arbitrary level u. Any
set of 9^7 blocks receives at most 9^7*u plus all mass above the cap.
The remaining estimate only uses the frequency distribution and can
choose a different threshold at each level of the sieve.
-/

namespace OMA.R_oeis_a124648_R1_H2_R1_H2_R1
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
  ∀ (B : Finset ℕ) (b : ℕ → ℕ) (I A : Finset ℕ), A ⊆ I →
    ∀ u : ℕ, ((B.filter fun n => b n ∈ A).card) ≤
      A.card*u + ∑ x ∈ I, (((B.filter fun n => b n = x).card) - u)

def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let B := fun j : ℕ => (((Ico (100^k) (100^(k+1))).filter fun n =>
      ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1))).filter fun n =>
        ∀ t : Fin (7*j), n^7/10^t.val%10 ≠ 0).filter fun n => ¬ n.Coprime 10
    let b := fun (j n : ℕ) => (n^7 / 10^(7*j)) % 10^7
    let f := fun j x => ((B j).filter fun n => b j n = x).card
    ∃ u : ℕ → ℕ, 4 * (∑ j ∈ range k, 2^j *
      (2 * (9^7 * u j + ∑ x ∈ range (10^7), (f j x - u j)) - (B j).card)) ≤ 2^k

theorem main : H1 → H2 → OMA.R_oeis_a124648_R1_H2_R1.H2 := by
  rintro bound ⟨K,cap⟩
  refine ⟨K,fun k hk => ?_⟩
  let B := fun j : ℕ => (((Ico (100^k) (100^(k+1))).filter fun n =>
    ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1))).filter fun n =>
      ∀ t : Fin (7*j), n^7/10^t.val%10 ≠ 0).filter fun n => ¬ n.Coprime 10
  let b := fun (j n : ℕ) => (n^7 / 10^(7*j)) % 10^7
  let I := range (10^7)
  let A := I.filter fun x => ∀ t : Fin 7, x/10^t.val%10 ≠ 0
  have size : A.card = 9^7 := count_zeroless_blocks 7
  have inside (j n : ℕ) : b j n ∈ I := mem_range.mpr (Nat.mod_lt _ (by decide))
  have step (j : ℕ) : B (j+1) = (B j).filter fun n => b j n ∈ A := by
    ext n
    simp only [B,A,mem_filter,inside j n,true_and,block (n^7) j]
    constructor
    · rintro ⟨⟨x,h,y⟩,cop⟩
      exact ⟨⟨⟨x,h⟩,cop⟩,y⟩
    · rintro ⟨⟨⟨x,h⟩,cop⟩,y⟩
      exact ⟨⟨x,h,y⟩,cop⟩
  obtain ⟨u,hu⟩ := cap k hk
  change 4 * (∑ j ∈ range k, 2^j*(2*(B (j+1)).card-(B j).card)) ≤ 2^k
  apply le_trans _ hu
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul_left
  rw [step,← size]
  exact bound _ _ I A (filter_subset _ _) (u j)

end OMA.R_oeis_a124648_R1_H2_R1_H2_R1

