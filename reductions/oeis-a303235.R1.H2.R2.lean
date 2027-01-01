import OMAReductions.R_oeis_a303235_R1

/-!
# A two-stage sieve for sums of two powers and two triangular numbers
-- Credit: @djinyus
-- Source: https://oeis.org/A303235 (the 4m+1 transformation)

A failed exponent pair costs at least two distinct prime divisors
congruent to 3 modulo 4. A single such divisor may occur, since
its exponent is then even. Count the cost after removing pairs with
a small such divisor. The resulting lower bound counts distinct pairs.
-/

namespace OMA.R_oeis_a303235_R1_H2_R2
open Finset

theorem sq_mod (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
  rw [sq,Nat.mul_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  generalize x%4 = r at *
  interval_cases r <;> decide

theorem triangles {m x y : ℕ} (e : 4*m+1 = x^2+y^2) (le : y ≤ x) :
    ∃ a b : ℕ, m = a*(a+1)/2+b*(b+1)/2 := by
  have v := sq_mod x
  have w := sq_mod y
  have px : x%2 = x^2%2 := by
    rw [sq,Nat.mul_mod]
    have := Nat.mod_lt x (by decide : 0 < 2)
    generalize x%2 = r at *
    interval_cases r <;> decide
  have py : y%2 = y^2%2 := by
    rw [sq,Nat.mul_mod]
    have := Nat.mod_lt y (by decide : 0 < 2)
    generalize y%2 = r at *
    interval_cases r <;> decide
  let a := (x+y)/2
  let b := (x-y)/2
  have ha : x+y = 2*a+1 := by unfold a; omega
  have hb : x = y+2*b+1 := by unfold b; omega
  have ea : 2 ∣ a*(a+1) := by
    rcases (show 2 ∣ a ∨ 2 ∣ a+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have eb : 2 ∣ b*(b+1) := by
    rcases (show 2 ∣ b ∨ 2 ∣ b+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have eq : 2*m = a*(a+1)+b*(b+1) := by
    have ha' := congrArg (fun z : ℕ => z^2) ha
    have hb' : (x:ℤ)-y = 2*b+1 := by omega
    have hb'' := congrArg (fun z : ℤ => z^2) hb'
    zify at e ha' ⊢
    nlinarith
  exact ⟨a,b,by omega⟩

theorem single_bad {m : ℕ}
    (few : ((4*m+1).primeFactors.filter fun r => r%4 = 3).card ≤ 1) :
    ∃ a b : ℕ, m = a*(a+1)/2+b*(b+1)/2 := by
  obtain ⟨s,t,_,_,fac,sf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < 4*m+1)
  have smod : s%4 = 1 := by
    have h := congrArg (fun z : ℕ => z%4) fac
    rw [Nat.mul_mod] at h
    rcases sq_mod t with ht|ht <;> rw [ht] at h <;> omega
  have no : ∀ q ∈ s.primeFactors, q%4 ≠ 3 := by
    intro q hq h3
    have sub := Nat.primeFactors_mono (show s ∣ 4*m+1 from ⟨t^2,by rw [mul_comm s,fac]⟩)
      (by omega)
    have one (p : ℕ) (hp : p ∈ s.primeFactors) (ne : p ≠ q) : p%4 = 1 := by
      have odd : ¬2 ∣ p := fun h => by
        have := h.trans (Nat.dvd_of_mem_primeFactors hp)
        omega
      have nz : p%4 ≠ 3 := by
        intro h
        have he := card_le_one.mp few p (mem_filter.mpr ⟨sub hp,h⟩)
          q (mem_filter.mpr ⟨sub hq,h3⟩)
        exact ne he
      omega
    have hm : (s : ZMod 4) = q := by
      calc
        _ = ∏ p ∈ s.primeFactors, (p : ZMod 4) := by
          rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sf]
        _ = _ := prod_eq_single_of_mem q hq fun p hp ne => by
          have mod : p ≡ 1 [MOD 4] := one p hp ne
          simpa using (ZMod.natCast_eq_natCast_iff p 1 4).mpr mod
    have eq := (ZMod.natCast_eq_natCast_iff s q 4).mp hm
    exact (by omega : s%4 ≠ q%4) eq
  obtain ⟨x,y,h⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mpr
    ⟨t,s,fac.symm,(ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three sf).mpr no⟩
  rcases le_total y x with h'|h'
  · exact triangles h h'
  · exact triangles (by rwa [add_comm (y^2)] : 4*m+1 = y^2+x^2) h'

theorem count_bound {ι : Type} (S : Finset ι) (B : ι → Finset ℕ) :
    2*S.card ≤ 2*(S.filter fun z => (B z).card ≤ 1).card + ∑ z ∈ S, (B z).card := by
  calc
    _ = ∑ _z ∈ S, 2 := by simp [mul_comm]
    _ ≤ ∑ z ∈ S, (2*(if (B z).card ≤ 1 then 1 else 0) + (B z).card) := by
      exact sum_le_sum fun z _ => by split <;> omega
    _ = _ := by rw [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id]

def H1 : Prop :=
  ∀ n : ℕ, 200 < n →
    let L := Nat.log 2 n
    let B := fun z : ℕ × ℕ =>
      (4*(n-(2^z.1+2^z.2))+1).primeFactors.filter fun r => r%4 = 3
    let S := ((range L).product (range L)).filter fun z =>
      z.1 ≤ z.2 ∧ ∀ p ∈ B z, 4*n+1 < p^3
    L ≤ S.card

def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    let L := Nat.log 2 n
    let B := fun z : ℕ × ℕ =>
      (4*(n-(2^z.1+2^z.2))+1).primeFactors.filter fun r => r%4 = 3
    let S := ((range L).product (range L)).filter fun z =>
      z.1 ≤ z.2 ∧ ∀ p ∈ B z, 4*n+1 < p^3
    (∑ z ∈ S, (B z).card) ≤ S.card

theorem many (h1 : H1) (h2 : H2) {n : ℕ} (big : 200 < n) :
    let L := Nat.log 2 n
    ∃ G : Finset (ℕ × ℕ), L ≤ 2*G.card ∧
      ∀ z ∈ G, z.1 ≤ z.2 ∧ z.2 < L ∧ ∃ a b : ℕ,
        n = 2^z.1 + 2^z.2 + a*(a+1)/2+b*(b+1)/2 := by
  intro L
  let B := fun z : ℕ × ℕ =>
    (4*(n-(2^z.1+2^z.2))+1).primeFactors.filter fun r => r%4 = 3
  let S := ((range L).product (range L)).filter fun z =>
    z.1 ≤ z.2 ∧ ∀ p ∈ B z, 4*n+1 < p^3
  have bound : L ≤ S.card := h1 n big
  have cost : (∑ z ∈ S, (B z).card) ≤ S.card := h2 n big
  have h := count_bound S B
  refine ⟨S.filter fun z => (B z).card ≤ 1,by omega,?_⟩
  intro z hz
  obtain ⟨hz,few⟩ := mem_filter.mp hz
  obtain ⟨hz,le,_⟩ := mem_filter.mp hz
  have lo : z.2 < L := mem_range.mp (mem_product.mp hz).2
  have first := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have second := Nat.pow_le_pow_right (by decide : 0 < 2) (show z.2+1 ≤ L from lo)
  rw [pow_succ] at second
  have last : 2^L ≤ n := Nat.pow_log_le_self _ (by omega)
  obtain ⟨a,b,e⟩ := single_bad (m := n-(2^z.1+2^z.2)) few
  exact ⟨le,lo,a,b,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a303235_R1.H2 := by
  intro h1 h2 n big _
  obtain ⟨G,sz,hG⟩ := many h1 h2 big
  have pos := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < G.card)
  obtain ⟨le,_,a,b,e⟩ := hG z hz
  exact ⟨z.1,z.2,a,b,le,e⟩

end OMA.R_oeis_a303235_R1_H2_R2
