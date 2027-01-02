import OMAReductions.R_oeis_a241604_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a241604_R1_H2_R2

open Finset OMA.S_oeis_a241604

/-- The reciprocal character test for two infinite progressions. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 24 = 23 →
  (∀ k, 2 * Nat.fib k < p → IsSquare ((Nat.fib k : ℕ) : ZMod p)) →
  ∀ j : ℕ, j%12 = 5 ∨ j%12 = 7 → 2 * Nat.fib j < p → jacobiSym p (Nat.fib j) = 1

/-- The remaining search after the reciprocal tests: an odd index outside
the two progressions, or a Lucas factor of an admissible even index. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 24 = 23 → (p%5 = 1 ∨ p%5 = 4) →
  (∀ j : ℕ, j%12 = 5 ∨ j%12 = 7 → 2 * Nat.fib j < p → jacobiSym p (Nat.fib j) = 1) →
  (∃ j : ℕ, Odd j ∧ j%12 ≠ 5 ∧ j%12 ≠ 7 ∧ 2 * Nat.fib j < p ∧
    ¬ IsSquare ((Nat.fib j : ℕ) : ZMod p)) ∨
  (∃ j : ℕ, 0 < j ∧ 2 * Nat.fib (2*j) < p ∧
    ¬ IsSquare ((2 * Nat.fib (j+1) - Nat.fib j : ℕ) : ZMod p))


lemma shift (n : ℕ) : Nat.fib (n+12) % 8 = Nat.fib n % 8 := by
  rw [show n+12=n+11+1 by omega, Nat.fib_add,
    show Nat.fib 11 = 89 by decide, show Nat.fib (11+1) = 144 by decide]
  omega

lemma residue (j : ℕ) (hj : j%12 = 5 ∨ j%12 = 7) : Nat.fib j % 8 = 5 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < 12
    · rcases (show j = 5 ∨ j = 7 by omega) with rfl | rfl <;> decide
    · have h := ih (j-12) (by omega) (by omega)
      rw [← shift (j-12), Nat.sub_add_cancel (by omega)] at h
      exact h

theorem reciprocal : H1 := by
  intro p hp h24 bad j hj small
  have : Fact p.Prime := ⟨hp⟩
  have r := residue j hj
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (show Nat.fib j % 4 = 1 by omega)
    (Nat.odd_iff.mpr (show p%2 = 1 by omega))]
  have cp : Nat.Coprime (Nat.fib j) p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply (jacobiSym.eq_one_or_neg_one (by simpa using cp.gcd_eq_one :
    Int.gcd (Nat.fib j) p = 1)).resolve_right
  intro e
  have ns := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp e
  exact ns (by simpa using bad j small)

lemma reduce_mod (x m : ℕ) : jacobiSym ((x%m : ℕ) : ℤ) m = jacobiSym x m := by
  rw [jacobiSym.mod_left (x : ℤ) m, Int.natCast_emod]

lemma half (m : ℕ) (hm : m % 8 = 5) :
    2 * ((range m).filter (fun x : ℕ => jacobiSym x m = 1)).card ≤ m := by
  let P := (range m).filter fun x : ℕ => jacobiSym x m = 1
  let N := (range m).filter fun x : ℕ => jacobiSym x m = -1
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have ht : jacobiSym 2 m = -1 := by
    rw [jacobiSym.at_two odd, ZMod.χ₈_nat_mod_eight, hm]
    decide
  have count : P.card ≤ N.card := by
    refine card_le_card_of_injOn (fun x => (2*x)%m) ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have he := (mem_filter.mp hx).2
      rw [reduce_mod, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, ht, he, mul_one]
    · intro x hx y hy eq
      have c := (Nat.coprime_two_left.mpr odd).symm.gcd_eq_one
      exact (Nat.ModEq.cancel_left_of_coprime c (a:=x) (b:=y) eq).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  have dis : Disjoint P N := by
    apply disjoint_left.mpr
    intro x hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  have h : P ∪ N ⊆ range m := union_subset (filter_subset _ _) (filter_subset _ _)
  have b := card_le_card h
  rw [card_union_of_disjoint dis, card_range] at b
  change 2*P.card ≤ m
  omega


lemma combine {M D : ℕ} (hc : Nat.Coprime M D) (T U : Finset ℕ) :
    let V := (range (M*D)).filter (fun r => r%M ∈ T ∧ r%D ∈ U)
    V.card ≤ T.card * U.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (x%M,x%D)) ?_ ?_
  · intro x hx
    exact mem_product.mpr (mem_filter.mp hx).2
  · intro x hx y hy h
    have he : x ≡ y [MOD M*D] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)

/-- Q tracks the product of the indices, M that of the moduli.
The next index 6Q-1 is always coprime to Q and is 5 modulo 12. -/
lemma sieve (t : ℕ) :
    ∃ Q M : ℕ, ∃ T : Finset ℕ, Odd Q ∧ 0 < M ∧
      (∀ i : ℕ, Nat.Coprime i Q → Nat.Coprime (Nat.fib i) M) ∧
      2^t * T.card ≤ M ∧
      ∀ p : ℕ, 2*M < p →
        (∀ j : ℕ, j%12 = 5 ∨ j%12 = 7 → 2 * Nat.fib j < p → jacobiSym p (Nat.fib j) = 1) →
        p % M ∈ T := by
  induction t with
  | zero => exact ⟨1,1,{0},by decide,by decide,by simp,by simp,by intro p _ _; exact mem_singleton.mpr (Nat.mod_one p)⟩
  | succ t ih =>
    obtain ⟨Q,M,T,hq,hm,keep,size,pass⟩ := ih
    let j := 6*Q-1
    have odd := Nat.odd_iff.mp hq
    have rem : j%12 = 5 := by dsimp [j]; omega
    have cop : Nat.Coprime j Q := by
      have c : Nat.Coprime (6*Q) j :=
        (Nat.coprime_self_sub_right (show 1 ≤ 6*Q by omega)).mpr (by simp)
      exact c.symm.of_dvd_right (dvd_mul_left Q 6)
    let D := Nat.fib j
    have hD : D % 8 = 5 := residue j (.inl rem)
    let U := (range D).filter (fun x : ℕ => jacobiSym x D = 1)
    let V := (range (M*D)).filter (fun r => r%M ∈ T ∧ r%D ∈ U)
    refine ⟨Q*j,M*D,V,hq.mul (Nat.odd_iff.mpr (by omega)),
      Nat.mul_pos hm (by omega), ?_, ?_, ?_⟩
    · intro i hi
      have cQ := hi.of_dvd_right (dvd_mul_right Q j)
      have cj := hi.of_dvd_right (dvd_mul_left j Q)
      have cD : Nat.Coprime (Nat.fib i) D := by
        change Nat.gcd (Nat.fib i) (Nat.fib j) = 1
        rw [← Nat.fib_gcd, cj.gcd_eq_one]; rfl
      exact (keep i cQ).mul_right cD
    · have v : V.card ≤ T.card * U.card := combine (keep j cop).symm T U
      calc
        _ ≤ 2^(t+1) * (T.card * U.card) := Nat.mul_le_mul_left _ v
        _ = 2^t * T.card * (2 * U.card) := by ring
        _ ≤ M*D := Nat.mul_le_mul size (half D hD)
    · intro p hp test
      have a : M ≤ M*D := Nat.le_mul_of_pos_right M (by omega)
      have b : D ≤ M*D := Nat.le_mul_of_pos_left D hm
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right M D), Nat.mod_mod_of_dvd _ (dvd_mul_left D M)]
      refine ⟨pass p (by omega) test, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩⟩
      rw [reduce_mod]
      exact test j (.inl rem) (show 2*D < p by omega)


/-- Uniform count of all surviving integers, with no primality restriction.
The bound therefore measures the sparsity imposed by the tests themselves. -/
theorem sparse (t : ℕ) : ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∀ A : Finset ℕ,
    (∀ p ∈ A, p < X ∧
      ∀ j : ℕ, j%12 = 5 ∨ j%12 = 7 → 2 * Nat.fib j < p → jacobiSym p (Nat.fib j) = 1) →
    2^t * A.card ≤ X := by
  obtain ⟨_,M,T,_,hm,_,size,pass⟩ := sieve (t+1)
  refine ⟨2^(t+1)*(2*M+1)+M, ?_⟩
  intro X hx A hA
  let U := A.filter fun p => 2*M < p
  have diff : A.card ≤ U.card + (2*M+1) := by
    have sub : A ⊆ U ∪ range (2*M+1) := by
      intro p hp
      by_cases b : 2*M < p
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,b⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_range]))
  have inj : U.card ≤ T.card * (X/M+1) := by
    have e : U.card ≤ (T ×ˢ range (X/M+1)).card := by
      refine card_le_card_of_injOn (fun p => (p%M,p/M)) ?_ ?_
      · intro p hp
        obtain ⟨ha,hb⟩ := mem_filter.mp hp
        exact mem_product.mpr ⟨pass p hb (hA p ha).2, mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hA p ha).1.le))⟩
      · intro p _ q _ he
        have h1 : p%M = q%M := congrArg Prod.fst he
        have h2 : p/M = q/M := congrArg Prod.snd he
        calc
          p = p%M + M*(p/M) := (Nat.mod_add_div p M).symm
          _ = q := by rw [h1,h2,Nat.mod_add_div]
    simpa using e
  have c : 2^(t+1)*U.card ≤ X+M := by
    calc
      _ ≤ 2^(t+1)*(T.card*(X/M+1)) := Nat.mul_le_mul_left _ inj
      _ ≤ M*(X/M+1) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ size
      _ ≤ X+M := by rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le X M) M
  have total := Nat.mul_le_mul_left (2^(t+1)) diff
  rw [mul_add] at total
  have e : 2^(t+1)*A.card = 2*(2^t*A.card) := by ring
  omega



/-- Factor even indices until the index is odd. The tests already cover
the two excluded odd progressions. -/
lemma isolate (p : ℕ) (hp : p.Prime)
    (test : ∀ j : ℕ, j%12 = 5 ∨ j%12 = 7 → 2 * Nat.fib j < p →
      jacobiSym p (Nat.fib j) = 1)
    (win : ∃ k, 2 * Nat.fib k < p ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod p)) :
    (∃ j : ℕ, Odd j ∧ j%12 ≠ 5 ∧ j%12 ≠ 7 ∧ 2 * Nat.fib j < p ∧
    ¬ IsSquare ((Nat.fib j : ℕ) : ZMod p)) ∨
  (∃ j : ℕ, 0 < j ∧ 2 * Nat.fib (2*j) < p ∧
    ¬ IsSquare ((2 * Nat.fib (j+1) - Nat.fib j : ℕ) : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! no
  obtain ⟨k,hk,ns⟩ := win
  apply ns
  clear ns
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with even | odd
    · obtain ⟨j,hj⟩ := even
      rw [← two_mul] at hj
      subst k
      by_cases h : j = 0
      · simp [h]
      have le := Nat.fib_mono (show j ≤ 2*j by omega)
      have hs := ih j (by omega) (by omega)
      rw [Nat.fib_two_mul, Nat.cast_mul]
      exact hs.mul (no.2 j (by omega) hk)
    · by_cases hj : k%12 = 5 ∨ k%12 = 7
      · have h := test k hj hk
        rw [← jacobiSym.quadratic_reciprocity_one_mod_four
          (show Nat.fib k % 4 = 1 by have := residue k hj; omega)
          (hp.odd_of_ne_two (by intro e; subst p; have := Nat.fib_pos.mpr odd.pos; omega))] at h
        simpa using ZMod.isSquare_of_jacobiSym_eq_one h
      · exact no.1 k odd (by omega) (by omega) hk

theorem main : H1 → H2 → OMA.R_oeis_a241604_R1.H2 := by
  intro test rest n _ h24 h5
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  have : Fact (pr n).Prime := ⟨hp⟩
  by_contra! missing
  rcases rest (pr n) hp h24 h5 (test (pr n) hp h24 missing) with
    ⟨j,_,_,_,hj,ns⟩ | ⟨j,hj,hb,ns⟩
  · exact ns (missing j hj)
  · have le := Nat.fib_mono (show j ≤ 2*j by omega)
    have nz : (Nat.fib j : ZMod (pr n)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.fib_pos.mpr hj) (by omega)
    have sq := (missing (2*j) hb).div (missing j (by omega))
    rw [Nat.fib_two_mul, Nat.cast_mul, mul_div_cancel_left₀ _ nz] at sq
    exact ns sq


/-- A solution of the parent step supplies the restricted search as well. -/
theorem necessary (sol : OMA.R_oeis_a241604_R1.H2) : H2 := by
  intro p hp h24 h5 tests
  have eq : pr (Nat.count Nat.Prime p + 1) = p := by
    unfold pr
    rw [Nat.add_sub_cancel, Nat.nth_count hp]
  have big : 2 < Nat.count Nat.Prime p + 1 := by
    by_contra! h
    have le := Nat.nth_monotone Nat.infinite_setOfPred_prime
      (show Nat.count Nat.Prime p ≤ 1 by omega)
    rw [Nat.nth_count hp, Nat.nth_prime_one_eq_three] at le
    omega
  apply isolate p hp tests
  rw [← eq] at h24 h5 ⊢
  exact sol _ big h24 h5

end OMA.R_oeis_a241604_R1_H2_R2

