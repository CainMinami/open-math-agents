import OMAReductions.R_oeis_a258838_R1

/-!
# Practical multipliers for Sun's second sandwich conjecture

-- Credit: @djinyus
-- Source: https://oeis.org/A258838
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379769
-- Credit: @Falcury (digits and extend)

A practical multiplier t at least v makes both ut and vt practical.
The finite certificates encode each t by a list of small multipliers.
For large v use X = 2^k ≥ v and t = Xz with 1 ≤ z ≤ X.
After sieving all four neighbors through X, every composite neighbor
has a divisor in the short multiplicative interval (X,(v+1)X].
Only the two estimates on these sieved sets are conjectural.
-/

namespace OMA.R_oeis_a258838_R1_H2_R1
open Finset OMA.S_oeis_a258838

lemma digits {d : ℕ} (h : IsPractical d) {x : ℕ} (hx : x ≤ d) :
    ∃ S : Finset ℕ, S ⊆ d.divisors ∧ ∑ i ∈ S, i = x := by
  by_cases e : x = 0
  · exact ⟨∅,empty_subset _,by simp [e]⟩
  exact h.2 x (by omega) hx

lemma extend {d m : ℕ} (h : IsPractical d) (hm : 0 < m) (hmd : m ≤ d+1) :
    IsPractical (d*m) := by
  have pos := Nat.mul_pos h.1 hm
  refine ⟨pos, ?_⟩
  intro x _ hx
  have hr := Nat.mod_lt x hm
  obtain ⟨U,hU,hu⟩ := digits h (show x%m ≤ d by omega)
  obtain ⟨V,hV,hv⟩ := digits h (show x/m ≤ d from Nat.div_le_of_le_mul (by rw [mul_comm]; exact hx))
  let f : ℕ → ℕ := fun i => m*i
  have inj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hm e
  have dis : Disjoint U (V.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hVf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hVf
    have hip := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hi)).1 h.1
    have hle : f i ≤ ∑ j ∈ U, j := single_le_sum (f := id) (by intros; omega) hz
    exact (Nat.le_mul_of_pos_right m hip).not_gt (show f i < m by omega)
  refine ⟨U ∪ V.image f, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with hzu | hzv
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hzu)).1 _,pos.ne'⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hzv
      exact Nat.mem_divisors.mpr ⟨by
        rw [mul_comm d m]
        exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hV hi)).1, pos.ne'⟩
  · rw [sum_union dis,sum_image inj.injOn,hu]
    change x % m + ∑ j ∈ V, m*j = x
    rw [← mul_sum,hv,Nat.mod_add_div]

lemma unit_practical : IsPractical 1 := by
  refine ⟨by decide, fun k hl hu => ⟨{1},by decide,?_⟩⟩
  simp; omega

lemma powPractical (k : ℕ) : IsPractical (2^k) := by
  induction k with
  | zero => exact unit_practical
  | succ k ih =>
    rw [pow_succ]
    exact extend ih (by decide) (by have := ih.1; omega)

lemma build (w : List ℕ) :
    IsPractical (w.foldr (fun m d => if 0 < m ∧ m ≤ d+1 then d*m else d) 1) := by
  induction w with
  | nil => exact unit_practical
  | cons m t ih =>
    rw [List.foldr_cons]
    split
    · rename_i h
      exact extend ih h.1 h.2
    · exact ih

theorem use_multiplier (u v t : ℕ) (hu : 1 < u) (hv : u < v)
    (ht : IsPractical t) (big : v ≤ t)
    (pr : (u*t-1).Prime ∧ (u*t+1).Prime ∧ (v*t-1).Prime ∧ (v*t+1).Prime) :
    IsSandwichOfSecondKind (u*t) ∧ IsSandwichOfSecondKind (v*t) := by
  refine ⟨⟨?_,pr.1,pr.2.1⟩,⟨?_,pr.2.2⟩⟩
  · rw [mul_comm]
    exact extend ht (by omega) (by omega)
  · rw [mul_comm]
    exact extend ht (by omega) (by omega)

theorem byFactorial (q : ℕ) (large : 1 < q) (size : q < 800^2)
    (test : q.Coprime (Nat.factorial (if q < 32^2 then 32 else 800))) : q.Prime := by
  by_contra h
  have sm := Nat.minFac_sq_le_self (by omega : 0 < q) h
  have mp := Nat.minFac_prime (by omega : q ≠ 1)
  have bd : q.minFac ≤ (if q < 32^2 then 32 else 800) := by
    split <;> nlinarith
  have dv := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial mp.pos bd)
  rw [test.gcd_eq_one] at dv
  exact mp.not_dvd_one dv

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 8192 in
theorem finite8 (u v : ℕ) (hu : 1 < u) (hv : u < v)
    (lo : 8 ≤ v) (hi : v ≤ 32) (cop : u.Coprime v) :
    ∃ t, IsSandwichOfSecondKind (u*t) ∧ IsSandwichOfSecondKind (v*t) := by
  let rows : List (List (List ℕ)) := [
    [[],[3,2,2,2],[],[5,3,2],[],[3,3,3,3,2,2]],
    [[5,3,2],[],[3,2,2,2,2],[3,2,2],[],[11,5,3,2],[5,3,2]],
    [[],[3,2,2,2],[],[],[],[5,3,2,2],[],[11,5,3,2]],
    [[5,3,2,2,2],[5,3,2,2],[3,3,2],[5,3,2,2,2],[3,3,2],[5,3,2,2],[23,5,3,2],[3,3,2,2,2,2,2],[3,3,2]],
    [[],[],[],[3,3,2,2],[],[13,3,2,2],[],[],[],[19,5,3,2,2]],
    [[13,3,2,2],[3,2,2,2],[5,5,3,2],[7,3,2,2],[5,3,3,3,3,2,2],[5,5,3,2],[3,2,2,2],[5,3,3,2,2],[3,2,2,2],[7,5,3,2],[13,3,2,2]],
    [[],[5,3,3,3,2,2],[],[5,3,2],[],[],[],[5,3,2],[],[3,2,2,2,2,2,2],[],[5,3,2,2,2,2]],
    [[3,3,3,2],[],[3,3,2],[],[],[13,3,2,2],[3,3,3,2],[],[],[3,3,2],[],[13,3,2,2],[7,5,3,2,2]],
    [[],[5,5,3,3,3,2],[],[11,3,2,2],[],[11,5,3,2],[],[11,5,3,2],[],[11,3,2,2],[],[7,5,3,2],[],[11,3,3,2]],
    [[3,3,3,2,2,2],[5,3,2,2],[5,3,2,2],[7,3,2,2],[5,3,3,3,3,2,2],[5,3,2,2],[41,5,5,3,2],[13,5,3,3,2],[5,3,2,2],[5,3,2,2],[3,3,3,2,2,2],[7,3,2,2],[7,5,3,3,2],[3,2,2,2,2,2,2,2,2,2],[5,5,3,2,2]],
    [[],[],[],[13,5,3,3,2],[],[7,3,3,2],[],[],[],[17,5,3,3,2],[],[3,2,2,2],[],[],[],[7,3,3,2]],
    [[5,3,2],[37,5,3,2,2],[11,5,3,2],[5,3,2],[5,3,2],[11,5,3,2],[5,3,2],[5,3,2],[11,5,3,2],[17,7,3,3,2],[7,5,3,3,2],[7,5,5,3,3,2,2],[5,3,2],[7,7,3,2,2],[11,5,3,2],[7,5,3,3,2],[13,5,5,3,2,2]],
    [[],[7,7,3,2],[],[],[],[5,5,3,2],[],[5,3,2],[],[7,3,3,3,2],[],[5,5,3,2],[],[],[],[5,5,3,2],[],[5,3,2]],
    [[5,5,3,2,2],[],[3,3,3,2,2],[17,5,3,2],[],[],[7,5,3,2,2],[],[7,3,2],[7,3,2],[],[7,5,3,2,2,2,2],[],[],[7,3,2,2,2],[5,5,3,2,2],[],[23,3,3,2,2],[7,3,2,2,2]],
    [[],[5,3,2,2],[],[5,3,2],[],[5,3,2,2],[],[5,3,2],[],[],[],[3,3,2,2,2,2],[],[7,5,3,2,2],[],[5,3,2,2],[],[5,3,2],[],[7,5,3,2,2]],
    [[3,3,2,2],[3,3,2,2],[11,5,3,2],[3,3,2,2],[13,5,3,2],[11,5,3,2],[13,5,3,2],[11,5,3,2],[11,5,3,2],[37,5,3,2,2],[3,3,2,2],[7,3,2,2],[5,3,2,2,2,2],[13,5,3,2],[11,5,3,2],[7,3,2,2],[11,3,3,3,3,2,2],[11,5,3,2],[5,3,2,2,2,2],[7,7,5,3,2],[5,3,2,2,2,2]],
    [[],[],[],[3,2,2,2,2],[],[5,5,3,3,2,2],[],[],[],[11,3,2,2],[],[5,5,3,3,2,2],[],[],[],[11,7,5,3,2,2],[],[37,5,3,2,2],[],[],[],[7,7,5,3,2]],
    [[5,3,2,2,2],[7,7,3,2],[13,3,3,2,2],[],[3,2,2,2,2,2,2],[7,5,5,3,2],[13,3,3,2],[7,3,3,2,2],[],[7,3,2],[7,7,3,2],[7,7,3,2],[3,3,3,3,2],[],[11,3,2,2],[7,7,3,2,2,2],[7,5,3,2,2],[7,3,3,2,2],[],[7,3,2],[7,5,3,2,2],[7,7,3,2],[11,3,2,2]],
    [[],[5,3,3,2],[],[5,3,2,2,2],[],[13,5,3,2],[],[5,3,3,2],[],[7,3,2],[],[],[],[13,5,3,2],[],[7,5,3,3,2,2,2],[],[7,3,3,2,2],[],[7,3,2],[],[13,5,3,2],[],[7,3,2]],
    [[5,3,2],[],[5,3,2,2],[5,3,2],[],[5,3,2,2],[5,3,2],[],[5,3,2,2],[5,3,2,2],[],[7,3,2,2],[5,3,2],[],[7,5,5,3,3,2,2],[5,3,2,2],[],[5,3,2],[5,3,2],[],[5,3,2],[7,3,2,2],[],[5,3,3,2,2,2],[13,5,3,2]],
    [[],[5,3,3,3,2],[],[5,3,2,2,2],[],[],[],[11,5,3,2],[],[5,3,2,2,2],[],[7,5,3,2],[],[5,3,3,3,2],[],[7,3,3,2],[],[11,5,3,2],[],[],[],[7,7,3,2],[],[5,3,2,2,2],[],[3,2,2,2,2,2]],
    [[7,5,3,2],[13,5,3,2,2],[13,5,3,2,2],[7,5,3,2],[3,3,2,2,2],[5,3,3,3,2,2,2],[11,5,3,2,2],[7,3,3,2,2],[7,7,3,3,2],[7,5,3,2],[11,7,5,3,2,2],[7,5,3,2],[5,3,2,2,2,2],[11,3,3,2],[3,3,2,2,2],[11,7,5,3,2,2],[29,5,3,2,2],[7,3,3,2,2],[5,3,2,2,2,2],[11,3,3,2],[5,3,2,2,2,2],[5,3,2,2,2,2],[29,5,3,2,2],[7,3,3,2,2],[3,3,2,2,2],[13,5,3,2,2],[7,5,3,2]],
    [[],[],[],[],[],[3,3,3,3,2,2],[],[],[],[7,5,3,2],[],[7,5,3,2],[],[],[],[5,5,3,2,2],[],[7,3,3,2,2],[],[],[],[7,7,3,2],[],[],[],[],[],[7,5,3,2]],
    [[5,3,3,2],[5,3,3,2],[3,2,2,2,2],[3,2,2,2,2],[7,3,3,3,2],[5,5,3,2],[13,7,5,3,2],[3,2,2,2,2],[7,3,2],[7,3,2],[29,5,3,3,2],[5,5,3,2],[3,3,3,3,2],[13,5,3,2,2],[11,3,2,2],[5,5,3,2],[5,3,3,2],[37,5,3,2,2],[5,5,3,2],[7,3,2],[5,5,3,2],[37,5,3,2,2],[3,2,2,2,2],[7,3,2],[7,3,2],[5,5,3,2],[13,5,3,2,2],[11,7,3,2],[17,7,3,2,2]],
    [[],[3,3,2,2],[],[3,3,2,2],[],[5,5,3,2],[],[7,5,3,2,2,2],[],[5,3,2,2,2,2,2],[],[7,3,2,2],[],[17,3,2,2,2,2],[],[7,3,2,2],[],[5,3,3,2,2,2,2],[],[7,5,3,3,3,2,2,2],[],[3,3,2,2],[],[13,3,3,2],[],[7,3,2,2],[],[19,17,5,3,2,2],[],[5,5,3,2]]]
  let code := fun i j : ℕ => (rows.getD (j-8) []).getD (i-2) []
  let val := fun i j : ℕ =>
    (code i j).foldr (fun m d => if 0 < m ∧ m ≤ d+1 then d*m else d) 1
  let good := fun q : ℕ => 1 < q ∧ q < 800^2 ∧
    q.Coprime (Nat.factorial (if q < 32^2 then 32 else 800))
  have ok (q) (h : good q) : q.Prime := byFactorial q h.1 h.2.1 h.2.2
  have check : ∀ i j : Fin 33, 1 < i.val → i.val < j.val → 8 ≤ j.val →
      i.val.Coprime j.val →
      let t := val i.val j.val
      j.val ≤ t ∧ good (i.val*t-1) ∧ good (i.val*t+1) ∧
        good (j.val*t-1) ∧ good (j.val*t+1) := by
    dsimp only [good,val,code,rows]
    decide +kernel
  obtain ⟨big,pr⟩ := check ⟨u,by omega⟩ ⟨v,by omega⟩ hu hv lo cop
  exact ⟨val u v,use_multiplier u v _ hu hv (build (code u v)) big
    ⟨ok _ pr.1,ok _ pr.2.1,ok _ pr.2.2.1,ok _ pr.2.2.2⟩⟩

/-- A lower bound for four simultaneous rough values on unbounded scales. -/
def H1 : Prop :=
  ∀ u v : ℕ, 1 < u → u < v → 32 < v → u.Coprime v →
    ∀ K : ℕ, ∃ k ≥ K,
      let X := 2^k
      let F := fun z : ℕ => ({u*(X*z)-1,u*(X*z)+1,v*(X*z)-1,v*(X*z)+1} : Finset ℕ)
      let S := (Icc 1 X).filter fun z => ∀ q ∈ F z, X < q.minFac
      X ≤ 100 * k^4 * S.card

/-- A bound for the sum of divisibility counts in a medium range.
Each occurrence is charged, even when a multiplier has several such divisors. -/
def H2 : Prop :=
  ∀ u v : ℕ, 1 < u → u < v → 32 < v → u.Coprime v →
    ∃ K : ℕ, ∀ k ≥ K,
      let X := 2^k
      let F := fun z : ℕ => ({u*(X*z)-1,u*(X*z)+1,v*(X*z)-1,v*(X*z)+1} : Finset ℕ)
      let S := (Icc 1 X).filter fun z => ∀ q ∈ F z, X < q.minFac
      100 * k^4 * (∑ d ∈ Ioc X ((v+1)*X),
        (S.filter fun z => ∃ q ∈ F z, d ∣ q).card) < X

theorem main : H1 → H2 → OMA.R_oeis_a258838_R1.H2 := by
  intro lower upper u v hu hv h7 cop
  by_cases small : v ≤ 32
  · exact finite8 u v hu hv h7 small cop
  have large : 32 < v := by omega
  obtain ⟨K,hK⟩ := upper u v hu hv large cop
  obtain ⟨k,hk,hlo⟩ := lower u v hu hv large cop (K+v)
  let X := 2^k
  let F := fun z : ℕ => ({u*(X*z)-1,u*(X*z)+1,v*(X*z)-1,v*(X*z)+1} : Finset ℕ)
  let S := (Icc 1 X).filter fun z => ∀ q ∈ F z, X < q.minFac
  let I := Ioc X ((v+1)*X)
  let bad := fun d : ℕ => S.filter fun z => ∃ q ∈ F z, d ∣ q
  have top : 100 * k^4 * (∑ d ∈ I, (bad d).card) < X := hK k (by omega)
  change X ≤ 100 * k^4 * S.card at hlo
  have few : (I.biUnion bad).card < S.card := by
    refine lt_of_le_of_lt card_biUnion_le ?_
    exact lt_of_mul_lt_mul_left (top.trans_le hlo) (Nat.zero_le _)
  obtain ⟨z,hz,clean⟩ := exists_mem_notMem_of_card_lt_card few
  obtain ⟨hz',rough⟩ := mem_filter.mp hz
  obtain ⟨zpos,zle⟩ := mem_Icc.mp hz'
  have big : v ≤ X := (show v ≤ k by omega).trans (Nat.lt_two_pow_self (n := k)).le
  have xp : 0 < X := by omega
  have hxt : X ≤ X*z := Nat.le_mul_of_pos_right _ zpos
  have pt := extend (powPractical k) (m := z) zpos (by change z ≤ X+1; omega)
  have both (q : ℕ) (hq : q ∈ F z) : q.Prime := by
    have low := Nat.le_mul_of_pos_right u (show 0 < X*z by omega)
    have cmp := Nat.mul_le_mul_right (X*z) hv.le
    have range : u*(X*z)-1 ≤ q ∧ q ≤ v*(X*z)+1 := by
      simp only [F,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> omega
    by_contra hn
    have sq := Nat.minFac_sq_le_self (show 0 < q by omega) hn
    have bound : q ≤ ((v+1)*X)^2 := by
      calc
        q ≤ v*(X*z)+1 := range.2
        _ ≤ v*(X*X)+1 := by gcongr
        _ ≤ ((v+1)*X)^2 := by
          have unit : 1 ≤ X^2 := by nlinarith
          nlinarith [Nat.zero_le (v*X^2), Nat.zero_le (v^2*X^2)]
    have hi : q.minFac ≤ (v+1)*X := by
      by_contra! h
      exact (not_lt_of_ge (sq.trans bound)) (Nat.pow_lt_pow_left h (by decide))
    exact clean (mem_biUnion.mpr ⟨q.minFac,mem_Ioc.mpr ⟨rough q hq,hi⟩,
      mem_filter.mpr ⟨hz,q,hq,Nat.minFac_dvd q⟩⟩)
  exact ⟨X*z,use_multiplier u v _ hu hv pt (big.trans hxt)
    ⟨both _ (by simp [F]),both _ (by simp [F]),both _ (by simp [F]),both _ (by simp [F])⟩⟩

end OMA.R_oeis_a258838_R1_H2_R1
