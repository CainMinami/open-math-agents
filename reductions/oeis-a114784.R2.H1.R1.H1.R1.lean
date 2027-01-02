import OMAReductions.R_oeis_a114784_R2_H1_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A114784
-- Uses @MonMothma1ABY's decimal identities and coprimality from #402974.

/-! A global matching for the loss in the third-root sieve.
A divisor cannot recur anywhere in a fixed adjacent-power band, even
in different blocks. The two-prime correction is exact. -/

namespace OMA.R_oeis_a114784_R2_H1_R1_H1_R1
open OMA.S_oeis_a114784 OMA.R_oeis_a114784_R2_H1_R1 Finset

lemma digit_upper (p k : ℕ) :
    prefixed k p < 10 ^ ((Nat.digits 10 p).length + k) := by
  have h := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)
  have e := scaled k p
  rw [pow_add]
  have l := Nat.le_mul_of_pos_right (10 ^ (Nat.digits 10 p).length)
    (by positivity : 0 < (10:ℕ)^k)
  rw [mul_assoc] at e
  omega

/-- Crossing a gap j between occurrences forces divisibility of
the repunit, including the factor of 9 lost by the scaled identity. -/
theorem recurrence {p k j q : ℕ} (hp : p.Coprime 10)
    (hk : q ∣ prefixed k p) (hl : q ∣ prefixed (k+j) p) :
    q ∣ (10^j-1)/9 ∧ prefixed (k+j) p = prefixed k p +
      2 * 10 ^ ((Nat.digits 10 p).length + k) * ((10^j-1)/9) := by
  have e := shift_scaled p k j
  have eq : 10^j-1 = 9*((10^j-1)/9) := by have := exact_geom j; omega
  rw [eq, mul_left_comm _ 9, ← mul_add] at e
  have h := Nat.mul_left_cancel (by decide : 0 < 9) e
  have hc : q.Coprime 10 := (coprime_ten p k hp).of_dvd_left hk
  have hc' : q.Coprime (2*10^((Nat.digits 10 p).length + k)) :=
    (hc.of_dvd_right (by decide)).mul_right (hc.pow_right _)
  rw [h] at hl
  exact ⟨hc'.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hk).mpr hl),h⟩

theorem no_return {p k l q d : ℕ} (hp : p.Coprime 10) (hkl : k < l)
    (hk : q ∣ prefixed k p) (hl : q ∣ prefixed l p)
    (lo : q^d ≤ prefixed k p) (hi : prefixed l p < q^(d+1)) : False := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkl.le
  have hj : 0 < j := by omega
  obtain ⟨dvd,eq⟩ := recurrence hp hk hl
  have hg := exact_geom j
  have hj' := Nat.pow_lt_pow_right (by decide : 1 < 10) hj
  have le := Nat.le_of_dvd (by simp only [pow_zero] at hj'; omega : 0 < (10^j-1)/9) dvd
  rw [eq,pow_succ] at hi
  apply hi.not_ge
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (lo.trans ((digit_upper p k).le.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) le

/-- Three different primes at most the cube root would have product
strictly below m. The remaining cofactor would supply a fourth factor. -/
lemma at_most_two {m : ℕ} (hm : 1 < m) (hu : m < m.minFac^4) :
    (m.primeFactors.filter (fun q => q^3 ≤ m)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  obtain ⟨aa,la⟩ := mem_filter.mp ha
  obtain ⟨bb,lb⟩ := mem_filter.mp hb
  obtain ⟨cc,lc⟩ := mem_filter.mp hc
  obtain ⟨pa,da,_⟩ := Nat.mem_primeFactors.mp aa
  obtain ⟨pb,db,_⟩ := Nat.mem_primeFactors.mp bb
  obtain ⟨pc,dc,_⟩ := Nat.mem_primeFactors.mp cc
  have d := ((Nat.coprime_primes pa pc).mpr ac).mul_left ((Nat.coprime_primes pb pc).mpr bc)
  obtain ⟨z,hz⟩ := d.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes pa pb).mpr ab).mul_dvd_of_dvd_of_dvd da db) dc
  have hlt : a*b*c < m := by
    apply lt_of_pow_lt_pow_left' (n := 3)
    rw [mul_pow,mul_pow]
    have hab : a^3*b^3 < m*m := by
      rcases lt_or_gt_of_ne ab with hab|hab
      · exact (Nat.mul_le_mul_left _ lb).trans_lt (Nat.mul_lt_mul_of_pos_right
          ((Nat.pow_lt_pow_left hab (by decide : 3 ≠ 0)).trans_le lb) (by omega))
      exact (Nat.mul_le_mul_right _ la).trans_lt (Nat.mul_lt_mul_of_pos_left
        ((Nat.pow_lt_pow_left hab (by decide : 3 ≠ 0)).trans_le la) (by omega))
    calc
      _ ≤ a^3*b^3*m := Nat.mul_le_mul_left _ lc
      _ < m*m*m := Nat.mul_lt_mul_of_pos_right hab (by omega)
      _ = m^3 := by ring
  have hz' : 2 ≤ z := by
    by_contra! hh
    interval_cases z <;> simp at hz <;> omega
  apply hu.not_ge
  rw [show m.minFac ^ 4 = m.minFac * m.minFac * m.minFac * m.minFac by ring]
  exact (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.minFac_le_of_dvd pa.two_le da) (Nat.minFac_le_of_dvd pb.two_le db))
    (Nat.minFac_le_of_dvd pc.two_le dc))
    (Nat.minFac_le_of_dvd hz' (show z ∣ m by rw [hz];exact dvd_mul_left _ _))).trans hz.ge

/-- Sharp charge at one fourth-root survivor, including repeated prime
powers. The ordered collision count is either zero or two. -/
lemma charge {m : ℕ} (hm : 1 < m) (hu : m < m.minFac^4) :
    let D := m.primeFactors.filter (fun q => q^3 ≤ m)
    2 * (if m < m.minFac^3 then 1 else 0) + 2 * D.card = 2 + D.offDiag.card := by
  intro D
  have cap : D.card ≤ 2 := at_most_two hm hu
  rw [offDiag_card]
  split
  next hi =>
    have he : D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨a,b⟩ := mem_filter.mp hq
      obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp a
      exact hi.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pq.two_le dq) 3).trans b)
    simp [he]
  next hn =>
    have pos : 0 < D.card := card_pos.mpr ⟨m.minFac,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩,
        le_of_not_gt hn⟩⟩
    interval_cases n : D.card <;> simp

/-- Uniform separation over all lengths and all adjacent powers. -/
def H1 : Prop :=
  ∀ (p k l q d : ℕ), p.Coprime 10 → k < l →
    q ∣ prefixed k p → q ∣ prefixed l p → q^d ≤ prefixed k p → q^(d+1) ≤ prefixed l p

theorem separation : H1 := by
  intro p k l q d hp hkl hk hl lo
  exact le_of_not_gt (no_return hp hkl hk hl lo)

/-- V is a single set of primes across all selected lengths. E counts
ordered adjacent pairs. Neither union has multiplicities. -/
theorem matching (sep : H1) (p : ℕ) (hp : p.Prime) (ht : p.Coprime 10) (S : Finset ℕ) :
    let f := fun k => prefixed k p
    let U := S.filter (fun k => f k < (f k).minFac^4)
    let T := S.filter (fun k => f k < (f k).minFac^3)
    let D := fun k => (f k).primeFactors.filter (fun q => q^3 ≤ f k)
    2*T.card + 2*(U.biUnion D).card =
      2*U.card + (U.biUnion (fun k => (D k).offDiag)).card := by
  intro f U T D
  have gt (i : ℕ) : 1 < f i := (Nat.one_le_pow i 10 (by decide)).trans_lt (lowerDigits p i hp)
  have band (i : ℕ) (hi : i ∈ U) (q : ℕ) (hq : q ∈ D i) :
      q ∣ f i ∧ q^3 ≤ f i ∧ f i < q^4 := by
    obtain ⟨a,b⟩ := mem_filter.mp hq
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp a
    exact ⟨dq,b,((mem_filter.mp hi).2).trans_le
      (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pq.two_le dq) 4)⟩
  have dis : (↑U : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro q qi qj
    obtain ⟨a,b,c⟩ := band i hi q qi
    obtain ⟨x,y,z⟩ := band j hj q qj
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact z.not_ge (sep p i j q 3 ht lt a x b)
    exact c.not_ge (sep p j i q 3 ht lt x a y)
  have edis : (↑U : Set ℕ).PairwiseDisjoint (fun k => (D k).offDiag) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e ee ef
    exact Finset.disjoint_left.mp (dis hi hj ne) (mem_offDiag.mp ee).1 (mem_offDiag.mp ef).1
  have eq : T = U.filter (fun i => f i < (f i).minFac^3) := by
    ext i
    simp only [T,U,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans_le
      (Nat.pow_le_pow_right (Nat.minFac_pos _) (by decide : 3 ≤ 4))⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq,card_biUnion dis,card_biUnion edis,card_filter,mul_sum,mul_sum,← sum_add_distrib]
  have h : 2 * U.card = ∑ _i ∈ U, (2 : ℕ) := by simp [mul_comm]
  rw [h,← sum_add_distrib]
  exact sum_congr rfl (fun i hi => charge (gt i) (mem_filter.mp hi).2)

lemma flatten (P : ℕ → Prop) [DecidablePred P] (M : ℕ) :
    let b := fun i : ℕ => (fun l : ℕ => l + l/3 + 1)^[i] 1
    (∑ i ∈ range M, ((Icc (b i) (b i + b i/3)).filter P).card) =
      ((Ico 1 (b M)).filter P).card := by
  intro b
  have step (i : ℕ) : b (i+1) = b i + b i/3 + 1 := Function.iterate_succ_apply' _ _ _
  have lo (i : ℕ) : 1 ≤ b i := by
    cases i with
    | zero => exact le_rfl
    | succ i => rw [step]; omega
  induction M with
  | zero => simp [b]
  | succ M ih =>
    have le : b M ≤ b (M+1) := by rw [step]; omega
    have h : Icc (b M) (b M + b M/3) = Ico (b M) (b (M+1)) := by
      ext i
      rw [step,mem_Icc,mem_Ico]
      omega
    rw [sum_range_succ,ih,h,← Ico_union_Ico_eq_Ico (lo M) le,filter_union]
    exact (card_union_of_disjoint ((Ico_disjoint_Ico_consecutive 1 (b M) (b (M+1))).mono
      (filter_subset _ _) (filter_subset _ _))).symm

/-- Single global estimate in terms of primes and pairs, with no
third-root survivor count. Each unordered edge is counted twice. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime 10 → 17 ≤ p →
    let f := fun k => prefixed k p
    let b := fun i : ℕ => (fun l : ℕ => l + l/3 + 1)^[i] 1
    let D := fun k => (f k).primeFactors.filter (fun q => q^3 ≤ f k)
    ∃ N : ℕ, ∀ M ≥ N,
      let U := (Ico 1 (b M)).filter (fun k => f k < (f k).minFac^4)
      10*(U.biUnion D).card < 4*U.card + 5*(U.biUnion (fun k => (D k).offDiag)).card

lemma at_cut (sep : H1) (p : ℕ) (hp : p.Prime) (ht : p.Coprime 10) (M : ℕ) :
    let f := fun k => prefixed k p
    let b := fun i : ℕ => (fun l : ℕ => l + l/3 + 1)^[i] 1
    let s := fun i => Icc (b i) (b i + b i/3)
    let U := (Ico 1 (b M)).filter (fun k => f k < (f k).minFac^4)
    let D := fun k => (f k).primeFactors.filter (fun q => q^3 ≤ f k)
    (3 * (∑ i ∈ range M, ((s i).filter (fun k => f k < (f k).minFac^4)).card) <
     5 * (∑ i ∈ range M, ((s i).filter (fun k => f k < (f k).minFac^3)).card)) ↔
      10*(U.biUnion D).card < 4*U.card + 5*(U.biUnion (fun k => (D k).offDiag)).card := by
  intro f b s U D
  have h := matching sep p hp ht (Ico 1 (b M))
  let T := (Ico 1 (b M)).filter (fun k => f k < (f k).minFac^3)
  change 2*T.card + 2*(U.biUnion D).card =
    2*U.card + (U.biUnion (fun k => (D k).offDiag)).card at h
  have eu : (∑ i ∈ range M, ((s i).filter (fun k => f k < (f k).minFac^4)).card) =
      U.card := flatten (fun k => f k < (f k).minFac^4) M
  have et : (∑ i ∈ range M, ((s i).filter (fun k => f k < (f k).minFac^3)).card) =
      T.card := flatten (fun k => f k < (f k).minFac^3) M
  rw [eu,et]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a114784_R2_H1_R1.H1 := by
  intro sep estimate p hp ht hl
  obtain ⟨N,hN⟩ := estimate p hp ht hl
  exact ⟨N,fun M h => (at_cut sep p hp ht M).mpr (hN M h)⟩

theorem converse (h : OMA.R_oeis_a114784_R2_H1_R1.H1) : H2 := by
  intro p hp ht hl
  obtain ⟨N,hN⟩ := h p hp ht hl
  exact ⟨N,fun M h => (at_cut separation p hp ht M).mp (hN M h)⟩

end OMA.R_oeis_a114784_R2_H1_R1_H1_R1

