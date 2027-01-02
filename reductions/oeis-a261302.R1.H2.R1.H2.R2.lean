import OMAReductions.R_oeis_a261302_R1_H2_R1

/-!
Source: https://oeis.org/A261302, comment on zeros.
Credit: @djinyus. The waiting-time argument uses the parent reduction
https://github.com/lefttosolve2/open-math-agents/pull/81240
and the discrepancy bookkeeping in desk notes on the parent step.

Start at zero s and put P = 2s+1 and M = floor sqrt(3P+2).
H1 bounds the number of nonunit jumps. H2 bounds the total excess
above M after omitting one width of our choice, e.g. the largest.
No size bound on the omitted width is assumed. It divides the positive
discrepancy before its jump, so the earlier costs control it.
The finite prefix through the zero at 644 is checked below.
-/

namespace OMA.R_oeis_a261302_R1_H2_R1_H2_R2
open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart recurrence)
open OMA.R_oeis_a261302_R1_H2_R1 (gap_before_full unit_stretch remainder_lt)
open Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem initial :
    a 644 = 0 ∧ ∀ n : ℕ, 1 ≤ n → n < 644 → 0 < a n →
      1 < Nat.gcd (a n) (2*n+1) →
      let D := 2*a (n+1)+(2*(n+1)+1)
      ¬ D.Prime → D < 7*(a (n+1)+1-D.minFac) := by
  let f := fun i : ℕ =>
    if i ≤ 2 then 2-i else if i ≤ 8 then 8-i else if i ≤ 26 then 26-i else
    if i ≤ 31 then 80-i else if i ≤ 74 then 74-i else if i ≤ 224 then 224-i else
    if i ≤ 237 then 674-i else if i ≤ 240 then 656-i else 644-i
  have check : ∀ i : Fin 643, let n := i.val+1
      f (n+1) = ((f n : ℤ) - Nat.gcd (f n) (2*n+1)).natAbs ∧
      (0 < f n → 1 < Nat.gcd (f n) (2*n+1) →
        let D := 2*f (n+1)+(2*(n+1)+1)
        ¬ D.Prime → D < 7*(f (n+1)+1-D.minFac)) := by
    unfold f
    decide +kernel
  have agree (n) (hn : 1 ≤ n) (hu : n ≤ 644) : a n = f n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [recurrence n hn, ih (by omega)]
      have h := (check ⟨n-1, by omega⟩).1
      simp only [Nat.sub_add_cancel hn] at h
      exact h.symm
  refine ⟨(agree 644 (by decide) le_rfl).trans rfl, ?_⟩
  intro n hn hu
  rw [agree n hn hu.le, agree (n+1) (by omega) hu]
  have h := (check ⟨n-1, by omega⟩).2
  simp only [Nat.sub_add_cancel hn] at h
  exact h

/-- The number of jumps in a block, in units of the square-root scale. -/
def H1 : Prop :=
  ∀ s n : ℕ, 644 ≤ s → a s = 0 → s < n → (∀ i, s < i → i ≤ n → 0 < a i) →
    let P := 2*s+1
    let M := Nat.sqrt (3*P+2)
    let J := (Ioc s n).filter fun i => 1 < Nat.gcd (a i) (2*i+1)
    10*(J.card*M) ≤ P

/-- Total excess over the scale with any one exceptional index allowed. -/
def H2 : Prop :=
  ∀ s n : ℕ, 644 ≤ s → a s = 0 → s < n → (∀ i, s < i → i ≤ n → 0 < a i) →
    let P := 2*s+1
    let M := Nat.sqrt (3*P+2)
    ∃ e ∈ Ioc s n, 20*(∑ i ∈ (Ioc s n).erase e, (Nat.gcd (a i) (2*i+1) - M)) ≤ P

theorem balance {s n : ℕ} (hs : 1 ≤ s) (hz : a s = 0) (hn : s ≤ n)
    (live : ∀ i, s < i → i ≤ n → 0 < a i) :
    a (n+1) + (n-s) + (∑ i ∈ Ioc s n, (Nat.gcd (a i) (2*i+1)-1)) = 2*s+1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [restart s hs hz]
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have := ih (fun i h l => live i h (by omega))
    have p := live (n+1) (by omega) le_rfl
    have := step (n+1) (by omega) p
    have := Nat.gcd_le_left (2*(n+1)+1) p
    have := Nat.gcd_pos_of_pos_left (2*(n+1)+1) p
    omega

theorem divisor_cap {s D : ℕ} (lo : 1 < D) (hi : D ≤ 3*(2*s+1)+2)
    (hc : ¬ D.Prime) : D.minFac ≤ Nat.sqrt (3*(2*s+1)+2) := by
  rw [Nat.le_sqrt, ← sq]
  exact (Nat.minFac_sq_le_self (by omega) hc).trans hi

/-- Count elapsed time by charging each unit stretch to its terminal jump. -/
theorem elapsed {s n : ℕ} (hs : 1 ≤ s) (hz : a s = 0) (hn : s < n)
    (live : ∀ i, s < i → i ≤ n → 0 < a i) (jump : 1 < Nat.gcd (a n) (2*n+1)) :
    n-s ≤ ((Ioc s n).filter fun i => 1 < Nat.gcd (a i) (2*i+1)).card *
      Nat.sqrt (3*(2*s+1)+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pos := live n hn le_rfl
    rcases unit_stretch n (by omega) pos with ⟨k,hk,hkn,kind,start,_,units⟩ | he
    case inr => omega
    have sk : s ≤ k := by
      by_contra! h
      have := (units s h hn).1
      omega
    let D := 2*a n + (2*n+1)
    let g := Nat.gcd (a n) (2*n+1)
    have hd : g ∣ D :=
      Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
    have hcomp : ¬ D.Prime := by
      intro hp
      have := Nat.gcd_le_left (2*n+1) pos
      rcases hp.eq_one_or_self_of_dvd _ hd with h|h <;> simp only [g,D] at * <;> omega
    have bal := balance hs hz (show s ≤ n-1 by omega) (fun i h l => live i h (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at bal
    have cap := divisor_cap (s := s) (D := D) (by unfold D; omega)
      (by unfold D; omega) hcomp
    have gap := gap_before_full n k hkn start units
    let J := fun m => (Ioc s m).filter fun i => 1 < Nat.gcd (a i) (2*i+1)
    let M := Nat.sqrt (3*(2*s+1)+2)
    have cost : n-k ≤ M := by unfold D at cap; unfold M; omega
    have prev : k-s ≤ (J k).card*M := by
      rcases kind with h|⟨hkpos,h⟩
      · by_cases eq : s = k
        · omega
        · have := live k (by omega) hkn.le
          omega
      · have lt : s < k := by
          by_contra! hl
          have : k = s := by omega
          subst k
          omega
        exact ih k hkn lt (fun i h l => live i h (by omega)) h
    have sub : insert n (J k) ⊆ J n := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,le_rfl⟩,jump⟩
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2.trans hkn.le⟩,h2⟩
    have more := card_le_card sub
    rw [card_insert_of_notMem (by simp [J, hkn.not_ge])] at more
    have mult := Nat.mul_le_mul_right M more
    rw [Nat.succ_mul] at mult
    change n-s ≤ (J n).card*M
    omega

/-- Charge one unbounded width to the discrepancy just before its jump.
The earlier excess sum cannot contain this exceptional term. -/
theorem trimmed {s n e M : ℕ} (hs : 1 ≤ s) (hz : a s = 0)
    (live : ∀ i, s < i → i ≤ n → 0 < a i) (he : e ∈ Ioc s n) :
    let g := fun i => Nat.gcd (a i) (2*i+1)
    let J := (Ioc s n).filter fun i => 1 < g i
    let B := J.card*M + ∑ i ∈ (Ioc s n).erase e, (g i - M)
    (∑ i ∈ Ioc s n, (g i-1)) ≤ B + (2 + 3*(n-s) + B - M) := by
  intro g J B
  let S := Ioc s n
  let t := fun i => g i - 1
  have rest : (∑ i ∈ S.erase e, t i) ≤ B := by
    calc
      _ ≤ ∑ i ∈ S.erase e, ((if 1 < g i then M else 0) + (g i - M)) := by
        apply sum_le_sum
        intro i _
        unfold t
        split <;> omega
      _ ≤ B := by
        rw [sum_add_distrib, ← sum_filter]
        have sub : (S.erase e).filter (fun i => 1 < g i) ⊆ J := by
          intro i hi
          obtain ⟨h,h'⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_of_mem_erase h,h'⟩
        rw [sum_const, smul_eq_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right M (card_le_card sub)) _
  have sub : Ioc s (e-1) ⊆ S.erase e := by
    intro i hi
    obtain ⟨h,l⟩ := mem_Ioc.mp hi
    obtain ⟨h1,h2⟩ := mem_Ioc.mp he
    exact mem_erase.mpr ⟨by omega, mem_Ioc.mpr ⟨h,by omega⟩⟩
  have prior := (sum_le_sum_of_subset (f := t) sub).trans rest
  obtain ⟨se,en⟩ := mem_Ioc.mp he
  have bal := balance hs hz (show s ≤ e-1 by omega) (fun i h l => live i h (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at bal
  change a e + (e-1-s) + (∑ i ∈ Ioc s (e-1), t i) = 2*s+1 at bal
  have le : g e ≤ 2*e+1 - a e := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (remainder_lt e (by omega)))
    (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have cap : g e ≤ 2 + 3*(n-s) + B := by omega
  calc
    _ ≤ ∑ i ∈ S, ((if 1 < g i then M else 0) + (g i - M)) := by
      apply sum_le_sum
      intro i _
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
        ← sum_erase_add S (fun i => g i - M) he]
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.sub_le_sub_right cap M) _

theorem scale (s : ℕ) (hs : 644 ≤ s) :
    20 * Nat.sqrt (3*(2*s+1)+2) ≤ 2*s+1 := by
  have := Nat.sqrt_le (3*(2*s+1)+2)
  nlinarith [Nat.mul_le_mul_right (2*s+1) hs]

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H2_R1.H2 := by
  intro count tail n hn pos jump _ D composite _
  by_cases small : n < 644
  · exact initial.2 n hn small pos jump composite
  let s := Nat.findGreatest (fun j => a j = 0) n
  have hs : 644 ≤ s := Nat.le_findGreatest (P := fun j => a j = 0) (by omega) initial.1
  have hz : a s = 0 := Nat.findGreatest_spec (m := 644) (P := fun j => a j = 0) (by omega) initial.1
  have sn : s < n := by
    have le : s ≤ n := Nat.findGreatest_le n
    exact lt_of_le_of_ne le (fun h => by rw [h] at hz; omega)
  have live (i : ℕ) (l : s < i) (h : i ≤ n) : 0 < a i := by
    by_contra! h0
    exact l.not_ge (Nat.le_findGreatest (P := fun j => a j = 0) h (by omega))
  let M := Nat.sqrt (3*(2*s+1)+2)
  let g := fun i => Nat.gcd (a i) (2*i+1)
  let R := ((Ioc s n).filter fun i => 1 < g i).card * M
  have hc : 10*R ≤ 2*s+1 := count s n hs hz sn live
  have ht : n-s ≤ R := elapsed (by omega) hz sn live jump
  obtain ⟨e,he,hE⟩ := tail s n hs hz sn live
  let E := ∑ i ∈ (Ioc s n).erase e, (g i - M)
  change 20*E ≤ 2*s+1 at hE
  let W := ∑ i ∈ Ioc s n, (g i-1)
  have hw : W ≤ R + E + (2 + 3*(n-s) + (R+E) - M) :=
    trimmed (M := M) (by omega) hz live he
  have bal : a (n+1) + (n-s) + W = 2*s+1 := balance (by omega) hz sn.le live
  have hm : 20*M ≤ 2*s+1 := scale s hs
  have cap : D.minFac ≤ M := divisor_cap (s := s) (by unfold D; omega)
    (by unfold D; omega) composite
  have eq : D = 2*a (n+1)+(2*(n+1)+1) := rfl
  omega

end OMA.R_oeis_a261302_R1_H2_R1_H2_R2
