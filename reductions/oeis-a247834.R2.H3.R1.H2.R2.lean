import OMAReductions.R_oeis_a247834_R2_H3_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A247834
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a247834.R2.lean
-- We use rank_eq and mixed_cube_class from the latter reduction.

namespace OMA.R_oeis_a247834_R2_H3_R1_H2_R2

open OMA.S_oeis_a247834 OMA.R_oeis_a247834_R2

/-- A fourth-power obstruction for the zero-based index of the least factor.
The bound j < 5k also makes the set of indices to check finite. -/
def H1 : Prop :=
  ∀ k m : ℕ, 300 < k → m ∈ candidates k → m < max (64^7) (64*k^3) →
    4 ≤ m.primeFactorsList.length →
    ∃ j : ℕ, j < 5*k ∧ (Nat.nth Nat.Prime j)^2 < Nat.nth Nat.Prime (k+j) ∧
      m < (Nat.nth Nat.Prime (k+j))^2

/-- A prime in a scaled gap between consecutive prime squares.
The lower endpoint is excluded and the upper endpoint is included. -/
def H2 : Prop :=
  ∀ k j : ℕ, 300 < k → j < 5*k → (Nat.nth Nat.Prime j)^2 < Nat.nth Nat.Prime (k+j) →
    ∃ i : ℕ, j < i ∧
      let a := Nat.nth Nat.Prime i
      let L := Nat.nth Nat.Prime (k+i-1)
      let U := Nat.nth Nat.Prime (k+i)
      (max (a-1) ((L^2-1) / a^2)).primeCounting < ((U^2-1) / a^2).primeCounting

theorem count_bound (n i : ℕ) :
    n.primeCounting ≤ i ↔ n < Nat.nth Nat.Prime i :=
  Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

theorem fourth_power {m : ℕ} (hm : 1 < m) (hlen : 4 ≤ m.primeFactorsList.length) :
    m.minFac ^ 4 ≤ m := by
  have bound (L : List ℕ) (h : ∀ p ∈ L, m.minFac ≤ p) :
      m.minFac ^ L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have he := bound m.primeFactorsList fun p h =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at he
  exact (Nat.pow_le_pow_right hp.pos hlen).trans he

theorem index_bound : H1 := by
  intro k m hk hm hcap hlen
  have big := hm.1
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  let j := m.minFac.primeCounting'
  let P := Nat.nth Nat.Prime
  have e : P j = m.minFac := Nat.nth_count hp
  have h4 := fourth_power big hlen
  have upper : m < (P (k+j))^2 := by
    apply Nat.sqrt_lt'.mp
    apply (count_bound _ _).mp
    have r := hm.2.2.2.1
    rw [rank_eq hm.2.2.1, Nat.primeCounting_sub_one] at r
    unfold j
    omega
  have h5 : m < (5*k)^4 := by
    apply hcap.trans_le
    apply max_le
    · exact le_trans (by norm_num : (64:ℕ)^7 ≤ 1505^4)
        (Nat.pow_le_pow_left (by omega : 1505 ≤ 5*k) 4)
    · calc
        64*k^3 ≤ (625*k)*k^3 := Nat.mul_le_mul_right _ (by omega)
        _ = (5*k)^4 := by ring
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have jsmall : j < 5*k := by
    by_contra! h
    have hle : 5*k ≤ m.minFac := h.trans ((mono.id_le j).trans_eq e)
    exact (not_le_of_gt h5) ((Nat.pow_le_pow_left hle 4).trans h4)
  refine ⟨j, jsmall, ?_, upper⟩
  change P j ^ 2 < P (k+j)
  rw [e]
  by_contra! h
  have bad := Nat.pow_le_pow_left h 2
  rw [← pow_mul] at bad
  exact (not_le_of_gt upper) (bad.trans h4)

theorem prime_between {l u : ℕ} (h : l.primeCounting < u.primeCounting) :
    ∃ c : ℕ, c.Prime ∧ l < c ∧ c ≤ u := by
  refine ⟨Nat.nth Nat.Prime l.primeCounting, Nat.prime_nth_prime _,
    (count_bound _ _).mp le_rfl, ?_⟩
  exact le_of_not_gt fun hu => h.not_ge ((count_bound _ _).mpr hu)

theorem main : H1 → H2 → OMA.R_oeis_a247834_R2_H3_R1.H2 := by
  intro cut gaps k m hk _ hm _ cap len
  obtain ⟨j, hj, hjp, top⟩ := cut k m hk hm cap len
  obtain ⟨i, hi, hgap⟩ := gaps k j hk hj hjp
  let P := Nat.nth Nat.Prime
  let a := P i
  let L := P (k+i-1)
  let U := P (k+i)
  have ha : a.Prime := Nat.prime_nth_prime _
  have hL : L.Prime := Nat.prime_nth_prime _
  have hU : U.Prime := Nat.prime_nth_prime _
  have posa : 0 < a^2 := pow_pos ha.pos _
  have posU : 0 < U^2 := pow_pos hU.pos _
  change (max (a-1) ((L^2-1) / a^2)).primeCounting < ((U^2-1) / a^2).primeCounting at hgap
  obtain ⟨c, hc, hlow, hu⟩ := prime_between hgap
  obtain ⟨hac, hl⟩ := max_lt_iff.mp hlow
  have ac : a ≤ c := by omega
  have left : L^2 ≤ a^2*c := by
    have h := (Nat.div_lt_iff_lt_mul posa).mp hl
    rw [mul_comm c] at h
    omega
  have right : a^2*c < U^2 := by
    have h := (Nat.le_div_iff_mul_le posa).mp hu
    rw [mul_comm c] at h
    omega
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have cmp : P (k+j) ≤ L := mono.monotone (by omega : k+j ≤ k+i-1)
  have gt : m < a^2*c := top.trans_le ((Nat.pow_le_pow_left cmp 2).trans left)
  have r : (a^2*c).sqrt.primeCounting = k+i := by
    have high := (count_bound (a^2*c).sqrt (k+i)).mpr (Nat.sqrt_lt'.mpr right)
    have low : ¬ (a^2*c).sqrt.primeCounting ≤ k+i-1 :=
      fun h => (Nat.le_sqrt'.mpr left).not_gt ((count_bound _ _).mp h)
    omega
  have cls := mixed_cube_class ha hc ac
  have before : (a-1).primeCounting = i := by
    rw [Nat.primeCounting_sub_one]
    exact Nat.primeCounting'_nth_eq _
  rw [r, before, Nat.add_sub_cancel] at cls
  refine ⟨a, a, c, ha, ha, hc, le_rfl, ac, ?_, ?_⟩
  · simpa only [pow_two] using gt
  · simpa only [pow_two] using cls

end OMA.R_oeis_a247834_R2_H3_R1_H2_R2
