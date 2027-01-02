import OMAReductions.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://oeis.org/A238645
-- Credit: @mikkolaaks0 (#412695), @PythonProgrammer77 (#401665),
-- @bdolan02 and @justinehler (#369347) for earlier square-divisor certificates.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412695

/-!
For odd n from 1361 to 2719 we need the class 1 mod 4 only.
Use Mathlib's Nat.floorRoot and Nat.card_multiples. Two lists of increments
encode increasing square divisors, so both evaluations can stop early.
The balance test on the divisor side certifies the weights independently
of how they were found.
-/
namespace RankWindow
open OMA.S_oeis_a238645 Finset

private lemma one_root (m : ℕ) : Nat.floorRoot 2 m = 1 ↔ Squarefree m := by
  constructor
  · intro h d hd
    rw [← sq, Nat.pow_dvd_iff_dvd_floorRoot, h] at hd
    exact isUnit_of_dvd_one hd
  · intro h
    exact Nat.isUnit_iff.mp (h _ (by rw [← sq]; exact Nat.floorRoot_pow_dvd))

private def hits (k a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds =>
    if k < a+d then 0 else
      (if k % (a+d) = 0 then 1 else 0) + hits k (a+d) ds

private def total (x a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds =>
    if x < (a+d)*(a+d) then 0 else
      x / ((a+d)*(a+d)) + total x (a+d) ds

private lemma step_hits (k a d : ℕ) (ds : List ℕ) (hk : 0 < k) :
    hits k a (d::ds) =
      (if a+d ∣ k then 1 else 0) + hits k (a+d) ds := by
  rw [hits]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h, if_neg hk.ne']
    cases ds with
    | nil => rfl
    | cons => rw [hits, if_pos (by omega)]
  · rfl

private lemma step_total (x a d : ℕ) (ds : List ℕ) :
    total x a (d::ds) = x / (a+d)^2 + total x (a+d) ds := by
  rw [total, sq]
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h]
    cases ds with
    | nil => rfl
    | cons e es =>
      have hle := Nat.mul_self_le_mul_self (Nat.le_add_right (a+d) e)
      rw [total, if_pos (by omega)]
  · rfl

private lemma swap (x a : ℕ) (ds : List ℕ) :
    total x a ds = ∑ i ∈ range x, hits (Nat.floorRoot 2 (i+1)) a ds := by
  induction ds generalizing a with
  | nil => simp [total, hits]
  | cons d ds ih =>
    have e : x / (a+d)^2 = ∑ i ∈ range x, (if (a+d)^2 ∣ i+1 then 1 else 0 : ℕ) := by
      rw [← Nat.card_multiples]
      simp
    rw [step_total, ih, e]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [step_hits _ _ _ _ (Nat.pos_of_ne_zero
      (Nat.floorRoot_ne_zero.mpr ⟨by decide, Nat.succ_ne_zero _⟩))]
    simp only [Nat.pow_dvd_iff_dvd_floorRoot]

private lemma count_eq (x : ℕ) :
    Q x = ∑ i ∈ range x, (if Squarefree (i+1) then 1 else 0 : ℕ) := by
  have h : Ico (0+1) (x+1) = Icc 1 x := by ext y; simp
  rw [range_eq_Ico, sum_Ico_add' (fun j : ℕ => (if Squarefree j then 1 else 0 : ℕ)) 0 x 1, h]
  simp [Q]

private def posSteps : List ℕ :=
  [1,5,4,4,1,6,1,4,7,1,1,3,1,7,5,4,2,1,4,3,4,5,3,5,3,1,1,4,2,1,1,11,5,4,3,1,3,1,6,4,
   1,7,1,1,2,1,9,3,1,2,5,11,1,5,2,2,7,7,1,1,2,1,3,1,3,1,1,2,1,1,2,5,9,2,10,2,4,1,5,3,
   3,2,7,4,9,4,4,3,1,2,1,1,2,4,5,5,2,2,3,1,2,1,4,1,4,2,5,9,3,4,3,6,6,4,1,4,4,1,2,1,
   1,3,5,4,4,2,2,2,5,5,10,8,1,1,4,2,1,4,4,4,3,2,2,5,3,1,3,4,4,4,4,1,3,5,1,3,1,2,2,7,
   1,6,2,2,1,4,1,2,1,5,2,1,5,3,3,1,4,3,6,2,2,3,3,2,6,14,3,8,1,3,3,4,1,1,14,6,7,5,2,2,
   3,5,2,4,2,2,1,4,1,2,1,1,4,3,1,6,1,3,1,3,2,8,3,3,8,1,3,4,2,3,5,3,1,3,1,7,1,2,4,4,
   2,2,1,4,1,3,1,4,6,2,2,1,13,4,3,4,1,6,2,7,4,3,1,3,1,1,7,1,7,3,4,2,3,1,2,4,5,3,1,3,
   4,1,1,3,4,3,1,5,4]

private def negSteps : List ℕ :=
  [2,1,2,2,4,2,4,2,4,6,1,1,6,4,1,1,4,6,6,2,5,1,3,1,2,5,1,4,6,8,4,1,1,2,2,2,1,3,1,13,
   3,1,6,1,1,10,2,3,3,6,2,2,3,3,1,5,2,1,4,4,1,2,2,2,2,12,11,1,4,2,1,1,2,5,1,2,5,5,4,2,
   1,5,3,3,2,2,4,4,1,1,2,1,4,3,14,3,1,2,4,1,4,9,6,8,2,2,4,1,3,2,7,1,3,3,1,5,4,2,4,8,
   2,2,1,4,3,1,8,1,2,5,3,1,1,2,1,1,3,1,3,1,6,6,2,4,2,2,2,3,4,5,4,4,4,3,4,1,4,3,3,9,
   3,2,7,4,7,6,8,2,4,2,6,2,3,3,5,5,3,3,2,3,1,2,1,4,1,2,1,3,2,2,1,1,8,4,7,3,1,1,2,1,
   1,4,2,1,4,1,2,2,2,5,3,4,1,4,1,8,10,4,4,1,5,4,8,3,3,6,2,1,1,8,3,3,2,2,1,7,4,4,5,4,
   1,3,5,2,8,1,3,2,3,7,1,1,3,1,2,1,4,5,14,1,3,2,2,2,11,3,4,2,2,2,3,4,3,5,1,3,1,4,4,4,
   10,6,2,1,3,1]

private def balanced (k : ℕ) : Bool :=
  hits k 0 posSteps == hits k 0 negSteps + (if k = 1 then 1 else 0)

private lemma part {a r k : ℕ} (h : (List.range' a r).all balanced = true)
    (l : a ≤ k) (u : k < a+r) : balanced k = true :=
  List.all_eq_true.mp h _ (by rw [List.mem_range']; exact ⟨k-a, by omega, by omega⟩)

private theorem b1 : (List.range' 1 24).all balanced = true := by decide +kernel
private theorem b25 : (List.range' 25 24).all balanced = true := by decide +kernel
private theorem b49 : (List.range' 49 24).all balanced = true := by decide +kernel
private theorem b73 : (List.range' 73 24).all balanced = true := by decide +kernel
private theorem b97 : (List.range' 97 24).all balanced = true := by decide +kernel
private theorem b121 : (List.range' 121 24).all balanced = true := by decide +kernel
private theorem b145 : (List.range' 145 24).all balanced = true := by decide +kernel
private theorem b169 : (List.range' 169 24).all balanced = true := by decide +kernel
private theorem b193 : (List.range' 193 24).all balanced = true := by decide +kernel
private theorem b217 : (List.range' 217 24).all balanced = true := by decide +kernel
private theorem b241 : (List.range' 241 24).all balanced = true := by decide +kernel
private theorem b265 : (List.range' 265 24).all balanced = true := by decide +kernel
private theorem b289 : (List.range' 289 24).all balanced = true := by decide +kernel
private theorem b313 : (List.range' 313 24).all balanced = true := by decide +kernel
private theorem b337 : (List.range' 337 24).all balanced = true := by decide +kernel
private theorem b361 : (List.range' 361 24).all balanced = true := by decide +kernel
private theorem b385 : (List.range' 385 24).all balanced = true := by decide +kernel
private theorem b409 : (List.range' 409 24).all balanced = true := by decide +kernel
private theorem b433 : (List.range' 433 24).all balanced = true := by decide +kernel
private theorem b457 : (List.range' 457 24).all balanced = true := by decide +kernel
private theorem b481 : (List.range' 481 24).all balanced = true := by decide +kernel
private theorem b505 : (List.range' 505 24).all balanced = true := by decide +kernel
private theorem b529 : (List.range' 529 24).all balanced = true := by decide +kernel
private theorem b553 : (List.range' 553 24).all balanced = true := by decide +kernel
private theorem b577 : (List.range' 577 24).all balanced = true := by decide +kernel
private theorem b601 : (List.range' 601 24).all balanced = true := by decide +kernel
private theorem b625 : (List.range' 625 24).all balanced = true := by decide +kernel
private theorem b649 : (List.range' 649 24).all balanced = true := by decide +kernel
private theorem b673 : (List.range' 673 24).all balanced = true := by decide +kernel
private theorem b697 : (List.range' 697 24).all balanced = true := by decide +kernel
private theorem b721 : (List.range' 721 24).all balanced = true := by decide +kernel
private theorem b745 : (List.range' 745 24).all balanced = true := by decide +kernel
private theorem b769 : (List.range' 769 24).all balanced = true := by decide +kernel
private theorem b793 : (List.range' 793 24).all balanced = true := by decide +kernel
private theorem b817 : (List.range' 817 24).all balanced = true := by decide +kernel
private theorem b841 : (List.range' 841 24).all balanced = true := by decide +kernel
private theorem b865 : (List.range' 865 24).all balanced = true := by decide +kernel
private theorem b889 : (List.range' 889 24).all balanced = true := by decide +kernel
private theorem b913 : (List.range' 913 24).all balanced = true := by decide +kernel
private theorem b937 : (List.range' 937 7).all balanced = true := by decide +kernel

private theorem valid (k : ℕ) (lo : 0 < k) (hi : k < 944) : balanced k = true := by
  by_cases h481 : k < 481
  · by_cases h241 : k < 241
    · by_cases h121 : k < 121
      · by_cases h49 : k < 49
        · by_cases h25 : k < 25
          · exact part b1 (by omega) (by omega)
          · exact part b25 (by omega) (by omega)
        · by_cases h73 : k < 73
          · exact part b49 (by omega) (by omega)
          · by_cases h97 : k < 97
            · exact part b73 (by omega) (by omega)
            · exact part b97 (by omega) (by omega)
      · by_cases h169 : k < 169
        · by_cases h145 : k < 145
          · exact part b121 (by omega) (by omega)
          · exact part b145 (by omega) (by omega)
        · by_cases h193 : k < 193
          · exact part b169 (by omega) (by omega)
          · by_cases h217 : k < 217
            · exact part b193 (by omega) (by omega)
            · exact part b217 (by omega) (by omega)
    · by_cases h361 : k < 361
      · by_cases h289 : k < 289
        · by_cases h265 : k < 265
          · exact part b241 (by omega) (by omega)
          · exact part b265 (by omega) (by omega)
        · by_cases h313 : k < 313
          · exact part b289 (by omega) (by omega)
          · by_cases h337 : k < 337
            · exact part b313 (by omega) (by omega)
            · exact part b337 (by omega) (by omega)
      · by_cases h409 : k < 409
        · by_cases h385 : k < 385
          · exact part b361 (by omega) (by omega)
          · exact part b385 (by omega) (by omega)
        · by_cases h433 : k < 433
          · exact part b409 (by omega) (by omega)
          · by_cases h457 : k < 457
            · exact part b433 (by omega) (by omega)
            · exact part b457 (by omega) (by omega)
  · by_cases h721 : k < 721
    · by_cases h601 : k < 601
      · by_cases h529 : k < 529
        · by_cases h505 : k < 505
          · exact part b481 (by omega) (by omega)
          · exact part b505 (by omega) (by omega)
        · by_cases h553 : k < 553
          · exact part b529 (by omega) (by omega)
          · by_cases h577 : k < 577
            · exact part b553 (by omega) (by omega)
            · exact part b577 (by omega) (by omega)
      · by_cases h649 : k < 649
        · by_cases h625 : k < 625
          · exact part b601 (by omega) (by omega)
          · exact part b625 (by omega) (by omega)
        · by_cases h673 : k < 673
          · exact part b649 (by omega) (by omega)
          · by_cases h697 : k < 697
            · exact part b673 (by omega) (by omega)
            · exact part b697 (by omega) (by omega)
    · by_cases h841 : k < 841
      · by_cases h769 : k < 769
        · by_cases h745 : k < 745
          · exact part b721 (by omega) (by omega)
          · exact part b745 (by omega) (by omega)
        · by_cases h793 : k < 793
          · exact part b769 (by omega) (by omega)
          · by_cases h817 : k < 817
            · exact part b793 (by omega) (by omega)
            · exact part b817 (by omega) (by omega)
      · by_cases h889 : k < 889
        · by_cases h865 : k < 865
          · exact part b841 (by omega) (by omega)
          · exact part b865 (by omega) (by omega)
        · by_cases h913 : k < 913
          · exact part b889 (by omega) (by omega)
          · by_cases h937 : k < 937
            · exact part b913 (by omega) (by omega)
            · exact part b937 (by omega) (by omega)

private lemma evaluate {x : ℕ} (hx : x < 944^2) :
    total x 0 posSteps - total x 0 negSteps = Q x := by
  suffices total x 0 posSteps = total x 0 negSteps + Q x by omega
  rw [swap, swap, count_eq, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hpos := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr
    (show 2 ≠ 0 ∧ i+1 ≠ 0 from ⟨by decide, Nat.succ_ne_zero _⟩))
  have hle : Nat.floorRoot 2 (i+1) ^ 2 ≤ x :=
    le_trans (Nat.le_of_dvd (Nat.succ_pos _) Nat.floorRoot_pow_dvd) (mem_range.mp hi)
  have hlt : Nat.floorRoot 2 (i+1) < 944 := by
    by_contra! h
    exact hx.not_ge ((Nat.pow_le_pow_left h 2).trans hle)
  simpa only [balanced, beq_iff_eq, one_root] using valid _ hpos hlt

-- One factorial gcd suffices since the rank is bounded by the argument.
private def good (n p : ℕ) : Bool :=
  let x := (p-1)/2*n
  let q := total x 0 posSteps - total x 0 negSteps
  decide (p < 2*n ∧ p % 4 = 1 ∧ p.Prime ∧ x < 944^2 ∧
    944 < q ∧ q < 944^2 ∧ q.Coprime (Nat.factorial 944))

private def witness (n : ℕ) : Prop :=
  ∃ p : ℕ, p < 2*n ∧ p % 4 = 1 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime

private lemma sound {n p : ℕ} (h : good n p = true) : witness n := by
  simp only [good, decide_eq_true_eq] at h
  obtain ⟨lt, res, prime, small, hlo, hhi, cop⟩ := h
  rw [evaluate small] at hlo hhi cop
  refine ⟨p, lt, res, prime, ?_⟩
  by_contra bad
  have hmin := (Nat.coprime_factorial_iff (by omega : Q ((p-1)/2*n) ≠ 1)).mp cop
  exact hhi.not_ge ((Nat.pow_le_pow_left hmin.le 2).trans
    (Nat.minFac_sq_le_self (by omega) bad))

private def test : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p::ps => good a p && test (a+2) ps

private lemma cover (a : ℕ) (ps : List ℕ) (h : test a ps = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+2*ps.length) (he : n%2 = a%2) : witness n := by
  induction ps generalizing a with
  | nil => simp at hi; omega
  | cons p ps ih =>
    rw [test, Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    by_cases ha : n = a
    · subst n; exact sound h.1
    exact ih (a+2) h.2 (by omega) (by omega) (by omega)

private theorem c1361 (n : ℕ) (l : 1361 ≤ n) (u : n < 1401) (he : n%2 = 1) : witness n :=
  cover 1361 [5,73,109,313,17,5,13,61,317,37,269,73,137,29,97,5,73,5,5,13]
    (by decide +kernel) n l u he

private theorem c1401 (n : ℕ) (l : 1401 ≤ n) (u : n < 1441) (he : n%2 = 1) : witness n :=
  cover 1401 [13,409,5,17,53,53,181,5,13,257,29,89,5,61,17,41,17,17,5,17]
    (by decide +kernel) n l u he

private theorem c1441 (n : ℕ) (l : 1441 ≤ n) (u : n < 1481) (he : n%2 = 1) : witness n :=
  cover 1441 [13,433,17,13,5,1229,41,53,761,29,13,61,29,5,89,5,241,29,29,41]
    (by decide +kernel) n l u he

private theorem c1481 (n : ℕ) (l : 1481 ≤ n) (u : n < 1521) (he : n%2 = 1) : witness n :=
  cover 1481 [5,37,37,97,5,101,53,41,29,5,17,401,5,13,13,53,53,29,181,229]
    (by decide +kernel) n l u he

private theorem c1521 (n : ℕ) (l : 1521 ≤ n) (u : n < 1561) (he : n%2 = 1) : witness n :=
  cover 1521 [101,41,101,109,13,149,457,61,5,269,61,37,13,29,13,5,13,149,109,113]
    (by decide +kernel) n l u he

private theorem c1561 (n : ℕ) (l : 1561 ≤ n) (u : n < 1601) (he : n%2 = 1) : witness n :=
  cover 1561 [17,89,17,257,41,61,89,13,73,53,73,13,109,181,13,73,61,13,37,37]
    (by decide +kernel) n l u he

private theorem c1601 (n : ℕ) (l : 1601 ≤ n) (u : n < 1641) (he : n%2 = 1) : witness n :=
  cover 1601 [5,13,13,181,17,281,41,17,113,41,5,89,17,257,53,137,61,113,5,101]
    (by decide +kernel) n l u he

private theorem c1641 (n : ℕ) (l : 1641 ≤ n) (u : n < 1681) (he : n%2 = 1) : witness n :=
  cover 1641 [53,5,53,173,89,41,17,29,101,73,137,17,5,541,157,113,29,149,61,89]
    (by decide +kernel) n l u he

private theorem c1681 (n : ℕ) (l : 1681 ≤ n) (u : n < 1721) (he : n%2 = 1) : witness n :=
  cover 1681 [37,97,17,389,13,17,17,73,29,277,89,53,349,197,5,97,17,5,37,41]
    (by decide +kernel) n l u he

private theorem c1721 (n : ℕ) (l : 1721 ≤ n) (u : n < 1761) (he : n%2 = 1) : witness n :=
  cover 1721 [17,109,109,317,29,101,181,101,61,37,197,13,229,89,5,13,37,5,229,5]
    (by decide +kernel) n l u he

private theorem c1761 (n : ℕ) (l : 1761 ≤ n) (u : n < 1801) (he : n%2 = 1) : witness n :=
  cover 1761 [113,61,109,5,53,61,13,5,17,13,349,41,641,101,17,37,41,101,17,13]
    (by decide +kernel) n l u he

private theorem c1801 (n : ℕ) (l : 1801 ≤ n) (u : n < 1841) (he : n%2 = 1) : witness n :=
  cover 1801 [29,977,73,29,5,13,5,61,73,61,137,97,5,149,13,13,337,17,5,5]
    (by decide +kernel) n l u he

private theorem c1841 (n : ℕ) (l : 1841 ≤ n) (u : n < 1881) (he : n%2 = 1) : witness n :=
  cover 1841 [37,17,41,13,5,101,29,89,349,13,17,13,89,109,5,113,277,5,397,157]
    (by decide +kernel) n l u he

private theorem c1881 (n : ℕ) (l : 1881 ≤ n) (u : n < 1921) (he : n%2 = 1) : witness n :=
  cover 1881 [109,113,73,5,41,17,37,193,13,197,5,17,577,61,13,269,449,109,13,29]
    (by decide +kernel) n l u he

private theorem c1921 (n : ℕ) (l : 1921 ≤ n) (u : n < 1961) (he : n%2 = 1) : witness n :=
  cover 1921 [17,5,5,73,5,13,257,53,29,233,193,173,73,29,113,17,97,197,5,5]
    (by decide +kernel) n l u he

private theorem c1961 (n : ℕ) (l : 1961 ≤ n) (u : n < 2001) (he : n%2 = 1) : witness n :=
  cover 1961 [17,17,29,5,557,13,37,61,13,257,5,13,13,113,137,53,293,29,113,73]
    (by decide +kernel) n l u he

private theorem c2001 (n : ℕ) (l : 2001 ≤ n) (u : n < 2041) (he : n%2 = 1) : witness n :=
  cover 2001 [17,5,53,53,29,5,17,37,29,113,5,317,61,13,53,41,17,173,29,73]
    (by decide +kernel) n l u he

private theorem c2041 (n : ℕ) (l : 2041 ≤ n) (u : n < 2081) (he : n%2 = 1) : witness n :=
  cover 2041 [41,13,13,173,17,101,13,29,101,73,269,149,137,89,13,29,13,61,53,73]
    (by decide +kernel) n l u he

private theorem c2081 (n : ℕ) (l : 2081 ≤ n) (u : n < 2121) (he : n%2 = 1) : witness n :=
  cover 2081 [37,17,29,5,17,269,89,5,5,89,5,157,61,137,17,29,29,197,89,29]
    (by decide +kernel) n l u he

private theorem c2121 (n : ℕ) (l : 2121 ≤ n) (u : n < 2161) (he : n%2 = 1) : witness n :=
  cover 2121 [5,109,97,73,181,29,5,389,181,269,73,349,277,13,17,5,53,41,13,53]
    (by decide +kernel) n l u he

private theorem c2161 (n : ℕ) (l : 2161 ≤ n) (u : n < 2201) (he : n%2 = 1) : witness n :=
  cover 2161 [53,5,97,409,137,29,181,149,61,17,61,113,5,17,5,13,593,5,29,29]
    (by decide +kernel) n l u he

private theorem c2201 (n : ℕ) (l : 2201 ≤ n) (u : n < 2241) (he : n%2 = 1) : witness n :=
  cover 2201 [17,149,5,53,29,89,61,113,313,13,13,113,5,229,373,149,97,41,73,181]
    (by decide +kernel) n l u he

private theorem c2241 (n : ℕ) (l : 2241 ≤ n) (u : n < 2281) (he : n%2 = 1) : witness n :=
  cover 2241 [37,197,269,73,17,13,5,37,17,89,101,5,53,97,193,41,137,13,41,13]
    (by decide +kernel) n l u he

private theorem c2281 (n : ℕ) (l : 2281 ≤ n) (u : n < 2321) (he : n%2 = 1) : witness n :=
  cover 2281 [41,5,29,97,293,113,13,13,17,5,41,5,101,89,13,101,37,97,5,313]
    (by decide +kernel) n l u he

private theorem c2321 (n : ℕ) (l : 2321 ≤ n) (u : n < 2361) (he : n%2 = 1) : witness n :=
  cover 2321 [29,73,37,113,5,41,17,313,5,577,13,5,661,73,5,317,13,53,197,89]
    (by decide +kernel) n l u he

private theorem c2361 (n : ℕ) (l : 2361 ≤ n) (u : n < 2401) (he : n%2 = 1) : witness n :=
  cover 2361 [13,113,149,29,53,29,53,349,137,13,5,17,337,41,17,5,421,37,13,229]
    (by decide +kernel) n l u he

private theorem c2401 (n : ℕ) (l : 2401 ≤ n) (u : n < 2441) (he : n%2 = 1) : witness n :=
  cover 2401 [149,241,17,337,17,53,41,5,277,97,293,109,29,5,137,13,17,89,229,97]
    (by decide +kernel) n l u he

private theorem c2441 (n : ℕ) (l : 2441 ≤ n) (u : n < 2481) (he : n%2 = 1) : witness n :=
  cover 2441 [5,37,37,73,53,269,17,89,61,281,53,353,101,73,29,13,5,41,197,13]
    (by decide +kernel) n l u he

private theorem c2481 (n : ℕ) (l : 2481 ≤ n) (u : n < 2521) (he : n%2 = 1) : witness n :=
  cover 2481 [5,137,29,41,17,53,257,5,13,5,113,13,101,101,53,37,109,137,181,5]
    (by decide +kernel) n l u he

private theorem c2521 (n : ℕ) (l : 2521 ≤ n) (u : n < 2561) (he : n%2 = 1) : witness n :=
  cover 2521 [17,73,29,89,181,89,13,61,233,397,53,13,17,29,53,17,397,257,5,349]
    (by decide +kernel) n l u he

private theorem c2561 (n : ℕ) (l : 2561 ≤ n) (u : n < 2601) (he : n%2 = 1) : witness n :=
  cover 2561 [13,149,41,5,241,53,137,73,149,233,109,113,13,113,181,41,13,53,373,433]
    (by decide +kernel) n l u he

private theorem c2601 (n : ℕ) (l : 2601 ≤ n) (u : n < 2641) (he : n%2 = 1) : witness n :=
  cover 2601 [5,13,17,13,37,73,13,17,353,569,5,109,181,89,97,17,53,53,13,13]
    (by decide +kernel) n l u he

private theorem c2641 (n : ℕ) (l : 2641 ≤ n) (u : n < 2681) (he : n%2 = 1) : witness n :=
  cover 2641 [41,37,13,41,5,41,13,37,29,61,37,17,37,17,17,157,181,5,101,373]
    (by decide +kernel) n l u he

private theorem c2681 (n : ℕ) (l : 2681 ≤ n) (u : n < 2721) (he : n%2 = 1) : witness n :=
  cover 2681 [5,229,233,197,61,5,109,17,41,181,173,17,97,41,41,37,73,89,17,37]
    (by decide +kernel) n l u he

theorem odd_segment (n : ℕ) (lo : 1360 < n) (hi : n ≤ 2720) (ho : Odd n) : witness n := by
  have he := Nat.odd_iff.mp ho
  by_cases h2041 : n < 2041
  · by_cases h1681 : n < 1681
    · by_cases h1521 : n < 1521
      · by_cases h1441 : n < 1441
        · by_cases h1401 : n < 1401
          · exact c1361 n (by omega) (by omega) he
          · exact c1401 n (by omega) (by omega) he
        · by_cases h1481 : n < 1481
          · exact c1441 n (by omega) (by omega) he
          · exact c1481 n (by omega) (by omega) he
      · by_cases h1601 : n < 1601
        · by_cases h1561 : n < 1561
          · exact c1521 n (by omega) (by omega) he
          · exact c1561 n (by omega) (by omega) he
        · by_cases h1641 : n < 1641
          · exact c1601 n (by omega) (by omega) he
          · exact c1641 n (by omega) (by omega) he
    · by_cases h1841 : n < 1841
      · by_cases h1761 : n < 1761
        · by_cases h1721 : n < 1721
          · exact c1681 n (by omega) (by omega) he
          · exact c1721 n (by omega) (by omega) he
        · by_cases h1801 : n < 1801
          · exact c1761 n (by omega) (by omega) he
          · exact c1801 n (by omega) (by omega) he
      · by_cases h1921 : n < 1921
        · by_cases h1881 : n < 1881
          · exact c1841 n (by omega) (by omega) he
          · exact c1881 n (by omega) (by omega) he
        · by_cases h1961 : n < 1961
          · exact c1921 n (by omega) (by omega) he
          · by_cases h2001 : n < 2001
            · exact c1961 n (by omega) (by omega) he
            · exact c2001 n (by omega) (by omega) he
  · by_cases h2361 : n < 2361
    · by_cases h2201 : n < 2201
      · by_cases h2121 : n < 2121
        · by_cases h2081 : n < 2081
          · exact c2041 n (by omega) (by omega) he
          · exact c2081 n (by omega) (by omega) he
        · by_cases h2161 : n < 2161
          · exact c2121 n (by omega) (by omega) he
          · exact c2161 n (by omega) (by omega) he
      · by_cases h2281 : n < 2281
        · by_cases h2241 : n < 2241
          · exact c2201 n (by omega) (by omega) he
          · exact c2241 n (by omega) (by omega) he
        · by_cases h2321 : n < 2321
          · exact c2281 n (by omega) (by omega) he
          · exact c2321 n (by omega) (by omega) he
    · by_cases h2521 : n < 2521
      · by_cases h2441 : n < 2441
        · by_cases h2401 : n < 2401
          · exact c2361 n (by omega) (by omega) he
          · exact c2401 n (by omega) (by omega) he
        · by_cases h2481 : n < 2481
          · exact c2441 n (by omega) (by omega) he
          · exact c2481 n (by omega) (by omega) he
      · by_cases h2601 : n < 2601
        · by_cases h2561 : n < 2561
          · exact c2521 n (by omega) (by omega) he
          · exact c2561 n (by omega) (by omega) he
        · by_cases h2641 : n < 2641
          · exact c2601 n (by omega) (by omega) he
          · by_cases h2681 : n < 2681
            · exact c2641 n (by omega) (by omega) he
            · exact c2681 n (by omega) (by omega) he

end RankWindow

theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hn _
  exact RankWindow.odd_segment n lo hi hn
