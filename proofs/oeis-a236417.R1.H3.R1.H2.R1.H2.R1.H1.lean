import OMAReductions.R_oeis_a236417_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a236417 OMA.R_oeis_a236417_R1_H3_R1

/-! The 187 relevant residues in (751,1502].
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a236417.R1.H3.R1.H2.R1.H1.lean
Credit: @sashaMSU (extension and totient evaluator), @JeremyDevs (statement). -/
namespace PartitionWitness

-- Extend the partition recurrence from @lennyRug’s R1.H1 and @Sovexe’s R1.H3.R1.

-- Rows indexed by the largest allowed part, with 25 bits per weight.
-- No appeal to the generation algorithm: check the defining recurrence.
-- Multiplication by a geometric series adds any number of copies
-- of part k+1. Retain the low 84 coefficients, append this row.
private def table (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let t := table P k
    let row := t >>> (2100*k)
    let step := 25*(k+1)
    let series := ((1 <<< (step*(84/(k+1)+1))) - 1) / ((1 <<< step)-1)
    let u := if P (k+1) then (row*series) % (1 <<< 2100) else row
    t + (u <<< (2100*(k+1)))

private def full : ℕ := table (fun _ => true) 83
private def odds : ℕ := table (fun i => i%2 == 1) 83
private def cell (a k n : ℕ) := (a >>> (25*(84*k+n))) % 33554432
private def Valid (a : ℕ) (P : ℕ → Bool) : Prop :=
  (∀ n : Fin 84, cell a 0 n = if n.val = 0 then 1 else 0) ∧
  ∀ k : Fin 83, ∀ n : Fin 84, cell a (k.val+1) n = cell a k n +
    if P (k.val+1) && decide (k.val+1 ≤ n.val) then cell a (k.val+1) (n.val-(k.val+1)) else 0

set_option maxHeartbeats 6000000 in
private theorem vfull : Valid full (fun _ => true) := by
  unfold Valid
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem vodds : Valid odds (fun i => i%2 == 1) := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private lemma entry (m : ℕ) (hm : m < 84) : r m = cell full m m - cell odds m m := by
  let S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
    Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

  have S_zero (P : ℕ → Bool) (n : ℕ) : (S P 0 n).card = if n = 0 then 1 else 0 := by
    split_ifs with h
    · subst h
      have : S P 0 0 = Finset.univ := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i hi
        have h1 := x.parts_pos hi
        have h2 := Nat.Partition.le_of_mem_parts hi
        omega
      rw [this, Finset.card_univ, Fintype.card_unique]
    · dsimp only [S]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have hne : x.parts ≠ 0 := by
        intro h0
        have := x.parts_sum
        rw [h0] at this
        simp at this
        exact h this.symm
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := x.parts_pos hi
      have h2 := (hx i hi).1
      omega

  have S_succ (P : ℕ → Bool) (k n : ℕ) :
      (S P (k + 1) n).card = (S P k n).card +
        if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
    rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
      (fun x => (k + 1) ∉ x.parts)]
    congr 1
    · congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hk⟩ i hi
        have h3 := h i hi
        refine ⟨?_, h3.2⟩
        have : i ≠ k + 1 := fun e => hk (e ▸ hi)
        omega
      · intro h
        refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
        have := (h _ hk).1
        omega
    · split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hP, hle⟩ := hc
        refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
          ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro i hi
          rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
          exact hx.1 i (Multiset.mem_of_mem_erase hi)
        · intro x hx y hy h
          have := (Equiv.injective _) h
          exact congrArg Subtype.val this
        · intro y hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
              = (k + 1) ::ₘ y.parts :=
            Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
          refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro i hi
              rw [hp, Multiset.mem_cons] at hi
              rcases hi with rfl | hi
              · exact ⟨le_rfl, hP⟩
              · exact hy i hi
            · rw [not_not, hp]
              exact Multiset.mem_cons_self _ _
          · exact Equiv.apply_symm_apply _ y
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [not_not] at hk
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

  have c_eq (P : ℕ → Bool) (a : ℕ) (ha : Valid a P) :
      ∀ f k n : ℕ, k+n < f → k < 84 → n < 84 → cell a k n = (S P k n).card := by
    intro f
    induction f with
    | zero => intro k n h; omega
    | succ f ih =>
      intro k n h hk hn
      cases k with
      | zero => rw [S_zero]; exact ha.1 ⟨n,hn⟩
      | succ k =>
        have step := ha.2 ⟨k,by omega⟩ ⟨n,hn⟩
        dsimp only at step
        rw [step, S_succ P k n, ih k n (by omega) (by omega) hn]
        congr 1
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ih (k + 1) (n - (k + 1)) (by omega) hk (by omega)
        · rfl

  have pt_eq (n : ℕ) (hn : n < 84) : pt n = cell full n n := by
    rw [c_eq _ _ vfull 167 n n (by omega) hn hn, pt, ← Finset.card_univ]
    congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
    intro i hi
    exact Nat.Partition.le_of_mem_parts hi

  have q_eq (n : ℕ) (hn : n < 84) : q n = cell odds n n := by
    rw [c_eq _ _ vodds 167 n n (by omega) hn hn, q, ← Nat.Partition.card_odds_eq_card_distincts]
    congr 1
    ext x
    simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
    constructor
    · intro h i hi
      exact ⟨Nat.Partition.le_of_mem_parts hi, h i hi⟩
    · intro h i hi
      exact (h i hi).2
  exact congrArg₂ Nat.sub (pt_eq m hm) (q_eq m hm)

private theorem values :
    cell full 53 53 - cell odds 53 53 = 324811 ∧
    cell full 71 71 - cell odds 71 71 = 4664213 ∧
    cell full 83 83 - cell odds 83 83 = 23236771 := by decide +kernel

private theorem tested : Nat.Prime 324811 ∧ Nat.Prime 4664213 ∧ Nat.Prime 23236771 := by
  have cert (p : ℕ) (lo : 5000 < p) (hi : p ≤ 5000^2)
      (c : ∀ i : Fin 51, ∀ j : Fin 100, p % (100*i.val+j.val+2) ≠ 0) : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
    have le : m ≤ 5000 := by nlinarith [Nat.le_sqrt.mp hs]
    have h := c ⟨(m-2)/100, by omega⟩ ⟨(m-2)%100, by omega⟩
    dsimp only at h
    rw [show 100*((m-2)/100)+(m-2)%100+2 = m by omega] at h
    exact h (Nat.mod_eq_zero_of_dvd hd)
  exact ⟨cert _ (by decide) (by decide) (by decide +kernel),
    cert _ (by decide) (by decide) (by decide +kernel),
    cert _ (by decide) (by decide) (by decide +kernel)⟩

private theorem more : (r 53).Prime ∧ (r 71).Prime ∧ (r 83).Prime :=
  ⟨((entry 53 (by decide)).trans values.1).symm ▸ tested.1,
   ((entry 71 (by decide)).trans values.2.1).symm ▸ tested.2.1,
   ((entry 83 (by decide)).trans values.2.2).symm ▸ tested.2.2⟩

private def phi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := n.minFac
    let q := n / p
    (if q % p = 0 then p else p-1) * phi k q

private theorem correct (k n : ℕ) (hn : 0 < n) (hb : n < 2^k) :
    phi k n = n.totient := by
  induction k generalizing n with
  | zero => simp at hb; omega
  | succ k ih =>
    rw [phi]
    split
    · subst n; simp
    next h =>
      let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime h
      have e : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq : 0 < q := Nat.pos_of_mul_pos_left (e.symm ▸ hn : 0 < p * q)
      have hsmall : q < 2^k := by
        rw [pow_succ] at hb
        have := Nat.mul_le_mul_right q hp.two_le
        omega
      change (if q % p = 0 then p else p-1) * phi k q = _
      rw [ih q hq hsmall]
      split
      · next hd => exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd)).symm.trans (congrArg Nat.totient e)
      · next hd => exact (Nat.totient_mul_of_prime_of_not_dvd hp (mt Nat.mod_eq_zero_of_dvd hd)).symm.trans (congrArg Nat.totient e)


-- Each row gives x, y, e and p, in order of increasing n.
private def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(335, 105, 1, 71), (35, 181, 1, 43), (39, 181, 1, 43), (37, 365, 0, 43),
   (15, 189, 1, 23), (5, 385, 0, 23), (105, 337, 0, 53), (29, 377, 0, 43),
   (57, 365, 0, 43), (63, 91, 2, 43), (53, 371, 0, 53), (715, 21, 1, 53),
   (63, 185, 1, 43), (69, 369, 0, 43), (91, 45, 3, 53), (765, 25, 0, 43),
   (777, 21, 0, 43), (63, 95, 2, 43), (55, 193, 1, 53), (765, 33, 0, 43),
   (17, 409, 0, 43), (69, 385, 0, 43), (53, 395, 0, 53), (819, 7, 1, 43),
   (45, 403, 0, 43), (819, 9, 1, 43), (45, 407, 0, 43), (5, 429, 0, 23),
   (831, 9, 1, 53), (35, 209, 1, 43), (39, 209, 1, 43), (13, 433, 0, 43),
   (55, 207, 1, 43), (21, 433, 0, 43), (855, 9, 1, 43), (125, 385, 0, 71),
   (45, 427, 0, 43), (35, 217, 1, 43), (39, 217, 1, 43), (785, 63, 0, 71),
   (105, 405, 0, 43), (855, 1, 5, 53), (915, 1, 2, 43), (63, 27, 4, 43),
   (15, 229, 1, 43), (5, 465, 0, 23), (63, 219, 1, 43), (29, 457, 0, 53),
   (37, 455, 0, 43), (63, 111, 2, 43), (37, 459, 0, 43), (75, 221, 1, 53),
   (87, 219, 1, 53), (57, 455, 0, 43), (945, 13, 0, 43), (13, 481, 0, 43),
   (165, 407, 0, 71), (21, 481, 0, 43), (945, 21, 0, 43), (123, 217, 1, 71),
   (5, 495, 0, 23), (51, 237, 1, 43), (33, 485, 0, 43), (41, 483, 0, 43),
   (35, 61, 3, 53), (39, 61, 3, 53), (69, 475, 0, 53), (87, 117, 2, 53),
   (35, 31, 4, 53), (39, 31, 4, 53), (13, 511, 0, 43), (51, 247, 1, 53),
   (21, 511, 0, 43), (17, 515, 0, 43), (141, 455, 0, 71), (5, 525, 0, 23),
   (5, 527, 0, 43), (97, 483, 0, 71), (37, 515, 0, 53), (5, 533, 0, 43),
   (85, 495, 0, 53), (999, 5, 3, 71), (1035, 3, 3, 53), (51, 259, 1, 53),
   (1071, 5, 1, 53), (55, 65, 3, 53), (45, 527, 0, 53), (13, 545, 0, 43),
   (969, 69, 0, 71), (21, 545, 0, 43), (51, 133, 2, 53), (69, 525, 0, 43),
   (1023, 25, 1, 71), (25, 551, 0, 53), (45, 543, 0, 43), (33, 551, 0, 53),
   (123, 127, 2, 83), (45, 549, 0, 43), (37, 555, 0, 43), (35, 279, 1, 43),
   (39, 279, 1, 43), (93, 533, 0, 71), (1155, 1, 2, 43), (57, 555, 0, 43),
   (975, 49, 1, 83), (55, 35, 4, 53), (35, 143, 2, 53), (25, 579, 0, 43),
   (39, 287, 1, 53), (33, 579, 0, 43), (75, 35, 4, 53), (15, 37, 4, 53),
   (63, 285, 1, 43), (37, 585, 0, 43), (1155, 7, 2, 53), (25, 595, 0, 43),
   (55, 291, 1, 53), (33, 595, 0, 43), (39, 297, 1, 43), (15, 19, 5, 53),
   (13, 611, 0, 53), (75, 291, 1, 53), (21, 611, 0, 53), (29, 609, 0, 43),
   (141, 555, 0, 71), (35, 305, 1, 53), (39, 305, 1, 53), (17, 623, 0, 53),
   (35, 77, 3, 53), (39, 77, 3, 53), (35, 155, 2, 53), (39, 155, 2, 53),
   (65, 609, 0, 53), (65, 611, 0, 71), (87, 301, 1, 71), (25, 635, 0, 53),
   (45, 627, 0, 43), (33, 635, 0, 53), (15, 323, 1, 53), (123, 297, 1, 71),
   (63, 313, 1, 71), (29, 645, 0, 43), (63, 315, 1, 43), (13, 657, 0, 43),
   (95, 309, 1, 71), (21, 657, 0, 43), (39, 325, 1, 53), (13, 665, 0, 43),
   (45, 651, 0, 43), (21, 665, 0, 43), (65, 645, 0, 53), (33, 663, 0, 43),
   (1305, 29, 0, 71), (41, 663, 0, 53), (69, 651, 0, 53), (29, 673, 0, 71),
   (147, 77, 3, 83), (51, 333, 1, 53), (147, 155, 2, 83), (87, 163, 2, 83),
   (45, 675, 0, 43), (55, 21, 5, 53), (13, 695, 0, 53), (91, 329, 1, 83),
   (21, 695, 0, 53), (37, 689, 0, 71), (5, 707, 0, 53), (1407, 1, 3, 71),
   (69, 679, 0, 71), (45, 693, 0, 43), (5, 715, 0, 43), (39, 175, 2, 53),
   (1377, 33, 0, 83), (147, 325, 1, 83), (5, 723, 0, 43), (51, 351, 1, 53),
   (85, 687, 0, 71), (73, 695, 0, 83), (165, 651, 0, 71), (15, 91, 3, 53),
   (15, 365, 1, 53), (1449, 15, 0, 71), (55, 357, 1, 53), (1395, 23, 1, 83),
   (45, 723, 0, 53), (13, 741, 0, 43), (29, 735, 0, 43)]

private def valid (i : ℕ) : Bool :=
  let (x,y,e,p) := rows.getD i (0,0,0,0)
  decide (x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = 755 + 4*i ∧
    p.Prime ∧ (p = 23 ∨ p = 43 ∨ p = 53 ∨ p = 71 ∨ p = 83) ∧
    ((4 ∣ phi 11 x ∧ 24 ∣ 2^e*phi 11 y ∧
      12*p = 6*phi 11 x + 2^e*phi 11 y + 12) ∨
     (24 ∣ phi 11 x ∧ 4 ∣ 2^e*phi 11 y ∧
      12*p = 6*(2^e*phi 11 y) + phi 11 x + 12)))

set_option maxRecDepth 6000 in
private theorem checked : (List.range 187).all valid = true := by decide +kernel

theorem proveStep : OMA.R_oeis_a236417_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 187 ∧ n = 755 + 4*i := by
    exact ⟨(n-755)/4, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  rcases hrow : rows.getD i (0,0,0,0) with ⟨x,y,e,p⟩
  unfold valid at h
  rw [hrow] at h
  obtain ⟨hx,hy,hn,hp,hcases,heq⟩ := of_decide_eq_true h
  have hx' : x < 2048 := by omega
  have hy' : y < 2048 := by
    have := Nat.le_mul_of_pos_left y (show 0 < 2^(e+1) by positivity)
    omega
  rw [correct 11 x (by omega) hx', correct 11 y (by omega) hy'] at heq
  refine ⟨x,y,e,p,hx,hy,hn,hp,?_,heq⟩
  obtain ⟨_,h23,h43⟩ := small_primes
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact h23
  · exact h43
  · exact more.1
  · exact more.2.1
  · exact more.2.2
end PartitionWitness

theorem OMA.solution : OMA.R_oeis_a236417_R1_H3_R1_H2_R1_H2_R1.H1 := PartitionWitness.proveStep
