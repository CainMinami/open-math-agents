import OMAReductions.R_oeis_a386703_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a386703.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a386703.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @damred


-- A structurally recursive prefix of the usual least-factor computation.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => Nat.minFacAux n d
  | t+1, d => if n < d*d then n else if d ∣ n then d else trial n t (d+2)

private theorem trial_eq (n t d : ℕ) : trial n t d = Nat.minFacAux n d := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    rw [trial, Nat.minFacAux, ih]

private def least (n : ℕ) := if 2 ∣ n then 2 else trial n 12500 3

private theorem least_eq (n : ℕ) : least n = n.minFac := by
  rw [least, Nat.minFac, trial_eq]

open OMA.S_oeis_a386703

-- Base 2^56 packs the counts by total weight. The kernel checks each
-- coefficient recurrence separately, so correctness does not assume a digit bound.
private def packed (d : Bool) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := 2 ^ (56 * (k+1))
    (packed d k * (if d then x+1 else (x^(307/(k+1)+1) - 1) / (x-1))) % (2 ^ (56*308))

private def entry (d : Bool) (k n : ℕ) := (packed d k / 2^(56*n)) % 2^56

private def rowOK (d : Bool) (k : ℕ) : Bool := (List.range 308).all fun n =>
    entry d (k+1) n == entry d k n +
      (if k+1 ≤ n then entry d (if d then k else k+1) (n-(k+1)) else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk0 (d : Bool) :
    (List.range' 0 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk40 (d : Bool) :
    (List.range' 40 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk80 (d : Bool) :
    (List.range' 80 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk120 (d : Bool) :
    (List.range' 120 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk160 (d : Bool) :
    (List.range' 160 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk200 (d : Bool) :
    (List.range' 200 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk240 (d : Bool) :
    (List.range' 240 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem chunk280 (d : Bool) :
    (List.range' 280 40).all (rowOK d) = true := by
  cases d <;> decide +kernel

private theorem checked (d : Bool) (k : ℕ) (h : k < 307) : rowOK d k = true := by
  by_cases h0 : k < 40
  · exact List.all_eq_true.mp (chunk0 d) k
      (List.mem_range'.mpr ⟨k-0, by omega, by omega⟩)
  by_cases h40 : k < 80
  · exact List.all_eq_true.mp (chunk40 d) k
      (List.mem_range'.mpr ⟨k-40, by omega, by omega⟩)
  by_cases h80 : k < 120
  · exact List.all_eq_true.mp (chunk80 d) k
      (List.mem_range'.mpr ⟨k-80, by omega, by omega⟩)
  by_cases h120 : k < 160
  · exact List.all_eq_true.mp (chunk120 d) k
      (List.mem_range'.mpr ⟨k-120, by omega, by omega⟩)
  by_cases h160 : k < 200
  · exact List.all_eq_true.mp (chunk160 d) k
      (List.mem_range'.mpr ⟨k-160, by omega, by omega⟩)
  by_cases h200 : k < 240
  · exact List.all_eq_true.mp (chunk200 d) k
      (List.mem_range'.mpr ⟨k-200, by omega, by omega⟩)
  by_cases h240 : k < 280
  · exact List.all_eq_true.mp (chunk240 d) k
      (List.mem_range'.mpr ⟨k-240, by omega, by omega⟩)
  by_cases h280 : k < 320
  · exact List.all_eq_true.mp (chunk280 d) k
      (List.mem_range'.mpr ⟨k-280, by omega, by omega⟩)
  omega

private def box (d : Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun a =>
    (∀ i ∈ a.parts, i ≤ k) ∧ (d = true → a.parts.Nodup)

private theorem inBox {d : Bool} {k n : ℕ} {a : Nat.Partition n} :
    a ∈ box d k n ↔ (∀ i ∈ a.parts, i ≤ k) ∧ (d = true → a.parts.Nodup) := by
  simp [box]

private def addPart {n k : ℕ} (h : k+1 ≤ n) (a : Nat.Partition (n-(k+1))) :
    Nat.Partition n :=
  ⟨(k+1) ::ₘ a.parts, by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · omega
    · exact a.parts_pos hi, by rw [Multiset.sum_cons, a.parts_sum]; omega⟩

private def delPart {n k : ℕ} (a : Nat.Partition n) (h : k+1 ∈ a.parts) :
    Nat.Partition (n-(k+1)) :=
  ⟨a.parts.erase (k+1), fun hi => a.parts_pos (Multiset.mem_of_mem_erase hi), by
    have e := congrArg Multiset.sum (Multiset.cons_erase h)
    rw [Multiset.sum_cons, a.parts_sum] at e
    omega⟩

-- Removing one largest part lowers the allowed maximum only in the distinct case.
private theorem countStep (d : Bool) (k n : ℕ) :
    (box d (k+1) n).card = (box d k n).card +
      (if k+1 ≤ n then (box d (if d then k else k+1) (n-(k+1))).card else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := box d (k+1) n)
    (fun a => k+1 ∈ a.parts), Nat.add_comm]
  congr 1
  · apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter, inBox]
    constructor
    · rintro ⟨⟨ha, hd⟩, hn⟩
      refine ⟨fun i hi => ?_, hd⟩
      have := ha i hi
      have : i ≠ k+1 := fun e => hn (e ▸ hi)
      omega
    · rintro ⟨ha, hd⟩
      exact ⟨⟨fun i hi => Nat.le_succ_of_le (ha i hi), hd⟩,
        fun hi => Nat.not_succ_le_self k (ha _ hi)⟩
  split
  next h =>
    refine Finset.card_bij' (fun a ha => delPart a (Finset.mem_filter.mp ha).2)
      (fun a _ => addPart h a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hb, hm⟩ := Finset.mem_filter.mp ha
      obtain ⟨hu, hd⟩ := inBox.mp hb
      apply inBox.mpr
      refine ⟨?_, fun e => Multiset.Nodup.erase _ (hd e)⟩
      intro i hi
      have le := hu i (Multiset.mem_of_mem_erase hi)
      split
      next e =>
        have nd := hd e
        rw [← Multiset.cons_erase hm, Multiset.nodup_cons] at nd
        have ne : i ≠ k+1 := by rintro rfl; exact nd.1 hi
        omega
      next => exact le
    · intro a ha
      obtain ⟨hu, hd⟩ := inBox.mp ha
      refine Finset.mem_filter.mpr ⟨inBox.mpr ⟨?_, ?_⟩, Multiset.mem_cons_self ..⟩
      · intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · exact le_rfl
        · specialize hu i hi
          split at hu <;> omega
      · intro e
        refine Multiset.nodup_cons.mpr ⟨?_, hd e⟩
        intro hm
        specialize hu (k+1) hm
        simp [e] at hu
    · intro a ha
      exact Nat.Partition.ext (Multiset.cons_erase (Finset.mem_filter.mp ha).2)
    · intro a _
      exact Nat.Partition.ext (Multiset.erase_cons_head _ _)
  next h =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact h (Nat.Partition.le_of_mem_parts (Finset.mem_filter.mp ha).2)

private theorem emptyRow (d : Bool) (n : ℕ) :
    (box d 0 n).card = entry d 0 n := by
  have empty (a : Nat.Partition n) (ha : a ∈ box d 0 n) : a.parts = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro i hi
    exact (Nat.not_le_of_lt (a.parts_pos hi)) ((inBox.mp ha).1 i hi)
  cases n with
  | zero =>
    rw [show entry d 0 0 = 1 by simp [entry, packed]]
    let z : Nat.Partition 0 := ⟨0, by simp, by simp⟩
    refine Finset.card_eq_one.mpr ⟨z, ?_⟩
    ext a
    rw [Finset.mem_singleton]
    exact ⟨fun ha => Nat.Partition.ext (empty a ha), by rintro rfl; apply inBox.mpr; simp [z]⟩
  | succ n =>
    have h : 1 < 2 ^ (56 * (n+1)) :=
      Nat.one_lt_pow (by omega) (by decide)
    rw [entry, packed, Nat.div_eq_of_lt h, Nat.zero_mod]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have e := a.parts_sum
    rw [empty a ha, Multiset.sum_zero] at e
    omega

private theorem correct (d : Bool) (k n : ℕ) (hk : k ≤ 307) (hn : n ≤ 307) :
    (box d k n).card = entry d k n := by
  induction k generalizing n with
  | zero => exact emptyRow d n
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n inner =>
      have row := checked d k (by omega)
      unfold rowOK at row
      have e := List.all_eq_true.mp row n (List.mem_range.mpr (by omega))
      simp only [beq_iff_eq] at e
      rw [countStep, ih n (by omega) hn, e]
      split
      · split
        · rw [ih _ (by omega) (by omega)]
        · rw [inner _ (by omega) (by omega)]
      · rfl

private theorem ordinary (n : ℕ) (hn : n ≤ 307) : p n = entry false 307 n := by
  have e : box false 307 n = Finset.univ := by
    ext a
    simp only [inBox, Finset.mem_univ, iff_true]
    exact ⟨fun _ hi => le_trans (Nat.Partition.le_of_mem_parts hi) hn, by simp⟩
  rw [← correct false 307 n le_rfl hn, e, Finset.card_univ, p]

private theorem distinctCount (n : ℕ) (hn : n ≤ 307) : q n = entry true 307 n := by
  rw [← correct true 307 n le_rfl hn, q]
  apply congrArg Finset.card
  ext a
  rw [inBox, Finset.mem_filter]
  exact ⟨fun h => ⟨fun _ hi => le_trans (Nat.Partition.le_of_mem_parts hi) hn,
    fun _ => h.2⟩, fun h => ⟨Finset.mem_univ _, h.2 rfl⟩⟩

private def witness : ℕ → ℕ
  | 158 => 11
  | 174 => 1924291
  | 175 => 51307057
  | 179 => 13
  | 198 => 13
  | 200 => 11
  | 207 => 370445393
  | 213 => 5
  | 217 => 5
  | 227 => 19
  | 230 => 7
  | 245 => 1163
  | 248 => 5167
  | 255 => 19
  | 264 => 11
  | 265 => 11
  | 274 => 21839
  | 278 => 23677
  | 290 => 7
  | 297 => 29
  | 305 => 608529829
  | 307 => 5
  | _ => 3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem witnesses : (List.range 308).all (fun n =>
    decide (157 < n → entry true 307 n % 4 = 2 → entry false 307 n % 2 = 0 →
      (2 ≤ witness n ∧ least (witness n) = witness n) ∧ witness n ≠ 2 ∧ witness n ∣ entry true 307 n ∧
        ¬ witness n ∣ entry false 307 n)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a386703_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n lo _ hi hq hp
  rw [ordinary n hi, Nat.even_iff] at hp
  rw [distinctCount n hi] at hq
  rw [ordinary n hi, distinctCount n hi]
  have hw := List.all_eq_true.mp witnesses n (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, least_eq, ← Nat.prime_def_minFac] at hw
  obtain ⟨pr, ne, dv, nd⟩ := hw lo hq hp
  refine ⟨witness n, pr, ne, ?_⟩
  rw [Nat.factorization_eq_zero_of_not_dvd nd]
  exact pr.factorization_pos_of_dvd (by omega) dv
