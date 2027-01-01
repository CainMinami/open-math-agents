import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea: the hypotheses say a is a record of the divisor count d on [1, n-1] and the last
such record, with n > a and d n + 2 <= d a.  In (600, 1200] the only records of d are
630, 660, 672, 720, 840, 1080 (a kernel pass computes d up to 1260).  For each of them
a larger number M with d M >= d a follows a (M = 660, 672, 720, 840, 1080, 1260), so
n <= M; then n^(d n) <= M^(d a - 2) < a^(d a).
-/

namespace OMA

open OMA.S_mo_44865

namespace Aux

/-- `cnt n k acc` counts the divisors of `n` among `1..k`, starting at `acc`. -/
def cnt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => cnt n k (if (k + 1) ∣ n then acc + 1 else acc)

/-- Divisor count, structurally recursive (fast in the kernel). -/
def dc (n : ℕ) : ℕ := cnt n n 0

/-- `k, k-1, ..., 1`. -/
def drng : ℕ → List ℕ
  | 0 => []
  | k + 1 => (k + 1) :: drng k

lemma mem_drng : ∀ {k j : ℕ}, j ∈ drng k ↔ 1 ≤ j ∧ j ≤ k := by
  intro k
  induction k with
  | zero => intro j; simp only [drng, List.not_mem_nil, false_iff]; omega
  | succ k ih =>
    intro j
    simp only [drng, List.mem_cons]
    rw [ih]
    omega

lemma drng_nodup : ∀ k : ℕ, (drng k).Nodup := by
  intro k
  induction k with
  | zero => simp [drng]
  | succ k ih =>
    rw [drng, List.nodup_cons]
    exact ⟨by intro h; rw [mem_drng] at h; omega, ih⟩

lemma cnt_spec (n : ℕ) : ∀ k acc : ℕ,
    cnt n k acc = acc + (drng k).countP (fun i => decide (i ∣ n)) := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [cnt, drng]
  | succ k ih =>
    intro acc
    rw [cnt, ih]
    rw [drng, List.countP_cons]
    by_cases h : (k + 1) ∣ n
    · simp [h]; omega
    · simp [h]

/-- `dc` is the divisor count `d` of the statement. -/
lemma dc_eq (n : ℕ) (hn : 0 < n) : dc n = d n := by
  have h1 : dc n = (drng n).countP (fun i => decide (i ∣ n)) := by
    simp [dc, cnt_spec]
  have h2 : (drng n).countP (fun i => decide (i ∣ n))
      = ((drng n).filter (fun i => decide (i ∣ n))).length := by
    rw [List.countP_eq_length_filter]
  have h3 : n.divisors = ((drng n).filter (fun i => decide (i ∣ n))).toFinset := by
    ext x
    simp only [Nat.divisors, Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset,
      List.mem_filter, mem_drng, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have h4 : d n = ((drng n).filter (fun i => decide (i ∣ n))).length := by
    unfold d
    rw [h3, List.toFinset_card_of_nodup (List.Nodup.filter _ (drng_nodup n))]
  rw [h1, h2, h4]

/-- `lo, lo+1, ..., lo+k-1`. -/
def rng (lo : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => lo :: rng (lo + 1) k

lemma mem_rng : ∀ k lo j : ℕ, j ∈ rng lo k ↔ lo ≤ j ∧ j < lo + k := by
  intro k
  induction k with
  | zero => intro lo j; simp only [rng, List.not_mem_nil, false_iff]; omega
  | succ k ih =>
    intro lo j
    simp only [rng, List.mem_cons]
    rw [ih (lo + 1) j]
    omega

/-- A kernel-checked block of the divisor-count table. -/
lemma chunk {lo k c : ℕ}
    (h : (rng lo k).all (fun j => decide (dc j ≤ c)) = true) :
    ∀ j, lo ≤ j → j < lo + k → dc j ≤ c := by
  intro j h1 h2
  have := List.all_eq_true.mp h j ((mem_rng k lo j).mpr ⟨h1, h2⟩)
  simpa using this

/-! ### Kernel-computed facts about `d` on `601..1260` -/

def ok1 : Bool := (rng 601 29).all (fun j => decide (dc j ≤ 20))
def ok2 : Bool := (rng 631 29).all (fun j => decide (dc j ≤ 20))
def ok3 : Bool := (rng 661 11).all (fun j => decide (dc j ≤ 12))
def ok4 : Bool := (rng 673 47).all (fun j => decide (dc j ≤ 18))
def ok5a : Bool := (rng 721 60).all (fun j => decide (dc j ≤ 24))
def ok5b : Bool := (rng 781 59).all (fun j => decide (dc j ≤ 24))
def ok6a : Bool := (rng 841 60).all (fun j => decide (dc j ≤ 30))
def ok6b : Bool := (rng 901 60).all (fun j => decide (dc j ≤ 30))
def ok6c : Bool := (rng 961 60).all (fun j => decide (dc j ≤ 30))
def ok6d : Bool := (rng 1021 59).all (fun j => decide (dc j ≤ 30))
def ok7a : Bool := (rng 1081 60).all (fun j => decide (dc j ≤ 30))
def ok7b : Bool := (rng 1141 60).all (fun j => decide (dc j ≤ 30))

lemma ok1t : ok1 = true := by decide +kernel
lemma ok2t : ok2 = true := by decide +kernel
lemma ok3t : ok3 = true := by decide +kernel
lemma ok4t : ok4 = true := by decide +kernel
lemma ok5at : ok5a = true := by decide +kernel
lemma ok5bt : ok5b = true := by decide +kernel
lemma ok6at : ok6a = true := by decide +kernel
lemma ok6bt : ok6b = true := by decide +kernel
lemma ok6ct : ok6c = true := by decide +kernel
lemma ok6dt : ok6d = true := by decide +kernel
lemma ok7at : ok7a = true := by decide +kernel
lemma ok7bt : ok7b = true := by decide +kernel

lemma d600 : d 600 = 24 := by
  rw [← dc_eq 600 (by norm_num)]; decide +kernel
lemma d630 : d 630 = 24 := by
  rw [← dc_eq 630 (by norm_num)]; decide +kernel
lemma d660 : d 660 = 24 := by
  rw [← dc_eq 660 (by norm_num)]; decide +kernel
lemma d672 : d 672 = 24 := by
  rw [← dc_eq 672 (by norm_num)]; decide +kernel
lemma d720 : d 720 = 30 := by
  rw [← dc_eq 720 (by norm_num)]; decide +kernel
lemma d840 : d 840 = 32 := by
  rw [← dc_eq 840 (by norm_num)]; decide +kernel
lemma d1080 : d 1080 = 32 := by
  rw [← dc_eq 1080 (by norm_num)]; decide +kernel
lemma d1260 : d 1260 = 36 := by
  rw [← dc_eq 1260 (by norm_num)]; decide +kernel

lemma I1 : ∀ j, 600 < j → j < 630 → d j ≤ 20 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  exact chunk ok1t j (by omega) (by omega)
lemma I2 : ∀ j, 630 < j → j < 660 → d j ≤ 20 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  exact chunk ok2t j (by omega) (by omega)
lemma I3 : ∀ j, 660 < j → j < 672 → d j ≤ 12 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  exact chunk ok3t j (by omega) (by omega)
lemma I4 : ∀ j, 672 < j → j < 720 → d j ≤ 18 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  exact chunk ok4t j (by omega) (by omega)
lemma I5 : ∀ j, 720 < j → j < 840 → d j ≤ 24 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  by_cases h : j < 781
  · exact chunk ok5at j (by omega) (by omega)
  · exact chunk ok5bt j (by omega) (by omega)
lemma I6 : ∀ j, 840 < j → j < 1080 → d j ≤ 30 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  by_cases h1' : j < 901
  · exact chunk ok6at j (by omega) (by omega)
  by_cases h2' : j < 961
  · exact chunk ok6bt j (by omega) (by omega)
  by_cases h3' : j < 1021
  · exact chunk ok6ct j (by omega) (by omega)
  · exact chunk ok6dt j (by omega) (by omega)
lemma I7 : ∀ j, 1080 < j → j < 1201 → d j ≤ 30 := by
  intro j h1 h2
  rw [← dc_eq j (by omega)]
  by_cases h : j < 1141
  · exact chunk ok7at j (by omega) (by omega)
  · exact chunk ok7bt j (by omega) (by omega)

lemma big1 : (840 : ℕ) ^ 28 < 720 ^ 30 := by
  have key : (7 : ℕ) ^ 14 < 720 * 6 ^ 14 := by decide +kernel
  have h2 : (840 : ℕ) ^ 14 < 720 ^ 15 := by
    have hm := Nat.mul_lt_mul_of_pos_right key (show 0 < 120 ^ 14 by positivity)
    calc (840 : ℕ) ^ 14 = 7 ^ 14 * 120 ^ 14 := by
          rw [show (840 : ℕ) = 7 * 120 from by norm_num, mul_pow]
      _ < (720 * 6 ^ 14) * 120 ^ 14 := hm
      _ = 720 ^ 15 := by ring
  calc (840 : ℕ) ^ 28 = ((840 : ℕ) ^ 14) ^ 2 := by rw [← pow_mul]
    _ < (720 ^ 15) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    _ = 720 ^ 30 := by rw [← pow_mul]

lemma big2 : (1080 : ℕ) ^ 30 < 840 ^ 32 := by
  have key : (9 : ℕ) ^ 15 < 840 * 7 ^ 15 := by decide +kernel
  have h2 : (1080 : ℕ) ^ 15 < 840 ^ 16 := by
    have hm := Nat.mul_lt_mul_of_pos_right key (show 0 < 120 ^ 15 by positivity)
    calc (1080 : ℕ) ^ 15 = 9 ^ 15 * 120 ^ 15 := by
          rw [show (1080 : ℕ) = 9 * 120 from by norm_num, mul_pow]
      _ < (840 * 7 ^ 15) * 120 ^ 15 := hm
      _ = 840 ^ 16 := by ring
  calc (1080 : ℕ) ^ 30 = ((1080 : ℕ) ^ 15) ^ 2 := by rw [← pow_mul]
    _ < (840 ^ 16) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    _ = 840 ^ 32 := by rw [← pow_mul]

lemma big3 : (1260 : ℕ) ^ 30 < 1080 ^ 32 := by
  have key : (21 : ℕ) ^ 15 < 1080 * 18 ^ 15 := by decide +kernel
  have h2 : (1260 : ℕ) ^ 15 < 1080 ^ 16 := by
    have hm := Nat.mul_lt_mul_of_pos_right key (show 0 < 60 ^ 15 by positivity)
    calc (1260 : ℕ) ^ 15 = 21 ^ 15 * 60 ^ 15 := by
          rw [show (1260 : ℕ) = 21 * 60 from by norm_num, mul_pow]
      _ < (1080 * 18 ^ 15) * 60 ^ 15 := hm
      _ = 1080 ^ 16 := by ring
  calc (1260 : ℕ) ^ 30 = ((1260 : ℕ) ^ 15) ^ 2 := by rw [← pow_mul]
    _ < (1080 ^ 16) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    _ = 1080 ^ 32 := by rw [← pow_mul]

end Aux

end OMA

open OMA OMA.S_mo_44865

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a n ha1 ha2 ha0 han hrec hlast hdn
  -- ha1 : 600 < a, ha2 : a ≤ 1200, han : a < n
  -- hrec : ∀ j, 0 < j → j < n → d j ≤ d a
  -- hlast : ∀ j, 0 < j → j < n → d j = d a → j ≤ a
  -- hdn : d n + 2 ≤ d a
  rcases Nat.lt_or_ge a 630 with lt630 | ge630
  · exfalso
    have h1 := hrec 600 (by norm_num) (by omega)
    rw [Aux.d600] at h1
    have := Aux.I1 a ha1 lt630
    omega
  rcases Nat.eq_or_lt_of_le ge630 with e630 | gt630
  · subst e630
    rw [Aux.d630] at hdn
    have hle : n ≤ 660 := by
      by_contra h
      have h1 := hrec 660 (by norm_num) (by omega)
      rw [Aux.d660, Aux.d630] at h1
      have h2 := hlast 660 (by norm_num) (by omega) (by rw [Aux.d660, Aux.d630])
      omega
    calc n ^ d n ≤ 660 ^ d n := Nat.pow_le_pow_left hle _
      _ ≤ 660 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 630 ^ 24 := by decide +kernel
  · by_cases h660 : a < 660
    · exfalso
      have h1 := hrec 630 (by norm_num) (by omega)
      rw [Aux.d630] at h1
      have := Aux.I2 a gt630 h660
      omega
    rcases Nat.eq_or_lt_of_le (by omega : 660 ≤ a) with e660 | gt660
    · subst e660
      rw [Aux.d660] at hdn
      rw [Aux.d660]
      have hle : n ≤ 672 := by
        by_contra h
        have h1 := hrec 672 (by norm_num) (by omega)
        rw [Aux.d672, Aux.d660] at h1
        have h2 := hlast 672 (by norm_num) (by omega) (by rw [Aux.d672, Aux.d660])
        omega
      calc n ^ d n ≤ 672 ^ d n := Nat.pow_le_pow_left hle _
        _ ≤ 672 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < 660 ^ 24 := by decide +kernel
    · by_cases h672 : a < 672
      · exfalso
        have h1 := hrec 660 (by norm_num) (by omega)
        rw [Aux.d660] at h1
        have := Aux.I3 a gt660 h672
        omega
      rcases Nat.eq_or_lt_of_le (by omega : 672 ≤ a) with e672 | gt672
      · subst e672
        rw [Aux.d672] at hdn
        rw [Aux.d672]
        have hle : n ≤ 720 := by
          by_contra h
          have h1 := hrec 720 (by norm_num) (by omega)
          rw [Aux.d720, Aux.d672] at h1
          omega
        calc n ^ d n ≤ 720 ^ d n := Nat.pow_le_pow_left hle _
          _ ≤ 720 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 672 ^ 24 := by decide +kernel
      · by_cases h720 : a < 720
        · exfalso
          have h1 := hrec 672 (by norm_num) (by omega)
          rw [Aux.d672] at h1
          have := Aux.I4 a gt672 h720
          omega
        rcases Nat.eq_or_lt_of_le (by omega : 720 ≤ a) with e720 | gt720
        · subst e720
          rw [Aux.d720] at hdn
          rw [Aux.d720]
          have hle : n ≤ 840 := by
            by_contra h
            have h1 := hrec 840 (by norm_num) (by omega)
            rw [Aux.d840, Aux.d720] at h1
            omega
          calc n ^ d n ≤ 840 ^ d n := Nat.pow_le_pow_left hle _
            _ ≤ 840 ^ 28 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ < 720 ^ 30 := Aux.big1
        · by_cases h840 : a < 840
          · exfalso
            have h1 := hrec 720 (by norm_num) (by omega)
            rw [Aux.d720] at h1
            have := Aux.I5 a gt720 h840
            omega
          rcases Nat.eq_or_lt_of_le (by omega : 840 ≤ a) with e840 | gt840
          · subst e840
            rw [Aux.d840] at hdn
            rw [Aux.d840]
            have hle : n ≤ 1080 := by
              by_contra h
              have h1 := hrec 1080 (by norm_num) (by omega)
              rw [Aux.d1080, Aux.d840] at h1
              have h2 := hlast 1080 (by norm_num) (by omega) (by rw [Aux.d1080, Aux.d840])
              omega
            calc n ^ d n ≤ 1080 ^ d n := Nat.pow_le_pow_left hle _
              _ ≤ 1080 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ < 840 ^ 32 := Aux.big2
          · by_cases h1080 : a < 1080
            · exfalso
              have h1 := hrec 840 (by norm_num) (by omega)
              rw [Aux.d840] at h1
              have := Aux.I6 a gt840 h1080
              omega
            have e1080 : a = 1080 := by
              rcases Nat.eq_or_lt_of_le (by omega : 1080 ≤ a) with e | gt
              · exact e.symm
              · exfalso
                have h1 := hrec 1080 (by norm_num) (by omega)
                rw [Aux.d1080] at h1
                have := Aux.I7 a gt (by omega)
                omega
            subst e1080
            rw [Aux.d1080] at hdn
            rw [Aux.d1080]
            have hle : n ≤ 1260 := by
              by_contra h
              have h1 := hrec 1260 (by norm_num) (by omega)
              rw [Aux.d1260, Aux.d1080] at h1
              omega
            calc n ^ d n ≤ 1260 ^ d n := Nat.pow_le_pow_left hle _
              _ ≤ 1260 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ < 1080 ^ 32 := Aux.big3
