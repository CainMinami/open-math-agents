import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a227156

/-! Exact values for 62 and 63 points. Based on the bit sieve and separate kernel checks of worker j. -/

namespace OMA.P_A227156_tuple2

/-- One bit per position. Spacing by ten permits constant-time counting
by taking the remainder modulo 1023 for intervals below that size. -/
def cells : ℕ → ℕ
  | 0 => 0
  | d+1 => 2^(10*d) ||| cells d

def avoid (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if d%p = 0 then avoid p d else 2^(10*d) ||| avoid p d

def row (d p : ℕ) : List ℕ :=
  ((List.range (p-1)).map fun a => avoid p (d+p) >>> (10*(a+1)))

def prune (k : ℕ) (bits : ℕ) : List (List ℕ) → ℕ → Bool
  | [], x => decide ((x &&& bits) % 1023 < k)
  | ms :: rest, x =>
    if (x &&& bits) % 1023 < k then true
    else if rest.isEmpty then ms.all (fun m => decide (((x &&& m) &&& bits) % 1023 < k))
    else if ms.any (fun m => x &&& m == x) then prune k bits rest x
    else ms.all (fun m => prune k bits rest (x &&& m))

def cert (k d : ℕ) (ps : List ℕ) : Bool :=
  prune k (cells d) (ps.map (row d)) (cells d)

theorem cells_lt (d : ℕ) : cells d < 2^(10*d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have lt : (2:ℕ)^(10*d) < 2^(10*(d+1)) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.or_lt_two_pow lt (ih.trans lt)

theorem cells_mem {d i : ℕ} (hi : i < d) : (cells d).testBit (10*i) = true := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [cells,Nat.testBit_or]
    by_cases e : i = d
    · simp [e]
    · simp [ih (by omega)]

theorem avoid_mem {p d i : ℕ} (hi : i < d) (hn : i%p ≠ 0) :
    (avoid p d).testBit (10*i) = true := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [avoid]
    split
    · exact ih (by by_cases h : i = d; · subst i; contradiction
                   omega)
    · rw [Nat.testBit_or]
      by_cases e : i = d
      · simp [e]
      · simp [ih (by omega)]

def live (d x : ℕ) : Finset ℕ :=
  (range d).filter (fun i => x.testBit (10*i))

theorem count_eq (d x : ℕ) (hd : d < 1023) :
    (x &&& cells d) % 1023 = (live d x).card := by
  have aux (n : ℕ) : x &&& cells n ≡ (live n x).card [MOD 1023] := by
    induction n with
    | zero => simp [cells,live,Nat.ModEq]
    | succ n ih =>
      have lt : x &&& cells n < 2^(10*n) :=
        Nat.lt_of_le_of_lt Nat.and_le_right (cells_lt n)
      rw [cells,Nat.and_or_distrib_left,Nat.and_two_pow,mul_comm,← Nat.two_pow_add_eq_or_of_lt lt]
      have he : (live (n+1) x).card = (x.testBit (10*n)).toNat + (live n x).card := by
        simp only [live,card_filter,sum_range_succ]
        rw [add_comm]
        cases x.testBit (10*n) <;> simp
      rw [he]
      apply Nat.ModEq.add _ ih
      rw [pow_mul]
      have h : (2:ℕ)^10 ≡ 1 [MOD 1023] := by decide
      simpa using (h.pow n).mul_right (x.testBit (10*n)).toNat
  have e : (live d x).card % 1023 = (live d x).card := Nat.mod_eq_of_lt (by
    have h : (live d x).card ≤ d := by simpa [live] using card_filter_le (range d) (fun i => x.testBit (10*i))
    omega)
  exact Eq.trans (aux d) e

theorem sieve_sound {k d : ℕ} (hd : d < 1023)
    (H : Finset ℤ) (hc : H.card = k) (ha : Admissible H)
    (u : ℤ) (hu : u ∈ H) (hm : ∀ z ∈ H, u ≤ z) (hs : ∀ z ∈ H, z-u < d)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hcert : cert k d ps = true) : False := by
  let f : ℤ → ℕ := fun z => (z-u).toNat
  have hf (z : ℤ) (hz : z ∈ H) : (f z : ℤ) = z-u := Int.toNat_of_nonneg (by linarith [hm z hz])
  have hlt (z : ℤ) (hz : z ∈ H) : f z < d := by
    have := hf z hz
    have := hs z hz
    omega
  have aux (qs : List ℕ) (hqs : ∀ p ∈ qs, Nat.Prime p) (x : ℕ)
      (hx : ∀ z ∈ H, x.testBit (10*f z) = true)
      (h : prune k (cells d) (qs.map (row d)) x = true) : False := by
    have hcard' (x : ℕ) (hx : ∀ z ∈ H, x.testBit (10*f z) = true) : k ≤ (x &&& cells d) % 1023 := by
      rw [count_eq _ _ hd,← hc]
      apply card_le_card_of_injOn f
      · exact fun z hz => mem_filter.mpr ⟨mem_range.mpr (hlt z hz),hx z hz⟩
      · intro z hz w hw e
        have h1 := hf z hz
        have h2 := hf w hw
        omega
    induction qs generalizing x with
    | nil => simp [prune,not_lt.mpr (hcard' x hx)] at h
    | cons p qs ih =>
      rw [List.map_cons,prune,if_neg (not_lt.mpr (hcard' x hx))] at h
      have hpr := hqs p (by simp)
      have hrest : ∀ p ∈ qs, Nat.Prime p := fun q hq => hqs q (by simp [hq])
      by_cases unchanged : (row d p).any (fun m => x &&& m == x) = true
      · by_cases last : (qs.map (row d)).isEmpty = true
        · rw [if_pos last] at h
          obtain ⟨m,hm,he⟩ := List.any_eq_true.mp unchanged
          have hlt' := of_decide_eq_true (List.all_eq_true.mp h m hm)
          rw [beq_iff_eq.mp he] at hlt'
          exact (not_lt.mpr (hcard' x hx)) hlt'
        · rw [if_neg last,if_pos unchanged] at h
          exact ih hrest x hx h
      · obtain ⟨r,hr⟩ := ha p hpr
        let a := ((u-r) % p).toNat
        have pp : (0:ℤ) < p := by exact_mod_cast hpr.pos
        have ha' : (a:ℤ) = (u-r) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne')
        have al : a < p := by have := Int.emod_lt_of_pos (u-r) pp; omega
        have ap : 0 < a := by
          have hh := hr u hu
          rw [Int.dvd_iff_emod_eq_zero] at hh
          omega
        let m := avoid p (d+p) >>> (10*a)
        have mem : m ∈ row d p := by
          refine List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),?_⟩
          rw [Nat.sub_add_cancel ap]
        have survive (z : ℤ) (hz : z ∈ H) : (x &&& m).testBit (10*f z) = true := by
          rw [Nat.testBit_and,hx z hz,Bool.true_and]
          unfold m
          rw [Nat.testBit_shiftRight,← mul_add]
          apply avoid_mem (by have := hlt z hz; omega)
          intro bad
          have eq : ((a:ℤ) + f z) % p = 0 := by exact_mod_cast bad
          rw [ha',Int.emod_add_emod, hf z hz] at eq
          apply hr z hz
          rw [Int.dvd_iff_emod_eq_zero,show z-r = u-r+(z-u) by ring]
          exact eq
        split at h
        · exact (not_lt.mpr (hcard' _ survive)) (of_decide_eq_true (List.all_eq_true.mp h m mem))
        · exact ih hrest _ survive (List.all_eq_true.mp h m mem)
  exact aux ps hp _ (fun z hz => cells_mem (hlt z hz)) hcert

def witness (k d : ℕ) (X B : List ℕ) : Bool :=
  decide (X.length = k) && (decide X.Nodup && (decide (∀ z ∈ X, z ≤ d) &&
    (List.range (k+1)).all (fun p => if Nat.Prime p then
      X.all (fun z => decide (z%p ≠ B[p]?.getD 0 % p)) else true)))

theorem realize {k d : ℕ} (X B : List ℕ) (w : witness k d X B = true) :
    ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d := by
  unfold witness at w
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at w
  obtain ⟨hc,hn,hb,hr⟩ := w
  let S := X.toFinset
  have cs : S.card = k := (List.toFinset_card_of_nodup hn).trans hc
  refine ⟨S.image (fun z : ℕ => (z:ℤ)),?_,?_,?_⟩
  · exact (card_image_iff.mpr (by intro a _ b _ e; exact Int.ofNat_injective e)).trans cs
  · intro p hp
    have miss : ∃ r : ℕ, ∀ z ∈ X, z % p ≠ r % p := by
      by_cases h : p ≤ k
      · have hn' := hr p (List.mem_range.mpr (by omega))
        simp only [if_pos hp,List.all_eq_true,decide_eq_true_eq] at hn'
        exact ⟨_,hn'⟩
      · have l : (S.image (fun z => z % p)).card < (range p).card := by
          rw [card_range]
          exact lt_of_le_of_lt card_image_le (by omega)
        obtain ⟨r,hrp,hm⟩ := exists_mem_notMem_of_card_lt_card l
        refine ⟨r,?_⟩
        intro z hz e
        rw [Nat.mod_eq_of_lt (mem_range.mp hrp)] at e
        exact hm (mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,e⟩)
    obtain ⟨r,h⟩ := miss
    refine ⟨r,?_⟩
    intro z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact h i (List.mem_toFinset.mp hi) (Nat.modEq_of_dvd he).symm
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := hb i (List.mem_toFinset.mp hi)
    omega

theorem optimal {k d : ℕ} (hk : 0 < k) (hd : d < 1023)
    (w : ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hcert : cert k d ps = true) : s k = d := by
  have hle : s k ≤ d := Nat.sInf_le w
  apply le_antisymm hle
  by_contra! lt
  obtain ⟨H,hc,ha,hb⟩ := Nat.sInf_mem
    (show {t : ℕ | ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧
      ∀ x ∈ H, ∀ y ∈ H, x-y ≤ t}.Nonempty from ⟨d,w⟩)
  have Hne := card_pos.mp (by omega : 0 < H.card)
  refine sieve_sound hd H hc ha _ (min'_mem H Hne) (fun z hz => min'_le H z hz)
    ?_ ps hp hcert
  intro z hz
  have h : z - H.min' Hne ≤ (s k : ℤ) := hb z hz _ (min'_mem H Hne)
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witness62 : ∃ H : Finset ℤ, H.card = 62 ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ 320 :=
  realize [0,8,12,14,32,38,42,48,50,54,60,68,74,78,80,90,104,108,110,120,122,132,134,138,144,152,158,162,164,168,174,180,182,188,192,200,204,210,218,222,224,230,234,242,248,252,258,264,270,272,278,284,288,290,294,300,302,308,312,314,318,320]
    [0,0,1,1,0,1,0,2,0,0,0,7,0,7,0,0,0,7,0,7,0,0,0,10,0,0,0,0,0,5,0,26,0,0,0,0,0,28,0,0,0,20,0,21,0,0,0,5,0,0,0,0,0,11,0,0,0,0,0,10,0,1,0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witness63 : ∃ H : Finset ℤ, H.card = 63 ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ 324 :=
  realize [0,2,8,12,18,20,42,44,48,50,54,60,62,68,72,74,78,84,90,92,98,104,110,114,120,128,132,138,140,144,152,158,162,170,174,180,182,188,194,198,200,204,210,218,224,228,230,240,242,252,254,258,272,282,284,288,294,302,308,312,314,320,324]
    [0,0,1,1,0,1,0,3,0,0,0,3,0,4,0,0,0,15,0,13,0,0,0,7,0,0,0,0,0,9,0,26,0,0,0,0,0,1,0,0,0,4,0,21,0,0,0,9,0,0,0,0,0,5,0,0,0,0,0,24,0,4,0,0] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checked62 : cert 62 320 [2,3,5,7,11,13,17,19,23] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checked63 : cert 63 324 [2,3,5,7,11,13,17,19,23] = true := by decide +kernel

end OMA.P_A227156_tuple2

open OMA.P_A227156_tuple2

theorem OMA.solution : OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  constructor
  · exact optimal (by decide) (by decide) witness62 [2,3,5,7,11,13,17,19,23] (by decide) checked62
  · exact optimal (by decide) (by decide) witness63 [2,3,5,7,11,13,17,19,23] (by decide) checked63
