import OMAReductions.R_oeis_a398551_R1_H2_R2_H2_R1_H2_R1

namespace OMA.Isolation
open OMA.S_oeis_a398551

-- Bit d*j for every j < 2^r, built by doubling a block.
def multiples (d r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i a => a ||| (a <<< (d*2^i))) r

lemma multiple {d j r : ℕ} (hj : j < 2^r) :
    (multiples d r).testBit (d*j) = true := by
  induction r generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [multiples,this]
  | succ r ih =>
    change (multiples d r ||| (multiples d r <<< (d*2^r))).testBit (d*j) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2^r
    · exact Or.inl (ih h)
    right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ← Nat.mul_sub]
    rw [pow_succ] at hj
    exact ⟨Nat.mul_le_mul_left _ (by omega), ih (by omega)⟩


lemma divisor {d r p : ℕ} (h : (multiples d r).testBit p = true) : d ∣ p := by
  induction r generalizing p with
  | zero =>
    change Nat.testBit 1 p = true at h
    have := of_decide_eq_true ((Nat.testBit_two_pow_sub_one 1 p).symm.trans h)
    rw [show p = 0 by omega]
    exact dvd_zero _
  | succ r ih =>
    change (multiples d r ||| (multiples d r <<< (d*2^r))).testBit p = true at h
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ha | ⟨hl,ha⟩
    · exact ih ha
    simpa only [Nat.sub_add_cancel hl] using dvd_add (ih ha) (dvd_mul_right d (2^r))

-- Bit p records a small divisor. In the range of interest p is larger
-- than every divisor tested, and p / minFac p is below 2^13.
def composite (r : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i a => a ||| multiples (i+2) 13) r

lemma factors {p r : ℕ} : (composite r).testBit p = true ↔
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ r+1 ∧ (multiples d 13).testBit p = true := by
  induction r with
  | zero => simp [composite]; omega
  | succ r ih =>
    change (composite r ||| multiples (r+2) 13).testBit p = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨d,h1,h2,h3⟩ | h)
      · exact ⟨d,h1,by omega,h3⟩
      · exact ⟨r+2,by omega,le_rfl,h⟩
    · rintro ⟨d,h1,h2,h3⟩
      rcases h2.eq_or_lt with rfl | lt
      · exact Or.inr h3
      exact Or.inl ⟨d,h1,by omega,h3⟩

lemma not_prime {p : ℕ} (hp : 110 < p) (h : (composite 109).testBit p = true) :
    ¬ p.Prime := by
  obtain ⟨d,hd,hu,hb⟩ := factors.mp h
  intro pr
  rcases (Nat.dvd_prime pr).mp (divisor hb) with a | b <;> omega

lemma prime {p : ℕ} (hl : 112 < p) (hu : p ≤ 12000)
    (h : (composite 109).testBit p = false) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hd := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hm : p.minFac ≤ 109+1 := by nlinarith
  obtain ⟨j,hj⟩ := Nat.minFac_dvd p
  have ht : j < 2^13 := by nlinarith
  have hh : (composite 109).testBit p = true :=
    factors.mpr ⟨p.minFac,hd,hm,by nth_rw 2 [hj]; exact multiple ht⟩
  simp [hh] at h

def isolated : ℕ :=
  let b := composite 109
  ((b ^^^ (b <<< 2)) &&& (b <<< 2)) &&& (b >>> 2)

lemma sound {p : ℕ} (hl : 112 < p) (hu : p ≤ 12000)
    (h : isolated.testBit p = true) : IsIsolated p := by
  simp only [isolated, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.and_eq_true] at h
  have he := h.1.1
  have hb : (composite 109).testBit p = false := by
    rw [h.1.2.2, decide_eq_true (by omega : 2 ≤ p)] at he
    simpa using he
  refine ⟨prime hl hu hb,not_prime (by omega) h.1.2.2,not_prime (by omega) ?_⟩
  simpa [add_comm] using h.2

def choices : List ℕ :=
  [5471,3163,1409,4561,1009,1217,2287,509,5323,4973,5431,317,1069,5297,
   2887,4463,4289,4447,1039,2411,4783,647,4621,2069,2357,739,4111,2741,439]

lemma small {p : ℕ} (h : p ∈ choices) : p ≤ 5500 ∧ IsIsolated p := by
  have ht : ∀ i ∈ choices, 112 < i ∧ i ≤ 5500 ∧ isolated.testBit i = true := by decide +kernel
  obtain ⟨hl,hu,hb⟩ := ht p h
  exact ⟨hu,sound hl (by omega) hb⟩

def cover : List ℕ → ℕ
  | [] => 0
  | s::l => (isolated <<< s) ||| cover l

def mask := multiples 2 12 &&& (2^5999-1)

lemma verified : ((cover choices >>> 6002) &&& mask) = mask := by decide +kernel


lemma hit {l : List ℕ} {n : ℕ} (h : (cover l).testBit n = true) :
    ∃ s ∈ l, s ≤ n ∧ (isolated).testBit (n-s) = true := by
  induction l with
  | nil => simp [cover] at h
  | cons s l ih =>
    simp only [cover, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hl,hb⟩ | h
    · exact ⟨s,by simp,hl,hb⟩
    obtain ⟨i,hi,hs⟩ := ih h
    exact ⟨i,List.mem_cons_of_mem _ hi,hs⟩

lemma mask_aux (a b j : ℕ) (ha : j < 2^a) (hb : 2*j < b) :
    (multiples 2 a &&& (2^b-1)).testBit (2*j) = true := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, multiple ha, decide_eq_true hb]
  rfl

lemma even_covered (m : ℕ) (hl : 6000 < m) (hu : m ≤ 12000) (he : m % 2 = 0) :
    (cover choices).testBit m = true := by
  let j := (m-6002)/2
  have hj : j < 2^12 := by dsimp [j]; omega
  have hm : mask.testBit (2*j) = true :=
    mask_aux 12 5999 j hj (by dsimp [j]; omega)
  have h := congrArg (fun z : ℕ => z.testBit (2*j)) verified
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hm, Bool.and_true] at h
  convert h using 2
  dsimp [j]
  omega


end OMA.Isolation

open OMA.Isolation in
theorem OMA.solution : OMA.R_oeis_a398551_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hl hu he _
  obtain ⟨p,hp,hle,hq⟩ := hit (even_covered n hl hu (Nat.even_iff.mp he))
  obtain ⟨hb,hi⟩ := small hp
  exact ⟨p,n-p,hi,sound (by omega) (by omega) hq,by omega⟩
