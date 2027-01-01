import OMAReductions.R_oeis_a265652_R1_H2_R1_H2_R1_H2_R1

-- The stronger coprime alternative already covers the whole interval.
-- Use a binary sieve and translate the surviving prime bits by 27 divisor sums.
namespace OMA.SigmaCover
open Finset

def shifts : List ℕ := [1,3,7,15,13,39,31,63,57,91,127,93,121,195,171,217,403,255,183,307,133,819,961,381,741,2149,1651]
def choices : List ℕ := [1,2,4,8,9,18,16,32,49,36,64,50,81,72,98,100,144,128,169,289,121,288,400,361,441,1156,576]

def total (k : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i a => a + if k % (i+1) = 0 then i+1 else 0) k

lemma total_eq (k : ℕ) (hk : 0 < k) : total k = ∑ a ∈ k.divisors, a := by
  have hh (n : ℕ) : Nat.rec (motive := fun _ => ℕ) 0
      (fun i a => a + if k % (i+1) = 0 then i+1 else 0) n =
      ∑ i ∈ Icc 1 n, if k % i = 0 then i else 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), ← ih]
  unfold total
  rw [hh, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc, Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => ⟨h.2,hk.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk,
    Nat.le_of_dvd hk h.1⟩,h.1⟩⟩

lemma shifts_valid {s : ℕ} (h : s ∈ shifts) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 1156 ∧ s = ∑ a ∈ k.divisors, a := by
  have he : shifts = choices.map total := by decide +kernel
  have hb : ∀ k ∈ choices, 0 < k ∧ k ≤ 1156 := by decide +kernel
  rw [he] at h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact ⟨k,(hb k hk).1,(hb k hk).2,total_eq k (hb k hk).1⟩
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

def clear (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (2^10493-1)
    (fun i a => a &&& (a ^^^ multiples (i+2) 13)) r

lemma missed {p r : ℕ} (hp : p ≤ 10492) (h : (clear r).testBit p = true)
    (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ r+1) : ¬ d ∣ p := by
  induction r with
  | zero => omega
  | succ r ih =>
    change (clear r &&& (clear r ^^^ multiples (r+2) 13)).testBit p = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    by_cases he : d = r+2
    · subst d
      rintro ⟨j,rfl⟩
      have hj : j < 2^13 := by nlinarith
      have hb := h.2
      rw [Nat.testBit_xor, h.1, multiple (d := r+2) hj] at hb
      contradiction
    exact ih h.1 (by omega)

lemma prime {p : ℕ} (hl : 1156 < p) (hu : p ≤ 10492)
    (h : (clear 101).testBit p = true) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  exact missed hu h p.minFac (Nat.minFac_prime (by omega : p ≠ 1)).two_le
    (by nlinarith) (Nat.minFac_dvd p)

def cover : List ℕ → ℕ
  | [] => 0
  | s::l => (clear 101 <<< s) ||| cover l

def mask := multiples 2 12 &&& (2^5245-1)

lemma verified : ((cover shifts >>> 5248) &&& mask) = mask := by decide +kernel

lemma hit {l : List ℕ} {n : ℕ} (h : (cover l).testBit n = true) :
    ∃ s ∈ l, s ≤ n ∧ (clear 101).testBit (n-s) = true := by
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

lemma even_covered (m : ℕ) (hl : 5246 < m) (hu : m ≤ 10492) (he : m % 2 = 0) :
    (cover shifts).testBit m = true := by
  let j := (m-5248)/2
  have hj : j < 2^12 := by dsimp [j]; omega
  have hm : mask.testBit (2*j) = true :=
    mask_aux 12 5245 j hj (by dsimp [j]; omega)
  have h := congrArg (fun z : ℕ => z.testBit (2*j)) verified
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hm, Bool.and_true] at h
  convert h using 2
  dsimp [j]
  omega

lemma represent (m : ℕ) (hl : 5246 < m) (hu : m ≤ 10492) (he : m % 2 = 0) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = m + 1 := by
  obtain ⟨s,hs,hle,hp⟩ := hit (even_covered m hl hu he)
  have bound : ∀ s ∈ shifts, s ≤ 2149 := by decide +kernel
  have := bound s hs
  have pr := prime (by omega : 1156 < m-s) (by omega) hp
  obtain ⟨k,hk,hk',eq⟩ := shifts_valid hs
  refine ⟨m-s,k,hk,by omega,pr.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hk h; omega),?_⟩
  rw [pr.divisors, Finset.sum_pair (by omega : 1 ≠ m-s), ← eq]
  omega

end OMA.SigmaCover

theorem OMA.solution : OMA.R_oeis_a265652_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu he hno
  exact (hno (OMA.SigmaCover.represent m hl hu he)).elim
