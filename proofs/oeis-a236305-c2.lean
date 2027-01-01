import OMAStatements.S_oeis_a236305_c2
import Mathlib

namespace OMA.OEISA236305C2

open OMA.S_oeis_a236305_c2

open OMA.S_oeis_a236305_c2

theorem top (b u : ℕ) (hu : u < 2 ^ b) : 2 ^ b ^^^ u = 2 ^ b + u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i b with h | h | h
  · have e1 := Nat.testBit_two_pow_add_gt h u
    have e2 : ¬ b = i := by omega
    simp [e1, e2]
  · subst h
    have e1 := Nat.testBit_two_pow_add_eq u i
    have e2 := Nat.testBit_lt_two_pow hu
    simp [e1, e2]
  · have h0 : (2 : ℕ) ^ (b + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at h0
    have h1 : u < 2 ^ i := by omega
    have h2 : 2 ^ b + u < 2 ^ i := by omega
    have e1 := Nat.testBit_lt_two_pow h1
    have e2 := Nat.testBit_lt_two_pow h2
    have e3 : ¬ b = i := by omega
    simp [e1, e2, e3]

theorem x1 (b x y : ℕ) (hx : x < 2 ^ b) (hy : y < 2 ^ b) :
    (2 ^ b + x) ^^^ y = 2 ^ b + (x ^^^ y) := by
  rw [← top b x hx, ← top b (x ^^^ y) (Nat.xor_lt_two_pow hx hy), Nat.xor_assoc]

theorem x2 (b x y : ℕ) (hx : x < 2 ^ b) (hy : y < 2 ^ b) :
    (2 ^ b + x) ^^^ (2 ^ b + y) = x ^^^ y := by
  rw [← top b x hx, ← top b y hy]
  calc (2 ^ b ^^^ x) ^^^ (2 ^ b ^^^ y) = (2 ^ b ^^^ 2 ^ b) ^^^ (x ^^^ y) := by ac_rfl
    _ = x ^^^ y := by rw [Nat.xor_self, Nat.zero_xor]

theorem xz (w z : ℕ) : w ^^^ z = 0 ↔ w = z := by
  constructor
  · intro h
    have h1 : (w ^^^ z) ^^^ z = w := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [h, Nat.zero_xor] at h1
    exact h1.symm
  · rintro rfl
    exact Nat.xor_self w

theorem cnt (b c y : ℕ) (hc : c ≤ 2 ^ b) (hy : y < 2 ^ b) :
    ∑ x ∈ Finset.range (2 ^ b), (if x ^^^ y < c then 1 else 0) = c := by
  have h1 : ∑ x ∈ Finset.range (2 ^ b), (if x ^^^ y < c then 1 else 0)
      = ∑ u ∈ Finset.range (2 ^ b), (if u < c then 1 else 0) := by
    refine Finset.sum_nbij' (fun x => x ^^^ y) (fun u => u ^^^ y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      exact Nat.xor_lt_two_pow hx hy
    · intro u hu
      rw [Finset.mem_range] at hu ⊢
      exact Nat.xor_lt_two_pow hu hy
    · intro x _
      show (x ^^^ y) ^^^ y = x
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro u _
      show (u ^^^ y) ^^^ y = u
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro x _
      rfl
  rw [h1]
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ b = c + d := ⟨2 ^ b - c, by omega⟩
  rw [hd, Finset.sum_range_add]
  have s1 : ∑ u ∈ Finset.range c, (if u < c then 1 else 0) = c := by
    have h : ∀ u ∈ Finset.range c, (if u < c then 1 else 0) = 1 :=
      fun u hu => if_pos (Finset.mem_range.mp hu)
    rw [Finset.sum_congr rfl h]
    simp
  have s2 : ∑ u ∈ Finset.range d, (if c + u < c then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    exact if_neg (by omega)
  rw [s1, s2, Nat.add_zero]

theorem cardT (n : ℕ) :
    ((Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
      (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2 = 0)).card
    = ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, (if x ^^^ y < n then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [xz]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem count (b c : ℕ) (hcb : c < 2 ^ b) :
    ∑ x ∈ Finset.range (2 ^ b + c), ∑ y ∈ Finset.range (2 ^ b + c),
      (if x ^^^ y < 2 ^ b + c then 1 else 0) = 4 ^ b + 3 * c ^ 2 := by
  have A : ∀ x ∈ Finset.range (2 ^ b),
      ∑ y ∈ Finset.range (2 ^ b + c), (if x ^^^ y < 2 ^ b + c then 1 else 0)
        = 2 ^ b + ∑ y ∈ Finset.range c, (if x ^^^ y < c then 1 else 0) := by
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Finset.sum_range_add]
    have e1 : ∑ y ∈ Finset.range (2 ^ b), (if x ^^^ y < 2 ^ b + c then 1 else 0) = 2 ^ b := by
      have h : ∀ y ∈ Finset.range (2 ^ b), (if x ^^^ y < 2 ^ b + c then 1 else 0) = 1 := by
        intro y hy
        rw [Finset.mem_range] at hy
        have h3 := Nat.xor_lt_two_pow hx hy
        exact if_pos (by omega)
      rw [Finset.sum_congr rfl h]
      simp
    have e2 : ∑ y ∈ Finset.range c, (if x ^^^ (2 ^ b + y) < 2 ^ b + c then 1 else 0)
        = ∑ y ∈ Finset.range c, (if x ^^^ y < c then 1 else 0) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      have hy' : y < 2 ^ b := by omega
      rw [Nat.xor_comm x (2 ^ b + y), x1 b y x hy' hx, Nat.xor_comm y x]
      have h3 : (2 ^ b + (x ^^^ y) < 2 ^ b + c) ↔ (x ^^^ y < c) := by omega
      simp only [h3]
    rw [e1, e2]
  have B : ∀ x ∈ Finset.range c,
      ∑ y ∈ Finset.range (2 ^ b + c), (if (2 ^ b + x) ^^^ y < 2 ^ b + c then 1 else 0)
        = c + c := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hx' : x < 2 ^ b := by omega
    rw [Finset.sum_range_add]
    have e1 : ∑ y ∈ Finset.range (2 ^ b),
        (if (2 ^ b + x) ^^^ y < 2 ^ b + c then 1 else 0) = c := by
      refine Eq.trans ?_ (cnt b c x hcb.le hx')
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      rw [x1 b x y hx' hy, Nat.xor_comm x y]
      have h3 : (2 ^ b + (y ^^^ x) < 2 ^ b + c) ↔ (y ^^^ x < c) := by omega
      simp only [h3]
    have e2 : ∑ y ∈ Finset.range c,
        (if (2 ^ b + x) ^^^ (2 ^ b + y) < 2 ^ b + c then 1 else 0) = c := by
      have h : ∀ y ∈ Finset.range c,
          (if (2 ^ b + x) ^^^ (2 ^ b + y) < 2 ^ b + c then 1 else 0) = 1 := by
        intro y hy
        rw [Finset.mem_range] at hy
        have hy' : y < 2 ^ b := by omega
        have h3 := Nat.xor_lt_two_pow hx' hy'
        rw [x2 b x y hx' hy']
        exact if_pos (by omega)
      rw [Finset.sum_congr rfl h]
      simp
    rw [e1, e2]
  have C : ∀ y ∈ Finset.range c,
      ∑ x ∈ Finset.range (2 ^ b), (if x ^^^ y < c then 1 else 0) = c := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact cnt b c y hcb.le (by omega)
  have S : ∑ x ∈ Finset.range (2 ^ b), ∑ y ∈ Finset.range c, (if x ^^^ y < c then 1 else 0)
      = c * c := by
    rw [Finset.sum_comm, Finset.sum_congr rfl C]
    simp
  rw [Finset.sum_range_add, Finset.sum_congr rfl A, Finset.sum_congr rfl B,
    Finset.sum_add_distrib, S]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h4 : (4 : ℕ) ^ b = 2 ^ b * 2 ^ b := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  ring

theorem main' : 
    ∀ n : ℕ, 1 ≤ n →
    a (n - 1) = 4 ^ Nat.log 2 n + 3 * (n % 2 ^ Nat.log 2 n) ^ 2
    := by
  intro n hn
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.log 2 n := ⟨_, rfl⟩
  rw [← hb]
  have hlo : 2 ^ b ≤ n := by
    rw [hb]
    exact Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (b + 1) := by
    rw [hb]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  rw [pow_succ] at hhi
  obtain ⟨c, hc⟩ : ∃ c, n = 2 ^ b + c := ⟨n - 2 ^ b, by omega⟩
  have hcb : c < 2 ^ b := by omega
  have hmod : n % 2 ^ b = c := by
    rw [hc, Nat.add_mod_left, Nat.mod_eq_of_lt hcb]
  have hn1 : n - 1 + 1 = n := by omega
  unfold a
  rw [hmod, hn1, cardT n, hc]
  exact count b c hcb

end OMA.OEISA236305C2

theorem OMA.solution : type_of% @OMA.S_oeis_a236305_c2.main := by
  exact OMA.OEISA236305C2.main'
