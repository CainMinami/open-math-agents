import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea.  Write S = ∑_{k<p} c^k b^(p-1-k), so (c-b)*S = c^p - b^p.  In either disjunct,
(c-b)*S = a^p, and a^p + b^p = c^p is forced by the equality of the statement.

Size bounds: S ≥ c^(p-1), and S ≤ 600^p in both disjuncts (case A: S = v^p, v ≤ a ≤ 600;
case B: S = p v^p with p*v ≤ a ≤ 600).  Hence c^(p-1) ≤ 600^p, which gives c ≤ 2969 (as
2970^4 > 600^5 and p ≥ 5), and 2^p ∣ a+b ≤ 600 + c - 1 < 3569 ≤ 2^12 gives p ≤ 11.
p = 11 is impossible: c^10 ≤ 600^11 gives c ≤ 1200, so a+b < 600 + 1200 < 2^11.

So p = 5 or p = 7 (p = 9 is not prime).  Then c-b = u^p (case A) or p^(p-1) u^p (case B)
is smaller than c, so u = 1 or 3 (for p=5); for p=7 only u=1 and no case B.  A direct finite
check of a^p + b^p = (b+d)^p over a in [301,600], 2^p ∣ a+b, and b below the bound closes
each remaining case.
-/

namespace Aux

/-- True when b < 3, otherwise says a^p + b^p differs from (b+d)^p. -/
def okb (p d a b : Nat) : Bool :=
  if b < 3 then true else decide (a ^ p + b ^ p ≠ (b + d) ^ p)

def b0 (step a : Nat) : Nat := (step - a % step) % step

def chk5 (d : Nat) : Bool :=
  (List.range 300).all fun i =>
    (List.range 93).all fun j =>
      okb 5 d (301 + i) (b0 32 (301 + i) + 32 * j)

def chk7 : Bool :=
  (List.range 300).all fun i =>
    (List.range 15).all fun j =>
      okb 7 1 (301 + i) (b0 128 (301 + i) + 128 * j)

theorem chk5_1 : chk5 1 = true := by decide +kernel
theorem chk5_243 : chk5 243 = true := by decide +kernel
theorem chk5_625 : chk5 625 = true := by decide +kernel
theorem chk7_1 : chk7 = true := by decide +kernel

theorem all_true {p : Nat → Bool} {l : List Nat} (h : l.all p = true) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.all_cons] at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

theorem range_all {p : Nat → Bool} {n : Nat} (h : (List.range n).all p = true) :
    ∀ i < n, p i = true := fun i hi => all_true h i (List.mem_range.mpr hi)

theorem okb_ne {p d a b : Nat} (h : okb p d a b = true) (hb : 3 ≤ b) :
    a ^ p + b ^ p ≠ (b + d) ^ p := by
  unfold okb at h
  rw [if_neg (Nat.not_lt.mpr hb)] at h
  exact of_decide_eq_true h

theorem beq_b32 (a b : Nat) (h : 32 ∣ a + b) : b0 32 a + 32 * (b / 32) = b := by
  have hm : b % 32 = b0 32 a := by unfold b0; omega
  have hdm := Nat.div_add_mod b 32
  omega

theorem beq_b128 (a b : Nat) (h : 128 ∣ a + b) : b0 128 a + 128 * (b / 128) = b := by
  have hm : b % 128 = b0 128 a := by unfold b0; omega
  have hdm := Nat.div_add_mod b 128
  omega

theorem okb5_true (d a b : Nat) (hd : d = 1 ∨ d = 243 ∨ d = 625)
    (ha1 : 301 ≤ a) (ha2 : a ≤ 600) (hmod32 : 32 ∣ a + b) (hb : b ≤ 2968) :
    okb 5 d a b = true := by
  have hi : a - 301 < 300 := by omega
  have haeq : 301 + (a - 301) = a := by omega
  have hcj : b / 32 < 93 := by omega
  have hbeq : b0 32 a + 32 * (b / 32) = b := beq_b32 a b hmod32
  rcases hd with rfl | rfl | rfl
  · have h1 : (List.range 93).all (fun j => okb 5 1 (301 + (a - 301)) (b0 32 (301 + (a - 301)) + 32 * j)) = true :=
      range_all chk5_1 (a - 301) hi
    have h2 := range_all h1 (b / 32) hcj
    rwa [haeq, hbeq] at h2
  · have h1 : (List.range 93).all (fun j => okb 5 243 (301 + (a - 301)) (b0 32 (301 + (a - 301)) + 32 * j)) = true :=
      range_all chk5_243 (a - 301) hi
    have h2 := range_all h1 (b / 32) hcj
    rwa [haeq, hbeq] at h2
  · have h1 : (List.range 93).all (fun j => okb 5 625 (301 + (a - 301)) (b0 32 (301 + (a - 301)) + 32 * j)) = true :=
      range_all chk5_625 (a - 301) hi
    have h2 := range_all h1 (b / 32) hcj
    rwa [haeq, hbeq] at h2

theorem okb7_true (a b : Nat) (ha1 : 301 ≤ a) (ha2 : a ≤ 600)
    (hmod128 : 128 ∣ a + b) (hb : b ≤ 1741) :
    okb 7 1 a b = true := by
  have hi : a - 301 < 300 := by omega
  have haeq : 301 + (a - 301) = a := by omega
  have hcj : b / 128 < 15 := by omega
  have hbeq : b0 128 a + 128 * (b / 128) = b := beq_b128 a b hmod128
  have h1 : (List.range 15).all (fun j => okb 7 1 (301 + (a - 301)) (b0 128 (301 + (a - 301)) + 128 * j)) = true :=
    range_all chk7_1 (a - 301) hi
  have h2 := range_all h1 (b / 128) hcj
  rwa [haeq, hbeq] at h2

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c p u v r1 r2 hlo ha600 ha3 hb3 hbc hc6 hcopab hcopac hcopbc
    hp hoddp hp5 hr1 hr2 hrne hr1c hr2c h2c haodd hbodd h2p h32 hu0 hv0 huodd hvodd hpv huv hdisj heq
  -- S: the geometric sum in the disjunction.
  set S : Nat := ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) with hSdef
  have hdisj' : (¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧ S = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧ S = p * v ^ p) := by
    rcases hdisj with h | h
    · left; refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [hSdef]; exact h.2.2.2
    · right; refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [hSdef]; exact h.2.2.2
  -- lower bound c^(p-1) ≤ S
  have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hlc : c ^ (p - 1) ≤ S := by
    have hterm : c ^ (p - 1) * b ^ (p - 1 - (p - 1)) = c ^ (p - 1) := by
      rw [Nat.sub_self, pow_zero, mul_one]
    rw [hSdef, ← hterm]
    exact Finset.single_le_sum (f := fun k => c ^ k * b ^ (p - 1 - k))
      (fun i hi => Nat.zero_le _) hmem
  -- upper bound S ≤ 600^p
  have hSbm : S ≤ 600 ^ p := by
    rcases hdisj' with ⟨-, huv_a, hcb, hS⟩ | ⟨-, huv_a, hcb, hS⟩
    · have hv600 : v ≤ 600 := by
        have h1 : v ≤ u * v := by
          have := Nat.le_mul_of_pos_left v hu0
          simpa [mul_comm] using this
        omega
      rw [hS]
      exact Nat.pow_le_pow_left hv600 p
    · have hpv600 : p * v ≤ 600 := by
        have h1 : p * v ≤ p * u * v := by
          have h2 : p * v ≤ p * v * u := Nat.le_mul_of_pos_right (p * v) hu0
          nlinarith [h2]
        omega
      have hv600 : v ≤ 600 := by
        have h1 : v ≤ p * v := Nat.le_mul_of_pos_left v (by omega : 0 < p)
        omega
      rw [hS]
      calc p * v ^ p = p * (v * v ^ (p - 1)) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        _ = (p * v) * v ^ (p - 1) := by ring
        _ ≤ 600 * 600 ^ (p - 1) := Nat.mul_le_mul hpv600 (Nat.pow_le_pow_left hv600 (p - 1))
        _ = 600 ^ p := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hcP : c ^ (p - 1) ≤ 600 ^ p := le_trans hlc hSbm
  -- c ≤ 2969
  have hc_le : c ≤ 2969 := by
    by_contra h
    have hcge : 2970 ≤ c := by omega
    have hp5' : p - 1 = 4 + (p - 5) := by omega
    have hgt : 2970 ^ (p - 1) > 600 ^ p := by
      calc 2970 ^ (p - 1) = 2970 ^ 4 * 2970 ^ (p - 5) := by rw [hp5', pow_add]
        _ ≥ 2970 ^ 4 * 600 ^ (p - 5) := by
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) (p - 5))
        _ > 600 ^ 5 * 600 ^ (p - 5) := by
            exact Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) (p - 5))
        _ = 600 ^ p := by rw [← pow_add]; congr 1; omega
    have hle : 2970 ^ (p - 1) ≤ c ^ (p - 1) := Nat.pow_le_pow_left hcge (p - 1)
    omega
  -- 2^p ≤ a+b : a+b ≤ 3568 → p ≤ 11
  have h2p_le : 2 ^ p ≤ a + b := Nat.le_of_dvd (by omega) h2p
  have hp_le11 : p ≤ 11 := by
    by_contra h
    have hge : 12 ≤ p := by omega
    have h4096 : (2 : Nat) ^ 12 = 4096 := by norm_num
    have h1 : 2 ^ 12 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hge
    have h2 : a + b ≤ 600 + (c - 1) := by omega
    omega
  -- p ∈ {5, 7, 11}
  have hpcases : p = 5 ∨ p = 7 ∨ p = 11 := by
    rcases hoddp with ⟨m, hm⟩
    have h : p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 := by omega
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst h; exact absurd hp (by decide)
    · exact Or.inr (Or.inr h)
  rcases hpcases with hp5' | hp7' | hp11'
  · -- p = 5
    subst hp5'
    have hc2969 := hc_le
    rcases hdisj' with ⟨hpa, huv_a, hcb, hS⟩ | ⟨hpa, huv_a, hcb, hS⟩
    · -- case A: a = u*v, c - b = u^5, S = v^5
      have hu4 : u ≤ 4 := by
        by_contra h
        have hge5 : 5 ≤ u := by omega
        have h1 : 5 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left hge5 5
        have h2 : u ^ 5 = c - b := hcb.symm
        have h3 : 5 ^ 5 = 3125 := by norm_num
        omega
      have hucas : u = 1 ∨ u = 3 := by
        rcases huodd with ⟨mu, hmu⟩
        omega
      have hgeom : S * (c - b) = c ^ 5 - b ^ 5 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 5
        rw [hSdef]; simpa using this
      have hb2968 : b ≤ 2968 := by omega
      have ha1 : 301 ≤ a := by omega
      have hb5le : b ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hbc.le 5
      rcases hucas with hu1 | hu3
      · -- u = 1, d = 1
        have hcb1 : c - b = 1 := by
          rw [hu1] at hcb; simpa using hcb
        have hva1 : v = a := by
          rw [hu1] at huv_a; simpa using huv_a
        have ha5 : a ^ 5 = c ^ 5 - b ^ 5 := by
          rw [← hgeom, hS, hcb1, hva1]
          simp
        have hceq : c = b + 1 := by omega
        have heq5 : a ^ 5 + b ^ 5 = (b + 1) ^ 5 := by
          have h1 : c ^ 5 = a ^ 5 + b ^ 5 := by omega
          rw [hceq] at h1
          exact h1.symm
        have hok := Aux.okb5_true 1 a b (Or.inl rfl) ha1 ha600 h32 hb2968
        exact Aux.okb_ne hok hb3 heq5
      · -- u = 3, d = 243
        have hcb243 : c - b = 243 := by
          rw [hu3] at hcb; norm_num at hcb; exact hcb
        have ha5 : a ^ 5 = c ^ 5 - b ^ 5 := by
          rw [← hgeom, hS, hcb243]
          rw [← huv_a, hu3]
          rw [mul_pow]
          norm_num
          ring
        have hceq : c = b + 243 := by omega
        have heq5 : a ^ 5 + b ^ 5 = (b + 243) ^ 5 := by
          have h1 : c ^ 5 = a ^ 5 + b ^ 5 := by omega
          rw [hceq] at h1
          exact h1.symm
        have hok := Aux.okb5_true 243 a b (Or.inr (Or.inl rfl)) ha1 ha600 h32 hb2968
        exact Aux.okb_ne hok hb3 heq5
    · -- case B: p = 5 ∣ a, a = 5*u*v, c - b = 5^4 * u^5, S = 5*v^5
      have hu1 : u = 1 := by
        rcases huodd with ⟨mu, hmu⟩
        by_contra hne
        have hu3 : 3 ≤ u := by omega
        have h1 : 3 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left hu3 5
        have h625 : (5 : Nat) ^ (5 - 1) = 625 := by norm_num
        rw [h625] at hcb
        have h2 : 625 * 3 ^ 5 ≤ 625 * u ^ 5 := Nat.mul_le_mul_left 625 h1
        have h3 : (625 : Nat) * 3 ^ 5 = 151875 := by norm_num
        omega
      have hcb625 : c - b = 625 := by
        have h625 : (5 : Nat) ^ (5 - 1) = 625 := by norm_num
        rw [h625] at hcb
        rw [hu1] at hcb
        simpa using hcb
      have ha5v : a = 5 * v := by
        rw [hu1] at huv_a; omega
      have hgeom : S * (c - b) = c ^ 5 - b ^ 5 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 5
        rw [hSdef]; simpa using this
      have ha5 : a ^ 5 = c ^ 5 - b ^ 5 := by
        rw [← hgeom, hS, hcb625]
        rw [ha5v]
        rw [mul_pow]
        norm_num
        ring
      have hceq : c = b + 625 := by omega
      have heq5 : a ^ 5 + b ^ 5 = (b + 625) ^ 5 := by
        have h1 : c ^ 5 = a ^ 5 + b ^ 5 := by
          have hb5le : b ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hbc.le 5
          omega
        rw [hceq] at h1
        exact h1.symm
      have hb2344 : b ≤ 2968 := by omega
      have ha1 : 301 ≤ a := by omega
      have hok := Aux.okb5_true 625 a b (Or.inr (Or.inr rfl)) ha1 ha600 h32 hb2344
      exact Aux.okb_ne hok hb3 heq5
  · -- p = 7
    subst hp7'
    have hc1742 : c ≤ 1742 := by
      by_contra h
      have hcge : 1743 ≤ c := by omega
      have h1 : 1743 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left hcge 6
      have h2 : (600 : Nat) ^ 7 < 1743 ^ 6 := by norm_num
      have h3 : c ^ (7 - 1) ≤ 600 ^ 7 := hcP
      norm_num at h3
      omega
    rcases hdisj' with ⟨hpa, huv_a, hcb, hS⟩ | ⟨hpa, huv_a, hcb, hS⟩
    · -- case A
      have hu1 : u = 1 := by
        rcases huodd with ⟨mu, hmu⟩
        by_contra hne
        have hu3 : 3 ≤ u := by omega
        have h1 : 3 ^ 7 ≤ u ^ 7 := Nat.pow_le_pow_left hu3 7
        have h2 : (3 : Nat) ^ 7 = 2187 := by norm_num
        omega
      have hcb1 : c - b = 1 := by
        rw [hu1] at hcb; simpa using hcb
      have hva1 : v = a := by
        rw [hu1] at huv_a; simpa using huv_a
      have hgeom : S * (c - b) = c ^ 7 - b ^ 7 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 7
        rw [hSdef]; simpa using this
      have ha7 : a ^ 7 = c ^ 7 - b ^ 7 := by
        rw [← hgeom, hS, hcb1, hva1]
        simp
      have hceq : c = b + 1 := by omega
      have heq7 : a ^ 7 + b ^ 7 = (b + 1) ^ 7 := by
        have hb7le : b ^ 7 ≤ c ^ 7 := Nat.pow_le_pow_left hbc.le 7
        have h1 : c ^ 7 = a ^ 7 + b ^ 7 := by omega
        rw [hceq] at h1
        exact h1.symm
      have h128 : 128 ∣ a + b := by
        have h2p' : 2 ^ (7 : Nat) ∣ a + b := h2p
        norm_num at h2p'
        exact h2p'
      have hb1741 : b ≤ 1741 := by omega
      have ha1 : 301 ≤ a := by omega
      have hok := Aux.okb7_true a b ha1 ha600 h128 hb1741
      exact Aux.okb_ne hok hb3 heq7
    · -- case B impossible for p = 7
      have h74 : (7 : Nat) ^ (7 - 1) = 117649 := by norm_num
      rw [h74] at hcb
      have h1 : 117649 * u ^ 7 ≥ 117649 := by
        have : 1 ≤ u ^ 7 := Nat.one_le_pow 7 u (by omega)
        calc (117649 : Nat) = 117649 * 1 := by rw [mul_one]
          _ ≤ 117649 * u ^ 7 := Nat.mul_le_mul_left 117649 this
      omega
  · -- p = 11
    subst hp11'
    have hc1200 : c ≤ 1200 := by
      by_contra h
      have hcge : 1201 ≤ c := by omega
      have h1 : 1201 ^ 10 ≤ c ^ 10 := Nat.pow_le_pow_left hcge 10
      have h2 : c ^ (11 - 1) ≤ 600 ^ 11 := hcP
      norm_num at h2
      have h3 : (600 : Nat) ^ 11 < 1201 ^ 10 := by norm_num
      omega
    have h2048 : (2 : Nat) ^ 11 = 2048 := by norm_num
    have h2p' : 2 ^ (11 : Nat) ≤ a + b := h2p_le
    omega
