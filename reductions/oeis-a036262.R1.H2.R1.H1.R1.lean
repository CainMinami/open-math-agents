import OMAReductions.R_oeis_a036262_R1_H2_R1
import Mathlib

/-!
# Two critical prefixes for each record prime gap

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A036262
Statement by @divmxnd0x. Gap estimate and gap parity from
@MonMothma1ABY's #402781.

For each strict record among gaps of odd primes, check its first eligible
prefix and the next fourth power. Between fourth powers the denominator
is fixed. At later fourth powers the normalized allowance increases.
Evenness removes the floor divisions exactly. The converse below shows
that both tests are necessary. Their number-theoretic bounds remain open.
-/

namespace OMA.R_oeis_a036262_R1_H2_R1_H1_R1
open OMA.S_oeis_a036262
open OMA.R_oeis_a036262_R1_H2_R1 (column_even)

private lemma fourth (b n : ℕ) : b ≤ n.sqrt.sqrt ↔ b^4 ≤ n := by
  rw [Nat.le_sqrt, Nat.le_sqrt, show b*b*(b*b) = b^4 by ring]

private lemma clearFloors {g n b : ℕ} (even : g % 2 = 0)
    (hn : 1024 ≤ n) (hb : 2 ≤ b) :
    g ≤ 2*((n-2)/(2*b)/4)+4 ↔ 4*(g-4)*b+2 ≤ n := by
  have eq : 2*((g-4)/2) = g-4 := by omega
  have mul : (g-4)/2 * 4 * (2*b) = 4*(g-4)*b := by
    calc
      _ = 4*(2*((g-4)/2))*b := by ring
      _ = _ := by rw [eq]
  rw [show (g ≤ 2*((n-2)/(2*b)/4)+4) ↔ ((g-4)/2 ≤ (n-2)/(2*b)/4) by omega,
    Nat.le_div_iff_mul_le (by decide : 0 < 4),
    Nat.le_div_iff_mul_le (by omega : 0 < 2*b), mul]
  omega

/-- At the first prefix that includes a strict record. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → (∀ i : ℕ, 1 ≤ i → i < j → T 1 i < T 1 j) →
    let N := max 1024 j
    let b := N.sqrt.sqrt
    4*(T 1 j-4)*b + 2 ≤ N

/-- At the next jump in the integer fourth root. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → (∀ i : ℕ, 1 ≤ i → i < j → T 1 i < T 1 j) →
    let b := (max 1024 j).sqrt.sqrt
    4*(T 1 j-4) < (b+1)^3

theorem necessary (h : OMA.R_oeis_a036262_R1_H2_R1.H1) : H1 ∧ H2 := by
  have bound (n j : ℕ) (hn : 1024 ≤ n) (hj : 1 ≤ j) (le : j ≤ n) :
      4*(T 1 j-4)*n.sqrt.sqrt+2 ≤ n := by
    have hb : 2 ≤ n.sqrt.sqrt := (fourth 2 n).mpr (by omega)
    exact (clearFloors (column_even 0 j hj) hn hb).mp (h n hn j hj le)
  constructor
  · intro j hj _
    exact bound (max 1024 j) j (le_max_left _ _) hj (le_max_right _ _)
  · intro j hj _
    let N := max 1024 j
    let c := N.sqrt.sqrt + 1
    have next : N < c^4 := by
      by_contra! hle
      have := (fourth c N).mpr hle
      unfold c at this
      omega
    have hN : 1024 ≤ N := le_max_left _ _
    have hjN : j ≤ N := le_max_right _ _
    have test := bound (c^4) j (by omega) hj (by omega)
    rw [show (c^4).sqrt.sqrt = c by
      rw [show c^4 = c*c*(c*c) by ring, Nat.sqrt_eq, Nat.sqrt_eq]] at test
    change 4*(T 1 j-4) < c^3
    by_contra! hbad
    have cmp := Nat.mul_le_mul_right c hbad
    rw [← pow_succ] at cmp
    change c^4 ≤ 4*(T 1 j-4)*c at cmp
    omega

theorem main : H1 → H2 → OMA.R_oeis_a036262_R1_H2_R1.H1 := by
  intro initialTest later n hn b m j hj hjn
  classical
  let hit := fun i : ℕ => 1 ≤ i ∧ T 1 j ≤ T 1 i
  have existsHit : ∃ i, hit i := ⟨j,hj,le_rfl⟩
  let i := Nat.find existsHit
  have spec : 1 ≤ i ∧ T 1 j ≤ T 1 i := Nat.find_spec existsHit
  have ij : i ≤ j := Nat.find_min' existsHit (show hit j from ⟨hj,le_rfl⟩)
  have record (l : ℕ) (hl : 1 ≤ l) (li : l < i) : T 1 l < T 1 i := by
    by_contra! h
    exact Nat.find_min existsHit li ⟨hl,spec.2.trans h⟩
  let N := max 1024 i
  have le : N ≤ n := max_le hn (ij.trans hjn)
  have mono : N.sqrt.sqrt ≤ b := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt le)
  have hb : 2 ≤ b := (fourth 2 n).mpr (by omega)
  apply spec.2.trans
  apply (clearFloors (column_even 0 i spec.1) hn hb).mpr
  rcases mono.eq_or_lt with e | lt
  · rw [← e]
    exact (initialTest i spec.1 record).trans le
  · have h : 4*(T 1 i-4) < b^3 :=
      (later i spec.1 record).trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt lt) 3)
    have cmp := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul, ← pow_succ] at cmp
    change 4*(T 1 i-4)*b + b ≤ b^4 at cmp
    change 4*(T 1 i-4)*b + 2 ≤ n
    have room := (fourth b n).mp le_rfl
    omega

end OMA.R_oeis_a036262_R1_H2_R1_H1_R1
