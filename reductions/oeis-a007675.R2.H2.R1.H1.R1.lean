import OMAReductions.R_oeis_a007675_R2_H2_R1
import Mathlib

/-! A finite-field criterion for square divisibility.

H1 constructs the logarithmic Fermat quotient and its translation law.
H2 sums the law over all units, replacing powers by the integer parts of
ordinary fractions. The remaining H3 only uses residues modulo q.
The criterion below proves the two tests jointly necessary and sufficient. -/

open OMA.S_oeis_a007675

namespace OMA.R_oeis_a007675_R2_H2_R1_H1_R1

def H1 : Prop := ∀ (q : ℕ) [Fact q.Prime], ∃ F : ℕ → ZMod q,
    (∀ a b : ℕ, (a : ZMod q) ≠ 0 → (b : ZMod q) ≠ 0 → F (a*b) = F a + F b) ∧
    (∀ a t : ℕ, (a : ZMod q) ≠ 0 → F (a+q*t) = F a - (t : ZMod q) / a)

def H2 : Prop := ∀ (q : ℕ) [Fact q.Prime] (F : ℕ → ZMod q),
    (∀ a b : ℕ, (a : ZMod q) ≠ 0 → (b : ZMod q) ≠ 0 → F (a*b) = F a + F b) →
    (∀ a t : ℕ, (a : ZMod q) ≠ 0 → F (a+q*t) = F a - (t : ZMod q) / a) →
    ∀ a : ℕ, (a : ZMod q) ≠ 0 →
      F a = ∑ i : (ZMod q)ˣ, (((a * (i : ZMod q).val / q : ℕ) : ZMod q) /
        ((a : ZMod q) * i))

def H3 : Prop := ∀ (q : ℕ) [Fact q.Prime], 521 < q → ∀ p : ℕ, p.Prime → 97 < p → p < q →
    let s := (Finset.range (p+1)).filter Nat.Prime
    (∏ a ∈ s, (a : ZMod q)) = 1 →
      (∑ a ∈ s, ∑ i : (ZMod q)ˣ,
        ((a * (i : ZMod q).val / q : ℕ) : ZMod q) / ((a : ZMod q) * i)) ≠ 0


variable (q : ℕ) [Fact q.Prime]

lemma sum_of_product (F : ℕ → ZMod q)
    (hmul : ∀ a b : ℕ, (a : ZMod q) ≠ 0 → (b : ZMod q) ≠ 0 → F (a*b) = F a + F b)
    (s : Finset ℕ) (hn : ∀ a ∈ s, (a : ZMod q) ≠ 0) :
    F (∏ a ∈ s, a) = ∑ a ∈ s, F a := by
  induction s using Finset.induction_on with
  | empty =>
    have h := hmul 1 1 (by simp) (by simp)
    simp at h
    simpa using h
  | @insert a s hs ih =>
    have hg (b) (hb : b ∈ s) := hn b (Finset.mem_insert_of_mem hb)
    have hp : ((∏ b ∈ s, b : ℕ) : ZMod q) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr hg
    rw [Finset.prod_insert hs, Finset.sum_insert hs,
      hmul _ _ (hn a (Finset.mem_insert_self _ _)) hp, ih hg]

theorem carry_iff (part1 : H1) (part2 : H2) (s : Finset ℕ) (hn : ∀ a ∈ s, (a : ZMod q) ≠ 0)
    (hpos : 0 < ∏ a ∈ s, a) (hc : (∏ a ∈ s, (a : ZMod q)) = 1) :
    q*q ∣ (∏ a ∈ s, a) - 1 ↔ (∑ a ∈ s, ∑ i : (ZMod q)ˣ,
    ((a * (i : ZMod q).val / q : ℕ) : ZMod q) / ((a : ZMod q) * i)) = 0 := by
  obtain ⟨F,hmul,hshift⟩ := part1 q
  let P := ∏ a ∈ s, a
  have hF : F P = (∑ a ∈ s, ∑ i : (ZMod q)ˣ,
    ((a * (i : ZMod q).val / q : ℕ) : ZMod q) / ((a : ZMod q) * i)) := by
    unfold P
    rw [sum_of_product q F hmul s hn]
    exact Finset.sum_congr rfl fun a ha => part2 q F hmul hshift a (hn a ha)
  have hcong : 1 ≡ P [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    simpa only [P,Nat.cast_prod] using hc.symm
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hpos).mp hcong
  have hp : P = 1 + q*t := by omega
  have h1 : F 1 = 0 := by
    have hh := hmul 1 1 (by simp) (by simp)
    simpa using hh
  change q*q ∣ P-1 ↔ _
  rw [← hF, hp, Nat.add_sub_cancel_left, hshift _ _ (by simp), h1, Nat.cast_one, div_one,
    zero_sub, neg_eq_zero, ZMod.natCast_eq_zero_iff, mul_dvd_mul_iff_left (Fact.out : q.Prime).ne_zero]

theorem primorial_criterion (part1 : H1) (part2 : H2) (p : ℕ) (h : p < q) :
    q*q ∣ OMA.S_oeis_a007675.primorial p - 1 ↔ (OMA.S_oeis_a007675.primorial p : ZMod q) = 1 ∧
      (∑ a ∈ ((Finset.range (p+1)).filter Nat.Prime), ∑ i : (ZMod q)ˣ,
    ((a * (i : ZMod q).val / q : ℕ) : ZMod q) / ((a : ZMod q) * i)) = 0 := by
  let s := (Finset.range (p+1)).filter Nat.Prime
  have hn (a : ℕ) (ha : a ∈ s) : (a : ZMod q) ≠ 0 := by
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp ha
    have hlt := Finset.mem_range.mp hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hp.pos (by omega)
  have hpos : 0 < ∏ a ∈ s, a := Finset.prod_pos fun _ ha => (Finset.mem_filter.mp ha).2.pos
  have he : OMA.S_oeis_a007675.primorial p = ∏ a ∈ s, a := rfl
  rw [he]
  constructor
  · intro hd
    have hd' := dvd_trans (dvd_mul_right q q) hd
    have hc := (Nat.modEq_iff_dvd' hpos).mpr hd'
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at hc
    refine ⟨hc.symm, (carry_iff q part1 part2 s hn hpos ?_).mp hd⟩
    rw [← Nat.cast_prod]
    exact hc.symm
  · rintro ⟨hc,hs⟩
    rw [Nat.cast_prod] at hc
    exact (carry_iff q part1 part2 s hn hpos hc).mpr hs

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007675_R2_H2_R1.H1 := by
  intro part1 part2 h r hr hb p hp hlo hpr _ hd
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨hc,hs⟩ := (primorial_criterion r part1 part2 p hpr).mp hd
  rw [OMA.S_oeis_a007675.primorial, Nat.cast_prod] at hc
  exact h r hb p hp hlo hpr hc hs

end OMA.R_oeis_a007675_R2_H2_R1_H1_R1
