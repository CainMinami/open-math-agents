import OMAReductions.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! A343387. Quadratic reciprocity and the lifting argument for the norm test. -/

namespace NormRootB

def good (n : ℕ) := n%8 = 1 ∨ n%8 = 3

lemma odd {n : ℕ} (h : good n) : n % 2 = 1 := by unfold good at h; omega

lemma join {a b : ℕ} (ab : a.Coprime b)
    (ha : ∃ t : ZMod a, t^2 = -2) (hb : ∃ t : ZMod b, t^2 = -2) :
    ∃ t : ZMod (a*b), t^2 = -2 := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  let e := ZMod.chineseRemainder ab
  refine ⟨e.symm (x,y),e.injective ?_⟩
  rw [map_pow,e.apply_symm_apply,map_neg,map_ofNat]
  exact Prod.ext hx hy

lemma primeRoot {p : ℕ} (hp : p.Prime) (hg : good p) :
    ∃ t : ZMod p, t^2 = -2 := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : p ≠ 2 := by have := odd hg; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_two_iff ne).mpr hg
  exact ⟨x,by rw [sq]; exact hx.symm⟩

lemma test (n x : ℕ) : (x : ZMod n)^2 = -2 ↔ n ∣ x^2+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero

lemma repeated {p d : ℕ} (hp : p.Prime) (hg : good p) (hd : 0 < d) (pd : p ∣ d)
    (h : ∃ t : ZMod d, t^2 = -2) : ∃ t : ZMod (p*d), t^2 = -2 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨t,ht⟩ := h
  let x := t.val
  have hx : d ∣ x^2+2 := (test d x).mp (by simpa [x] using ht)
  have hxp := (test p x).mpr (pd.trans hx)
  have two : (2 : ZMod p) ≠ 0 := by
    have np : ¬p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide) h
      have := hp.two_le
      have := odd hg
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp np
  have xn : (x:ZMod p) ≠ 0 := by
    intro h
    simp [h,two] at hxp
  obtain ⟨s,hs⟩ := hx
  let v : ZMod p := -(s:ZMod p)/(2*x)
  have ev : (s:ZMod p) + 2*x*v + d*v^2 = 0 := by
    rw [show (d:ZMod p) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr pd]
    dsimp [v]
    rw [mul_div_cancel₀ _ (mul_ne_zero two xn)]
    ring
  have hp' : p ∣ s+2*x*v.val+d*v.val^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa using ev
  refine ⟨((↑(x+d*v.val):ZMod (p*d))), (test _ _).mpr ?_⟩
  rw [show (x+d*v.val)^2+2 = d*(s+2*x*v.val+d*v.val^2) by nlinarith only [hs],
    mul_comm p]
  exact Nat.mul_dvd_mul_left _ hp'

lemma root (n : ℕ) (hn : 0 < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → good p) :
    ∃ t : ZMod n, t^2 = -2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨p,hp,⟨d,rfl⟩⟩ := Nat.exists_prime_and_dvd he
    have dh := Nat.pos_of_mul_pos_left hn
    have hg := hs p hp (dvd_mul_right _ _)
    have small : d < p*d := by nlinarith [Nat.mul_le_mul_right d hp.two_le]
    have h := ih d small dh (fun q hq hdiv => hs q hq (dvd_mul_of_dvd_right hdiv _))
    by_cases pd : p ∣ d
    · exact repeated hp hg dh pd h
    exact join (hp.coprime_iff_not_dvd.mpr pd) (primeRoot hp hg) h

theorem roots : OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro N hn h
  have no : ¬2 ∣ N := by
    intro d
    have e := h 2 Nat.prime_two d
    norm_num at e
  have e := root N hn h
  have cp : Nat.Coprime 2 N := Nat.prime_two.coprime_iff_not_dvd.mpr no
  exact ⟨e,join cp ⟨0,by decide⟩ e⟩

end NormRootB

theorem OMA.solution : OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := NormRootB.roots
