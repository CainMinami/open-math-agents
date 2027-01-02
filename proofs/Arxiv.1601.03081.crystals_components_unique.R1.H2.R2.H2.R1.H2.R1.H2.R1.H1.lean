import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
In the range 600 < n ≤ 1200 the only crystal is n = 923 = 13 * 71.
Indeed the smaller component a of a crystal n = a * b with a ≤ b and n ≤ 1200
satisfies a ≤ 34 and b = n / a, and a short boolean test decides the crystal
divisibility condition for all 601 ≤ n ≤ 1200, 2 ≤ a ≤ 34, leaving only
(n, a) = (923, 13).  Hence any two crystal pairs with the same n in this
range are both (13, 71), and the product ((a+1)(b+1))((c+1)(e+1)) is the
square of (14 * 72) = 1008.
-/

namespace Aux

open Arxiv.«1601.03081»

/-- Boolean test: if `a` divides `n` and `a`, `n / a` are crystal components
with `a ≤ n / a`, then `n = 923` and `a = 13`. -/
def pairOK (n a : ℕ) : Bool :=
  if _ : a ∣ n then
    if _ : 1 < a ∧ 1 < n / a ∧ a * (n / a) = n ∧ a ≤ n / a ∧
        2 * (a + 1) * (n / a + 1) ∣ (a + n / a) ^ 2 + (a * (n / a) + 1) ^ 2 then
      decide (n = 923 ∧ a = 13)
    else true
  else true

set_option maxRecDepth 50000 in
theorem check : ∀ n ∈ Finset.Icc 601 1200, ∀ a ∈ Finset.Icc 2 34, pairOK n a = true := by
  decide

theorem crystal_eq {n a b : ℕ} (hn1 : 600 < n) (hn2 : n ≤ 1200)
    (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    n = 923 ∧ a = 13 ∧ b = 71 := by
  rw [IsCrystalWithComponents] at h
  obtain ⟨hodd, ha, hb, hn, hdvd⟩ := h
  have ha34 : a ≤ 34 := by
    rw [hn] at hn2
    have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a hab
    by_contra hgt
    have h2 : 35 * 35 ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : a ∣ n := ⟨b, hn⟩
  have hdiv : n / a = b := by
    rw [hn]
    exact Nat.mul_div_cancel_left b (by omega)
  have hcond : 1 < a ∧ 1 < n / a ∧ a * (n / a) = n ∧ a ≤ n / a ∧
      2 * (a + 1) * (n / a + 1) ∣ (a + n / a) ^ 2 + (a * (n / a) + 1) ^ 2 := by
    rw [hdiv]
    exact ⟨ha, hb, hn.symm, hab, hdvd⟩
  have hok := check n (by simp only [Finset.mem_Icc]; omega)
    a (by simp only [Finset.mem_Icc]; omega)
  rw [pairOK, dif_pos hd, dif_pos hcond] at hok
  have hres := of_decide_eq_true hok
  refine ⟨hres.1, hres.2, ?_⟩
  rw [hres.1, hres.2] at hn
  have h1 : 13 * b = 13 * 71 := by rw [← hn]
  exact Nat.mul_left_cancel (by norm_num) h1

end Aux

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b c e hn1 hn2 hab hce hle_b hle_e hnc
  obtain ⟨hn, ha, hb⟩ := Aux.crystal_eq hn1 hn2 hab hle_b
  obtain ⟨_, hc, he⟩ := Aux.crystal_eq hn1 hn2 hce hle_e
  subst hn ha hb hc he
  exact ⟨1008, by norm_num⟩
