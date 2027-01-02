import OMAReductions.R_oeis_a088072_R1_H3_R1_H2_R1

/-!
# Odd prime exponents and binary forms over the integers

Factor b² - 2 in the quadratic ring with square root of two.
The two factors are coprime by an explicit Bezout identity. Extracting
a p-th power up to a reduced unit would leave p binary form equations,
each obtained by setting the coefficient of the square root equal to one.
Power extraction and finiteness of these equations are the remaining steps.
-/

namespace OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := ∀ e a b : ℕ, 3 ≤ e → 1 < a → a^e+2=b^2 →
  ∃ p x : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ e ∧ 1 < x ∧ Odd b ∧ x^p+2=b^2

def H2 : Prop := ∀ b : ℕ, Odd b →
  let r : Zsqrtd 2 := Zsqrtd.sqrtd
  IsCoprime ((b:Zsqrtd 2)+r) ((b:Zsqrtd 2)-r)

def H3 : Prop := ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ u v x : Zsqrtd 2, IsCoprime u v → u*v = x^p →
    ∃ j < p, ∃ z : Zsqrtd 2, u = (1 + Zsqrtd.sqrtd)^j * z^p

def H4 : Prop := ∀ (p : ℕ), p.Prime → p ≠ 2 → p ≤ 100 →
  ∀ j < p, {z : Zsqrtd 2 | ((1 + Zsqrtd.sqrtd)^j * z^p).im = 1}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088072_R1_H3_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ e he h100
  classical
  let r : Zsqrtd 2 := Zsqrtd.sqrtd
  let F (p j : ℕ) (z : Zsqrtd 2) := (1+r)^j*z^p
  have hb (p j : ℕ) : ∃ B : ℕ, p.Prime → p ≠ 2 → p ≤ 100 → j < p →
      ∀ z : Zsqrtd 2, (F p j z).im = 1 → (F p j z).re.natAbs ≤ B := by
    by_cases h : p.Prime ∧ p ≠ 2 ∧ p ≤ 100 ∧ j < p
    · have hf : {z | (F p j z).im = 1}.Finite :=
        h₄ p h.1 h.2.1 h.2.2.1 j h.2.2.2
      obtain ⟨B,hB⟩ := (hf.image (fun z => (F p j z).re.natAbs)).bddAbove
      exact ⟨B,fun _ _ _ _ z hz => hB ⟨z,hz,rfl⟩⟩
    · exact ⟨0,fun h1 h2 h3 h4 => (h ⟨h1,h2,h3,h4⟩).elim⟩
  choose C hC using hb
  refine ⟨(Finset.range (e+1)).sup (fun p => (Finset.range p).sup (C p)),?_⟩
  intro a b ha hab
  obtain ⟨p,x,hp,hodd,hpe,_,hb',hx⟩ := h₁ e a b he ha hab
  have heq : ((b:Zsqrtd 2)+r)*(b-r) = (x:Zsqrtd 2)^p := by
    have hr : r*r = 2 := by simp [r]
    have hh : (x:Zsqrtd 2)^p + 2 = (b:Zsqrtd 2)^2 := by exact_mod_cast hx
    linear_combination -hh - hr
  obtain ⟨j,hj,z,hz⟩ := h₃ p hp hodd _ _ _ (h₂ b hb') heq
  change (b:Zsqrtd 2) + r = F p j z at hz
  have hf : (F p j z).im = 1 := by rw [← hz]; simp [r]
  have hr : (F p j z).re.natAbs = b := by rw [← hz]; simp [r]
  have hbound := hC p j hp hodd (hpe.trans h100) hj z hf
  rw [hr] at hbound
  exact (hbound.trans (Finset.le_sup (f := C p) (Finset.mem_range.mpr hj))).trans
    (Finset.le_sup (f := fun t => (Finset.range t).sup (C t)) (Finset.mem_range.mpr (by omega)))

end OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1
