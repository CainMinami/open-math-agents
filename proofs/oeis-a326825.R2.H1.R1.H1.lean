import OMAReductions.R_oeis_a326825_R2_H1_R1

open OMA.S_oeis_a326825 OMA.R_oeis_a326825_R2

namespace Sieve326

private lemma backward {v j : ℕ} (ha : j^2 ≤ v) (hb : v < j*(j+1))
    (hp : (v + j*(j+1)/2)%2 = 1) :
    let m := v - j*(j+1)/2; 0 < m ∧ 2*m < v ∧ f m = v := by
  let T : ℕ → ℕ := fun a => a*(a+1)/2
  have hT : ∀ i, 2*T i = i*(i+1) := tri_formula
  obtain ⟨S,hS⟩ := indices hT
  change (v + T j)%2 = 1 at hp
  have hj : 1 ≤ j := by
    by_contra! e
    have h : j = 0 := by omega
    simp [h] at hb
  have ht := hT j
  have hv : T j ≤ v := by nlinarith [Nat.mul_le_mul_left j hj]
  let m := v - T j
  have he : m + T j = v := Nat.sub_add_cancel hv
  have ho : m % 2 = 1 := by omega
  have hu : m < T j := by omega
  have hs := index_le hT hS hu
  have hsj : S m = j := by
    by_contra h
    have h1 := (tri_mono hT).monotone (show S m + 1 ≤ j by omega)
    rw [tri_succ hT] at h1
    have h2 := (hS m).2.2.2
    nlinarith [hT (S m),Nat.mul_self_le_mul_self (show S m + 1 ≤ j by omega)]
  change 0 < m ∧ 2*m < v ∧ f m = v
  refine ⟨by omega,by omega,?_⟩
  rw [(odd_step hT hS ho).1,hsj,he]

end Sieve326

open Sieve326

theorem OMA.solution : OMA.R_oeis_a326825_R2_H1_R1.H1 := by
  intro C
  constructor
  · intro hc
    constructor
    · intro x
      simpa [f] using (hc (2*x)).symm
    · intro v j ha hb hp
      obtain ⟨hu,hl,he⟩ := backward ha hb hp
      have hx := hc (v - j*(j+1)/2)
      rw [he] at hx
      exact ⟨hu,hl,hx⟩
  · rintro ⟨h2,hs⟩ x
    by_cases h : x%2 = 0
    · rw [f,if_pos h]
      exact (h2 (x/2) |>.symm).trans (by rw [show 2*(x/2) = x by omega])
    let T : ℕ → ℕ := fun a => a*(a+1)/2
    have hT : ∀ i, 2*T i = i*(i+1) := tri_formula
    obtain ⟨S,hS⟩ := indices hT
    have ⟨e,_,_,ha,hb⟩ := odd_step hT hS (show x%2 = 1 by omega)
    have he : f x = x + S x*(S x+1)/2 := e
    have hi := hs _ _ ha hb (by omega)
    exact hi.2.2.trans (by rw [show f x - S x*(S x+1)/2 = x by omega])

