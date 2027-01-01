import OMAReductions.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Eliminate every even exponent, with no bound on the length of
the repunit. The odd length gives a Pell equation whose first
coordinate would have to be a power of the base prime.
-/

namespace OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset

/-- Descent for the generalized Pell equation. -/
def H1 : Prop := ∀ p x y : ℤ, 5 ≤ p → 0 < x → 0 < y →
    p*x^2 = (p-1)*y^2+1 →
    ∃ X : ℕ → ℤ, X 0 = 1 ∧ X 1 = 4*p-3 ∧
      (∀ n, X (n+2) + X n = (4*p-2)*X (n+1)) ∧ ∃ j, X j = x

/-- Prime power exclusion for the first coordinates on this orbit. -/
def H2 : Prop := ∀ p : ℕ, 5 ≤ p → p.Prime → ∀ X : ℕ → ℤ, X 0 = 1 → X 1 = 4*(p:ℤ)-3 →
    (∀ n, X (n+2) + X n = (4*(p:ℤ)-2)*X (n+1)) →
    ∀ j k : ℕ, 0 < k → X j ≠ (p:ℤ)^k

/-- Remaining odd powers. -/
def H3 : Prop := ∀ p k q b : ℕ, 150 < p → p ≤ 300 → p.Prime → 0 < k →
    q.Prime → Odd q → 3 ≤ b → Odd b → q^b ≡ 1+p [MOD p^2] →
    p*(p^k)^2 ≠ (p-1)*q^b + 1

lemma parity {p : ℕ} (h : Odd p) (n : ℕ) : (∑ i ∈ range n, p^i) ≡ n [MOD 2] := by
  have a : p ≡ 1 [MOD 2] := Nat.odd_iff.mp h
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ]
    simpa only [one_pow] using ih.add (a.pow n)

lemma second (p n : ℕ) : (∑ i ∈ range (n+2), p^i) ≡ 1+p [MOD p^2] := by
  induction n with
  | zero => simp [sum_range_succ,Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ]
    have h := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p (show 2 ≤ n+2 by omega))
    simpa using ih.add h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ p a q b hp hu _ pp ha pq oq hb eq
  exfalso
  have odd := parity (pp.odd_of_ne_two (by omega)) (a+1)
  rw [eq] at odd
  have hodd := Nat.odd_iff.mp (oq.pow (n:=b))
  unfold Nat.ModEq at odd
  obtain ⟨k,rfl⟩ : ∃ k, a = 2*k := ⟨a/2,by omega⟩
  have hk : 0 < k := by omega
  have core : p*(p^k)^2 = (p-1)*q^b+1 := by
    rw [← eq,← pow_mul,mul_comm k 2,← pow_succ',mul_comm (p-1)]
    have geo (n : ℕ) : p^n = (∑ i ∈ range n, p^i)*(p-1)+1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,add_mul,add_right_comm,← ih,pow_succ]
        have he : p-1+1 = p := by omega
        calc
          _ = p^n*(p-1+1) := congrArg (p^n * ·) he.symm
          _ = _ := by ring
    exact geo _
  rcases Nat.even_or_odd b with he|ho
  · obtain ⟨c,rfl⟩ := he
    rw [pow_add,← sq] at core
    have h : (p:ℤ)*(p^k)^2 = (p-1:ℤ)*((q:ℤ)^c)^2+1 := by
      zify [show 1 ≤ p by omega] at core
      exact core
    have hq := pq.pos
    obtain ⟨X,hx,hy,hr,j,hj⟩ := h₁ _ _ _ (by omega) (by positivity) (by positivity) h
    exact h₂ p (by omega) pp X hx hy hr j k hk hj
  · have he : q^b ≡ 1+p [MOD p^2] := by
      rw [← eq,show 2*k+1 = (2*k-1)+2 by omega]
      exact second p _
    exact h₃ p k q b hp hu pp hk pq oq (by have := Nat.odd_iff.mp ho; omega) ho he core

end OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
