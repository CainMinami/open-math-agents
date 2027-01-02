import OMAReductions.R_oeis_a398140_R1_H2_R1_H1_R1

/-! The two halves of the outer and inner products are consecutive.
Their squarefree parts are coprime. Both original products lie strictly
between the same two successive squares.
Credit: @csjune for the consecutive-neighbor substitution.
-/

namespace Quartet

private theorem splitSq (n : ℕ) (hn : 0 < n) :
    ∃ a u : ℕ, Squarefree a ∧ n = a * u^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨n, 1, h, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,k,hk⟩ := h
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    have hlt : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left hk0 (by nlinarith [hp.two_le])
    obtain ⟨a,u,ha,hu⟩ := ih k hlt hk0
    exact ⟨a,p*u,ha,by rw [hk,hu]; ring⟩

private theorem between {a u m : ℕ} (lo : (m+1)^2 < 2*a*u^2)
    (hi : 2*a*u^2 < (m+2)^2) : ¬ IsSquare (2*a) := by
  rintro ⟨x,hx⟩
  rw [hx, ← sq, ← mul_pow] at lo hi
  rcases le_or_gt (x*u) (m+1) with h | h
  · exact lo.not_ge (Nat.pow_le_pow_left h 2)
  · exact hi.not_ge (Nat.pow_le_pow_left h 2)

end Quartet

open Quartet in
theorem OMA.solution : OMA.R_oeis_a398140_R1_H2_R1_H1_R1.H1 := by
  intro m hm hs
  obtain ⟨x,hx⟩ : 2 ∣ m*(m+3) := by
    rcases Nat.even_or_odd m with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨t*(m+3), by rw [ht]; ring⟩
    · exact ⟨m*(t+2), by rw [ht]; ring⟩
  have hy : (m+1)*(m+2) = 2*(x+1) := by nlinarith
  obtain ⟨a,u,ha,hu⟩ := splitSq x (by nlinarith)
  obtain ⟨b,v,hb,hv⟩ := splitSq (x+1) (by omega)
  have hc : a.Coprime b :=
    Nat.Coprime.of_dvd ⟨_,hu⟩ ⟨_,hv⟩ (Nat.coprime_self_add_right.mpr (by simp))
  have hab := (Nat.squarefree_mul hc).mpr ⟨ha,hb⟩
  have he : m*(m+1)*(m+2)*(m+3) = a*b * (u*v) * (4*u*v) := by
    calc
      _ = (m*(m+3))*((m+1)*(m+2)) := by ring
      _ = _ := by rw [hx,hy,hv,hu]; ring
  have hdiv : a*b * (u*v) ∣ m*(m+1)*(m+2)*(m+3) := ⟨_,he⟩
  rw [hu] at hx
  rw [hv] at hy
  refine ⟨a,b,u,v,?_,between (m := m) (u := u) ?_ ?_,
    between (m := m) (u := v) ?_ ?_,?_,?_,?_⟩
  · have h : ∏ p ∈ (a*b).primeFactors, p ∣ primorial 99 := by
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      obtain ⟨hprime,hd,-⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (hs p hprime ((dvd_mul_of_dvd_left hd _).trans hdiv)), hprime⟩
    rwa [Nat.prod_primeFactors_of_squarefree hab] at h
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · exact fun p hp hd => hs p hp ((dvd_mul_of_dvd_right hd _).trans hdiv)
  · nlinarith
  · nlinarith

