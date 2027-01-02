import OMAReductions.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

open OMA.S_oeis_a283875

private def CenterD (x : ℕ) := (6*x-1).Prime ∧ (6*x+1).Prime

private theorem endsD {x : ℕ} (h : CenterD x) :
    IsTwinPrime (6*x-1) ∧ IsTwinPrime (6*x+1) := by
  have := h.1.two_le
  exact ⟨⟨h.1, Or.inr (by rw [show 6*x-1+2 = 6*x+1 by omega]; exact h.2)⟩,
    ⟨h.2, Or.inl (by rw [show 6*x+1-2 = 6*x-1 by omega]; exact h.1)⟩⟩

private theorem tripleD {x y z n : ℕ} (hx : CenterD x) (hy : CenterD y) (hz : CenterD z)
    (lo : 6*(x+y+z) ≤ n+3) (hi : n ≤ 6*(x+y+z)+3) (ho : n%2=1) :
    ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  have build (a b c : ℕ) (ha : IsTwinPrime a) (hb : IsTwinPrime b) (hc : IsTwinPrime c)
      (e : a+b+c = n) : ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
    refine ⟨[a,b,c], by simp, ?_, ?_⟩
    · simp [ha,hb,hc]
    · simpa [add_assoc] using e
  obtain ⟨a,A⟩ := endsD hx
  obtain ⟨b,B⟩ := endsD hy
  obtain ⟨c,C⟩ := endsD hz
  have ha := hx.1.two_le
  have hb := hy.1.two_le
  have hc := hz.1.two_le
  by_cases h : n+3 = 6*(x+y+z)
  · exact build _ _ _ a b c (by omega)
  by_cases h' : n+1 = 6*(x+y+z)
  · exact build _ _ _ A b c (by omega)
  by_cases h'' : n = 6*(x+y+z)+1
  · exact build _ _ _ A B c (by omega)
  exact build _ _ _ A B C (by omega)

theorem OMA.solution : OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n x y z hn h hx hy hz
  by_cases hp : n%2 = 1
  · obtain ⟨l,hl,ht,he⟩ := tripleD (n := n) hx hy hz (by omega) (by omega) hp
    exact ⟨l,by omega,ht,he⟩
  obtain ⟨l,hl,ht,he⟩ := tripleD (n := n-3) hx hy hz (by omega) (by omega) (by omega)
  refine ⟨3::l, by rw [List.length_cons]; omega, ?_, by rw [List.sum_cons]; omega⟩
  intro p hmem
  rcases List.mem_cons.mp hmem with rfl|hmem
  · exact ⟨by decide,Or.inr (by decide)⟩
  · exact ht p hmem
