import OMAReductions.R_oeis_a291191_R1_H3_R1
import Mathlib
open Finset
namespace PairSums0

lemma fits {r a t : ℕ}
    (h : ∀ j ∈ Ioc a r.sqrt, j % 2 = a % 2 → ¬ IsSquare (r-j^2))
    (ht : t % 2 = a % 2) {v : ℕ} (he : r = t^2 + v^2) : t ≤ a := by
  by_contra! hlt
  have hs : t ≤ r.sqrt := Nat.le_sqrt.mpr (by rw [← sq];omega)
  exact h t (mem_Ioc.mpr ⟨hlt,hs⟩) ht ⟨v,by rw [he,Nat.add_sub_cancel_left,sq]⟩

lemma fitPair (a b r : ℕ) (hab : Odd (a+b)) (hr : Odd r)
    (hf : ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r))
    (h : ∀ c ∈ ({a,b} : Finset ℕ), ∀ j ∈ Ioc c r.sqrt, j%2=c%2 → ¬ IsSquare (r-j^2)) :
    ∃ u v : ℕ, r = u^2+v^2 ∧ u ≤ a ∧ v ≤ b ∧ u%2=a%2 ∧ v%2=b%2 := by
  obtain ⟨x,y,hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  have hm (z : ℕ) : z^2 % 2 = z%2 := by
    rw [Nat.pow_mod]
    rcases (show z%2=0 ∨ z%2=1 by omega) with h0|h1
    · rw [h0]
    · rw [h1]
  rw [Nat.odd_iff] at hab hr
  rw [hxy,Nat.add_mod,hm,hm] at hr
  have go (u v : ℕ) (he : r = u^2+v^2) (hu : u%2=a%2) (hv : v%2=b%2) :
      ∃ d e : ℕ, r = d^2+e^2 ∧ d ≤ a ∧ e ≤ b ∧ d%2=a%2 ∧ e%2=b%2 :=
    ⟨u,v,he,fits (h a (by simp)) hu he,
      fits (h b (by simp)) hv (by rwa [add_comm]),hu,hv⟩
  by_cases hx : x%2 = a%2
  · exact go x y hxy hx (by omega)
  · exact go y x (by rw [add_comm,hxy]) (by omega) (by omega)

end PairSums0

theorem OMA.solution : OMA.R_oeis_a291191_R1_H3_R1.H1 := PairSums0.fitPair

