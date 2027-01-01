import OMAReductions.R_oeis_a291191_R1_H3_R1
import Mathlib
open Finset
namespace PairSums1

lemma halve (a u : ℕ) (hu : u ≤ a) (hp : u%2=a%2) :
    ∃ x y : ℕ, x+y=a ∧ 2*(x^2+y^2)=a^2+u^2 := by
  let x := (a+u)/2
  let y := (a-u)/2
  have hs : x+y=a := by unfold x y; omega
  have hd : x=y+u := by unfold x y; omega
  exact ⟨x,y,hs,by rw [← hs,hd]; ring⟩

lemma realize (n a b r u v : ℕ)
    (hn : 2*n = a^2+b^2+r) (hr : r=u^2+v^2)
    (hu : u ≤ a) (hv : v ≤ b) (h1 : u%2=a%2) (h2 : v%2=b%2) :
    ∃ x y z w : ℕ, n=x^2+y^2+z^2+w^2 ∧ x+y=a ∧ z+w=b := by
  obtain ⟨x,y,hxy,hxy'⟩ := halve a u hu h1
  obtain ⟨z,w,hzw,hzw'⟩ := halve b v hv h2
  exact ⟨x,y,z,w,by omega,hxy,hzw⟩

end PairSums1

theorem OMA.solution : OMA.R_oeis_a291191_R1_H3_R1.H2 := PairSums1.realize

