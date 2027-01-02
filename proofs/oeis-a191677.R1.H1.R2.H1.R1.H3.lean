import OMAReductions.R_oeis_a191677_R1_H1_R2_H1_R1
import Mathlib

open Finset

private theorem oddPairD {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    (x*y+1)%4 = (x+y)%4 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [show (2*a+1)*(2*b+1)+1 = (2*a+1)+(2*b+1)+4*(a*b) by ring]
  omega

private theorem sumProdD (n : ℕ) (ho : Odd n) (s : Finset ℕ) (hs : ∀ p ∈ s, p ∣ n) :
    Odd (∏ p ∈ s, p) ∧ ((∑ p ∈ s, n/p) + ∏ p ∈ s, p)%4 = (s.card*n+1)%4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hd := hs p (by simp)
    have he := Nat.mul_div_cancel' hd
    obtain ⟨hp,hq⟩ := Nat.odd_mul.mp (show Odd (p*(n/p)) by rw [he]; exact ho)
    obtain ⟨ht,hi⟩ := ih (fun r hr => hs r (by simp [hr]))
    rw [sum_insert hn,prod_insert hn,card_insert_of_notMem hn,Nat.add_mul,one_mul]
    have hx := oddPairD hp hq
    rw [he] at hx
    have hy := oddPairD hp ht
    exact ⟨hp.mul ht,by omega⟩

private theorem modFourD (n j : ℕ) (ho : Odd n) (hsq : Squarefree n) (hn : n%4=1)
    (he : (∑ p ∈ n.primeFactors, n / p) = n*(2*j)+1) :
    n.primeFactors.card % 4 = (2*j+1)%4 := by
  have h := (sumProdD n ho n.primeFactors (fun _ hp => Nat.dvd_of_mem_primeFactors hp)).2
  rw [he, Nat.prod_primeFactors_of_squarefree hsq] at h
  have ha : n*(2*j)%4 = (2*j)%4 := by rw [Nat.mul_mod n,hn,one_mul,Nat.mod_mod]
  have hb : n.primeFactors.card*n%4 = n.primeFactors.card%4 := by
    rw [Nat.mul_mod _ n,hn,mul_one,Nat.mod_mod]
  omega

theorem OMA.solution : OMA.R_oeis_a191677_R1_H1_R2_H1_R1.H3 := modFourD
