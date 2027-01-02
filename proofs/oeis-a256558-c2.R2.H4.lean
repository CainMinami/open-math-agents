import OMAReductions.R_oeis_a256558_c2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a256558_c2_R2.H4 := by
  intro n
  let M := 4*n+3
  let F := fun x : ℕ => (x+1)*(x+2)
  let P := (range (n.sqrt+1)).filter Nat.Prime
  let A := (range M).filter fun x => F x+8 ≤ M
  let B := fun (x q : ℕ) => F x+4*q^2 ≤ M ∧ (F x/4)%q = n%q
  change (∃ x ∈ A, ∀ q ∈ P, ¬ B x q) ↔ _
  constructor
  · rintro ⟨x,hx,free⟩
    have bound : F x+8 ≤ 4*n+3 := (mem_filter.mp hx).2
    let p := n - F x/4
    have hp : 2 ≤ p := by dsimp [p];omega
    have eq : n = p + F x/4 := by dsimp [p];omega
    refine ⟨p,x+1,?_,by omega,eq⟩
    by_contra nc
    let q := p.minFac
    have sq : q^2 ≤ p := Nat.minFac_sq_le_self (by omega) nc
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have hq : q ∈ P := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_)),qp⟩
      rw [← pow_two]
      omega
    apply free q hq
    constructor
    · change F x+4*q^2 ≤ 4*n+3
      omega
    · have zero : p%q = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _)
      rw [eq,Nat.add_mod p,zero,Nat.zero_add,Nat.mod_mod]
  · rintro ⟨p,k,hp,hk,eq⟩
    let x := k-1
    have e : n = p + F x/4 := by
      have e1 : x+1=k := by omega
      have e2 : x+2=k+1 := by omega
      simpa only [F,e1,e2] using eq
    have hp2 := hp.two_le
    refine ⟨x,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,?_⟩
    · have le : x ≤ F x := by dsimp [F]; nlinarith
      dsimp [M]
      omega
    · dsimp [M]
      omega
    · intro q hq bad
      have qp : q.Prime := (mem_filter.mp hq).2
      obtain ⟨cut,test⟩ := bad
      change F x+4*q^2 ≤ 4*n+3 at cut
      have dv : q ∣ p := by
        have h := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq test.symm)
        rwa [e,Nat.add_sub_cancel] at h
      have sq : q^2 ≤ p := by omega
      rcases hp.eq_one_or_self_of_dvd q dv with h | h
      · exact qp.ne_one h
      · subst q
        nlinarith
