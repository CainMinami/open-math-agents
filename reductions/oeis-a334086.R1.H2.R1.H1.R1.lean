import OMAReductions.R_oeis_a334086_R1_H2_R1
import Mathlib

/-!
Fourth-power descent and a square-root cutoff for the obstruction test.
A least even exception above the threshold would have to descend to an
exception below it under every available fourth-power division of 4n+1.
Moreover, the bad primes in a shifted value occur in even numbers, so a
single prime above its square root cannot obstruct representation.
-/

namespace OMA.R_oeis_a334086_R1_H2_R1_H1_R1

open OMA.S_oeis_a334086 (Rep)
open OMA.R_oeis_a334086_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ n m d : ℕ, Odd d → 4*n+1 = d^4*(4*m+1) → Rep m → Rep n

def H2 : Prop :=
  ∀ m : ℕ, m%4 = 1 →
    Even (m.primeFactors.filter (fun p => p%4=3 ∧ ¬ Even (m.factorization p))).card

def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ m) →
    Even s.card → (∀ p ∈ s, m < p^2) → s = ∅

def H4 : Prop :=
  ∀ n : ℕ, 4592329 < n → n%2=0 →
    (∀ d : ℕ, 1 < d → d^4 ∣ 4*n+1 →
      ∃ m : ℕ, m ≤ 4592329 ∧ n%4=m%4 ∧ 4*n+1 = d^4*(4*m+1) ∧ ¬ Rep m) →
    (∀ x : ℕ, x ≤ 38 →
      let m := 4*(n-2*x^4)+1
      ∃ p ∈ m.primeFactors, p^2 ≤ m ∧ p%4=3 ∧ ¬ Even (m.factorization p)) →
    ∃ x : ℕ, 38 < x ∧ 2*x^4 ≤ n ∧
      let m := 4*(n-2*x^4)+1
      ∀ p ∈ m.primeFactors, p^2 ≤ m → p%4=3 → Even (m.factorization p)

theorem descendD (n d : ℕ) (hd : 1 < d) (h : d^4 ∣ 4*n+1) :
    ∃ m : ℕ, m < n ∧ Odd d ∧ n%4=m%4 ∧ 4*n+1 = d^4*(4*m+1) := by
  have ho : Odd d := (show Odd (4*n+1) from ⟨2*n,by ring⟩).of_dvd_nat
    ((dvd_pow_self d (by decide : 4 ≠ 0)).trans h)
  have hmod : d^4%16 = 1 := by
    rw [Nat.pow_mod]
    have he := Nat.odd_iff.mp ho
    have hl : d%16 < 16 := Nat.mod_lt _ (by decide)
    have hs : d%16%2=1 := by omega
    generalize d%16 = a at hl hs ⊢
    interval_cases a <;> omega
  obtain ⟨r,hr⟩ := h
  have hrm : (4*n+1)%16 = r%16 := by
    rw [hr,Nat.mul_mod,hmod,one_mul,Nat.mod_mod]
  have hgt : 1 < d^4 := one_lt_pow₀ hd (by decide)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hr; omega)
  have hrlt : r < d^4*r := by simpa using Nat.mul_lt_mul_of_pos_right hgt hr0
  refine ⟨r/4,by omega,ho,by omega,?_⟩
  exact hr.trans (congrArg (fun k => d^4*k) (show r = 4*(r/4)+1 by omega))

theorem smallObstructionD (h2 : H2) (h3 : H3)
    (n x : ℕ) (hx : 2*x^4 ≤ n) (hr : ¬ Rep n) :
    let m := 4*(n-2*x^4)+1
    ∃ p ∈ m.primeFactors, p^2 ≤ m ∧ p%4=3 ∧ ¬ Even (m.factorization p) := by
  let m := 4*(n-2*x^4)+1
  let s := (m.primeFactors.filter (fun p => p%4=3 ∧ ¬ Even (m.factorization p)))
  by_contra ht
  have hs : ∀ p ∈ s, p.Prime ∧ p ∣ m := by
    intro p hp
    have h := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact ⟨h.1,h.2.1⟩
  have hu : ∀ p ∈ s, m < p^2 := by
    intro p hp
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hp
    exact lt_of_not_ge (fun h => ht ⟨p,hm,h,ha,hb⟩)
  have hz := h3 m (by unfold m; omega) s hs (h2 m (by unfold m; omega)) hu
  apply hr
  refine rep_of_shift n x hx ?_
  intro p hp hmod
  rw [← Nat.factorization_def _ (Nat.mem_primeFactors.mp hp).1]
  by_contra hb
  have hmem : p ∈ s := mem_filter.mpr ⟨hp,hmod,hb⟩
  rw [hz] at hmem
  exact notMem_empty _ hmem

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a334086_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 n hn _ he
  by_contra hr
  have hex : ∃ t : ℕ, 4592329 < t ∧ t%2=0 ∧ ¬ Rep t := ⟨n,hn,he,hr⟩
  let t := Nat.find hex
  have ht : 4592329 < t ∧ t%2=0 ∧ ¬ Rep t := Nat.find_spec hex
  have hd : ∀ d : ℕ, 1 < d → d^4 ∣ 4*t+1 →
      ∃ m : ℕ, m ≤ 4592329 ∧ t%4=m%4 ∧ 4*t+1 = d^4*(4*m+1) ∧ ¬ Rep m := by
    intro d hd h
    obtain ⟨m,hmt,ho,h4m,hm⟩ := descendD t d hd h
    have hnr : ¬ Rep m := fun h => ht.2.2 (h1 t m d ho hm h)
    refine ⟨m,?_,h4m,hm,hnr⟩
    by_contra! hgt
    exact Nat.find_min hex hmt ⟨hgt,by omega,hnr⟩
  obtain ⟨x,_,hx,hgood⟩ := h4 t ht.1 ht.2.1 hd (fun x h =>
    smallObstructionD h2 h3 t x (by
      have := Nat.pow_le_pow_left h 4
      omega) ht.2.2)
  obtain ⟨p,hp,hps,hmod,hbad⟩ := smallObstructionD h2 h3 t x hx ht.2.2
  exact hbad (hgood p hp hps hmod)

end OMA.R_oeis_a334086_R1_H2_R1_H1_R1
