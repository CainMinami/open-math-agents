import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Associate an earlier composite survivor to its least prime divisor. -/

open Finset

theorem locate (x e q : ℕ) (he : 0 < e) (hq : e < q) (hd : q ∣ x+e) :
    e = q - x % q := by
  have hm := Nat.mod_lt x (show 0 < q by omega)
  have hh := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hq] at hh
  have hv := Nat.dvd_of_mod_eq_zero hh
  have hl := Nat.le_of_dvd (show 0 < x % q + e by omega) hv
  have hw := Nat.dvd_sub hv (dvd_refl q)
  by_contra! h
  have := Nat.le_of_dvd (by omega : 0 < x%q+e-q) hw
  omega

theorem cover (n d : ℕ) (hn : 2 ≤ n) (hd : d ≤ n)
    (none : ¬ ∃ e : ℕ, 0 < e ∧ e < d ∧ (n^2+e).Prime) :
    let S := (Ico 1 d).filter fun e => Nat.Coprime (n^2+e) d.factorial
    let V := ((Icc (d+1) n).filter Nat.Prime).image fun q => q - n^2 % q
    S ⊆ V := by
  intro S V e he
  obtain ⟨hi,hc⟩ := mem_filter.mp he
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have hnp : ¬ (n^2+e).Prime := fun hp => none ⟨e,h1,h2,hp⟩
  let q := (n^2+e).minFac
  have hp : q.Prime := Nat.minFac_prime (by nlinarith)
  have hdiv : q ∣ n^2+e := Nat.minFac_dvd _
  have hq : q ≤ n := by
    have hs : q^2 ≤ n^2+e := Nat.minFac_sq_le_self (by nlinarith) hnp
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hlo : d < q := by
    by_contra! h
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hdiv (Nat.dvd_factorial hp.pos h))
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hq⟩,hp⟩,
    (locate _ _ _ h1 (h2.trans hlo) hdiv).symm⟩

theorem OMA.solution : OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n d hn hd none S V e he
  obtain ⟨ne,mem⟩ := mem_erase.mp he
  obtain ⟨hi,hc⟩ := mem_filter.mp mem
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact cover n d hn hd none (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,hc⟩)
