import OMAStatements.S_oeis_a147799_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

open OMA.S_oeis_a147799_c2

private theorem dvd_scan {p z : Nat} (hp : p.Prime) (k : Nat) :
    p ∣ scan z k ↔ p ≤ k ∧ p ∣ z := by
  induction k with
  | zero =>
      simp [scan, hp.not_dvd_one, hp.ne_zero]
  | succ k ih =>
      rw [scan]
      split
      next h =>
        have hprime : p ∣ k + 1 ↔ p = k + 1 :=
          ⟨fun hd => ((Nat.dvd_prime h.1).mp hd).resolve_left hp.ne_one,
            fun he => he.symm ▸ dvd_rfl⟩
        rw [hp.dvd_mul, ih, hprime]
        constructor
        · rintro (he | ⟨hle, hd⟩)
          · subst p
            exact ⟨le_rfl, h.2⟩
          · exact ⟨Nat.le.step hle, hd⟩
        · rintro ⟨hle, hd⟩
          by_cases he : p = k + 1
          · exact Or.inl he
          · exact Or.inr ⟨by omega, hd⟩
      next h =>
        rw [ih]
        constructor
        · rintro ⟨hle, hd⟩
          exact ⟨Nat.le.step hle, hd⟩
        · rintro ⟨hle, hd⟩
          refine ⟨?_, hd⟩
          by_contra hn
          have he : p = k + 1 := by omega
          exact h (he ▸ And.intro hp hd)

private theorem dvd_score {n m p : Nat} (hm : candidate n m) (hp : p.Prime) :
    p ∣ score n m ↔ p ∣ m * (7^n - m) := by
  unfold score
  rw [dvd_scan hp]
  have hz : 0 < m * (7^n - m) := Nat.mul_pos hm.1 (Nat.sub_pos_of_lt hm.2.1)
  exact ⟨And.right, fun hd => ⟨Nat.le_of_dvd hz hd, hd⟩⟩

private theorem seven_mod (n d : Nat) (hd : 1 < d) (h : 7 % d = 1) :
    7^n % d = 1 := by
  induction n with
  | zero => exact Nat.mod_eq_of_lt hd
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, h, one_mul, Nat.mod_eq_of_lt hd]

theorem OMA.solution : type_of% @OMA.S_oeis_a147799_c2.main := by
  classical
  intro n hn
  have h2 := seven_mod n 2 (by decide) (by decide)
  have h3 := seven_mod n 3 (by decide) (by decide)
  have even_score (m : Nat) (hm : candidate n m) : 2 ∣ score n m := by
    have hlt := hm.2.1
    rw [dvd_score hm Nat.prime_two, Nat.prime_two.dvd_mul,
      Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    omega
  refine ⟨?_, fun m hm => ⟨even_score m hm, ?_⟩⟩
  · have hex : ∃ r, attained n r := by
      refine ⟨score n 1, 1, ⟨by decide, ?_, Nat.coprime_one_left 7⟩, rfl⟩
      cases n with
      | zero => omega
      | succ k =>
          rw [pow_succ]
          have hp : 0 < (7 : Nat)^k := by positivity
          omega
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, fun s hs => Nat.find_min' hex hs⟩
    obtain ⟨m, hm, he⟩ := Nat.find_spec hex
    exact he ▸ even_score m hm
  · have hlt := hm.2.1
    rw [dvd_score hm Nat.prime_three, Nat.prime_three.dvd_mul,
      Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    omega
