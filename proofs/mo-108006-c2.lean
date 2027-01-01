import OMAStatements.S_mo_108006_c2
import Mathlib.NumberTheory.Bertrand

open OMA.S_mo_108006_c2

theorem OMA.solution : type_of% @OMA.S_mo_108006_c2.main := by
  intro n hn
  classical
  have hw (p : ℕ) (hp : p.Prime) (hnp : n < p) : Works n p := by
    intro m _
    refine ⟨p, hp, hnp, ?_⟩
    by_cases hz : m % p = 0
    · have hd₀ : p ∣ m + 0 := by simpa using Nat.dvd_of_mod_eq_zero hz
      exact hd₀.trans (Finset.dvd_prod_of_mem (fun j : ℕ => m + j)
        (Finset.mem_range.mpr hp.pos : 0 ∈ Finset.range p))
    · let j := p - m % p
      have hj : j < p := by dsimp [j]; omega
      have hrem := Nat.mod_add_div m p
      have hlt := Nat.mod_lt m hp.pos
      have he : m + j = p * (m / p + 1) := by
        dsimp [j]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdj : p ∣ m + j := he.symm ▸ dvd_mul_right p (m / p + 1)
      exact hdj.trans
        (Finset.dvd_prod_of_mem (fun i : ℕ => m + i) (Finset.mem_range.mpr hj))
  obtain ⟨p, hp, hnp, hp₂⟩ : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
    exact Nat.exists_prime_lt_and_le_two_mul n (Nat.ne_of_gt hn)
  have hex : ∃ l, Works n l := ⟨p, hw p hp hnp⟩
  let k := Nat.find hex
  have hk : Works n k := Nat.find_spec hex
  have hmin (l : ℕ) (hl : Works n l) : k ≤ l := Nat.find_min' hex hl
  have hrun (m r : ℕ) (hm : n < m) (hb : m + r ≤ 2 * n + 1)
      (hc : ∀ j < r, ¬ (m + j).Prime) : r < k := by
    by_contra! hkr
    obtain ⟨q, hq, hnq, hd⟩ := hk m hm
    obtain ⟨j, hj, hjd⟩ := (hq.prime.dvd_finsetProd_iff (fun j => m + j)).mp hd
    have hjk := Finset.mem_range.mp hj
    obtain ⟨a, ha⟩ := hjd
    have ha₁ : a = 1 := by
      rcases a with _ | _ | a
      · simp at ha
        omega
      · rfl
      · exfalso
        have hqa : 2 * q ≤ q * (a + 1 + 1) := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left q (show 2 ≤ a + 1 + 1 by omega)
        omega
    apply hc j (by omega)
    simpa [ha, ha₁] using hq
  refine ⟨k, ⟨hk, fun l hl => hmin l hl⟩, (hmin p (hw p hp hnp)).trans hp₂,
    fun q hq hnq => hmin q (hw q hq hnq), hrun, ?_⟩
  intro t ht
  by_cases ht₀ : t = 0
  · omega
  let f := t.factorial
  let b := f * (n / f + 1)
  have hf : 0 < f := Nat.factorial_pos t
  have hrem := Nat.mod_add_div n f
  have hlt := Nat.mod_lt n hf
  have hb₀ : n < b := by
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hb₁ : b ≤ n + f := by
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hh : t - 1 < k := by
    apply hrun (b + 2) (t - 1) (by omega) (by change f + t ≤ n at ht; omega)
    intro j hj hjp
    have hdt : j + 2 ≤ t := by omega
    have hdf : j + 2 ∣ f := Nat.dvd_factorial (by omega) hdt
    have hdb : j + 2 ∣ b := hdf.trans (dvd_mul_right f (n / f + 1))
    have hd : j + 2 ∣ b + 2 + j := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        dvd_add hdb (dvd_refl (j + 2))
    rcases (Nat.dvd_prime hjp).mp hd with h | h <;> omega
  omega
