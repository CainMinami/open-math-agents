import OMAStatements.S_oeis_a069517

section

open ArithmeticFunction OMA.S_oeis_a069517 Function

namespace OMA.S_oeis_a069517

-- The machine started on 2^v * m (m odd) walks left over v zero cells, turns at the first
-- one-cell, then runs a binary counter on the v cells below it until the head leaves on the right.

-- `N` steps lead from `c` to `d`, and the head stays at or left of cell `l` before step `N`.
def R (l : ℤ) (N : ℕ) (c d : Cfg) : Prop := step^[N] c = d ∧ ∀ s < N, l ≤ (step^[s] c).pos

theorem R.trans {l N M c d e} (h : R l N c d) (h' : R l M d e) : R l (N + M) c e := by
  rw [add_comm]
  refine ⟨by rw [iterate_add_apply, h.1, h'.1], fun s hs => ?_⟩
  rcases lt_or_ge s N with h1 | h1
  · exact h.2 s h1
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [iterate_add_apply, h.1]
    exact h'.2 r (by omega)

theorem one {l p : ℤ} {q tp d} (h : l ≤ p) (e : step ⟨q, p, tp⟩ = d) : R l 1 ⟨q, p, tp⟩ d :=
  ⟨e, fun s hs => by simpa [Nat.lt_one_iff.1 hs]⟩

theorem walk (l p : ℤ) (tp : ℤ → Bool) (hl : l ≤ p) : ∀ k : ℕ,
    (∀ j, p ≤ j → j < p + k → tp j = false) → R l k ⟨0, p, tp⟩ ⟨0, p + k, tp⟩
  | 0, _ => by simp [R]
  | k + 1, h => (walk l p tp hl k fun j a b => h j a (by omega)).trans
      (one (by omega) (by simp [step, h (p + k) (by omega) (by omega), add_assoc]))

-- The counter on the `k` cells `p, p - 1, …` below a one-cell, which takes `2 ^ (k + 2) - k - 4` steps.
theorem block (l p : ℤ) (k : ℕ) : ∀ tp : ℤ → Bool, l + k ≤ p + 1 →
    (∀ j, p - k < j → j ≤ p → tp j = false) → tp (p + 1) = true →
    ∃ N : ℕ, (N : ℤ) + k + 4 = 2 ^ (k + 2) ∧ R l N ⟨1, p, tp⟩ ⟨1, p - k, tp⟩ := by
  induction k with
  | zero => exact fun tp _ _ _ => ⟨0, by norm_num, by simp [R]⟩
  | succ k ih =>
    intro tp hl hz hw
    have hb : tp (p - k) = false := hz _ (by omega) (by omega)
    obtain ⟨n, e, g⟩ := ih tp (by omega) (by grind) hw
    obtain ⟨m, f, g'⟩ := ih (update tp (p - k) true) (by omega) (by grind) (by grind)
    have hw' : update tp (p - k) true (p + 1) = true := by grind
    refine ⟨_, ?_, ((((g.trans (one (by omega) (by simp [step, hb]))).trans
      (walk l (p - k + 1) (update tp (p - k) true) (by omega) k (by grind))).trans
      (one (by omega) (by simp [step, hw', sub_add_eq_add_sub]))).trans g').trans
      (one (by omega) (by simp [step, hb, sub_sub]))⟩
    push_cast
    linear_combination e + f

end OMA.S_oeis_a069517

theorem OMA.solution : type_of% @OMA.S_oeis_a069517.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  let tp := (init (2 ^ v * m)).tape
  have hz : ∀ j : ℤ, 0 ≤ j → j < v → tp j = false := fun j h _ => by
    simp [tp, init, Nat.testBit_two_pow_mul, h, show ¬v ≤ j.toNat by omega]
  have hw : tp v = true := by simp [tp, init, Nat.testBit_two_pow_mul, Nat.odd_iff.1 hm]
  obtain ⟨N, e, g⟩ := block 0 (v - 1) v tp (by omega) (fun j _ _ => hz _ (by omega) (by omega))
    (by simpa)
  have G := ((walk 0 0 tp le_rfl v fun j a _ => hz j a (by omega)).trans
    (one (by omega) (by simp [step, hw]))).trans g
  refine ⟨_, ⟨(congrArg Cfg.pos G.1).trans_lt (by simp), G.2⟩, ?_⟩
  have key : ∀ d ∈ (2 ^ v * m).divisors, a d ^ 2 * d.totient =
      4 * (if d ∣ 2 ^ v then (d.totient : ℤ) else 0) - if d = 1 then 3 else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have e1 : d.gcd m = 1 ↔ d ∣ 2 ^ v := ⟨fun h => Nat.Coprime.dvd_of_dvd_mul_right h hd.1,
      fun h => ((Nat.coprime_two_left.2 hm).pow_left v).coprime_dvd_left h⟩
    have hodd : d.divisors.filter Odd = (d.gcd m).divisors := by
      ext x
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨h, o⟩ => ⟨⟨h.1, ((Nat.coprime_two_right.2 o).pow_right v).dvd_of_dvd_mul_left
          (h.1.trans hd.1)⟩, Nat.gcd_ne_zero_right hm.pos.ne'⟩,
        fun ⟨h, _⟩ => ⟨⟨h.1, ne_zero_of_dvd_ne_zero hd.2 hd.1⟩, hm.of_dvd_nat h.2⟩⟩
    have hx : ∀ x : ℕ, (-1) ^ (x + 1) * moebius x =
        (if Odd x then 2 * moebius x else 0) - moebius x := fun x => by
      simp only [neg_one_pow_eq_ite, Nat.even_add_one, Nat.not_even_iff_odd]
      split <;> ring
    have ha : a d = 2 * (if d ∣ 2 ^ v then 1 else 0) - if d = 1 then 1 else 0 := by
      simp only [a, hx, Finset.sum_sub_distrib, ← Finset.sum_filter, hodd, ← Finset.mul_sum,
        ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply, e1]
    rw [ha]
    by_cases h : d = 1 <;> norm_num [h]
  simp [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.sum_filter,
    Nat.divisors_filter_dvd_of_dvd hn0 ⟨m, rfl⟩, ← Nat.cast_sum, Nat.sum_totient, hn0]
  linear_combination e

end
