import OMAStatements.S_mo_349248_c2
import Mathlib

/-
Idea. If p does not divide d, the p t terms run t times through all residues mod p and, as p - 1 divides m, the sum is
-t mod p, while an m-th power is 0 or 1 mod p. If p divides d but not n, the sum is p t n^m mod p^2, so p divides it
exactly once. If p divides both, divide everything by p and descend.
-/

namespace P349248

private lemma pow01 {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hd : (p - 1) ∣ m) (x : ZMod p) :
    x ^ m = 1 - if x = 0 then 1 else 0 := by
  obtain ⟨k, rfl⟩ := hd
  split_ifs with h
  · subst h; rw [zero_pow (by omega)]; ring
  · rw [pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow]; ring

private lemma sumrange {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ q ∈ Finset.range p, f (q : ZMod p) = ∑ x : ZMod p, f x := by
  refine Finset.sum_bij (fun q _ => (q : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro x _
    exact ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private lemma sumt {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) (t : ℕ) :
    ∑ q ∈ Finset.range (p * t), f (q : ZMod p) = t * ∑ x : ZMod p, f x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ x, f ((p * t + x : ℕ) : ZMod p) = f (x : ZMod p) := by intro x; simp
    simp only [this]
    rw [sumrange]; push_cast; ring

private lemma caseA {p m t n d a : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hd : (p - 1) ∣ m)
    (h1 : ¬ p ∣ t) (h2 : ¬ p ∣ t + 1) (hpd : ¬ p ∣ d)
    (h : ∑ q ∈ Finset.range (p * t), (n + q * d) ^ m = a ^ m) : False := by
  have hd0 : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have e := congrArg (Nat.cast : ℕ → ZMod p) h
  push_cast at e
  rw [sumt (fun x : ZMod p => ((n : ZMod p) + x * (d : ZMod p)) ^ m) t] at e
  have e2 : ∑ x : ZMod p, ((n : ZMod p) + x * d) ^ m = -1 := by
    have : ∀ x : ZMod p, ((n : ZMod p) + x * d) ^ m = 1 - if x = -n / d then 1 else 0 := by
      intro x
      rw [pow01 hm hd]
      congr 2
      rw [eq_iff_iff, eq_div_iff hd0]
      constructor <;> intro h <;> linear_combination h
    simp only [this, Finset.sum_sub_distrib]
    simp
  rw [e2, pow01 hm hd] at e
  split_ifs at e
  · apply h1; rw [← ZMod.natCast_eq_zero_iff]; linear_combination -e
  · apply h2; rw [← ZMod.natCast_eq_zero_iff]; push_cast; linear_combination -e

private lemma caseB {p m t n e a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (h1 : ¬ p ∣ t) (hn : ¬ p ∣ n)
    (h : ∑ q ∈ Finset.range (p * t), (n + q * (p * e)) ^ m = a ^ m) : False := by
  have hex : ∀ q : ℕ, ∃ z : ℕ, (n + q * (p * e)) ^ m
      = n ^ m + m * n ^ (m - 1) * (q * (p * e)) + z * (q * (p * e)) ^ 2 := fun q =>
    ⟨_, (Polynomial.powAddExpansion n (q * (p * e)) m).2⟩
  choose z hz using hex
  have hs : p ∣ ∑ q ∈ Finset.range (p * t), q := by
    have := Finset.sum_range_id_mul_two (p * t)
    have h3 : p ∣ (∑ q ∈ Finset.range (p * t), q) * 2 := by
      rw [this, mul_assoc]; exact dvd_mul_right _ _
    rcases hp.dvd_mul.1 h3 with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
  obtain ⟨s, hs⟩ := hs
  have key : ∑ q ∈ Finset.range (p * t), (n + q * (p * e)) ^ m
      = p * (t * n ^ m) + p ^ 2 * (m * n ^ (m - 1) * e * s
        + ∑ q ∈ Finset.range (p * t), z q * (q * e) ^ 2) := by
    simp only [hz, Finset.sum_add_distrib]
    have e1 : ∑ q ∈ Finset.range (p * t), m * n ^ (m - 1) * (q * (p * e))
        = m * n ^ (m - 1) * (p * e) * ∑ q ∈ Finset.range (p * t), q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ q ∈ Finset.range (p * t), z q * (q * (p * e)) ^ 2
        = p ^ 2 * ∑ q ∈ Finset.range (p * t), z q * (q * e) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2, hs, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  rw [h] at key
  have ha : p ∣ a := by
    apply hp.dvd_of_dvd_pow (n := m)
    rw [key, pow_two, mul_assoc, ← mul_add]; exact dvd_mul_right _ _
  have ha2 : p ^ 2 ∣ a ^ m := (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow a hm)
  rw [key, Nat.dvd_add_left (dvd_mul_right _ _), pow_two, Nat.mul_dvd_mul_iff_left hp.pos] at ha2
  rcases hp.dvd_mul.1 ha2 with h | h
  · exact h1 h
  · exact hn (hp.dvd_of_dvd_pow h)

private lemma gen {p m t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m) (hd : (p - 1) ∣ m)
    (h1 : ¬ p ∣ t) (h2 : ¬ p ∣ t + 1) : ∀ n d a : ℕ, 1 ≤ n →
      ∑ q ∈ Finset.range (p * t), (n + q * d) ^ m ≠ a ^ m := by
  haveI := Fact.mk hp
  have hm2 : 2 ≤ m := by
    have := Nat.le_of_dvd hm hd
    have := hp.two_le
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d a hn h
  by_cases hpd : p ∣ d
  · obtain ⟨e, rfl⟩ := hpd
    by_cases hpn : p ∣ n
    · obtain ⟨k, rfl⟩ := hpn
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have e1 : ∑ q ∈ Finset.range (p * t), (p * k + q * (p * e)) ^ m
          = p ^ m * ∑ q ∈ Finset.range (p * t), (k + q * e) ^ m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [← mul_pow]; ring
      rw [e1] at h
      have ha : p ∣ a := (Nat.pow_dvd_pow_iff (by omega)).1 (h ▸ dvd_mul_right _ _)
      obtain ⟨b, rfl⟩ := ha
      rw [mul_pow] at h
      have hlt : k < p * k := by have := hp.two_le; nlinarith
      exact ih k hlt e b hk (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) h)
    · exact caseB hp hp2 hm2 h1 hpn h
  · exact caseA hm hd h1 h2 hpd h

end P349248

theorem OMA.solution : type_of% @OMA.S_mo_349248_c2.main := by
  refine ⟨?_, ?_⟩
  · intro p m t u hp hp2 hm hd h1 h2 hu n d a hn _ _
    rw [hu]; exact P349248.gen hp hp2 hm hd h1 h2 n d a hn
  · intro m u hm he hu n d a hn _ _
    obtain ⟨t, ht⟩ : ∃ t, u + 1 = 3 * t := ⟨(u + 1) / 3, by omega⟩
    rw [ht]
    exact P349248.gen Nat.prime_three (by norm_num) (by omega) he.two_dvd (by omega) (by omega) n d a hn
