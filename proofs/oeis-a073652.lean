import OMAStatements.S_oeis_a073652
import Mathlib

open Nat

lemma K (p a : ℕ) (l : List ℕ) (i : ∀ q ∈ l, q.Prime) (h : l.prod = p - 1 := by decide)
    (j : (a : ZMod p) ^ (p - 1) = 1 := by reduce_mod_char)
    (k : ∀ q ∈ l, (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a j λ q hq d ↦ by
    rw [← h, hq.prime.dvd_prod_iff] at d
    obtain ⟨x, m, d⟩ := d
    exact (prime_dvd_prime_iff_eq hq (i x m)).1 d ▸ k x m

abbrev C (x L m : ℕ) := x ^ (L + 2) ≡ x ^ 2 [MOD m]

lemma W {x m L} (h : C x L m) (a) : x ^ (a+2) ≡ x ^ (a % L + 2) [MOD m] :=
  (Function.Periodic.map_mod_nat (f := λ a ↦ x ^ (a+2) % m)
    (λ a ↦ by simpa [← pow_add] using! h.mul_left (x ^ a)) a).symm

lemma G (A B L M a b) {q : ℕ} (hq : q.Prime) (e : 2 ^ (a+2) + A = q ^ (b+2) + B) (l : 0 < L := by simp)
    (h : ∀ r < L, ∃ v < 332, 2 ^ (r + 2) + A ≡ B [MOD v] ∧ C 2 L v ∧ v.Prime ∧
      C 2 L M ∧ C v L M ∧
      ∀ s < L, ¬2 ^ (r + 2) + A ≡ v ^ (s + 2) + B [MOD M] := by decide +kernel) : False := by
  obtain ⟨v, _, c, d, p, f, g, h⟩ := h _ (mod_lt a l)
  have t := ((W d a).add_right A).trans c
  rw [e, ModEq.comm, modEq_iff_dvd' (by simp), Nat.add_sub_cancel] at t
  obtain rfl := prime_eq_prime_of_dvd_pow p hq t
  exact h _ (mod_lt b l) (((W f a).add_right A).symm.trans (e ▸ (W g b).add_right B))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073652.main) := by
  intro h
  let t := 47867742232066880047611079
  obtain ⟨l, u, ⟨⟨c, d⟩, ⟨f, g⟩, _⟩, e⟩ := h t (K _ 3 [2, 3, 7, 7, 29, 62311, 90101681149415123] (by
    simp [K 90101681149415123 2 [2, 11, 17, 214499, 1123145497] (by simp [K 1123145497 7 [2, 2, 2, 3, 3, 11, 283, 5011] (by norm_num)]; norm_num)]; norm_num))
  rcases (isPrimePow_nat_iff _).1 c, (isPrimePow_nat_iff _).1 f with
    ⟨⟨p, _|_|a, i, _, rfl⟩, ⟨q, _|_|b, j, _, rfl⟩⟩ <;> simp_all [add_assoc]
  obtain rfl | m := i.eq_two_or_odd'
  · exact G t 0 48 340 a b j (by omega)
  obtain rfl | n := j.eq_two_or_odd'
  · exact G 0 t 180 793 b a i (by omega)
  exact (by decide : ¬ Even t) (e ▸ Nat.Odd.sub_odd n.pow m.pow)
