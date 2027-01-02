import OMAStatements.S_mo_270052
import Mathlib

namespace OMA.P_mo_270052

open Finset Nat

def G (q y : ℕ) : ℕ := ∑ z ∈ range y, z / q

lemma G_small (q y : ℕ) (h : y ≤ q) : G q y = 0 :=
  sum_eq_zero fun _ hz => Nat.div_eq_of_lt <| (mem_range.1 hz).trans_le h

lemma G_add (q y : ℕ) (hq : 0 < q) : G q (q + y) = G q y + y := by
  rw [G, sum_range_add, ← G, G_small q q le_rfl]
  simp [G, Nat.add_div_left _ hq, sum_add_distrib]

lemma G3 (q y : ℕ) (hq : 0 < q) (hy : y ≤ 3 * q) : G q y = (y - q) + (y - 2 * q) := by
  have h : ∀ y, G q y = G q (y - q) + (y - q) := fun y => by
    rcases le_total y q with h | h
    · rw [G_small q y h, Nat.sub_eq_zero_of_le h]; rfl
    conv_lhs => rw [← Nat.add_sub_cancel' h]
    exact G_add q _ hq
  rw [h, h (y - q), G_small q (y - q - q) (by omega)]
  omega

def E (q a b c : ℕ) : ℤ :=
  (G q (b + c + a) : ℤ) + G q a + G q b + G q c - G q (b + a) - G q (c + a) - G q (b + c)

lemma E_main (q P a b c : ℕ) (hq : 0 < q) (hm : b + c ≤ P) :
    0 ≤ E q a b c ∧ (q ∣ P ∨ P ∣ q → P ∣ a ∨ P ∣ b + c + a → E q a b c = 0) := by
  have h : ∀ x y z, E q (x % q) y z = E q x y z := fun x y z =>
    Function.Periodic.map_mod_nat (f := (E q · y z)) (fun x => by
      simp only [E, add_comm x q, add_left_comm _ q, G_add q _ hq]
      push_cast; ring) x
  have r : ∀ x y z, E q x y z = E q y z x := fun x y z => by unfold E; ring_nf
  have m : ∀ x, x % q < q := fun x => Nat.mod_lt x hq
  have := m a
  have := m b
  have := m c
  rw [← h a, r, ← h b, r, ← h c, r]
  unfold E
  simp (disch := omega) only [G3 q _ hq]
  refine ⟨by omega, fun hd hP => ?_⟩
  obtain h | h | ⟨_|_|_|u, h⟩ :
      a % q = 0 ∨ b % q + c % q + a % q ≤ q ∨ q ∣ b % q + c % q + a % q := by
    rcases hd with hd | hd
    · rcases hP with hP | hP
      · exact .inl (Nat.mod_eq_zero_of_dvd (hd.trans hP))
      refine .inr (.inr ?_)
      simpa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] using Nat.mod_eq_zero_of_dvd (hd.trans hP)
    refine .inr (.inl ?_)
    have := Nat.mod_le b q
    have := Nat.mod_le c q
    rcases hP with hP | hP
    · have := Nat.le_of_lt_add_of_dvd (show a % q + P < q + P by omega)
        (dvd_add ((Nat.dvd_mod_iff hd).2 hP) dvd_rfl) hd
      omega
    have : b + c + a % q ≤ q := Nat.le_of_lt_add_of_dvd (show _ < q + P by omega)
      (((((mod_modEq a q).of_dvd hd).add_left _).dvd_iff dvd_rfl).2 hP) hd
    omega
  all_goals (try ring_nf at h); omega

lemma key (a b c : ℕ) : ∃ N D : ℕ, N ≠ 0 ∧ D ≠ 0 ∧
    OMA.S_mo_270052.gamma c (c + b) (c + a) = N / D ∧
    ∀ p : ℕ, p.Prime → (D.factorization p : ℤ) + ∑ i ∈ Ico 1 (b + c + a), E (p ^ i) a b c
      = N.factorization p := by
  refine ⟨∏ j ∈ range a, (b + c + j)! * j !, ∏ j ∈ range a, (b + j)! * (c + j)!,
    by positivity, by positivity, ?_, fun p hp => ?_⟩
  · simp only [OMA.S_mo_270052.gamma, Nat.add_sub_cancel_left, Nat.cast_prod, Nat.cast_mul,
      ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [add_comm c b, add_assoc b, Nat.cast_add_choose, Nat.cast_add_choose]
    field_simp
  have F : ∀ f g : ℕ → ℕ, (∀ j < a, f j < b + c + a ∧ g j < b + c + a) →
      (∏ j ∈ range a, (f j)! * (g j)!).factorization p
        = ∑ i ∈ Ico 1 (b + c + a), ∑ j ∈ range a, (f j / p ^ i + g j / p ^ i) := fun f g h => by
    have L : ∀ n < b + c + a, (n)!.factorization p = ∑ i ∈ Ico 1 (b + c + a), n / p ^ i :=
      fun n hn => factorization_factorial hp ((Nat.log_le_self p n).trans_lt hn)
    rw [factorization_prod_apply fun _ _ => by positivity, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have := h j (mem_range.1 hj)
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, L _ this.1,
      L _ this.2, sum_add_distrib]
  rw [F (b + ·) (c + ·) (fun j _ => by omega), F (b + c + ·) (·) (fun j _ => by omega)]
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [E, G, sum_range_add, sum_add_distrib]
  push_cast; ring

theorem solve : ∀ k m n : ℕ, 1 ≤ m → 1 ≤ n → k ≤ min m n →
      (n ≡ k [MOD 2 ^ Nat.clog 2 m] ∨ n + m ≡ k [MOD 2 ^ Nat.clog 2 m]) →
        ∃ z : ℤ, OMA.S_mo_270052.gamma k m n = (z : ℚ) ∧ Odd z := by
  intro k m n _ _ hk hmod
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (hk.trans (min_le_right _ _))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (hk.trans (min_le_left _ _))
  generalize hL : Nat.clog 2 (k + b) = L at hmod
  have hm : b + k ≤ 2 ^ L := by
    rw [← hL, add_comm]; exact Nat.le_pow_clog one_lt_two _
  have h : 2 ^ L ∣ a ∨ 2 ^ L ∣ b + k + a := by
    refine hmod.imp (fun h => ?_) (fun h => ?_) <;>
      convert (Nat.modEq_iff_dvd' (by omega)).1 h.symm using 1 <;> omega
  obtain ⟨N, D, hN, hD, e, H⟩ := key a b k
  obtain ⟨R, rfl⟩ : D ∣ N := (factorization_prime_le_iff_dvd hD hN).1 fun p hp => by
    have := H p hp
    have := sum_nonneg fun i (_ : i ∈ Ico 1 (b + k + a)) =>
      (E_main (p ^ i) _ a b k (pow_pos hp.pos i) le_rfl).1
    omega
  have hR := right_ne_zero_of_mul hN
  refine ⟨R, by rw [e]; push_cast; field_simp, (Int.odd_coe_nat R).2 <| Nat.odd_iff.2 <|
    Nat.two_dvd_ne_zero.1 fun h2 => ?_⟩
  have := H 2 prime_two
  rw [sum_eq_zero fun i _ => (E_main (2 ^ i) _ a b k (by positivity) hm).2
    ((le_total i L).imp (Nat.pow_dvd_pow 2) (Nat.pow_dvd_pow 2)) h,
    Nat.factorization_mul hD hR, Finsupp.add_apply] at this
  have := prime_two.factorization_pos_of_dvd hR h2
  omega

end OMA.P_mo_270052

theorem OMA.solution : type_of% @OMA.S_mo_270052.main := OMA.P_mo_270052.solve
