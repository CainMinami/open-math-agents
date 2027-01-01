import OMAStatements.S_mo_268138_c2
import Mathlib

namespace W12d
open OMA.S_mo_268138_c2 Nat

/-- the step function at `t / L` -/
def G (L : ℕ) (A : List ℕ) (t : ℕ) : ℕ := (A.map fun a => a * t / L).sum

lemma factProd_ne (A : List ℕ) (n : ℕ) : factProd A n ≠ 0 := by
  unfold factProd
  intro h
  obtain ⟨a, _, ha⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
  exact Nat.factorial_ne_zero _ ha

lemma div_step {a L : ℕ} (hL : 0 < L) (ha : a ∣ L) (n q : ℕ) : a * n / q = a * (L * n / q) / L := by
  obtain ⟨m, rfl⟩ := ha
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right hL
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left hL
  rw [Nat.mul_div_mul_left _ _ ha0, Nat.div_div_eq_div_mul, show a * m * n = a * n * m by ring,
    Nat.mul_div_mul_right _ _ hm0]

lemma val {L : ℕ} (hL : 0 < L) {p : ℕ} [Fact p.Prime] {n b : ℕ} (hb : L * n < p ^ b) :
    ∀ A : List ℕ, (∀ a ∈ A, a ∣ L) →
      padicValNat p (factProd A n) = ∑ i ∈ Finset.Ico 1 b, G L A (L * n / p ^ i) := by
  intro A
  induction A with
  | nil => intro _; simp [factProd, G]
  | cons a A ih =>
    intro h
    have haL : a ∣ L := h a (by simp)
    have e1 : factProd (a :: A) n = (a * n)! * factProd A n := by simp [factProd]
    have b0 : b ≠ 0 ∨ L * n = 0 := by
      by_cases hb0 : b = 0
      · right; subst hb0; simpa using hb
      · exact Or.inl hb0
    have hle : a * n ≤ L * n := Nat.mul_le_mul_right n (Nat.le_of_dvd hL haL)
    rw [e1, padicValNat.mul (Nat.factorial_ne_zero _) (factProd_ne A n), ih fun x hx => h x (by simp [hx])]
    have e2 : padicValNat p (a * n)! = ∑ i ∈ Finset.Ico 1 b, a * n / p ^ i := by
      rcases Nat.eq_zero_or_pos (a * n) with h0 | h0
      · simp [h0]
      · exact padicValNat_factorial (Nat.log_lt_of_lt_pow h0.ne' (hle.trans_lt hb))
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_step hL haL n (p ^ i)]
    simp [G]

lemma G_period {L : ℕ} (hL : 0 < L) (A : List ℕ) (t k : ℕ) : G L A (t + L * k) = G L A t + A.sum * k := by
  induction A with
  | nil => simp [G]
  | cons a A ih =>
    have : a * (t + L * k) / L = a * t / L + a * k := by
      rw [show a * (t + L * k) = a * t + L * (a * k) by ring, Nat.add_mul_div_left _ _ hL]
    simp only [G, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, this]; ring

lemma int_iff (A B : List ℕ) (n : ℕ) : (∃ z : ℤ, u A B n = z) ↔ factProd B n ∣ factProd A n := by
  have hB : (factProd B n : ℚ) ≠ 0 := by exact_mod_cast factProd_ne B n
  unfold u
  constructor
  · rintro ⟨z, hz⟩
    rw [div_eq_iff hB] at hz
    have hz : (factProd A n : ℤ) = z * factProd B n := by exact_mod_cast hz
    exact Int.natCast_dvd_natCast.1 ⟨z, by rw [hz]; ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc, div_eq_iff hB]; push_cast; ring

lemma criterion {A B : List ℕ} {L : ℕ} (hL : 0 < L) (hA : ∀ a ∈ A, a ∣ L) (hB : ∀ b ∈ B, b ∣ L)
    (hs : A.sum = B.sum) :
    (∀ n, factProd B n ∣ factProd A n) ↔ ∀ t < L, G L B t ≤ G L A t := by
  constructor
  · intro h t ht
    obtain ⟨p, hpL, hp⟩ := Nat.exists_infinite_primes (L + 1)
    have : Fact p.Prime := ⟨hp⟩
    have hp0 : 0 < p := hp.pos
    set n := (t * p + (L - 1)) / L with hn
    have h1 : L * n ≤ t * p + (L - 1) := Nat.mul_div_le _ _
    have h2 : t * p + (L - 1) < L * n + L := by
      have := Nat.lt_mul_div_succ (t * p + (L - 1)) hL
      rw [Nat.mul_succ] at this; exact this
    have h3 : L * n / p = t := by
      rw [Nat.div_eq_iff hp0]; constructor
      · omega
      · omega
    have h4 : L * n < p ^ 2 := by
      have : (t + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul, one_mul] at this
      rw [pow_two]; omega
    have h5 := (padicValNat_dvd_iff_le (factProd_ne A n)).1
      (pow_padicValNat_dvd.trans (h n) : p ^ padicValNat p (factProd B n) ∣ factProd A n)
    rw [val hL h4 A hA, val hL h4 B hB] at h5
    simpa [h3] using h5
  · intro h n
    have h' : ∀ t, G L B t ≤ G L A t := by
      intro t
      rw [← Nat.mod_add_div t L, G_period hL, G_period hL, hs]
      exact Nat.add_le_add_right (h _ (Nat.mod_lt _ hL)) _
    rw [← Nat.factorization_prime_le_iff_dvd (factProd_ne B n) (factProd_ne A n)]
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      val hL (Nat.lt_pow_self hp.one_lt) A hA, val hL (Nat.lt_pow_self hp.one_lt) B hB]
    exact Finset.sum_le_sum fun i _ => h' _

lemma fact_step (a n : ℕ) :
    (((a * (n + 1))! : ℕ) : ℚ) = (∏ i ∈ Finset.range a, ((a : ℚ) * n + i + 1)) * ((a * n)! : ℕ) := by
  have : ∀ k : ℕ, (((a * n + k)! : ℕ) : ℚ) = (∏ i ∈ Finset.range k, ((a : ℚ) * n + i + 1)) * ((a * n)! : ℕ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← Nat.add_assoc, Nat.factorial_succ]
      push_cast [ih]; ring
  exact this a

lemma prod_step (A : List ℕ) (n : ℕ) : (factProd A (n + 1) : ℚ) = stepPoly A n * factProd A n := by
  induction A with
  | nil => simp [factProd, stepPoly]
  | cons a A ih =>
    simp only [factProd, stepPoly, List.map_cons, List.prod_cons, Nat.cast_mul] at ih ⊢
    rw [ih, fact_step]; ring

lemma factProd_zero (A : List ℕ) : factProd A 0 = 1 := by simp [factProd]

end W12d

open OMA.S_mo_268138_c2 W12d in
theorem OMA.solution : type_of% @OMA.S_mo_268138_c2.main := by
  intro A B L hL hA hB hs
  refine ⟨⟨by simp [u, factProd_zero], fun n => ?_⟩, ?_⟩
  · unfold u
    rw [prod_step, prod_step, mul_div_mul_comm]
  · simp only [int_iff]
    exact criterion hL hA hB hs
