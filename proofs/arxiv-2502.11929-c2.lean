import OMAStatements.S_arxiv_2502_11929_c2
import Mathlib

namespace KB0P2502

open OMA.S_arxiv_2502_11929_c2

/-- The map `x ↦ x² − 1` on `ZMod p`. -/
def g (p : ℕ) : ZMod p → ZMod p := fun x => x ^ 2 - 1

theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl

theorem orbit_succ (n k : ℕ) : orbit n (k + 1) = orbit n k ^ 2 - 1 :=
  Function.iterate_succ_apply' _ _ _

theorem orbit_ge (n : ℕ) (h : 2 ≤ n) : ∀ k, 2 ≤ orbit n k := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [orbit_succ]
    have : 4 ≤ orbit n k ^ 2 := by nlinarith
    omega

theorem orbit_cast (p n : ℕ) (h : 2 ≤ n) (k : ℕ) :
    ((orbit n k : ℕ) : ZMod p) = (g p)^[k] (n : ZMod p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit_succ, Function.iterate_succ_apply', ← ih]
    have h1 : 1 ≤ orbit n k ^ 2 := by nlinarith [orbit_ge n h k]
    rw [Nat.cast_sub h1]
    simp [g]

theorem mem_of (p n : ℕ) (hp : p.Prime) (h : 2 ≤ n) (m : ℕ)
    (hm : (g p)^[m] (n : ZMod p) = 0) : p ∈ primeSet n :=
  ⟨hp, m, by rw [← ZMod.natCast_eq_zero_iff, orbit_cast p n h]; exact hm⟩

/-- The first `L` points of the orbit of `n` in `ZMod p`. -/
def T (p n L : ℕ) : Finset (ZMod p) :=
  (Finset.range L).image (fun m => (g p)^[m] (n : ZMod p))

theorem not_mem_of (p n : ℕ) (h : 2 ≤ n) (L : ℕ) (hL : 0 < L)
    (hcl : ∀ t ∈ T p n L, g p t ∈ T p n L) (h0 : (0 : ZMod p) ∉ T p n L) :
    p ∉ primeSet n := by
  rintro ⟨_, k, hk⟩
  have hall : ∀ j, (g p)^[j] (n : ZMod p) ∈ T p n L := by
    intro j
    induction j with
    | zero => exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, rfl⟩
    | succ j ih => rw [Function.iterate_succ_apply']; exact hcl _ ih
  rw [← ZMod.natCast_eq_zero_iff, orbit_cast p n h] at hk
  exact h0 (hk ▸ hall k)

theorem sep (p a b : ℕ) (hp : p.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b) (m L : ℕ)
    (hm : (g p)^[m] (a : ZMod p) = 0) (hL : 0 < L)
    (hcl : ∀ t ∈ T p b L, g p t ∈ T p b L) (h0 : (0 : ZMod p) ∉ T p b L) :
    primeSet a ≠ primeSet b := by
  intro heq
  exact not_mem_of p b hb L hL hcl h0 (heq ▸ mem_of p a hp ha m hm)

theorem h_2_4 : primeSet 2 ≠ primeSet 4 :=
  (sep 5 4 2 (by norm_num) (by norm_num) (by norm_num) 1 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_2_5 : primeSet 2 ≠ primeSet 5 :=
  (sep 5 5 2 (by norm_num) (by norm_num) (by norm_num) 0 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_2_6 : primeSet 2 ≠ primeSet 6 :=
  (sep 5 6 2 (by norm_num) (by norm_num) (by norm_num) 1 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_2_7 : primeSet 2 ≠ primeSet 7 :=
  sep 31 2 7 (by norm_num) (by norm_num) (by norm_num) 4 5 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem h_2_9 : primeSet 2 ≠ primeSet 9 :=
  (sep 5 9 2 (by norm_num) (by norm_num) (by norm_num) 1 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_2_10 : primeSet 2 ≠ primeSet 10 :=
  (sep 5 10 2 (by norm_num) (by norm_num) (by norm_num) 0 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_4_5 : primeSet 4 ≠ primeSet 5 :=
  (sep 41 5 4 (by norm_num) (by norm_num) (by norm_num) 3 8 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_4_6 : primeSet 4 ≠ primeSet 6 :=
  (sep 17 6 4 (by norm_num) (by norm_num) (by norm_num) 2 7 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_4_7 : primeSet 4 ≠ primeSet 7 :=
  sep 5 4 7 (by norm_num) (by norm_num) (by norm_num) 1 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem h_4_9 : primeSet 4 ≠ primeSet 9 :=
  (sep 47 9 4 (by norm_num) (by norm_num) (by norm_num) 4 14 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_4_10 : primeSet 4 ≠ primeSet 10 :=
  (sep 11 10 4 (by norm_num) (by norm_num) (by norm_num) 1 1 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_5_6 : primeSet 5 ≠ primeSet 6 :=
  (sep 17 6 5 (by norm_num) (by norm_num) (by norm_num) 2 5 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_5_7 : primeSet 5 ≠ primeSet 7 :=
  sep 5 5 7 (by norm_num) (by norm_num) (by norm_num) 0 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem h_5_9 : primeSet 5 ≠ primeSet 9 :=
  sep 41 5 9 (by norm_num) (by norm_num) (by norm_num) 3 6 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem h_5_10 : primeSet 5 ≠ primeSet 10 :=
  (sep 11 10 5 (by norm_num) (by norm_num) (by norm_num) 1 4 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_6_7 : primeSet 6 ≠ primeSet 7 :=
  sep 5 6 7 (by norm_num) (by norm_num) (by norm_num) 1 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem h_6_9 : primeSet 6 ≠ primeSet 9 :=
  sep 17 6 9 (by norm_num) (by norm_num) (by norm_num) 2 5 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem h_6_10 : primeSet 6 ≠ primeSet 10 :=
  (sep 11 10 6 (by norm_num) (by norm_num) (by norm_num) 1 4 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_7_9 : primeSet 7 ≠ primeSet 9 :=
  (sep 5 9 7 (by norm_num) (by norm_num) (by norm_num) 1 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_7_10 : primeSet 7 ≠ primeSet 10 :=
  (sep 5 10 7 (by norm_num) (by norm_num) (by norm_num) 0 2 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

theorem h_9_10 : primeSet 9 ≠ primeSet 10 :=
  (sep 11 10 9 (by norm_num) (by norm_num) (by norm_num) 1 3 (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)).symm

/-! ### Every `P(n)` is infinite (Penkov and Stoll, Proposition 2.3). -/

theorem orbit_two_step (n : ℕ) (h : 2 ≤ n) (k : ℕ) :
    orbit n (k + 2) = orbit n k ^ 2 * (orbit n k ^ 2 - 2) := by
  rw [orbit_succ, orbit_succ]
  have hx := orbit_ge n h k
  set y := orbit n k ^ 2 with hy
  have h4 : 4 ≤ y := by nlinarith
  have e1 : 1 ≤ y := by omega
  have e2 : 1 ≤ (y - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [e1, e2, (by omega : 2 ≤ y)]
  ring

theorem dvd_two_step (n : ℕ) (h : 2 ≤ n) (k : ℕ) : orbit n k ∣ orbit n (k + 2) := by
  rw [orbit_two_step n h k]
  exact Dvd.dvd.mul_right (dvd_pow_self _ (by norm_num)) _

theorem orbit_ge_three (n : ℕ) (h : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) : 3 ≤ orbit n k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [orbit_succ]
  have := orbit_ge n h j
  have : 4 ≤ orbit n j ^ 2 := by nlinarith
  omega

/-- For `x ≥ 3`, `x² − 2` has an odd prime factor. -/
theorem odd_prime_factor (x : ℕ) (hx : 3 ≤ x) : ∃ q, q.Prime ∧ q ∣ x ^ 2 - 2 ∧ q ≠ 2 := by
  by_contra hcon
  push Not at hcon
  have h9 : 9 ≤ x ^ 2 := by nlinarith
  have hne : x ^ 2 - 2 ≠ 0 := by omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hne (fun {d} hd hdd => hcon d hd hdd)
  obtain ⟨e, he⟩ : ∃ e, x ^ 2 - 2 = 2 ^ e := ⟨_, hpow⟩
  have h4 : 4 ∣ x ^ 2 - 2 := by
    rcases e with _ | _ | e
    · simp at he; omega
    · simp at he; omega
    · rw [he, show e + 1 + 1 = 2 + e by ring, pow_add]; exact Dvd.dvd.mul_right (by norm_num) _
  have hm : x ^ 2 % 4 = 2 := by omega
  have : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [Nat.pow_mod, h] at hm

/-- The primes dividing `aₖ aₖ₊₁`. -/
def F (n k : ℕ) : Finset ℕ := (orbit n k * orbit n (k + 1)).primeFactors

theorem F_ne (n : ℕ) (h : 2 ≤ n) (k : ℕ) : orbit n k * orbit n (k + 1) ≠ 0 := by
  have := orbit_ge n h k; have := orbit_ge n h (k + 1); positivity

theorem F_sub (n : ℕ) (h : 2 ≤ n) (k : ℕ) : F n k ⊆ F n (k + 1) := by
  intro p hp
  simp only [F, Nat.mem_primeFactors] at hp ⊢
  obtain ⟨hpp, hd, _⟩ := hp
  refine ⟨hpp, ?_, F_ne n h (k + 1)⟩
  rcases (Nat.Prime.dvd_mul hpp).mp hd with h1 | h1
  · exact Dvd.dvd.mul_left (h1.trans (dvd_two_step n h k)) _
  · exact Dvd.dvd.mul_right h1 _

theorem F_new (n : ℕ) (h : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) : ∃ q ∈ F n (k + 1), q ∉ F n k := by
  have hx := orbit_ge_three n h k hk
  obtain ⟨q, hq, hqd, hq2⟩ := odd_prime_factor _ hx
  refine ⟨q, ?_, ?_⟩
  · simp only [F, Nat.mem_primeFactors]
    refine ⟨hq, ?_, F_ne n h (k + 1)⟩
    rw [show k + 1 + 1 = k + 2 by ring, orbit_two_step n h k]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hqd _) _
  · simp only [F, Nat.mem_primeFactors, not_and]
    intro _ hd _
    have h9 : 9 ≤ orbit n k ^ 2 := by nlinarith
    rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
    · have h2 : q ∣ orbit n k ^ 2 := Dvd.dvd.mul_left h1 _ |>.trans (by rw [sq])
      have h3 : q ∣ orbit n k ^ 2 - (orbit n k ^ 2 - 2) := Nat.dvd_sub h2 hqd
      rw [show orbit n k ^ 2 - (orbit n k ^ 2 - 2) = 2 by omega] at h3
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h3)
    · rw [orbit_succ] at h1
      have h3 : q ∣ (orbit n k ^ 2 - 1) - (orbit n k ^ 2 - 2) := Nat.dvd_sub h1 hqd
      rw [show (orbit n k ^ 2 - 1) - (orbit n k ^ 2 - 2) = 1 by omega] at h3
      exact hq.one_lt.ne' (Nat.dvd_one.mp h3)

theorem F_card (n : ℕ) (h : 2 ≤ n) : ∀ k, k ≤ (F n (k + 1)).card := by
  intro k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨q, hq1, hq2⟩ := F_new n h (k + 1) (by omega)
    have hss : F n (k + 1) ⊂ F n (k + 1 + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨F_sub n h (k + 1), fun he => hq2 (he ▸ hq1)⟩
    have := Finset.card_lt_card hss
    omega

theorem F_subset_primeSet (n : ℕ) (k : ℕ) : ↑(F n k) ⊆ primeSet n := by
  intro p hp
  simp only [F, Finset.mem_coe, Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hd, _⟩ := hp
  rcases (Nat.Prime.dvd_mul hpp).mp hd with h1 | h1
  · exact ⟨hpp, k, h1⟩
  · exact ⟨hpp, k + 1, h1⟩

theorem infinite (n : ℕ) (h : 2 ≤ n) : (primeSet n).Infinite := by
  intro hfin
  set c := hfin.toFinset.card
  have h1 := F_card n h (c + 1)
  have h2 : F n (c + 1 + 1) ⊆ hfin.toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    exact F_subset_primeSet n _ (Finset.mem_coe.mpr hp)
  have := Finset.card_le_card h2
  omega

/-! ### Primes in every `P(n)` (Lemma 1.3, the primes 2, 3, 7, 23). -/

theorem mem_all (p : ℕ) (hp : p.Prime) (hall : ∀ x : ZMod p, ∃ m : Fin p, (g p)^[m] x = 0)
    (n : ℕ) (h : 2 ≤ n) : p ∈ primeSet n := by
  obtain ⟨m, hm⟩ := hall (n : ZMod p)
  exact mem_of p n hp h m hm

end KB0P2502

open OMA.S_arxiv_2502_11929_c2 KB0P2502 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_11929_c2.main := by
  refine ⟨infinite, ?_, ?_⟩
  · intro n h p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_all 2 (by norm_num) (by decide +kernel) n h
    · exact mem_all 3 (by norm_num) (by decide +kernel) n h
    · exact mem_all 7 (by norm_num) (by decide +kernel) n h
    · exact mem_all 23 (by norm_num) (by decide +kernel) n h
  · rintro a b ⟨ha2, haS⟩ ⟨hb2, hbS⟩ ha10 hb10 heq
    interval_cases a <;> interval_cases b
    all_goals first
      | rfl
      | exact (haS 2 (by norm_num) rfl).elim
      | exact (hbS 2 (by norm_num) rfl).elim
      | exact (haS 3 (by norm_num) rfl).elim
      | exact (hbS 3 (by norm_num) rfl).elim
      | exact absurd heq h_2_4
      | exact absurd heq.symm h_2_4
      | exact absurd heq h_2_5
      | exact absurd heq.symm h_2_5
      | exact absurd heq h_2_6
      | exact absurd heq.symm h_2_6
      | exact absurd heq h_2_7
      | exact absurd heq.symm h_2_7
      | exact absurd heq h_2_9
      | exact absurd heq.symm h_2_9
      | exact absurd heq h_2_10
      | exact absurd heq.symm h_2_10
      | exact absurd heq h_4_5
      | exact absurd heq.symm h_4_5
      | exact absurd heq h_4_6
      | exact absurd heq.symm h_4_6
      | exact absurd heq h_4_7
      | exact absurd heq.symm h_4_7
      | exact absurd heq h_4_9
      | exact absurd heq.symm h_4_9
      | exact absurd heq h_4_10
      | exact absurd heq.symm h_4_10
      | exact absurd heq h_5_6
      | exact absurd heq.symm h_5_6
      | exact absurd heq h_5_7
      | exact absurd heq.symm h_5_7
      | exact absurd heq h_5_9
      | exact absurd heq.symm h_5_9
      | exact absurd heq h_5_10
      | exact absurd heq.symm h_5_10
      | exact absurd heq h_6_7
      | exact absurd heq.symm h_6_7
      | exact absurd heq h_6_9
      | exact absurd heq.symm h_6_9
      | exact absurd heq h_6_10
      | exact absurd heq.symm h_6_10
      | exact absurd heq h_7_9
      | exact absurd heq.symm h_7_9
      | exact absurd heq h_7_10
      | exact absurd heq.symm h_7_10
      | exact absurd heq h_9_10
      | exact absurd heq.symm h_9_10
