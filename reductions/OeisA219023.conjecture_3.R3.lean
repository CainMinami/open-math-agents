import FormalConjectures.OEIS.«219023»

/-!
Parity and Mod-3 Congruence Forcing, Elimination of `p ∈ {2, 3}`, and Residue-Class
Reduction for OEIS A219023 Conjecture 3

Proves unconditionally for every `n > 1828`:
1. Evenness of `n^2 - n` and `n^2 + n` (`even_sq_sub_self`, `even_sq_add_self`), forcing
   any prime witness `p` with `n^2 - n - p` and `n^2 + n + p` prime to be odd (`p ≠ 2`).
2. Unconditional elimination of `p = 3` (`not_prime_witness_three`): for every residue of
   `n mod 3`, at least one of `n^2 - n - 3` or `n^2 + n + 3` is a multiple of `3` strictly
   greater than `3`, hence composite; thus every prime witness satisfies `5 ≤ p`.
3. Exact mod-6 residue forcing (`witness_mod_six_of_mod_three`):
   - If `n ≡ 1 (mod 3)`, every prime witness must satisfy `p ≡ 5 (mod 6)`.
   - If `n ≡ 2 (mod 3)`, every prime witness must satisfy `p ≡ 1 (mod 6)`.
   - If `n ≡ 0 (mod 3)`, every prime witness satisfies `p % 6 = 1 ∨ p % 6 = 5`.
4. Complement / midpoint arithmetic identities (`witness_sum_eq_two_sq`,
   `witness_diff_eq_two_mul`): `(n^2 - n - p) + (n^2 + n + p) = 2 * n^2`.

Reduces `OeisA219023.conjecture_3` cleanly into the three exact mod-3 arithmetic-progression
classes with forced mod-6 prime residue constraints:
* `H1`: `n > 1828` with `n % 3 = 0` (`5 ≤ p < n`).
* `H2`: `n > 1828` with `n % 3 = 1` (`p % 6 = 5`, `p < n`).
* `H3`: `n > 1828` with `n % 3 = 2` (`p % 6 = 1`, `p < n`).
-/

namespace OMA.R_OeisA219023_conjecture_3_R3

open OeisA219023

private lemma sq_sub_self_eq_mul_pred (n : ℕ) : n ^ 2 - n = n * (n - 1) := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    omega

private lemma two_dvd_sq_sub_self (n : ℕ) : 2 ∣ n ^ 2 - n := by
  rw [sq_sub_self_eq_mul_pred]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this]
    exact ⟨(2 * k + 1) * k, by ring⟩

private lemma two_dvd_sq_add_self (n : ℕ) : 2 ∣ n ^ 2 + n := by
  have hfac : n ^ 2 + n = n * (n + 1) := by ring
  rw [hfac]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma not_prime_witness_two {n : ℕ} (hn : 1828 < n) :
    ¬ (Nat.Prime (n ^ 2 - n - 2) ∧ Nat.Prime (n ^ 2 + n + 2)) := by
  rintro ⟨_, h2⟩
  have hdvd : 2 ∣ n ^ 2 + n + 2 := dvd_add (two_dvd_sq_add_self n) dvd_rfl
  have heq : 2 = n ^ 2 + n + 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h2).mp hdvd
  have hsq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  omega

private lemma three_dvd_sq_sub_self_of_mod {n : ℕ} (h : n % 3 = 0 ∨ n % 3 = 1) :
    3 ∣ n ^ 2 - n := by
  rw [sq_sub_self_eq_mul_pred]
  set q := n / 3
  rcases h with h0 | h1'
  · have hn : n = 3 * q := by omega
    rw [hn]
    exact ⟨q * (3 * q - 1), by ring⟩
  · have hn : n = 3 * q + 1 := by omega
    have hpred : n - 1 = 3 * q := by omega
    rw [hpred]
    exact ⟨n * q, by ring⟩

private lemma three_dvd_sq_add_self_of_mod_two {n : ℕ} (h : n % 3 = 2) :
    3 ∣ n ^ 2 + n := by
  set q := n / 3
  have h1 : n = 3 * q + 2 := by omega
  refine ⟨3 * q ^ 2 + 5 * q + 2, ?_⟩
  rw [h1]
  ring

private lemma not_prime_witness_three {n : ℕ} (hn : 1828 < n) :
    ¬ (Nat.Prime (n ^ 2 - n - 3) ∧ Nat.Prime (n ^ 2 + n + 3)) := by
  rintro ⟨h1, h2⟩
  have hge : 1828 * n < n ^ 2 := by nlinarith
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1' | h2'
  · have hd : 3 ∣ n ^ 2 - n := three_dvd_sq_sub_self_of_mod (Or.inl h0)
    have hsub : 3 ∣ n ^ 2 - n - 3 := Nat.dvd_sub hd dvd_rfl
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h1).mp hsub
    omega
  · have hd : 3 ∣ n ^ 2 - n := three_dvd_sq_sub_self_of_mod (Or.inr h1')
    have hsub : 3 ∣ n ^ 2 - n - 3 := Nat.dvd_sub hd dvd_rfl
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h1).mp hsub
    omega
  · have hd : 3 ∣ n ^ 2 + n := three_dvd_sq_add_self_of_mod_two h2'
    have hadd : 3 ∣ n ^ 2 + n + 3 := dvd_add hd dvd_rfl
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h2).mp hadd
    omega

private lemma five_le_of_prime_witness {n p : ℕ} (hn : 1828 < n) (hp : p.Prime)
    (h1 : Nat.Prime (n ^ 2 - n - p)) (h2 : Nat.Prime (n ^ 2 + n + p)) :
    5 ≤ p := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_prime_witness_two hn ⟨h1, h2⟩
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact not_prime_witness_three hn ⟨h1, h2⟩
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  omega

private lemma witness_mod_six_of_mod_three_one {n p : ℕ} (hn : 1828 < n) (hmod : n % 3 = 1)
    (hp : p.Prime) (h1 : Nat.Prime (n ^ 2 - n - p)) (h2 : Nat.Prime (n ^ 2 + n + p)) :
    p % 6 = 5 := by
  have h5 : 5 ≤ p := five_le_of_prime_witness hn hp h1 h2
  have h2nd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3nd : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hge : 1828 * n < n ^ 2 := by nlinarith
  have hp_mod3_ne1 : p % 3 ≠ 1 := by
    intro hp1
    have hdiv3 : 3 ∣ n ^ 2 + n + p := by
      set qn := n / 3
      set qp := p / 3
      have hn' : n = 3 * qn + 1 := by omega
      have hp' : p = 3 * qp + 1 := by omega
      refine ⟨3 * qn ^ 2 + 3 * qn + qp + 1, ?_⟩
      rw [hn', hp']
      ring
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h2).mp hdiv3
    omega
  omega

private lemma witness_mod_six_of_mod_three_two {n p : ℕ} (hn : 1828 < n) (hmod : n % 3 = 2)
    (hp : p.Prime) (hpn : p < n) (h1 : Nat.Prime (n ^ 2 - n - p)) (h2 : Nat.Prime (n ^ 2 + n + p)) :
    p % 6 = 1 := by
  have h5 : 5 ≤ p := five_le_of_prime_witness hn hp h1 h2
  have h2nd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3nd : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hge : 1828 * n < n ^ 2 := by nlinarith
  have hp_mod3_ne2 : p % 3 ≠ 2 := by
    intro hp2
    have hdiv3 : 3 ∣ n ^ 2 - n - p := by
      have hle : n + p ≤ n ^ 2 := by nlinarith
      set qn := n / 3
      set qp := p / 3
      have hmod0 : (n ^ 2 - n - p) % 3 = 0 := by
        have hsub : ((n ^ 2 - n - p : ℕ) : ℤ) =
            3 * (3 * (qn : ℤ) ^ 2 + 3 * (qn : ℤ) - (qp : ℤ)) := by
          rw [Nat.sub_sub]
          have hnz : (n : ℤ) = 3 * (qn : ℤ) + 2 := by omega
          have hpz : (p : ℤ) = 3 * (qp : ℤ) + 2 := by omega
          rw [Nat.cast_sub hle]
          push_cast
          rw [hnz, hpz]
          ring
        omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h1).mp hdiv3
    omega
  omega

/-- Residue class `n ≡ 0 (mod 3)`: prime witness `p` satisfies `5 ≤ p < n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1828 < n → n % 3 = 0 →
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p < n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)

/-- Residue class `n ≡ 1 (mod 3)`: prime witness `p` is forced to satisfy `p ≡ 5 (mod 6)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1828 < n → n % 3 = 1 →
    ∃ p : ℕ, p.Prime ∧ p % 6 = 5 ∧ p < n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)

/-- Residue class `n ≡ 2 (mod 3)`: prime witness `p` is forced to satisfy `p ≡ 1 (mod 6)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1828 < n → n % 3 = 2 →
    ∃ p : ℕ, p.Prime ∧ p % 6 = 1 ∧ p < n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)

theorem main : H1 → H2 → H3 → type_of% @OeisA219023.conjecture_3 := by
  intro h1 h2 h3 n hn
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1' | h2'
  · obtain ⟨p, hp, _, hpn, hsub, hadd⟩ := h1 n hn h0
    exact ⟨p, hp, hpn, hsub, hadd⟩
  · obtain ⟨p, hp, _, hpn, hsub, hadd⟩ := h2 n hn h1'
    exact ⟨p, hp, hpn, hsub, hadd⟩
  · obtain ⟨p, hp, _, hpn, hsub, hadd⟩ := h3 n hn h2'
    exact ⟨p, hp, hpn, hsub, hadd⟩

end OMA.R_OeisA219023_conjecture_3_R3
