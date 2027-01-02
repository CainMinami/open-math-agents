import OMAReductions.R_oeis_a141399_R1_H2_R1_H2_R1_H2_R1

/-!
Even `D` in `(600, 1200]`: a witness `(x, y)` with `1 < x < 572990042167693644135641`
and `x^2 = 1 + D y^2` (or `x^2 = D` for a square `D`, where no fundamental solution
exists) is checked for all 300 even `D` by one kernel computation.
Odd `D` is vacuous: `Odd u.x` forces `u.y` even, so `2 ∣ D` contradicts `D` odd.
The three even `D = 2p` with `p = 443, 557, 587` have no solution at all with `y`
supported on `{2, p}`.
-/

open Pell

namespace PellBound1200

private lemma odd_false {D : ℕ} (hD : D % 2 = 1) {u : Solution₁ (D : ℤ)}
    (hodd : Odd u.x)
    (hcond : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ (D : ℤ)) : False := by
  obtain ⟨k, hk⟩ := hodd
  have hprop := u.prop
  have h8 : (8 : ℤ) ∣ (D : ℤ) * u.y ^ 2 := by
    have h1 : (D : ℤ) * u.y ^ 2 = u.x ^ 2 - 1 := by linarith
    rw [h1, hk]
    have heven : (2 : ℤ) ∣ k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (2 * m + 1), by rw [hm]; ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by rw [hm]; ring⟩
    obtain ⟨t, ht⟩ := heven
    refine ⟨t, ?_⟩
    have h4 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
    rw [h4, ht]; ring
  have h2y : (2 : ℤ) ∣ u.y := by
    have h2D : (2 : ℤ) ∣ (D : ℤ) * u.y ^ 2 := dvd_trans (by norm_num : (2 : ℤ) ∣ 8) h8
    rcases Int.prime_two.dvd_mul.mp h2D with h | h
    · have : (2 : ℕ) ∣ D := by exact_mod_cast h
      obtain ⟨c, hc⟩ := this
      omega
    · exact Int.prime_two.dvd_of_dvd_pow h
  have hcontra := hcond 2 Nat.prime_two h2y
  have : (2 : ℕ) ∣ D := by exact_mod_cast hcontra
  obtain ⟨c, hc⟩ := this
  omega

private lemma form_two_p {Y p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hY : Y ≠ 0)
    (hsub : ∀ q : ℕ, q.Prime → q ∣ Y → q = 2 ∨ q = p) :
    Y = 2 ^ (Y.factorization 2) * p ^ (Y.factorization p) := by
  have hsupport : Y.factorization.support ⊆ ({2, p} : Finset ℕ) := by
    intro q hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, -⟩ := hq
    rcases hsub q hqp hqd with h | h <;> simp [h]
  have h1 := Nat.prod_factorization_pow_eq_self hY
  rw [Finsupp.prod_of_support_subset Y.factorization hsupport (fun x e => x ^ e)
    (by intro x hx; simp)] at h1
  rw [Finset.prod_pair (show (2 : ℕ) ≠ p from fun h => hp2 h.symm)] at h1
  exact h1.symm

private lemma coprime_split {m α β p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m ≠ 0)
    (hcop : Nat.Coprime m (m + 1)) (h : m * (m + 1) = 2 ^ α * p ^ β) :
    (m = 2 ^ α ∧ m + 1 = p ^ β) ∨ (m = p ^ β ∧ m + 1 = 2 ^ α) ∨
      (m = 2 ^ α * p ^ β ∧ m + 1 = 1) ∨ (m = 1 ∧ m + 1 = 2 ^ α * p ^ β) := by
  have hm1 : m + 1 ≠ 0 := by omega
  have hsubm : ∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = p := by
    intro q hq hqd
    have hq2 : q ∣ 2 ^ α * p ^ β := by rw [← h]; exact dvd_mul_of_dvd_left hqd (m + 1)
    rcases hq.dvd_mul.mp hq2 with h1 | h1
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)).resolve_left hq.ne_one)
    · exact Or.inr (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h1)).resolve_left hq.ne_one)
  have hsubm1 : ∀ q : ℕ, q.Prime → q ∣ m + 1 → q = 2 ∨ q = p := by
    intro q hq hqd
    have hq2 : q ∣ 2 ^ α * p ^ β := by rw [← h]; exact dvd_mul_of_dvd_right hqd m
    rcases hq.dvd_mul.mp hq2 with h1 | h1
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)).resolve_left hq.ne_one)
    · exact Or.inr (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h1)).resolve_left hq.ne_one)
  have hmform := form_two_p hp hp2 hm hsubm
  have hm1form := form_two_p hp hp2 hm1 hsubm1
  have hfac2 : m.factorization 2 + (m + 1).factorization 2 = α := by
    have hL : (m * (m + 1)).factorization 2 = m.factorization 2 + (m + 1).factorization 2 := by
      rw [Nat.factorization_mul hm hm1, Finsupp.add_apply]
    have hR : (2 ^ α * p ^ β).factorization 2 = α := by
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero),
        Finsupp.add_apply]
      simp [Nat.prime_two.factorization, hp.factorization, Finsupp.single_apply, hp2, Ne.symm hp2]
    rw [← hL, h, hR]
  have hfacp : m.factorization p + (m + 1).factorization p = β := by
    have hL : (m * (m + 1)).factorization p = m.factorization p + (m + 1).factorization p := by
      rw [Nat.factorization_mul hm hm1, Finsupp.add_apply]
    have hR : (2 ^ α * p ^ β).factorization p = β := by
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero),
        Finsupp.add_apply]
      simp [Nat.prime_two.factorization, hp.factorization, Finsupp.single_apply, hp2, Ne.symm hp2]
    rw [← hL, h, hR]
  have hg1 : Nat.gcd m (m + 1) = 1 := hcop
  have hnot2 : ¬ ((2 : ℕ) ∣ m ∧ (2 : ℕ) ∣ m + 1) := by
    rintro ⟨h1, h2⟩
    have hg : (2 : ℕ) ∣ Nat.gcd m (m + 1) := Nat.dvd_gcd h1 h2
    rw [hg1] at hg
    omega
  have hnotp : ¬ (p ∣ m ∧ p ∣ m + 1) := by
    rintro ⟨h1, h2⟩
    have hg : p ∣ Nat.gcd m (m + 1) := Nat.dvd_gcd h1 h2
    rw [hg1] at hg
    have := Nat.le_of_dvd (by decide) hg
    exact absurd this (by have := hp.two_le; omega)
  have h2split : m.factorization 2 = 0 ∨ (m + 1).factorization 2 = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨ha, hb⟩ := hcon
    refine hnot2 ⟨?_, ?_⟩
    · rw [hmform]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    · rw [hm1form]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hpsplit : m.factorization p = 0 ∨ (m + 1).factorization p = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨ha, hb⟩ := hcon
    refine hnotp ⟨?_, ?_⟩
    · rw [hmform]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    · rw [hm1form]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  rcases h2split with h2a | h2b <;> rcases hpsplit with hpa | hpb
  · have hm1' : m = 1 := by rw [hmform, h2a, hpa]; simp
    have h2ab : m + 1 = 2 ^ α * p ^ β := by rw [← h, hm1']
    exact Or.inr (Or.inr (Or.inr ⟨hm1', h2ab⟩))
  · have hm' : m = p ^ (m.factorization p) := by
      conv_lhs => rw [hmform]
      rw [h2a]
      simp
    have hm1' : m + 1 = 2 ^ ((m + 1).factorization 2) := by
      conv_lhs => rw [hm1form]
      rw [hpb]
      simp
    have hjβ : m.factorization p = β := by omega
    have hiα : (m + 1).factorization 2 = α := by omega
    exact Or.inr (Or.inl ⟨by rw [hm', hjβ], by rw [hm1', hiα]⟩)
  · have hm' : m = 2 ^ (m.factorization 2) := by
      conv_lhs => rw [hmform]
      rw [hpa]
      simp
    have hm1' : m + 1 = p ^ ((m + 1).factorization p) := by
      conv_lhs => rw [hm1form]
      rw [h2b]
      simp
    have hiα : m.factorization 2 = α := by omega
    have hjβ : (m + 1).factorization p = β := by omega
    exact Or.inl ⟨by rw [hm', hiα], by rw [hm1', hjβ]⟩
  · have h1 : m + 1 = 1 := by rw [hm1form, h2b, hpb]; simp
    omega

private lemma pow_mod_eight {x β : ℕ} (hx : x % 8 = 3 ∨ x % 8 = 5) (hβ : β % 2 = 1) :
    x ^ β % 8 = x % 8 := by
  obtain ⟨b, rfl⟩ : ∃ b, β = 2 * b + 1 := ⟨β / 2, by omega⟩
  clear hβ
  rw [pow_succ, pow_mul]
  have hx2 : x ^ 2 % 8 = 1 := by
    rcases hx with h | h <;> rw [sq, Nat.mul_mod, h] <;> decide
  have hb : (x ^ 2) ^ b % 8 = 1 := by
    induction b with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx2]
  calc (x ^ 2) ^ b * x % 8 = ((x ^ 2) ^ b % 8) * (x % 8) % 8 := Nat.mul_mod _ _ _
    _ = 1 * (x % 8) % 8 := by rw [hb]
    _ = x % 8 := by rw [one_mul, Nat.mod_mod]

private lemma no_mod8 (p α β : ℕ) (hp : p.Prime) (_hp2 : p ≠ 2)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) (hα1 : 1 ≤ α) (hαodd : α % 2 = 1)
    (_hβ1 : 1 ≤ β) (hβodd : β % 2 = 1) (hgt : 3 < p) :
    p ^ β ≠ 2 ^ α + 1 ∧ 2 ^ α ≠ p ^ β + 1 := by
  have hpm := pow_mod_eight hp8 hβodd
  constructor
  · intro hcontra
    rcases Nat.lt_or_ge α 3 with h3 | h3
    · have hαeq : α = 1 := by omega
      rw [hαeq] at hcontra
      norm_num at hcontra
      have hpdvd : p ∣ 3 := by rw [← hcontra]; exact dvd_pow_self p (by omega)
      have hp3 : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp hpdvd).resolve_left hp.ne_one
      omega
    · have hdiv : 8 ∣ 2 ^ α := by
        have := pow_dvd_pow 2 (show 3 ≤ α by omega)
        simpa using this
      have h0 : 2 ^ α % 8 = 0 := Nat.mod_eq_zero_of_dvd hdiv
      rw [hcontra, Nat.add_mod, h0, zero_add] at hpm
      rcases hp8 with h | h <;> omega
  · intro hcontra
    rcases Nat.lt_or_ge α 3 with h3 | h3
    · have hαeq : α = 1 := by omega
      rw [hαeq] at hcontra
      norm_num at hcontra
      have hle : p ≤ p ^ β := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
      omega
    · have hdiv : 8 ∣ 2 ^ α := by
        have := pow_dvd_pow 2 (show 3 ≤ α by omega)
        simpa using this
      have h0 : 2 ^ α % 8 = 0 := Nat.mod_eq_zero_of_dvd hdiv
      have h7 : p ^ β % 8 = 7 := by
        have : (p ^ β + 1) % 8 = 0 := by rw [← hcontra]; exact h0
        omega
      rw [hpm] at h7
      rcases hp8 with h | h <;> omega

private lemma special_false {D : ℕ} (hD : D = 886 ∨ D = 1114 ∨ D = 1174) {u : Solution₁ (D : ℤ)}
    (hu : IsFundamental u) (hodd : Odd u.x)
    (hcond : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ u.y → (q : ℤ) ∣ (D : ℤ)) : False := by
  have hcase : ∃ p : ℕ, D = 2 * p ∧ (p = 443 ∨ p = 557 ∨ p = 587) := by
    rcases hD with rfl | rfl | rfl
    · exact ⟨443, by norm_num, Or.inl rfl⟩
    · exact ⟨557, by norm_num, Or.inr (Or.inl rfl)⟩
    · exact ⟨587, by norm_num, Or.inr (Or.inr rfl)⟩
  obtain ⟨p, rfl, hpbig⟩ := hcase
  have hp : p.Prime := by rcases hpbig with rfl | rfl | rfl <;> norm_num
  have hp8 : p % 8 = 3 ∨ p % 8 = 5 := by rcases hpbig with rfl | rfl | rfl <;> norm_num
  have hp2 : p ≠ 2 := by rcases hp8 with h | h <;> omega
  have hpgt : 3 < p := by rcases hpbig with rfl | rfl | rfl <;> norm_num
  obtain ⟨X, hX⟩ : ∃ X : ℕ, (X : ℤ) = u.x := ⟨u.x.toNat, Int.toNat_of_nonneg (by linarith [hu.1])⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, (Y : ℤ) = u.y := ⟨u.y.toNat, Int.toNat_of_nonneg (le_of_lt hu.2.1)⟩
  have hYpos : 0 < Y := by
    have : (0 : ℤ) < (Y : ℤ) := by rw [hY]; exact hu.2.1
    omega
  have hXgt : 1 < X := by
    have : (1 : ℤ) < (X : ℤ) := by rw [hX]; exact hu.1
    omega
  have heq : X ^ 2 = 1 + (2 * p) * Y ^ 2 := by
    have h : (X : ℤ) ^ 2 - ((2 * p : ℕ) : ℤ) * (Y : ℤ) ^ 2 = 1 := by
      rw [hX, hY]; exact u.prop
    have h2 : (X : ℤ) ^ 2 = 1 + (2 * (p : ℤ)) * (Y : ℤ) ^ 2 := by push_cast at h ⊢; linarith
    exact_mod_cast h2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, X = 2 * m + 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [← hX] at hk
    have hk0 : 0 ≤ k := by omega
    refine ⟨k.toNat, ?_⟩
    have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    have : (X : ℤ) = ((2 * k.toNat + 1 : ℕ) : ℤ) := by push_cast; rw [hk', hk]
    exact_mod_cast this
  have hm1 : 1 ≤ m := by omega
  have hstep : 2 * (m * (m + 1)) = p * Y ^ 2 := by
    have e1' : X ^ 2 = 1 + 2 * (p * Y ^ 2) := by rw [heq]; ring
    have e1 : (2 * m + 1) ^ 2 = 1 + 2 * (p * Y ^ 2) := by rw [← hm]; exact e1'
    have e2 : (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) := by ring
    omega
  have h8 : (8 : ℤ) ∣ ((2 * p : ℕ) : ℤ) * u.y ^ 2 := by
    have h1 : ((2 * p : ℕ) : ℤ) * u.y ^ 2 = u.x ^ 2 - 1 := by have hup := u.prop; linarith
    rw [h1]
    obtain ⟨k, hk⟩ := hodd
    rw [hk]
    have heven : (2 : ℤ) ∣ k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨m', hm'⟩ | ⟨m', hm'⟩
      · exact ⟨m' * (2 * m' + 1), by rw [hm']; ring⟩
      · exact ⟨(2 * m' + 1) * (m' + 1), by rw [hm']; ring⟩
    obtain ⟨t, ht⟩ := heven
    refine ⟨t, ?_⟩
    have h4 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
    rw [h4, ht]; ring
  have hYevenZ : (2 : ℤ) ∣ u.y := by
    obtain ⟨t, ht⟩ := h8
    have hA : (p : ℤ) * u.y ^ 2 = 4 * t := by
      have h2 : (2 : ℤ) * ((p : ℤ) * u.y ^ 2) = 8 * t := by
        calc (2 : ℤ) * ((p : ℤ) * u.y ^ 2) = ((2 * p : ℕ) : ℤ) * u.y ^ 2 := by push_cast; ring
          _ = 8 * t := ht
      omega
    have h2A : (2 : ℤ) ∣ (p : ℤ) * u.y ^ 2 := ⟨2 * t, by rw [hA]; ring⟩
    rcases Int.prime_two.dvd_mul.mp h2A with h2p | h2y2
    · have h2pn : (2 : ℕ) ∣ p := by exact_mod_cast h2p
      obtain ⟨c, hc⟩ := h2pn
      rcases hp8 with h | h <;> omega
    · exact Int.prime_two.dvd_of_dvd_pow h2y2
  have hYeven : (2 : ℕ) ∣ Y := by
    have : (2 : ℤ) ∣ (Y : ℤ) := by rw [hY]; exact hYevenZ
    exact_mod_cast this
  have hsubY : ∀ q : ℕ, q.Prime → q ∣ Y → q = 2 ∨ q = p := by
    intro q hq hqd
    have hc : (q : ℤ) ∣ u.y := by rw [← hY]; exact_mod_cast hqd
    have hc2 : (q : ℤ) ∣ ((2 * p : ℕ) : ℤ) := hcond q hq hc
    have hq2p : q ∣ 2 * p := by exact_mod_cast hc2
    rcases hq.dvd_mul.mp hq2p with h | h
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one)
    · exact Or.inr (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one)
  have hYform : Y = 2 ^ (Y.factorization 2) * p ^ (Y.factorization p) :=
    form_two_p hp hp2 (by omega) hsubY
  have ha1 : 1 ≤ Y.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) hYeven
  set a := Y.factorization 2 with ha
  set b := Y.factorization p with hb
  have hYform' : Y = 2 ^ a * p ^ b := hYform
  have hmm : m * (m + 1) = 2 ^ (2 * a - 1) * p ^ (2 * b + 1) := by
    have hsq : (2 ^ a * p ^ b) ^ 2 = 2 ^ (2 * a) * p ^ (2 * b) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2]
    have h2a : 2 ^ (2 * a) = 2 * 2 ^ (2 * a - 1) := by
      conv_lhs => rw [show 2 * a = 1 + (2 * a - 1) by omega]
      rw [pow_add, pow_one]
    have hpY : p * Y ^ 2 = 2 * (2 ^ (2 * a - 1) * p ^ (2 * b + 1)) := by
      rw [hYform', hsq, h2a]
      have hp1 : p ^ (2 * b + 1) = p ^ (2 * b) * p := pow_succ p (2 * b)
      rw [hp1]
      ring
    have he : 2 * (m * (m + 1)) = 2 * (2 ^ (2 * a - 1) * p ^ (2 * b + 1)) := by
      rw [hstep]; exact hpY
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  have hcop : Nat.Coprime m (m + 1) := by
    rw [Nat.coprime_self_add_right]; exact (Nat.coprime_one_right_iff m).mpr trivial
  have hα1 : 1 ≤ 2 * a - 1 := by omega
  have hβ1 : 1 ≤ 2 * b + 1 := by omega
  have hmod := no_mod8 p (2 * a - 1) (2 * b + 1) hp hp2 hp8 hα1 (by omega) hβ1 (by omega) hpgt
  rcases coprime_split hp hp2 (by omega : m ≠ 0) hcop hmm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hmod.1 (by rw [← h2, h1])
  · exact hmod.2 (by rw [← h2, h1])
  · omega
  · have heq2 : 2 = 2 ^ (2 * a - 1) * p ^ (2 * b + 1) := by rw [← h2, h1]
    have hdvd : p ^ (2 * b + 1) ∣ 2 := ⟨2 ^ (2 * a - 1), by rw [mul_comm]; exact heq2⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · have hle : p ≤ p ^ (2 * b + 1) := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
      omega
    · have hpdvd : p ∣ 2 := by rw [← h]; exact dvd_pow_self p (by omega)
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hpdvd).resolve_left hp.ne_one)

private def check : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | D, (x, y) :: rows =>
    (D == 886 || D == 1114 || D == 1174 || x*x == D ||
      (1 < x && x < 572990042167693644135641 && x*x == 1 + D*y*y)) &&
      check (D + 2) rows

private theorem sound {D : ℕ} (u : Solution₁ (D : ℤ)) (hu : IsFundamental u)
    (hodd : Odd u.x)
    (hcond : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ (D : ℤ)) :
    ∀ (s : ℕ) (rows : List (ℕ × ℕ)), s ≤ D → D < s + 2 * rows.length → D % 2 = s % 2 →
      check s rows = true → u.x < 572990042167693644135641 := by
  intro s rows
  induction rows generalizing s with
  | nil =>
    intro lo hi _ _
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hi
    omega
  | cons pair rows ih =>
    obtain ⟨x, y⟩ := pair
    intro lo hi hpar ok
    simp only [List.length_cons] at hi
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    rcases Nat.eq_or_lt_of_le lo with heq | hlt
    · subst s
      rcases ok.1 with (((h886 | h1114) | h1174) | hsq) | ⟨⟨hx, hb⟩, he⟩
      · exact (special_false (Or.inl h886) hu hodd hcond).elim
      · exact (special_false (Or.inr (Or.inl h1114)) hu hodd hcond).elim
      · exact (special_false (Or.inr (Or.inr h1174)) hu hodd hcond).elim
      · exact (hu.d_nonsquare ⟨(x : ℤ), by exact_mod_cast hsq.symm⟩).elim
      · have eqn : (x : ℤ)^2 - (D : ℤ) * (y : ℤ)^2 = 1 := by
          have hz : (x : ℤ) * x = 1 + D * (y : ℤ) * y := by exact_mod_cast he
          rw [sq, sq, hz, mul_assoc (D : ℤ), add_sub_cancel_right]
        let w := Solution₁.mk (d := (D : ℤ)) x y eqn
        have low : 1 < w.x := by
          change 1 < (x : ℤ)
          exact_mod_cast hx
        apply lt_of_le_of_lt (hu.2.2 low)
        change (x : ℤ) < 572990042167693644135641
        exact_mod_cast hb
    · have hD2 : s + 2 ≤ D := by omega
      exact ih (s + 2) hD2 (by omega) (by omega) ok.2

private def witnesses : List (ℕ × ℕ) :=
  [
    [(687,28), (5972991296311683199,243037569063951720), (42187499,1713750), (2737,111)],
    [(10323982819,418005846), (2177,88), (348291186245,14055888354), (21295,858)],
    [(10093,406), (249,10), (13804370063,553504812), (25,1)],
    [(1251,50), (46698728731849,1863482146110), (251,10), (7743,308)],
    [(8711856945587257031251,345992039259400361250), (3505951,139020), (42283,1674), (1039681,41097)],
    [(5777,228), (11775,464), (305,12), (19601,770)],
    [(51,2), (8212499464321351,321626301297510), (8915765,348634), (2049,80)],
    [(1693,66), (1079,42), (1718102501,66775950), (1700902565,66007821)],
    [(27365201,1060380), (56447,2184), (5791211,223734), (337,13)],
    [(675,26), (26,0), (677,26), (339,13)],
    [(1197901,45870), (57799,2210), (10850138895,414260228), (24248647,924471)],
    [(1471,56), (2499849,95030), (38782105445014642382885,1472148590903997672114), (1451,55)],
    [(51999603,1968214), (8193151,309672), (53,2), (79201,2985)],
    [(34595,1302), (62423,2346), (1279,48), (1601,60)],
    [(4115,154), (35115719688199,1312336060110), (8933399183036079503,333391496474140716), (161,6)],
    [(22619537,841812), (2469645423824185801,91783649341730970), (485,18), (27,1)],
    [(1459,54), (487,18), (10394175,383656), (24335,897)],
    [(163,6), (9249,340), (263091151,9658380), (7501,275)],
    [(61268974069299,2243216519470), (5658247,206886), (2550251,93122), (4607,168)],
    [(836977699,30480930), (55,2), (413959717,15035694), (52021,1887)],
    [(6349,230), (161784071999999,5853142302000), (145933611945744638015,5272795728865625208), (18817,679)],
    [(111,4), (6224323426849,224018302020), (10405,374), (195,7)],
    [(5964562960504723,213839942395674), (391,14), (783,28), (28,0)],
    [(785,28), (393,14), (6616066879,235389096), (197,7)],
    [(1828310451,64884310), (529178298454520220799,18756227493635055480), (113,4), (19601,693)],
    [(295496099,10434330), (515095,18166), (6166395,217202), (19731763,694161)],
    [(27379,962), (57,2), (4206992174549,147454999410), (4999,175)],
    [(40899,1430), (39689,1386), (7397,258), (59535,2074)],
    [(222239304685,7732694382), (1151,40), (146411,5082), (842401,29205)],
    [(6552578705,226897244), (46551,1610), (42112785797,1454762046), (29,1)],
    [(1683,58), (154962314660167628644999,5334022845973817148450), (2143295,73688), (66249,2275)],
    [(2449,84), (194399,6660), (1294299,44290), (695359189925,23766887823)],
    [(703,24), (3871,132), (358022566147312125503,12194296994921665128), (470449,16005)],
    [(42435,1442), (3844063,130476), (59,2), (126003,4267)],
    [(3725,126), (10951,370), (9314703,314356), (89,3)],
    [(19601,660), (1665,56), (0,0), (149,5)],
    [(179,6), (100351,3360), (299,10), (449,15)],
    [(899,30), (30,0), (901,30), (451,15)],
    [(301,10), (102151,3390), (181,6), (151,5)],
    [(62563299,2069410), (5848201,193230), (4120901,136010), (91,3)],
    [(351605368773852499,11579506138834350), (11551,380), (304560297142335,10008472361032), (768555217,25229061)],
    [(61,2), (1072400673,35127652), (3034565,99294), (5201,170)],
    [(17151,560), (4231,138), (106133,3458), (561799,18285)],
    [(45225786400145,1470417148788), (228151,7410), (202501,6570), (11663,378)],
    [(32080051,1038630), (76759023628799,2482564242480), (16762522330425599,541572514048560), (31,1)],
    [(1923,62), (10085143557001249,324820602522300), (57499,1850), (19601,630)],
    [(215395035859,6915917802), (9863382151,316368130), (488825745235215,15662987185124), (1766319049,56538495)],
    [(118337,3784), (51841,1656), (8837,282), (88805,2831)],
    [(49299,1570), (14549450527,462879684), (881,28), (63,2)],
    [(1135,36), (8553815,271038), (984076901,31150410), (39480499,1248483)],
    [(206869247,6535248), (27009633024199,852416459730), (14125267563780214605455,445346140255574921748), (127,4)],
    [(3395619,106846), (3222617399,101302110), (4656965,146246), (255,8)],
    [(15155578752298003,475005498176334), (511,16), (1023,32), (32,0)],
    [(1025,32), (513,16), (884307011291,27553987434), (257,8)],
    [(15885,494), (847225,26322), (15404267,478126), (129,4)],
    [(1302499,40350), (192119201,5945940), (3987042510565,123277842162), (104980517,3242859)],
    [(8749,270), (38713200767,1193579112), (3355576256056895,103358645005416), (65,2)],
    [(131836323,4053146), (73738369,2264856), (306917,9418), (685,21)],
    [(23597172197299,722738781870), (11539207,353094), (2948491,90138), (4771081927,145720107)],
    [(3489425,106476), (13449,410), (197,6), (5291,161)],
    [(3185797868403,96851106538), (26900393642040537919999,817041270290926993200), (725,22), (33,1)],
    [(2179,66), (727,22), (14898540581538085,450438047467914), (3959299,119595)],
    [(118097,3564), (199,6), (11382443,342882), (7775,234)],
    [(5055,152), (159150073798980475849,4781200586939013510), (1999,60), (2501,75)],
    [(0,0), (4620799,138320), (4213,126), (126001,3765)],
    [(67,2), (2262200630049,67475787740), (91205,2718), (2351,70)],
    [(381939,11362), (38239443505885447,1136549486236362), (362074049,10752040), (24220799,718620)],
    [(243198723043,7209251214), (2431,72), (906612101,26828010), (561835,16611)],
    [(3447551,101840), (165887,4896), (1184384449,34925592), (577,17)],
    [(1155,34), (34,0), (1157,34), (579,17)],
    [(22616173,663462), (168199,4930), (660427701,19340870), (2281249,66750)],
    [(6499,190), (12320649,359890), (0,0), (4801,140)],
    [(59583,1736), (2024999,58950), (27252587,792682), (27365201,795285)],
    [(6320195,183522), (48599,1410), (69,2), (335473872499,9716739825)],
    [(21647468749,626476750), (415,12), (4206256963502359251599,121525492983646316460), (1351,39)]

  ].flatten

set_option maxRecDepth 8192 in
private theorem verified : check 602 witnesses = true ∧ witnesses.length = 300 := by
  decide +kernel

end PellBound1200

open PellBound1200

theorem OMA.solution :
    OMA.R_oeis_a141399_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D h601 h1200 _hdvd u hu hodd hcond
  rcases Nat.mod_two_eq_zero_or_one D with h0 | h1
  · exact sound u hu hodd hcond 602 witnesses (by omega)
      (by rw [verified.2]; omega) (by omega) verified.1
  · exact (odd_false h1 hodd hcond).elim
