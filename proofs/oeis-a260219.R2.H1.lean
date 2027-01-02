import OMAReductions.R_oeis_a260219_R2

open Finset

-- The second difference detects 2a. For p = 2 only the first two samples are needed.
private lemma good_sample (a b c : ℤ) (hg : Int.gcd (Int.gcd a b) c = 1)
    (ho : Odd (a+b) ∨ Odd c) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ¬ (p:ℤ) ∣ a*(t:ℤ)^2 + b*t + c := by
  by_contra! h
  have hc : (p:ℤ) ∣ c := by simpa using h 0
  have hab : (p:ℤ) ∣ a+b := by simpa using dvd_sub (h 1) hc
  have hn : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp
      (show (p:ℤ) ∣ ↑(2:ℕ) by simpa using hd))
    have he : p = 2 := by have := hp.two_le; omega
    subst p
    rcases ho with ⟨k,hk⟩ | ⟨k,hk⟩ <;> norm_num at hc hab <;> omega
  have h2a : (p:ℤ) ∣ 2*a := by
    have hh := dvd_sub (dvd_sub (h 2) hc) (dvd_mul_of_dvd_right hab (2:ℤ))
    rw [show 2*a = (a*(↑(2:ℕ):ℤ)^2+b*↑(2:ℕ)+c-c)-2*(a+b) by push_cast; ring]
    exact hh
  have ha := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h2a).resolve_left hn
  have hb : (p:ℤ) ∣ b := by simpa using dvd_sub hab ha
  have := Int.dvd_gcd (Int.dvd_coe_gcd ha hb) hc
  exact hp.not_dvd_one (hg ▸ this)

theorem OMA.solution : OMA.R_oeis_a260219_R2.H1 := by
  intro a b c hg ho s hs
  choose! t ht using good_sample a b c hg ho
  have hn : ∀ p ∈ s, p ≠ 0 := fun p hp => (hs p hp).ne_zero
  have hpair : (s : Set ℕ).Pairwise Nat.Coprime :=
    fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  let r := Nat.chineseRemainderOfFinset t id s hn hpair
  refine ⟨r.val, Nat.chineseRemainderOfFinset_lt_prod t id hn hpair, ?_⟩
  intro j p hp
  have hz : (∏ l ∈ s, l) * j ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_prod_of_mem id hp) j)
  have he : (↑(r.val + (∏ l ∈ s, l) * j) : ℤ) ≡ ↑(t p) [ZMOD (p:ℤ)] := by
    rw [Int.natCast_modEq_iff]
    simpa using (r.property p hp).add hz
  exact fun hd => ht p (hs p hp)
    ((((he.pow 2).mul_left a).add (he.mul_left b)).add_right c |>.dvd_iff.mp hd)


