import OMAReductions.R_oeis_a064709_R2_H3_R1_H1_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A064709
-- Credit: @PythonProgrammer77 for the prime and coprimality hypotheses of the parent.
/-!
The two-prime conditions on N−1 and N+1 force very specific prime powers.
In particular, N+1 is not a square modulo 5. Its prime other than 7 must
occur to odd exponent, and be 1 or 7 modulo 24. This rules out 11.
For a = 7 mod 30, a sieve on b modulo 5 now eliminates every possibility.
The remaining tasks concern the two possible residues of the prime next to 7.
-/

namespace OMA.R_oeis_a064709_R2_H3_R1_H1_R2_H2_R1

private theorem cycle_mod (x k m d : ℕ) (h : x^d%m=1) :
    x^k%m = x^(k%d)%m := by
  conv_lhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul, Nat.mul_mod,
    Nat.pow_mod (x^d), h, one_pow]
  simp

private theorem support_pair {m p : ℕ} (hm : m ≠ 0) (hc : m.primeFactors.card = 2)
    (hp : p.Prime) (hd : p ∣ m) :
    ∃ q e f : ℕ, q.Prime ∧ q ≠ p ∧ 0 < e ∧ 0 < f ∧ q ∣ m ∧
      m.primeFactors = {p,q} ∧ m = p^e * q^f := by
  have pm := Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩
  have ex : ∃ q : ℕ, p ≠ q ∧ m.primeFactors = {p,q} := by
    obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp hc
    rw [h, Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with rfl | rfl
    · exact ⟨_,hxy,h⟩
    · exact ⟨_,hxy.symm,h.trans (Finset.pair_comm _ _)⟩
  obtain ⟨q,hq,E⟩ := ex
  have qm : q ∈ m.primeFactors := by rw [E]; simp
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp qm
  refine ⟨q,_,_,pr,hq.symm,hp.factorization_pos_of_dvd hm hd,
    pr.factorization_pos_of_dvd hm dvd,dvd,E,?_⟩
  have h := Nat.prod_primeFactors_pow_factorization hm
  rw [E, Finset.prod_insert (by simpa using hq), Finset.prod_singleton] at h
  exact h

private theorem unit_sq {m q : ℕ} (hd : q ∣ m) (hm : m%24 = 1 ∨ m%24 = 23) :
    q^2%24 = 1 := by
  have h2 : ¬ 2 ∣ q := fun h => by have := h.trans hd; omega
  have h3 : ¬ 3 ∣ q := fun h => by have := h.trans hd; omega
  have small : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val^2%24 = 1 := by decide
  rw [Nat.pow_mod]
  exact small ⟨q%24,by omega⟩ (by dsimp; omega) (by dsimp; omega)

private theorem odd_exp {p q e f m : ℕ} (hp : p = 5 ∨ p = 7)
    (hd : q ∣ m) (hm : m%24 = 1 ∨ m%24 = 23)
    (hs : m%24 = 1 → m%5 = 2) (he : m = p^e*q^f) :
    f%2 = 1 ∧ m%24 = (p^(e%2) * q)%24 := by
  have sp : p^2%24 = 1 := by rcases hp with rfl | rfl <;> decide
  have sq := unit_sq hd hm
  have E : m%24 = (p^(e%2) * q^(f%2))%24 := by
    rw [he, Nat.mul_mod, cycle_mod p e 24 2 sp, cycle_mod q f 24 2 sq, ← Nat.mul_mod]
  by_cases hf : f%2 = 1
  · rw [hf, pow_one] at E
    exact ⟨hf,E⟩
  have f0 : f%2 = 0 := by omega
  rw [f0,pow_zero,mul_one] at E
  have e0 : e%2 = 0 := by
    by_contra h
    rw [show e%2 = 1 by omega, pow_one] at E
    omega
  rw [e0,pow_zero] at E
  have h := hs E
  let t := p^(e/2) * q^(f/2)
  have ht : m = t^2 := by
    unfold t
    rw [mul_pow,← pow_mul,← pow_mul,show e/2*2=e by omega,show f/2*2=f by omega]
    exact he
  rw [ht,Nat.pow_mod] at h
  have bad : ∀ i : Fin 5, i.val^2%5 ≠ 2 := by decide
  exact (bad ⟨t%5,by omega⟩ h).elim

private theorem residues {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b)
    (e : a%12 = b%12) (c : a%12 = 1 ∨ a%12 = 7) :
    2304 < 2^a*3^b ∧ 2^a*3^b%24 = 0 ∧ 2^a*3^b%5 = 1 ∧ 2^a*3^b%7 = 6 := by
  refine ⟨lt_of_lt_of_le (by decide : 2304 < 2^7*3^7)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
      (Nat.pow_le_pow_right (by decide) hb)),?_,?_,?_⟩
  · exact Nat.mod_eq_zero_of_dvd (show 2^3*3^1 ∣ 2^a*3^b from
      Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
  · rw [Nat.mul_mod, cycle_mod 2 a 5 4 (by decide), cycle_mod 3 b 5 4 (by decide)]
    rcases c with h|h
    · rw [show a%4=1 by omega, show b%4=1 by omega]; decide
    · rw [show a%4=3 by omega, show b%4=3 by omega]; decide
  · rw [Nat.mul_mod, cycle_mod 2 a 7 3 (by decide), cycle_mod 3 b 7 6 (by decide),
      show a%3=1 by omega, show b%6=1 by omega]
    decide

private theorem obstruction {p u : ℕ} (hp : u.Prime) (hs : 1 < p) (hu : p < u)
    (h : u%p = 0) : False := by
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem eliminate {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b)
    (e : a%12 = b%12) (c : a%12 = 1 ∨ a%12 = 7)
    (cop : (a-2).Coprime b)
    (um : (2^(a-1)*3^b-1).Prime) (up : (2^(a-1)*3^b+1).Prime)
    (wp : (2^a*3^(b-1)+1).Prime) (no11 : ¬ 11 ∣ 2^a*3^b+1) : a%30 ≠ 7 := by
  intro ar
  have big := (residues ha hb e c).1
  have u : 2^a*3^b = 2*(2^(a-1)*3^b) := by
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have w : 2^a*3^b = 3*(2^a*3^(b-1)) := by
    rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have k : 2^a*3^b%11 = (2^7%11 * (3^(b%5)%11))%11 := by
    rw [Nat.mul_mod, cycle_mod 2 a 11 10 (by decide), cycle_mod 3 b 11 5 (by decide),
      show a%10=7 by omega]
  rcases (show b%5=0 ∨ b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 by omega) with h|h|h|h|h
  · have := Nat.eq_one_of_dvd_coprimes cop (by omega : 5 ∣ a-2) (by omega : 5 ∣ b)
    omega
  · rw [h] at k
    norm_num at k
    omega
  · rw [h] at k
    norm_num at k
    exact obstruction wp (by decide : 1 < 11) (by omega) (by omega)
  · rw [h] at k
    norm_num at k
    exact obstruction um (by decide : 1 < 11) (by omega) (by omega)
  · have r : 2^a*3^b%61 = 2 ∨ 2^a*3^b%61 = 59 := by
      rw [Nat.mul_mod, cycle_mod 2 a 61 60 (by decide), cycle_mod 3 b 61 10 (by decide),
        show b%10=9 by omega]
      rcases (show a%60=7 ∨ a%60=37 by omega) with g|g <;> rw [g] <;> decide
    rcases r with r|r
    · exact obstruction um (by decide : 1 < 61) (by omega) (by omega)
    · exact obstruction up (by decide : 1 < 61) (by omega) (by omega)

/-- The exponent of seven is odd. -/
def H1 : Prop :=
  ∀ a b : ℕ, 7 ≤ a → a ≤ 300 → 7 ≤ b →
    a%12=b%12 → (a%12=1 ∨ a%12=7) → a%20 ≠ 15 → a%48 ≠ 19 → a%30 ≠ 7 →
    a.Coprime b → (a-1).Coprime b → (a-2).Coprime b → a.Coprime (b-1) →
    (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^(a-2)*3^b-1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    ∀ q r d f g j : ℕ, q.Prime → r.Prime → q ≠ 5 → r ≠ 7 →
    0 < d → 0 < g → f%2 = 1 → j%2 = 1 →
    (q%24 = 19 ∨ q%24 = 23) → g%2 = 1 → r%24 = 7 →
    2^a*3^b-1 = 5^d*q^f → 2^a*3^b+1 = 7^g*r^j →
    (2^a*3^b-5).primeFactors.card ≠ 2

/-- The exponent of seven is even. -/
def H2 : Prop :=
  ∀ a b : ℕ, 7 ≤ a → a ≤ 300 → 7 ≤ b →
    a%12=b%12 → (a%12=1 ∨ a%12=7) → a%20 ≠ 15 → a%48 ≠ 19 → a%30 ≠ 7 →
    a.Coprime b → (a-1).Coprime b → (a-2).Coprime b → a.Coprime (b-1) →
    (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^(a-2)*3^b-1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    ∀ q r d f g j : ℕ, q.Prime → r.Prime → q ≠ 5 → r ≠ 7 →
    0 < d → 0 < g → f%2 = 1 → j%2 = 1 →
    (q%24 = 19 ∨ q%24 = 23) → g%2 = 0 → r%24 = 1 →
    2^a*3^b-1 = 5^d*q^f → 2^a*3^b+1 = 7^g*r^j →
    (2^a*3^b-5).primeFactors.card ≠ 2

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_oeis_a064709_R2_H3_R1_H1_R2.H2 := by
  intro h1 h2 a b ha hi hb e c s t c0 c1 c2 c3 um up vm wm wp
  by_contra! h
  obtain ⟨big,m24,m5,m7⟩ := residues ha hb e c
  have lm := h 4 (by decide)
  have lp := h 6 (by decide)
  rw [show 2^a*3^b-5+4 = 2^a*3^b-1 by omega] at lm
  rw [show 2^a*3^b-5+6 = 2^a*3^b+1 by omega] at lp
  obtain ⟨q,d,f,qp,qn,dp,_,qd,_,eq⟩ :=
    support_pair (by omega) lm (by decide : Nat.Prime 5) (by omega)
  obtain ⟨r,g,j,rp,rn,gp,_,rd,sup,er⟩ :=
    support_pair (by omega) lp (by decide : Nat.Prime 7) (by omega)
  obtain ⟨fo,hq⟩ := odd_exp (.inl rfl) qd (by omega) (by omega) eq
  obtain ⟨jo,hr⟩ := odd_exp (.inr rfl) rd (by omega) (by omega) er
  have qr : q%24 = 19 ∨ q%24 = 23 := by
    rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with z|z
    · rw [z,pow_zero,one_mul] at hq
      omega
    · rw [z,pow_one] at hq
      omega
  have rr : g%2 = 1 ∧ r%24 = 7 ∨ g%2 = 0 ∧ r%24 = 1 := by
    rcases (show g%2 = 0 ∨ g%2 = 1 by omega) with z|z
    · rw [z,pow_zero,one_mul] at hr
      omega
    · rw [z,pow_one] at hr
      omega
  have no11 : ¬ 11 ∣ 2^a*3^b+1 := by
    intro hd
    have mem : 11 ∈ (2^a*3^b+1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide,hd,Nat.succ_ne_zero _⟩
    rw [sup,Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have ex := eliminate ha hb e c c2 um up wp no11
  have bad := h 0 (by decide)
  rcases rr with ⟨eg,res⟩|⟨eg,res⟩
  · exact h1 a b ha hi hb e c s t ex c0 c1 c2 c3 um up vm wm wp
      q r d f g j qp rp qn rn dp gp fo jo qr eg res eq er bad
  · exact h2 a b ha hi hb e c s t ex c0 c1 c2 c3 um up vm wm wp
      q r d f g j qp rp qn rn dp gp fo jo qr eg res eq er bad

end OMA.R_oeis_a064709_R2_H3_R1_H1_R2_H2_R1
