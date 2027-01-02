import OMAReductions.R_oeis_a099119_c2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Codex (gpt-6.3-astra).
-- A099119 offset one, full residual divisor, m > 30.
-- The unused cofactor d of (m-1)! is coprime to m. Thus c contains
-- the whole factorial contribution at every prime dividing m.
-- Except for m = 2p, this forces m² | c. Consecutive integers then
-- distribute the cube of m between two coprime blocks. For m = 2p
-- the two blocks are fixed by parity and the valuations of 2 and p.

namespace OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Exclude adjacent multiples of cubes of complementary coprime factors.
The product of their multipliers is restricted by the factorial quotient. -/
def H1 : Prop :=
  ∀ a b u v d : ℕ, 1 < a → 1 < b → Nat.Coprime a b → 30 < a*b →
    Nat.Coprime (a*b) d →
    (a*b-1).factorial = (a*b)^2 * (u*v) * d →
    a^3*u + 1 ≠ b^3*v

/-- At twice a prime, the full power of two goes to one neighbor and
the prime square to the other. The two possible orders are both excluded. -/
def H2 : Prop :=
  ∀ p t u v d : ℕ, p.Prime → 30 < 2*p →
    Nat.Coprime (2*p) (u*v*d) →
    (2*p-1).factorial = 2^t * p * (u*v*d) →
    ¬ (2^(t+1)*u + 1 = p^2*v ∨ p^2*v + 1 = 2^(t+1)*u)

-- For e ≥ 2, p^(e-1) q is at least 3e for any other prime q.
theorem primePairGrowth {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (j : ℕ) : 3*(j+2) ≤ p^(j+1)*q := by
  have h := hp.two_le
  have h' := hq.two_le
  induction j with
  | zero =>
    rw [pow_one]
    rcases lt_or_gt_of_ne hne with l | l
    · exact le_trans (show 3*(0+2) ≤ 2*3 by decide)
        (Nat.mul_le_mul h (show 3 ≤ q by omega))
    · exact Nat.mul_le_mul (show 3 ≤ p by omega) h'
  | succ j ih =>
    rw [pow_succ p (j+1), mul_right_comm]
    exact le_trans (show 3*(j+1+2) ≤ 3*(j+2)*2 by omega) (Nat.mul_le_mul ih h)

private theorem square_dvd {m : ℕ} (hm : 30 < m)
    (hs : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*q ∣ m)
    (hn : ¬ ∃ p : ℕ, p.Prime ∧ m = 2*p) :
    m^2 ∣ (m-1).factorial := by
  have hm0 : m ≠ 0 := by omega
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hm0)
    (Nat.factorial_ne_zero _)).mp
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hd : p ∣ m
  · obtain ⟨q,hq,hne,hqm⟩ : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ q ∣ m := by
      obtain ⟨r,s,hr,hs',hrs,hdv⟩ := hs
      by_cases e : p = r
      · exact ⟨s,hs',by rw [e]; exact hrs,(dvd_mul_left s r).trans hdv⟩
      · exact ⟨r,hr,e,(dvd_mul_right r s).trans hdv⟩
    have cop : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.mpr (fun d => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
    have hbound : 3 * m.factorization p ≤ m / p := by
      cases he : m.factorization p with
      | zero => simp
      | succ i =>
        have hpow : p^(i+1) ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr he.ge
        have hprod := (cop.pow_left (i+1)).mul_dvd_of_dvd_of_dvd hpow hqm
        have low : p^i*q ≤ m / p := by
          apply (Nat.le_div_iff_mul_le hp.pos).mpr
          rw [mul_right_comm, ← pow_succ]
          exact Nat.le_of_dvd (by omega) hprod
        cases i with
        | zero =>
          rw [pow_zero, one_mul] at low
          have h2 := hq.two_le
          have hnot : m / p ≠ 2 := by
            intro e
            exact hn ⟨p,hp,by rw [← Nat.div_mul_cancel hd, e]⟩
          omega
        | succ j => exact (primePairGrowth hp hq hne j).trans low
    have hv := Nat.factorization_factorial_mul (n := m / p) hp
    rw [Nat.mul_div_cancel' hd] at hv
    have hf : m.factorial = m * (m-1).factorial := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using Nat.factorial_succ (m-1)
    rw [hf, Nat.factorization_mul hm0 (Nat.factorial_ne_zero _), Finsupp.add_apply] at hv
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

-- The exceptional prime occurs exactly once in the old factorial.
private theorem prime_once {p : ℕ} (hp : p.Prime) (hm : 30 < 2*p) :
    ¬ p^2 ∣ (2*p-1).factorial := by
  have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h0 := Nat.factorization_eq_zero_of_not_dvd h
  have hf : (2*p).factorial = 2*p * (2*p-1).factorial := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2*p by omega)] using Nat.factorial_succ (2*p-1)
  have hv := Nat.factorization_factorial_mul (n := 2) hp
  rw [mul_comm p 2, hf, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Nat.factorization_mul (by decide) hp.ne_zero,
      Finsupp.add_apply, hp.factorization_self, show Nat.factorial 2 = 2 by decide, h0] at hv
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
  omega

-- Name the even neighbor A, regardless of which one is smaller.
private theorem exceptional (h : H2) {p c d A B : ℕ} (hp : p.Prime)
    (hm : 30 < 2*p) (hf : (2*p-1).factorial = c*d)
    (hd : Nat.Coprime (2*p) d) (hab : Nat.Coprime A B)
    (he : 2 ∣ A) (ha : ¬ 2*p ∣ A) (heq : A*B = 2*p*c)
    (adj : A+1 = B ∨ B+1 = A) : False := by
  have hcp : Nat.Coprime p A := hp.coprime_iff_not_dvd.mpr (fun hpa =>
    ha ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 => (show 2 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2))).mul_dvd_of_dvd_of_dvd he hpa))
  have hc2 : Nat.Coprime 2 B := hab.coprime_dvd_left he
  have hpc : p ∣ c := by
    apply (Nat.coprime_mul_iff_left.mp hd).2.dvd_of_dvd_mul_right
    rw [← hf]
    exact Nat.dvd_factorial hp.pos (by omega)
  obtain ⟨s,hs⟩ := hpc
  have hs0 : s ≠ 0 := by
    intro hz
    exact Nat.factorial_ne_zero (2*p-1) (by rw [hf, hs, hz, mul_zero, zero_mul])
  obtain ⟨t,w,hw,hodd⟩ := Nat.exists_eq_two_pow_mul_odd hs0
  have eq : A*B = 2^(t+1)*p^2*w := by rw [heq,hs,hodd,pow_succ]; ring
  have da : 2^(t+1) ∣ A := (hc2.pow_left _).dvd_of_dvd_mul_right
    (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have db : p^2 ∣ B := (hcp.pow_left _).dvd_of_dvd_mul_left
    (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨u,hu⟩ := da
  obtain ⟨v,hv⟩ := db
  have huv : u*v = w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(t+1)*p^2 from
      Nat.mul_pos (by positivity) (pow_pos hp.pos _))
    rw [← eq,hu,hv]
    ring
  have hc : Nat.Coprime (2*p) (w*d) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun e => (Nat.not_even_iff_odd.mpr hw) (even_iff_two_dvd.mpr e)), ?_⟩, hd⟩
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨z,hz⟩
    apply prime_once hp hm
    refine ⟨2^t*z*d, ?_⟩
    rw [hf,hs,hodd,hz]
    ring
  apply h p t u v d hp hm (by rwa [huv]) (by rw [hf,hs,hodd,huv]; ring)
  rwa [← hu, ← hv]

private theorem general (h : H1) {m c d k : ℕ} (hm : 30 < m)
    (hf : (m-1).factorial = c*d) (hd : Nat.Coprime m d)
    (hsq : m^2 ∣ (m-1).factorial) (heq : k*(k+1) = m*c)
    (hl : ¬ m ∣ k) (hr : ¬ m ∣ k+1) : False := by
  have hcop : Nat.Coprime k (k+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  let a := Nat.gcd m k
  let b := Nat.gcd m (k+1)
  have hab : a*b = m := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr
    (by rw [heq]; exact dvd_mul_right m c)
  have ak : a ∣ k := Nat.gcd_dvd_right _ _
  have bk : b ∣ k+1 := Nat.gcd_dvd_right _ _
  have ha : 1 < a := by
    by_contra hn
    have ae : a = 1 := by
      have : 0 < a := Nat.gcd_pos_of_pos_left k (by omega : 0 < m)
      omega
    rw [ae, one_mul] at hab
    exact hr (by rw [← hab]; exact bk)
  have hb : 1 < b := by
    by_contra hn
    have be : b = 1 := by
      have : 0 < b := Nat.gcd_pos_of_pos_left (k+1) (by omega : 0 < m)
      omega
    rw [be, mul_one] at hab
    exact hl (by rw [← hab]; exact ak)
  have mc : m^2 ∣ c := (hd.pow_left 2).dvd_of_dvd_mul_right (by rwa [← hf])
  obtain ⟨z,hz⟩ := mc
  have big : k*(k+1) = (a*b)^3*z := by rw [heq,hz,hab]; ring
  have da : a^3 ∣ k := ((hcop.coprime_dvd_left ak).pow_left 3).dvd_of_dvd_mul_right
    (by rw [big,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have db : b^3 ∣ k+1 := ((hcop.symm.coprime_dvd_left bk).pow_left 3).dvd_of_dvd_mul_left
    (by rw [big,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨u,hu⟩ := da
  obtain ⟨v,hv⟩ := db
  have huv : u*v = z := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (a*b)^3 by positivity)
    calc
      (a*b)^3*(u*v) = (a^3*u)*(b^3*v) := by ring
      _ = k*(k+1) := by rw [← hu,← hv]
      _ = _ := big
  exact h a b u v d ha hb ((hcop.coprime_dvd_left ak).coprime_dvd_right bk)
    (by rwa [hab]) (by rwa [hab]) (by rw [hab,hf,hz,huv]) (by rw [← hu,← hv])

theorem main : H1 → H2 → OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m c x hm hc hcop hs hx
  let k := (x-1)/2
  have hxk : x = 2*k+1 := by
    have hodd : x % 2 = 1 := by
      by_contra hn
      obtain ⟨z,hz⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
      rw [hz] at hx
      have : 4*z^2 = 4*(m*c)+1 := by linarith
      omega
    unfold k
    omega
  have heq : k*(k+1) = m*c := by rw [hxk] at hx; nlinarith
  by_contra hn
  have hl : ¬ m ∣ k := fun e => hn (Or.inl (by
    rw [hxk,Nat.add_sub_cancel]; exact Nat.mul_dvd_mul_left 2 e))
  have hr : ¬ m ∣ k+1 := fun e => hn (Or.inr (by
    rw [hxk,show 2*k+1+1 = 2*(k+1) by ring]; exact Nat.mul_dvd_mul_left 2 e))
  have hf := (Nat.mul_div_cancel' hc).symm
  by_cases ex : ∃ p : ℕ, p.Prime ∧ m = 2*p
  · obtain ⟨p,hp,rfl⟩ := ex
    have cop : Nat.Coprime k (k+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
    rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ k*(k+1) by
      rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) with e | e
    · exact exceptional h2 hp hm hf hcop cop e hl heq (.inl rfl)
    · exact exceptional h2 hp hm hf hcop cop.symm e hr
        (by rw [mul_comm,heq]) (.inr rfl)
  · exact general h1 hm hf hcop (square_dvd hm hs ex) heq hl hr

end OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1_H2_R1_H2_R1
