import OMAReductions.R_Erdos891_erdos_891_R2

/-!
# Erdős 891 at k = 2. Prime triples in a bad six-term block

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/891
-- Source: https://erdosproblemaday.com/report/891 (smooth centre observation)

In a bad block the multiple of six is 2^a 3^b. When a ≥ 3 and b ≥ 2
the offsets among ±2, ±3 and ±4 in the block force three primes.
The key is that if L is large, divisible by six and supported on 2 and 3,
then a prime power at distance one from L has exponent one. For exponents
at least three use LTE at both primes. For squares use residues modulo 80.
-/

namespace OMA.R_Erdos891_erdos_891_R2_H1_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.omega

theorem smooth {n : ℕ} (hn : 0 < n) (six : 6 ∣ n) (few : ω n ≤ 2) :
    ∃ a b : ℕ, n = 2^a * 3^b := by
  have card : n.primeFactors.card ≤ 2 := by
    rw [cardDistinctFactors_apply] at few
    rw [← Nat.toFinset_factors, List.card_toFinset]
    exact few
  have sub : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 6) six,hn.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd_trans (by decide : 3 ∣ 6) six,hn.ne'⟩
  have eq := eq_of_subset_of_card_le sub (by simpa using card)
  refine ⟨n.factorization 2,n.factorization 3,?_⟩
  have h := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [← eq] at h
  simpa using h

theorem mod_eighty (c : ℕ) :
    3^c % 80 = 1 ∨ 3^c % 80 = 3 ∨ 3^c % 80 = 9 ∨ 3^c % 80 = 27 := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

theorem adjacent {a b u v : ℕ} (hu : 16 ≤ u)
    (step : u+1 = v ∨ v+1 = u)
    (du : u ∣ 2^a * 3^b) (dv : v ∣ 2^a * 3^b)
    (free : ¬3 ∣ u) : False := by
  have c := (Nat.prime_three.coprime_iff_not_dvd.mpr free).symm.pow_right b
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (c.dvd_of_dvd_mul_right du)
  have he4 : 4 ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [← he]
    exact hu)
  have high : 16 ∣ u := he.symm ▸ (pow_dvd_pow 2 he4)
  have cv := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ v)).symm.pow_right a
  obtain ⟨f,_,hf⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (cv.dvd_of_dvd_mul_left dv)
  have res := mod_eighty f
  rw [← hf] at res
  have five : 5 ∣ u := by omega
  have h := (show Nat.Prime 5 by decide).dvd_of_dvd_pow (he ▸ five : 5 ∣ 2^e)
  exact (by decide : ¬5 ∣ 2) h

theorem no_square {L a b y : ℕ} (big : 1100 ≤ L) (six : 6 ∣ L)
    (sm : L ∣ 2^a * 3^b) (near : y^2+1 = L ∨ y^2 = L+1) : False := by
  have mod3 : y^2 % 3 = 0 ∨ y^2 % 3 = 1 := by
    rw [sq,Nat.mul_mod]
    have := Nat.mod_lt y (by decide : 0 < 3)
    generalize y%3 = r at *
    interval_cases r <;> decide
  have eq : y^2 = L+1 := by omega
  have odd : ¬ 2 ∣ y := fun h => by
    have := dvd_pow h (by decide : 2 ≠ 0)
    omega
  obtain ⟨u,eu⟩ : ∃ u, y = 2*u+1 := ⟨y/2,by omega⟩
  have lo : 16 ≤ u := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : y ≤ 31) 2
    omega
  have prod : L = 4*u*(u+1) := by rw [eu] at eq; nlinarith
  have du : u ∣ 2^a * 3^b := by
    apply dvd_trans _ sm
    rw [prod]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dv : u+1 ∣ 2^a * 3^b := dvd_trans (by rw [prod]; exact dvd_mul_left _ _) sm
  by_cases h : 3 ∣ u
  · exact adjacent (by omega) (Or.inr rfl) dv du (by omega)
  · exact adjacent lo (Or.inl rfl) du dv h

theorem power_growth {x : ℕ} (hx : 5 ≤ x) {k : ℕ} (hk : 3 ≤ k) :
    (x^2-1)*k+1 < x^k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith [Nat.sub_le (x^2) 1, Nat.pow_le_pow_left hx 2,
      Nat.mul_le_mul_right (x^2) hx]
  | succ k h ih =>
    rw [pow_succ x k]
    have h1 : x^2-1 ≤ (x^2-1)*k := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith [Nat.mul_le_mul_left (x^k) hx]

theorem lte_bound {x k L a b : ℕ} (hx : 5 ≤ x) (h2 : ¬2 ∣ x) (h3 : ¬3 ∣ x)
    (hk : 0 < k) (sm : L ∣ 2^a * 3^b)
    (near : x^k+1 = L ∨ x^k = L+1) : L ∣ (x^2-1)*k := by
  have large : 1 < x^2 := by nlinarith
  have pos : x^2-1 ≠ 0 := by omega
  have xn : 1 < x^(2*k) := Nat.one_lt_pow (by omega) (by omega)
  have dn : L ∣ x^(2*k)-1 := by
    rw [mul_comm 2 k,pow_mul]
    have r := Nat.pow_two_sub_pow_two (x^k) 1
    rw [one_pow] at r
    rw [r]
    rcases near with h | h
    · exact dvd_mul_of_dvd_left (by rw [h]) _
    · exact dvd_mul_of_dvd_right (by simp [h]) _
  have dm : (x^2-1)*k ≠ 0 := mul_ne_zero pos hk.ne'
  have dt : x^(2*k)-1 ≠ 0 := by omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp dj
  by_cases z : j = 0
  · simp [z]
  have dp := hp.dvd_mul.mp (dvd_trans (dvd_pow_self p z) (dvd_trans dj sm))
  have which : p = 2 ∨ p = 3 := by
    rcases dp with h|h
    · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
    · exact Or.inr ((Nat.prime_three.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  have : Fact p.Prime := ⟨hp⟩
  have hh := (padicValNat_dvd_iff_le dt).mp (dvd_trans dj dn)
  rw [padicValNat_dvd_iff_le dm,padicValNat.mul pos hk.ne']
  rcases which with rfl | rfl
  · have u := padicValNat.pow_two_sub_one (by omega : 1 < x) h2
      (by omega : 2*k ≠ 0) (even_two_mul k)
    have v := padicValNat.pow_two_sub_one (by omega : 1 < x) h2
      (by decide : 2 ≠ 0) (by decide : Even 2)
    rw [padicValNat.mul (by decide : 2 ≠ 0) hk.ne'] at u
    omega
  · have sq3 : 3 ∣ x^2-1 := by
      have m : x^2 % 3 = 1 := by
        rw [sq,Nat.mul_mod]
        rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with h|h <;> rw [h]
      omega
    have u := padicValNat.pow_sub_pow (by decide : Odd 3) large sq3
      (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hk.ne'
    rw [one_pow,← pow_mul] at u
    exact hh.trans_eq u

theorem neighbor_prime {L a b t : ℕ} (big : 1100 ≤ L) (six : 6 ∣ L)
    (sm : L ∣ 2^a * 3^b) (near : t+1 = L ∨ t = L+1)
    (pp : IsPrimePow t) : t.Prime := by
  obtain ⟨x,k,hx,hk,rfl⟩ := (isPrimePow_nat_iff t).mp pp
  have two : ¬2 ∣ x := fun h => by
    have := dvd_pow h hk.ne'
    omega
  have three : ¬3 ∣ x := fun h => by
    have := dvd_pow h hk.ne'
    omega
  have large : 5 ≤ x := by have := hx.two_le; omega
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h|h|h
  · simpa [h] using hx
  · subst k
    exact (no_square big six sm near).elim
  · have hsq : 1 < x^2 := by nlinarith
    have u := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < x^2-1) hk)
      (lte_bound large two three hk sm near)
    have v := power_growth large h
    omega

theorem strip {L a b t d : ℕ} (big : 1100 ≤ L) (six : 6 ∣ L)
    (sm : L ∣ 2^a * 3^b) (near : t+1 = L ∨ t = L+1)
    (hd : 1 < d) (ds : d ∣ 6^2) (few : ω (d*t) ≤ 2) : t.Prime := by
  have co : L.Coprime t := by
    rcases near with h | h
    · rw [← h]
      rw [Nat.coprime_comm,Nat.coprime_self_add_right]
      simp
    · rw [h]
      rw [Nat.coprime_self_add_right]
      simp
  have cop := ((co.of_dvd_left six).pow_left 2).of_dvd_left ds
  rw [cardDistinctFactors_mul cop] at few
  have u := cardDistinctFactors_pos.mpr hd
  have v := cardDistinctFactors_pos.mpr (by omega : 1 < t)
  exact neighbor_prime big six sm near (cardDistinctFactors_eq_one_iff.mp (by omega))

theorem shifted {R a b d : ℕ} (big : 4400 ≤ R) (sm : R = 2^a * 3^b)
    (div : 6*d ∣ R) (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    (ω (R+d) ≤ 2 → (R/d+1).Prime) ∧ (ω (R-d) ≤ 2 → (R/d-1).Prime) := by
  have pos : 1 < d := by omega
  have ds : d ∣ 6^2 := by rcases hd with rfl|rfl|rfl <;> decide
  have dv : d ∣ R := dvd_trans (dvd_mul_left _ _) div
  have eq := Nat.mul_div_cancel' dv
  have dl : R/d ∣ 2^a * 3^b := ⟨d,by rw [← sm,mul_comm,eq]⟩
  have lo : 1100 ≤ R/d := by rcases hd with rfl|rfl|rfl <;> omega
  have six : 6 ∣ R/d := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < d)
    rw [eq,mul_comm d]
    exact div
  constructor
  · intro h
    apply strip lo six dl (Or.inr rfl) pos ds
    rwa [mul_add,mul_one,eq]
  · intro h
    apply strip lo six dl (Or.inl (by omega)) pos ds
    rwa [Nat.mul_sub,mul_one,eq]

theorem avoid_five {p : ℕ} (hp : p.Prime) (big : 5 < p) : ¬5 ∣ p :=
  fun h => big.ne ((hp.eq_one_or_self_of_dvd 5 h).resolve_left (by decide))

theorem interior {n R a b : ℕ} (big : 4400 ≤ R) (sm : R = 2^a * 3^b)
    (div : 72 ∣ R) (mem : R ∈ Ico n (n+6))
    (bad : ∀ t ∈ Ico n (n+6), ω t ≤ 2) :
    (R%5 = 1 ∨ R%5 = 4) ∧
    (((R/2+1).Prime ∧ (R/3+1).Prime ∧ (R/4+1).Prime) ∨
     ((R/2-1).Prime ∧ (R/2+1).Prime ∧ (R/3+1).Prime) ∨
     ((R/2-1).Prime ∧ (R/2+1).Prime ∧ (R/3-1).Prime) ∨
     ((R/2-1).Prime ∧ (R/3-1).Prime ∧ (R/4-1).Prime)) := by
  obtain ⟨s,t⟩ := mem_Ico.mp mem
  have two := shifted (d := 2) big sm (by omega) (by decide)
  have three := shifted (d := 3) big sm (by omega) (by decide)
  have four := shifted (d := 4) big sm (by omega) (by decide)
  have p2 (h : R+2 < n+6) := two.1 (bad _ (mem_Ico.mpr (by omega)))
  have m2 (h : n ≤ R-2) := two.2 (bad _ (mem_Ico.mpr (by omega)))
  have p3 (h : R+3 < n+6) := three.1 (bad _ (mem_Ico.mpr (by omega)))
  have m3 (h : n ≤ R-3) := three.2 (bad _ (mem_Ico.mpr (by omega)))
  constructor
  · have nz : ¬5 ∣ R := by
      rw [sm]
      intro h
      have f : Nat.Prime 5 := by decide
      rcases f.dvd_mul.mp h with h | h
      · exact (by decide : ¬5 ∣ 2) (f.dvd_of_dvd_pow h)
      · exact (by decide : ¬5 ∣ 3) (f.dvd_of_dvd_pow h)
    have h2 : R%5 ≠ 2 := by
      intro h
      by_cases e : n ≤ R-2
      · exact avoid_five (m2 e) (by omega) (by omega)
      · exact avoid_five (p3 (by omega)) (by omega) (by omega)
    have h3 : R%5 ≠ 3 := by
      intro h
      by_cases e : n ≤ R-3
      · exact avoid_five (m3 e) (by omega) (by omega)
      · exact avoid_five (p2 (by omega)) (by omega) (by omega)
    omega
  · by_cases lo : R ≤ n+1
    · exact Or.inl ⟨p2 (by omega), p3 (by omega),four.1 (bad _ (mem_Ico.mpr (by omega)))⟩
    right
    by_cases mid : R = n+2
    · exact Or.inl ⟨m2 (by omega),p2 (by omega),p3 (by omega)⟩
    right
    by_cases last : R = n+3
    · exact Or.inl ⟨m2 (by omega),p2 (by omega),m3 (by omega)⟩
    exact Or.inr ⟨m2 (by omega),m3 (by omega),four.2 (bad _ (mem_Ico.mpr (by omega)))⟩

/-- Boundary families with a = 1 or 2, or b = 1. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ R ∈ Ico n (n+6), 6 ∣ R → ¬72 ∣ R →
    (∃ a b : ℕ, R = 2^a * 3^b) → ∃ t ∈ Ico n (n+6), 2 < ω t

/-- Exclude four triples of primes for the remaining smooth centres. -/
def H2 : Prop :=
  ∀ᶠ R : ℕ in atTop, 72 ∣ R → (∃ a b : ℕ, R = 2^a * 3^b) → (R%5 = 1 ∨ R%5 = 4) →
    ¬ (((R/2+1).Prime ∧ (R/3+1).Prime ∧ (R/4+1).Prime) ∨
       ((R/2-1).Prime ∧ (R/2+1).Prime ∧ (R/3+1).Prime) ∨
       ((R/2-1).Prime ∧ (R/2+1).Prime ∧ (R/3-1).Prime) ∨
       ((R/2-1).Prime ∧ (R/3-1).Prime ∧ (R/4-1).Prime))

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_R2.H1 := by
  intro boundary triples
  obtain ⟨N,hN⟩ := eventually_atTop.1 triples
  have size : (∏ i ∈ range 2, Nat.nth Nat.Prime i) = 6 := by
    rw [prod_range_succ,prod_range_succ,prod_range_zero,Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
    decide
  unfold OMA.R_Erdos891_erdos_891_R2.H1
  rw [size]
  filter_upwards [boundary, eventually_ge_atTop (max 4400 N)] with n bound hn
  let R := 6*((n+5)/6)
  have mem : R ∈ Ico n (n+6) := mem_Ico.mpr (by unfold R; omega)
  have low := (mem_Ico.mp mem).1
  have h := max_le_iff.mp hn
  have six : 6 ∣ R := dvd_mul_right _ _
  by_contra! bad
  obtain ⟨a,b,sm⟩ := smooth (by omega : 0 < R) six (bad _ mem)
  by_cases div : 72 ∣ R
  · obtain ⟨res,pat⟩ := interior (by omega) sm div mem bad
    exact hN R (by omega) div ⟨a,b,sm⟩ res pat
  · obtain ⟨t,ht,gt⟩ := bound R mem six div ⟨a,b,sm⟩
    exact gt.not_ge (bad _ ht)

end OMA.R_Erdos891_erdos_891_R2_H1_R1
