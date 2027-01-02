import OMAStatements.S_oeis_a300666_c2

-- Reduction oeis-a300666-c2.R2
-- Credit: @MonMothma1ABY
-- The candidate tuples, residue table method, two-square lifting
-- and bit mask argument build on @huynd2210's oeis-a300666-c2.R1.
-- See also the quartic parametrization by @perturbedmuffin and
-- the separate branch obstructions noted by @PianothShaveck.

/-!
For an admissible pair x,y take m to be the odd part of the positive
remainder. Retain m congruent to 1 mod 4 and prime to 3. Call a prime
inert if it is 3 mod 4. In S(k), every inert prime p dividing m must
be prime to n and satisfy m < p^k.

The product construction in seed starts the sieve. For e > 4, H1
bounds the number of times an inert prime divides m in the interval
p^e ≤ m < p^(e+1), counted over S(e+1). At least 5/7 of that set
survives into S(e), so S(5) is nonempty.

For m in S(5) which fails the two-square criterion, badPair finds
distinct inert divisors p < q with pq dividing m. Thus p² < m.
H1 at e = 4 covers p^4 ≤ m and H2 covers m < p^4. Their combined
cost is at most 2/7 + 7/10 = 69/70 per triple. No cancellation
estimate for composite divisors is needed.
-/

namespace OMA.R_oeis_a300666_c2_R2
open Finset

/-- At most two sevenths as many incidences in one short prime interval
as there are triples left after removing the smaller primes. For e > 4
we only need this when the elementary product construction is too large. -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → (∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) →
  ∀ e : ℕ, 4 ≤ e →
  (e = 4 ∨ n ≤ 2 * (6 * (∏ p ∈ (range (n+1)).filter
    (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n), p))^4) →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
    ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^(e+1)) →
    7 * (∑ t ∈ S, (t.2.2.primeFactors.filter
      (fun p => p%4 = 3 ∧ p^e ≤ t.2.2)).card) ≤ 2*S.card

/-- A separate upper bound for the interval between the fourth and
square roots. There is no sieve inside this interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → (∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
    ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^5) →
    10 * (∑ t ∈ S, (t.2.2.primeFactors.filter
      (fun p => p%4 = 3 ∧ t.2.2 < p^4 ∧ p^2 < t.2.2)).card) ≤ 7 * S.card

lemma charge {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (w : α → ℕ) (h : ∀ t ∈ S, ¬P t → 1 ≤ w t) :
    S.card ≤ (S.filter P).card + ∑ t ∈ S, w t := by
  calc
    S.card = ∑ _t ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ t ∈ S, ((if P t then 1 else 0) + w t) := by
      apply sum_le_sum
      intro t ht
      split
      · omega
      · exact le_trans (h t ht (by assumption)) (by omega)
    _ = _ := by simp [sum_add_distrib]

lemma candidate (n e : ℕ) :
    ∃ S : Finset (ℕ × ℕ × ℕ), ∀ x y m, (x,y,m) ∈ S ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^e := by
  classical
  let P := fun t : ℕ × ℕ × ℕ =>
    ((IsSquare t.1 ∨ IsSquare (2*t.2.1)) ∧ IsSquare (t.1+3*t.2.1) ∧
      t.2.2%4 = 1 ∧ ¬3 ∣ t.2.2 ∧ ∃ a : ℕ, t.1^2+t.2.1^2+2^a*t.2.2 = n) ∧
      ∀ p ∈ t.2.2.primeFactors, p%4 = 3 → ¬p ∣ n ∧ t.2.2 < p^e
  let R := range (n+1)
  refine ⟨(R ×ˢ (R ×ˢ R)).filter P,fun x y m => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨⟨_,_,_,_,a,ha⟩,_⟩
  have hm := Nat.le_mul_of_pos_left m (show 0 < 2^a by positivity)
  have hx : x ≤ x^2 := Nat.le_self_pow (by decide) _
  have hy : y ≤ y^2 := Nat.le_self_pow (by decide) _
  change x^2+y^2+2^a*m=n at ha
  simp only [mem_product,R,mem_range]
  omega

/-- The cost of sieving one interval is at most its prime incidence count. -/
lemma retain (ha : H1) (n : ℕ) (hn : 1048576 ≤ n)
    (hf : ∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) (e : ℕ) (he : 4 ≤ e)
    (hg : e = 4 ∨ n ≤ 2 * (6 * (∏ p ∈ (range (n+1)).filter
    (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n), p))^4)
    (S T : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ x y m, (x,y,m) ∈ S ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^(e+1))
    (hT : ∀ x y m, (x,y,m) ∈ T ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^e) :
    5*S.card ≤ 7*T.card := by
  classical
  let w := fun t : ℕ × ℕ × ℕ =>
    (t.2.2.primeFactors.filter (fun p => p%4 = 3 ∧ p^e ≤ t.2.2)).card
  have h : 7 * (∑ t ∈ S, w t) ≤ 2*S.card := ha n hn hf e he hg S hS
  have hc : S.card ≤ (S.filter (· ∈ T)).card + ∑ t ∈ S, w t := by
    refine charge S (· ∈ T) w ?_
    rintro ⟨x,y,m⟩ hmem hout
    have ht := (hS x y m).mp hmem
    change (x,y,m) ∉ T at hout
    rw [hT, and_iff_right ht.1] at hout
    by_contra! hzero
    apply hout
    intro p hpm h3
    refine ⟨(ht.2 p hpm h3).1, ?_⟩
    by_contra! hpe
    apply hzero.not_ge
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hpm,h3,hpe⟩⟩
  have hle : (S.filter (· ∈ T)).card ≤ T.card :=
    card_le_card fun t ht => (mem_filter.mp ht).2
  omega

-- Use the two diagonal choices from @huynd2210's R1, now with a
-- multiplier g coprime to 6. The parameter t must be strictly positive.
set_option maxHeartbeats 1500000 in
lemma residue (n g : ℕ) (hn : ¬16 ∣ n) (h2 : ¬2 ∣ g) (h3 : ¬3 ∣ g)
    (hg : 2*(6*g)^4 < n) :
    ∃ c t a m : ℕ, (c = 1 ∨ c = 2) ∧ 1 ≤ t ∧ t ≤ 6 ∧
      m%4 = 1 ∧ ¬3 ∣ m ∧ c*(t*g)^4 + 2^a*m = n := by
  have unitTab : ∀ i : Fin 96, ¬2 ∣ i.val → ¬3 ∣ i.val →
      i.val^4%96 = 1 ∨ i.val^4%96 = 49 := by decide +kernel
  have hunit : ∃ j : Fin 2, g^4%96 = 1+48*j.val := by
    have h := unitTab ⟨g%96,Nat.mod_lt _ (by decide)⟩
      (by change ¬2 ∣ g%96; omega) (by change ¬3 ∣ g%96; omega)
    rw [Nat.pow_mod]
    rcases h with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have table : ∀ i : Fin 96, ¬16 ∣ i.val → ∀ j : Fin 2,
      ∃ b : Fin 2, ∃ u : Fin 6,
      let r := (i.val+96-((b.val+1)*((u.val+1)^4*(1+48*j.val)))%96)%96
      (r%12 = 1 ∨ r%12 = 5) ∨ (r%24 = 2 ∨ r%24 = 10) ∨
      (r%48 = 4 ∨ r%48 = 20) ∨ (r = 8 ∨ r = 40) := by decide +kernel
  obtain ⟨j,hj⟩ := hunit
  obtain ⟨b,u,h⟩ := table ⟨n%96,Nat.mod_lt _ (by decide)⟩
    (by change ¬16 ∣ n%96; omega) j
  let c := b.val+1
  let t := u.val+1
  let d := c*(t*g)^4
  have hc : c = 1 ∨ c = 2 := by unfold c; omega
  have ht : t ≤ 6 := by unfold t; omega
  have hd : d < n := by
    have hc' : c ≤ 2 := by omega
    unfold d
    apply lt_of_le_of_lt _ hg
    gcongr
  have hmod : d%96 = (c*(t^4*(1+48*j.val)))%96 := by
    have hge : g^4 ≡ 1+48*j.val [MOD 96] := by
      change g^4%96=(1+48*j.val)%96
      omega
    unfold d
    rw [mul_pow]
    exact (hge.mul_left _).mul_left _
  have hr : (n%96+96-(c*(t^4*(1+48*j.val)))%96)%96 = (n-d)%96 := by omega
  dsimp only at h
  unfold c t at hr
  rw [hr] at h
  have ht1 : 1 ≤ t := by unfold t; omega
  rcases h with h|h|h|h
  · exact ⟨c,t,0,n-d,hc,ht1,ht,by omega,by omega,by change d+1*(n-d)=n; omega⟩
  · exact ⟨c,t,1,(n-d)/2,hc,ht1,ht,by omega,by omega,by change d+2*((n-d)/2)=n; omega⟩
  · exact ⟨c,t,2,(n-d)/4,hc,ht1,ht,by omega,by omega,by change d+4*((n-d)/4)=n; omega⟩
  · exact ⟨c,t,3,(n-d)/8,hc,ht1,ht,by omega,by omega,by change d+8*((n-d)/8)=n; omega⟩

/-- Make a residual without any of the small inert primes. Include in
g each relevant prime not dividing n. At the remaining primes the
nonzero multiplier forces the shift to be a unit. -/
lemma seed (n e : ℕ) (hn : ¬16 ∣ n)
    (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ x y m, (x,y,m) ∈ S ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^e)
    (hb : 2 * (6 * (∏ p ∈ (range (n+1)).filter
    (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n), p))^4 < n) : S.Nonempty := by
  let P := (range (n+1)).filter
    (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n)
  let g := ∏ p ∈ P, p
  have div (p : ℕ) (hp : p.Prime) : p ∣ g ↔ p ∈ P := by
    constructor
    · intro h
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun a : ℕ => a)).mp h
      have he : p = q := ((Nat.dvd_prime (mem_filter.mp hq).2.1).mp hpq).resolve_left hp.ne_one
      rwa [he]
    · exact fun h => dvd_prod_of_mem (fun a : ℕ => a) h
  have h2 : ¬2 ∣ g := fun h => by
    have hv : 7 ≤ 2 := (mem_filter.mp ((div 2 Nat.prime_two).mp h)).2.2.1
    omega
  have h3 : ¬3 ∣ g := fun h => by
    have hv : 7 ≤ 3 := (mem_filter.mp ((div 3 Nat.prime_three).mp h)).2.2.1
    omega
  obtain ⟨c,t,a,m,hc,ht,ht',hm,hm3,he⟩ := residue n g hn h2 h3 hb
  have hrough : ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^e := by
    intro p hpm h4
    obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hpm
    have h7 : 7 ≤ p := by
      have : p ≠ 3 := by rintro rfl; contradiction
      omega
    have hmle : m ≤ n := by
      have := Nat.le_mul_of_pos_left m (show 0 < 2^a by positivity)
      omega
    have hm' := dvd_mul_of_dvd_right hd (2^a)
    have hpn : ¬p ∣ n := by
      intro hpn
      have hq : p ∣ c*(t*g)^4 := (Nat.dvd_add_iff_left hm').mpr (by rwa [he])
      have hc' : ¬p ∣ c := fun h => by
        have := Nat.le_of_dvd (show 0 < c by omega) h
        omega
      have htg := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hq).resolve_left hc')
      have hg := (hp.dvd_mul.mp htg).resolve_left (fun h => by
        have := Nat.le_of_dvd ht h
        omega)
      exact (mem_filter.mp ((div p hp).mp hg)).2.2.2.2.2 hpn
    refine ⟨hpn,?_⟩
    by_contra! hle
    have hg : p ∣ g := (div p hp).mpr (mem_filter.mpr
        ⟨mem_range.mpr (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd; omega),
          hp,h7,h4,hle.trans hmle,hpn⟩)
    apply hpn
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_right hg t) (by decide : 4 ≠ 0)) c) hm'
  rcases hc with rfl|rfl
  · refine ⟨((t*g)^2,0,m),(hS _ _ _).mpr ⟨⟨Or.inl ⟨t*g,by ring⟩,
      ⟨t*g,by ring⟩,hm,hm3,a,?_⟩,hrough⟩⟩
    rw [← he]
    ring
  · refine ⟨((t*g)^2,(t*g)^2,m),(hS _ _ _).mpr ⟨⟨Or.inl ⟨t*g,by ring⟩,
      ⟨2*(t*g),by ring⟩,hm,hm3,a,?_⟩,hrough⟩⟩
    rw [← he]
    ring

lemma nonemptyFive (ha : H1) (n : ℕ) (hn : 1048576 ≤ n)
    (hf : ∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ x y m, (x,y,m) ∈ T ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^5) : T.Nonempty := by
  have h16 : ¬16 ∣ n := hf 2 (by decide)
  have descend (k : ℕ) : ∀ (e : ℕ), e+k = n+5 → 5 ≤ e →
      ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^e) → S.Nonempty := by
    induction k with
    | zero =>
      intro e he _ S hS
      have hempty : (range (n+1)).filter
          (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_,_,h7,_,hp',_⟩ := mem_filter.mp hp
        have hlt : n < 2^n := Nat.lt_two_pow_self
        have hle : 2^n ≤ p^e := by gcongr <;> omega
        omega
      apply seed n e h16 S hS
      rw [hempty,prod_empty]
      omega
    | succ k ih =>
      intro e he he5 S hS
      by_cases h : 2 * (6 * (∏ p ∈ (range (n+1)).filter
          (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n), p))^4 < n
      · exact seed n e h16 S hS h
      obtain ⟨U,hU⟩ := candidate n (e+1)
      have hpos := card_pos.mpr (ih (e+1) (by omega) (by omega) U hU)
      have hr := retain ha n hn hf e (by omega) (Or.inr (Nat.le_of_not_lt h)) U S hU hS
      exact card_pos.mp (by omega)
  exact descend n 5 (by omega) le_rfl T hT

lemma badPrime (m : ℕ) (hm : m % 4 = 3) : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, d, e⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases h3 : p % 4 = 3
    · exact ⟨p, hp, h3, d, e⟩
    have hd : d < m := by
      have hm0 : m ≠ 0 := by omega
      have hd0 : d ≠ 0 := by rintro rfl; simp at e; contradiction
      have := Nat.mul_le_mul_right d hp.two_le
      omega
    rw [e, Nat.mul_mod] at hm
    have h1 : p % 4 = 1 := by
      have h := Nat.mod_lt p (by decide : 0 < 4)
      generalize p % 4 = a at *
      interval_cases a <;> omega
    rw [h1, one_mul, Nat.mod_mod] at hm
    obtain ⟨q, hq, hq3, hqd⟩ := ih d hd hm
    exact ⟨q, hq, hq3, hqd.trans (by rw [e]; exact dvd_mul_left _ _)⟩

lemma badPair (m : ℕ) (hm : m % 4 = 1)
    (no : ¬ ∃ z w : ℕ, m = z^2 + w^2) :
    ∃ p q : ℕ, p.Prime ∧ p % 4 = 3 ∧ q.Prime ∧ q % 4 = 3 ∧ p < q ∧ p*q ∣ m := by
  have hne : m ≠ 0 := by omega
  rw [Nat.eq_sq_add_sq_iff] at no
  push Not at no
  obtain ⟨p, hpm, hp3, hodd⟩ := no
  have hp := (Nat.mem_primeFactors.mp hpm).1
  let : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p m
  have hdv : p^v ∣ m := (padicValNat_dvd_iff_le hne).mpr le_rfl
  obtain ⟨d, hd⟩ := hdv
  have hpd : ¬ p ∣ d := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) hne
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hd.symm)
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hodd
  change v = 2*k+1 at hk
  have hpv : (p^v) % 4 = 3 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, hp3]
    have h : p^2 ≡ 1 [MOD 4] := by
      change p^2%4 = 1%4
      rw [Nat.pow_mod, hp3]
    have he : (p^2)^k % 4 = 1 % 4 := by
      change (p^2)^k ≡ 1 [MOD 4]
      simpa using h.pow k
    rw [he]
  have hd3 : d % 4 = 3 := by
    rw [hd, Nat.mul_mod, hpv] at hm
    omega
  obtain ⟨q,hq,hq3,hqd⟩ := badPrime d hd3
  have hnq : p ≠ q := by rintro rfl; contradiction
  have hdv : p*q ∣ m := by
    rw [hd]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) hqd
  rcases lt_or_gt_of_ne hnq with h|h
  · exact ⟨p,q,hp,hp3,hq,hq3,h,hdv⟩
  · exact ⟨q,p,hq,hq3,hp,hp3,h,by rwa [mul_comm]⟩

/-- At least one in seventy sifted triples has a two-square residual.
Charge a failed residual to the smaller of the two obstructing primes.
This prime lies strictly below the square root. -/
lemma gain (ha : H1) (hb : H2) (n : ℕ) (hn : 1048576 ≤ n)
    (hf : ∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n)
    (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ x y m, (x,y,m) ∈ S ↔
      ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
      ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^5)
    (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ t, P t ↔ ∃ z w : ℕ, t.2.2 = z^2+w^2) :
    S.card ≤ 70*(S.filter P).card := by
  let f := fun t : ℕ × ℕ × ℕ =>
    (t.2.2.primeFactors.filter (fun p => p%4 = 3 ∧ p^4 ≤ t.2.2)).card
  let g := fun t : ℕ × ℕ × ℕ =>
    (t.2.2.primeFactors.filter (fun p => p%4 = 3 ∧ t.2.2 < p^4 ∧ p^2 < t.2.2)).card
  have ha' : 7*(∑ t ∈ S, f t) ≤ 2*S.card := ha n hn hf 4 le_rfl (Or.inl rfl) S hS
  have hb' : 10*(∑ t ∈ S, g t) ≤ 7*S.card := hb n hn hf S hS
  have hc : S.card ≤ (S.filter P).card + ∑ t ∈ S, (f t + g t) := by
    refine charge S P (fun t => f t + g t) ?_
    rintro ⟨x,y,m⟩ ht hno
    rw [hP] at hno
    have hm := ((hS x y m).mp ht).1.2.2.1
    obtain ⟨p,q,hp,hp3,_,_,hpq,hd⟩ := badPair m hm hno
    have hpm : p ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p q).trans hd,by omega⟩
    have hlt : p^2 < m := by
      rw [sq]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpq hp.pos)
        (Nat.le_of_dvd (by omega) hd)
    rcases le_or_gt (p^4) m with h|h
    · have hpos : 0 < f (x,y,m) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpm,hp3,h⟩⟩
      omega
    · have hpos : 0 < g (x,y,m) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpm,hp3,h,hlt⟩⟩
      omega
  rw [sum_add_distrib] at hc
  omega

-- The bit mask argument is adapted from the A300666-c2 R1 reduction
-- by @huynd2210. The 73 witnesses below cover a larger initial interval.
/-- Recover a summand from a set bit of a union of shifted masks. -/
lemma unpack (v n : ℕ) (s : List ℕ)
    (h : (s.foldr (fun a z => (v <<< a) ||| z) 0).testBit n = true) :
    ∃ a ∈ s, ∃ m : ℕ, v.testBit m = true ∧ a+m=n := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hl,hb⟩|hs
    · exact ⟨a,List.mem_cons_self,n-a,hb,by omega⟩
    obtain ⟨b,hb,m,hm,he⟩ := ih hs
    exact ⟨b,List.mem_cons_of_mem _ hb,m,hm,he⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
/-- Kernel check of all inputs below 1048576. The list stores (x,y,a,b)
with either x or 2y equal to a² and with x+3y=b². Combining a list
of squares with itself constructs the two-square mask. -/
lemma initial (n : ℕ) (hn : n < 1048576) :
    ∃ x y z w : ℕ, z ≤ w ∧ (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧
      x^2+y^2+z^2+w^2=n := by
  let L : List (ℕ × ℕ × ℕ × ℕ) :=
    [(0, 0, 0, 0), (1, 5, 1, 4), (3, 2, 2, 3), (106, 50, 10, 16),
     (9, 105, 3, 18), (100, 0, 10, 10), (121, 93, 11, 20), (25, 8, 5, 7),
     (4, 132, 2, 20), (36, 0, 6, 6), (49, 49, 7, 14), (40, 8, 4, 8),
     (9, 45, 3, 12), (1, 33, 1, 10), (76, 8, 4, 10), (16, 0, 4, 4),
     (0, 3, 0, 3), (30, 2, 2, 6), (4, 4, 2, 4), (1, 1, 1, 2),
     (108, 72, 12, 18), (16, 80, 4, 16), (235, 18, 6, 17), (120, 8, 4, 12),
     (64, 44, 8, 14), (27, 18, 6, 9), (0, 48, 0, 12), (169, 105, 13, 22),
     (12, 8, 4, 6), (160, 288, 24, 32), (1, 85, 1, 16), (40, 72, 12, 16),
     (4, 0, 2, 2), (121, 56, 11, 17), (184, 200, 20, 28), (64, 0, 8, 8),
     (9, 9, 3, 6), (172, 8, 4, 14), (304, 32, 8, 20), (169, 285, 13, 32),
     (160, 32, 8, 16), (36, 36, 6, 12), (0, 12, 0, 6), (361, 221, 19, 32),
     (64, 320, 8, 32), (48, 32, 8, 12), (0, 192, 0, 24), (10, 18, 6, 8),
     (1, 96, 1, 17), (4, 20, 2, 8), (256, 0, 16, 16), (144, 144, 12, 24),
     (67, 18, 6, 11), (324, 192, 18, 30), (121, 185, 11, 26), (144, 0, 12, 12),
     (640, 128, 16, 32), (324, 660, 18, 48), (46, 18, 6, 10), (16, 16, 4, 8),
     (192, 128, 16, 24), (10, 2, 2, 4), (81, 0, 9, 9), (64, 64, 8, 16),
     (64, 240, 8, 28), (16, 60, 4, 14), (19, 2, 2, 5), (64, 12, 8, 10),
     (100, 52, 10, 16), (64, 112, 8, 20), (256, 256, 16, 32), (480, 32, 8, 24),
     (256, 448, 16, 40)]
  have ok : ∀ q ∈ L, (q.1=q.2.2.1^2 ∨ 2*q.2.1=q.2.2.1^2) ∧
      q.1+3*q.2.1=q.2.2.2^2 := by
    unfold L
    decide +kernel
  let A := L.map (fun q => q.1^2 + q.2.1^2)
  let B := (List.range 1024).map (fun i => i^2)
  let U := B.foldr (fun a z => ((1:ℕ) <<< a) ||| z) 0
  let V := B.foldr (fun a z => (U <<< a) ||| z) 0
  let W := A.foldr (fun a z => (V <<< a) ||| z) 0
  have full : W % 2^1048576 = 2^1048576-1 := by
    unfold W A V U B L
    decide +kernel
  have hbit := congrArg (fun t : ℕ => t.testBit n) full
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true hn,Bool.true_and] at hbit
  obtain ⟨a,ha,b,hb,hab⟩ := unpack V n A hbit
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨z',hz,w',hw,hzw⟩ := unpack U b B hb
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨v,hv,m,hm,hvm⟩ := unpack 1 w' B hw
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  have hm0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hm
  obtain ⟨hc,hs⟩ := ok q hq
  have hor : IsSquare q.1 ∨ IsSquare (2*q.2.1) := by
    rcases hc with h|h
    · exact Or.inl ⟨q.2.2.1,by simpa [sq] using h⟩
    exact Or.inr ⟨q.2.2.1,by simpa [sq] using h⟩
  have hp : IsSquare (q.1+3*q.2.1) := ⟨q.2.2.2,by simpa [sq] using hs⟩
  rcases le_total z w with hl|hl
  · exact ⟨q.1,q.2.1,z,w,hl,hor,hp,by omega⟩
  exact ⟨q.1,q.2.1,w,z,hl,hor,hp,by omega⟩

lemma lift_squares (a m : ℕ) (hm : ∃ z w : ℕ, m = z^2+w^2) :
    ∃ z w : ℕ, 2^a*m = z^2+w^2 := by
  induction a with
  | zero => simpa using hm
  | succ a ih =>
    obtain ⟨z,w,hzw⟩ := ih
    rw [pow_succ',mul_assoc]
    exact Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) hzw

lemma large_case (ha : H1) (hb : H2) (n : ℕ) (hn : 1048576 ≤ n)
    (hf : ∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) :
    ∃ x y z w : ℕ, z ≤ w ∧ (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧
      x^2+y^2+z^2+w^2=n := by
  classical
  obtain ⟨S,hS⟩ := candidate n 5
  let P := fun t : ℕ × ℕ × ℕ => ∃ z w : ℕ, t.2.2 = z^2+w^2
  have hpos := card_pos.mpr (nonemptyFive ha n hn hf S hS)
  have hmany := gain ha hb n hn hf S hS P (fun _ => Iff.rfl)
  have h : 0 < (S.filter P).card := by omega
  obtain ⟨⟨x,y,m⟩,ht⟩ := card_pos.mp h
  obtain ⟨hin,hgood⟩ := mem_filter.mp ht
  obtain ⟨⟨hx,hy,_,_,a,he⟩,_⟩ := (hS x y m).mp hin
  obtain ⟨z,w,hzw⟩ := lift_squares a m hgood
  rcases le_total z w with hle|hle
  · exact ⟨x,y,z,w,hle,hx,hy,by omega⟩
  · exact ⟨x,y,w,z,hle,hx,hy,by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300666_c2.main := by
  intro ha hb n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1048576
    · exact initial n hn
    by_cases hf : ∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n
    · exact large_case ha hb n (by omega) hf
    push Not at hf
    obtain ⟨b,hb2,m,hbm⟩ := hf
    have hm : m < n := by
      have hge : 16 ≤ b^4 := Nat.pow_le_pow_left hb2 4
      have := Nat.mul_le_mul_right m hge
      omega
    obtain ⟨x,y,z,w,hzw,hxy,hc,hs⟩ := ih m hm
    have hsquare : IsSquare (b^2) := ⟨b,by ring⟩
    refine ⟨b^2*x,b^2*y,b^2*z,b^2*w,Nat.mul_le_mul_left _ hzw,?_,?_,?_⟩
    · rcases hxy with hx|hy
      · exact Or.inl (hsquare.mul hx)
      · right
        rw [mul_left_comm]
        exact hsquare.mul hy
    · rw [mul_left_comm 3, ← mul_add]
      exact hsquare.mul hc
    · rw [hbm, ← hs]
      ring

end OMA.R_oeis_a300666_c2_R2
