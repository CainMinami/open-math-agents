import OMAStatements.S_oeis_a236574

-- Reduction oeis-a236574.R1 of A236574: Primes p with prime(p)^3 + 2*p^3 and p^3 + 2*prime(p)^3 both prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236574_R1

open OMA.S_oeis_a236574

-- Let q be the p-th prime. Start with prime indices p for which both
-- cubic values have least prime factor above √q. Call this set T.
-- Of these, M counts those hit by some prime in (√q, 2q]. Beyond
-- that band each cubic is prime or a product of two primes. Assign
-- each failure to the side with the smaller least prime factor.
--
-- Thus on every prefix, T = M + P + A + B in counts, where P counts
-- the desired pairs and A,B are the two disjoint failure counts.
-- The bounds below leave a positive fraction since 7/9 + 2/10 = 44/45.
-- In particular 90P ≥ 2T - 9(c₁ + c₂) on the selected prefixes.
-- The four sieve estimates are hypotheses.

open scoped Classical

-- Infinitely many primes avoid the two linear congruences for each
-- cube root of 2 at every prime modulus at most √q.
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ ¬∃ l : ℕ, l.Prime ∧ l ^ 2 ≤ prime p ∧
    ∃ t : ZMod l, t ^ 3 = 2 ∧
      ((prime p : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * prime p = 0)}.Infinite

-- Among the first-sieve survivors T, bound the fraction hit by at
-- least one modulus in the next band, on arbitrarily long prefixes.
def H2 : Prop :=
  let T (p : ℕ) := p.Prime ∧
    prime p < (prime p ^ 3 + 2 * p ^ 3).minFac ^ 2 ∧
    prime p < (p ^ 3 + 2 * prime p ^ 3).minFac ^ 2
  let M (p : ℕ) := ∃ l : ℕ, l.Prime ∧ prime p < l ^ 2 ∧ l ≤ 2 * prime p ∧
    ∃ t : ZMod l, t ^ 3 = 2 ∧
      ((prime p : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * prime p = 0)
  ∀ k : ℕ, ∃ n ≥ k, 9 * (((Finset.range n).filter T).filter M).card ≤
    7 * ((Finset.range n).filter T).card

-- Upper bounds for ordered semiprime representations. The strict
-- comparison with the other least factor charges a double failure once.
def H3 : Prop :=
  let T (p : ℕ) := p.Prime ∧
    prime p < (prime p ^ 3 + 2 * p ^ 3).minFac ^ 2 ∧
    prime p < (p ^ 3 + 2 * prime p ^ 3).minFac ^ 2
  let A (p : ℕ) := p.Prime ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 * prime p < r ∧ r ≤ s ∧
    r * s = prime p ^ 3 + 2 * p ^ 3 ∧ r < (p ^ 3 + 2 * prime p ^ 3).minFac
  ∃ c : ℕ, ∀ n : ℕ, 10 * ((Finset.range n).filter A).card ≤
    ((Finset.range n).filter T).card + c

def H4 : Prop :=
  let T (p : ℕ) := p.Prime ∧
    prime p < (prime p ^ 3 + 2 * p ^ 3).minFac ^ 2 ∧
    prime p < (p ^ 3 + 2 * prime p ^ 3).minFac ^ 2
  let B (p : ℕ) := p.Prime ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 * prime p < r ∧ r ≤ s ∧
    r * s = p ^ 3 + 2 * prime p ^ 3 ∧ r < (prime p ^ 3 + 2 * p ^ 3).minFac
  ∃ c : ℕ, ∀ n : ℕ, 10 * ((Finset.range n).filter B).card ≤
    ((Finset.range n).filter T).card + c

-- The determinant of the two linear combinations of cubes is 3 up to sign.
lemma cube_mod_three (a : ℕ) : a ^ 3 % 3 = a % 3 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases a % 3 <;> decide

lemma three_iff (p q : ℕ) : 3 ∣ q ^ 3 + 2 * p ^ 3 ↔ p % 3 = q % 3 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, cube_mod_three, cube_mod_three]
  omega

lemma common_dvd {p q d : ℕ} (hc : p.Coprime q)
    (ha : d ∣ q ^ 3 + 2 * p ^ 3) (hb : d ∣ p ^ 3 + 2 * q ^ 3) : d ∣ 3 := by
  have h₁ : d ∣ 3 * p ^ 3 := by
    have ht := Nat.dvd_sub (dvd_mul_of_dvd_right ha 2) hb
    rwa [show 2 * (q ^ 3 + 2 * p ^ 3) - (p ^ 3 + 2 * q ^ 3) = 3 * p ^ 3 by omega] at ht
  have h₂ : d ∣ 3 * q ^ 3 := by
    have ht := Nat.dvd_sub (dvd_mul_of_dvd_right hb 2) ha
    rwa [show 2 * (p ^ 3 + 2 * q ^ 3) - (q ^ 3 + 2 * p ^ 3) = 3 * q ^ 3 by omega] at ht
  have h := Nat.dvd_gcd h₁ h₂
  have hcop : (p ^ 3).Coprime (q ^ 3) := (hc.pow_left _).pow_right _
  rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at h

lemma indexed_lt {p : ℕ} (hp : p.Prime) : p < prime p := by
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have aux : ∀ n : ℕ, n + 2 ≤ Nat.nth Nat.Prime n := by
    intro n
    induction n with
    | zero => simp [Nat.nth_prime_zero_eq_two]
    | succ n ih =>
      have ht : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := mono (Nat.lt_succ_self n)
      omega
  have := aux (p - 1)
  have := hp.two_le
  unfold prime
  omega

lemma indexed_gcd {p : ℕ} (hp : p.Prime) :
    Nat.gcd (prime p ^ 3 + 2 * p ^ 3) (p ^ 3 + 2 * prime p ^ 3) =
      if p % 3 = prime p % 3 then 3 else 1 := by
  have hq : (prime p).Prime := Nat.prime_nth_prime _
  have hc := (Nat.coprime_primes hp hq).mpr (indexed_lt hp).ne
  have hd := common_dvd hc (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  split
  · rename_i h
    exact Nat.dvd_antisymm hd (Nat.dvd_gcd ((three_iff _ _).mpr h)
      ((three_iff _ _).mpr h.symm))
  · rename_i h
    apply (Nat.dvd_prime Nat.prime_three |>.mp hd).resolve_right
    intro he
    have hd' := Nat.gcd_dvd_left (prime p ^ 3 + 2 * p ^ 3) (p ^ 3 + 2 * prime p ^ 3)
    rw [he] at hd'
    exact h ((three_iff _ _).mp hd')

-- A third prime factor, counted with multiplicity, would force n > z³.
lemma rough_composite {n z : ℕ} (hn : 2 ≤ n) (hsize : n < z ^ 3)
    (hr : z < n.minFac) (hc : ¬n.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ z < r ∧ r ≤ s ∧ r * s = n := by
  have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdiv := Nat.minFac_le_div (by omega : 0 < n) hc
  have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  refine ⟨n.minFac, n / n.minFac, hmin, ?_, hr, hdiv, hmul⟩
  have h2 := hmin.two_le
  by_contra hnq
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n / n.minFac) hnq
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime
    (show n / n.minFac ≠ 1 by omega)).two_le
      (dvd_trans (Nat.minFac_dvd (n / n.minFac)) (show n / n.minFac ∣ n from
        ⟨n.minFac, by rw [mul_comm, hmul]⟩))
  have aux : z ^ 3 ≤ n := by
    calc
      z ^ 3 = z * z ^ 2 := by ring
      _ ≤ n.minFac * (n / n.minFac).minFac ^ 2 := by gcongr; omega
      _ ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_left _ hsq
      _ = n := hmul
  omega

lemma cubic_bounds {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    3 < 2 * q ∧ 2 * q < q ^ 3 ∧
    q ^ 3 ≤ q ^ 3 + 2 * p ^ 3 ∧ q ^ 3 ≤ p ^ 3 + 2 * q ^ 3 ∧
    q ^ 3 + 2 * p ^ 3 < (2 * q) ^ 3 ∧ p ^ 3 + 2 * q ^ 3 < (2 * q) ^ 3 ∧
    q ^ 3 + 2 * p ^ 3 < (q ^ 3) ^ 2 ∧ p ^ 3 + 2 * q ^ 3 < (q ^ 3) ^ 2 := by
  have h : p ^ 3 ≤ q ^ 3 := by gcongr
  have hq : 3 ≤ q := by omega
  have hsq : 3 ^ 2 ≤ q ^ 2 := by gcongr
  have hs : 2 * q < q ^ 3 := by nlinarith [Nat.mul_le_mul_right q hsq]
  have hbig : 3 * q ^ 3 < (q ^ 3) ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [mul_pow]
  norm_num
  omega

-- Both forms are at least q³ and less than its square. If just one is
-- composite, its least factor is smaller than the prime on the other side.
lemma forced_side {z a b : ℕ} (hb : 2 ≤ b)
    (hsize : b < (z ^ 3) ^ 2) (hz : z ^ 3 ≤ a)
    (hlt : a.minFac < b.minFac) (h : ¬ (a.Prime ∧ b.Prime)) : ¬a.Prime := by
  intro hpa
  have hcn : ¬b.Prime := fun hpb => h ⟨hpa, hpb⟩
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < b) hcn
  have he := (Nat.prime_def_minFac.mp hpa).2
  have he' : (z ^ 3) ^ 2 ≤ b.minFac ^ 2 := by gcongr; omega
  omega

lemma two_primes {r s a : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≤ s) (he : r * s = a) : a.minFac = r ∧ ¬a.Prime := by
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  have hlt : r < a := by nlinarith
  have hd : r ∣ a := ⟨s, he.symm⟩
  have hm := Nat.minFac_prime (by omega : a ≠ 1)
  have heq : a.minFac = r := by
    have hle := Nat.minFac_le_of_dvd hr2 hd
    have hd' : a.minFac ∣ r * s := by rw [he]; exact Nat.minFac_dvd a
    rcases hm.dvd_mul.mp hd' with h | h
    · exact ((hr.dvd_iff_eq hm.ne_one).mp h).symm
    · have := (hs.dvd_iff_eq hm.ne_one).mp h
      omega
  refine ⟨heq, fun hp => ?_⟩
  have := (Nat.prime_def_minFac.mp hp).2
  omega

lemma split_side {a b z : ℕ} (ha : 2 ≤ a) (hsize : a < z ^ 3) :
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ z < r ∧ r ≤ s ∧ r * s = a ∧ r < b.minFac) ↔
      z < a.minFac ∧ a.minFac < b.minFac ∧ ¬a.Prime := by
  constructor
  · rintro ⟨r, s, hr, hs, hz, hle, he, hlt⟩
    obtain ⟨eq, np⟩ := two_primes hr hs hle he
    exact ⟨eq.symm ▸ hz, eq.symm ▸ hlt, np⟩
  · rintro ⟨hz, hlt, hnp⟩
    obtain ⟨r, s, hr, hs, h, hle, he⟩ := rough_composite ha hsize hz hnp
    have eq := (two_primes hr hs hle he).1
    exact ⟨r, s, hr, hs, h, hle, he, eq ▸ hlt⟩

lemma partition_forms {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hg : Nat.gcd (q ^ 3 + 2 * p ^ 3) (p ^ 3 + 2 * q ^ 3) ∣ 3) :
    let a := q ^ 3 + 2 * p ^ 3
    let b := p ^ 3 + 2 * q ^ 3
    (2 * q < a.minFac ∧ 2 * q < b.minFac) ↔
    (a.Prime ∧ b.Prime) ∨
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 * q < r ∧ r ≤ s ∧ r * s = a ∧ r < b.minFac) ∨
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 * q < r ∧ r ≤ s ∧ r * s = b ∧ r < a.minFac) := by
  intro a b
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := cubic_bounds hp hpq
  have ha : 2 ≤ a := by unfold a; omega
  have hb : 2 ≤ b := by unfold b; omega
  rw [split_side ha h₄, split_side hb h₅]
  constructor
  · rintro ⟨hua, hub⟩
    by_cases h : a.Prime ∧ b.Prime
    · exact Or.inl h
    right
    rcases lt_trichotomy a.minFac b.minFac with hab | hab | hab
    · exact Or.inl ⟨hua, hab, forced_side hb h₇ h₂ hab h⟩
    · have hd := Nat.minFac_dvd b
      rw [← hab] at hd
      have hl := Nat.le_of_dvd (by decide : 0 < 3) ((Nat.dvd_gcd (Nat.minFac_dvd a) hd).trans hg)
      omega
    · exact Or.inr ⟨hub, hab, forced_side ha h₆ h₃ hab (fun hb' => h hb'.symm)⟩
  · rintro (⟨hpa,hpb⟩ | ⟨hu,hl,_⟩ | ⟨hu,hl,_⟩)
    · rw [(Nat.prime_def_minFac.mp hpa).2, (Nat.prime_def_minFac.mp hpb).2]
      exact ⟨h₁.trans_le h₂, h₁.trans_le h₃⟩
    · exact ⟨hu, hu.trans hl⟩
    · exact ⟨hu.trans hl, hu⟩

-- In the forward direction y must be invertible modulo l. Otherwise
-- both coordinates vanish, contrary to coprimality.
lemma root_criterion {x y l : ℕ} (hc : x.Coprime y) (hl : l.Prime) :
    l ∣ x ^ 3 + 2 * y ^ 3 ↔
      ∃ t : ZMod l, t ^ 3 = 2 ∧ (x : ZMod l) + t * y = 0 := by
  let _ : Fact l.Prime := ⟨hl⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    have hy : (y : ZMod l) ≠ 0 := by
      intro hy
      rw [hy] at h
      have hx : (x : ZMod l) = 0 := by simpa using h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl,
        (ZMod.natCast_eq_zero_iff _ _).mp hx, (ZMod.natCast_eq_zero_iff _ _).mp hy⟩) hc
    refine ⟨-(x : ZMod l) / y, ?_, ?_⟩
    · rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
      linear_combination -h
    · rw [div_mul_cancel₀ _ hy, add_neg_cancel]
  · rintro ⟨t, ht, hxy⟩
    rw [eq_neg_of_add_eq_zero_left hxy, neg_pow, mul_pow, ht]
    norm_num

lemma root_pair {p q l : ℕ} (hc : p.Coprime q) (hl : l.Prime) :
    (l ∣ q ^ 3 + 2 * p ^ 3 ∨ l ∣ p ^ 3 + 2 * q ^ 3) ↔
      ∃ t : ZMod l, t ^ 3 = 2 ∧ ((q : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * q = 0) := by
  rw [root_criterion hc.symm hl, root_criterion hc hl]
  simp only [and_or_left, exists_or]

lemma small_sieve {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    let a := q ^ 3 + 2 * p ^ 3
    let b := p ^ 3 + 2 * q ^ 3
    (q < a.minFac ^ 2 ∧ q < b.minFac ^ 2) ↔
      ¬∃ l : ℕ, l.Prime ∧ l ^ 2 ≤ q ∧
        ∃ t : ZMod l, t ^ 3 = 2 ∧ ((q : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * q = 0) := by
  intro a b
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := cubic_bounds hp hpq
  have ha := Nat.minFac_prime (show a ≠ 1 by unfold a; omega)
  have hb := Nat.minFac_prime (show b ≠ 1 by unfold b; omega)
  constructor
  · rintro ⟨hua, hub⟩ ⟨l, hl, hs, ht⟩
    rcases (root_pair hc hl).mpr ht with h | h
    · have hle : a.minFac ≤ l := Nat.minFac_le_of_dvd hl.two_le h
      exact hua.not_ge (le_trans (Nat.pow_le_pow_left hle 2) hs)
    · have hle : b.minFac ≤ l := Nat.minFac_le_of_dvd hl.two_le h
      exact hub.not_ge (le_trans (Nat.pow_le_pow_left hle 2) hs)
  · intro h
    exact ⟨lt_of_not_ge fun hs => h ⟨_, ha, hs, (root_pair hc ha).mp (Or.inl (Nat.minFac_dvd a))⟩,
      lt_of_not_ge fun hs => h ⟨_, hb, hs, (root_pair hc hb).mp (Or.inr (Nat.minFac_dvd b))⟩⟩

lemma middle_sieve {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    let a := q ^ 3 + 2 * p ^ 3
    let b := p ^ 3 + 2 * q ^ 3
    ((q < a.minFac ^ 2 ∧ q < b.minFac ^ 2) ∧
      ¬∃ l : ℕ, l.Prime ∧ q < l ^ 2 ∧ l ≤ 2 * q ∧
        ∃ t : ZMod l, t ^ 3 = 2 ∧ ((q : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * q = 0)) ↔
      2 * q < a.minFac ∧ 2 * q < b.minFac := by
  intro a b
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := cubic_bounds hp hpq
  have ha := Nat.minFac_prime (show a ≠ 1 by unfold a; omega)
  have hb := Nat.minFac_prime (show b ≠ 1 by unfold b; omega)
  constructor
  · rintro ⟨⟨hua, hub⟩, h⟩
    exact ⟨lt_of_not_ge fun hs => h ⟨_, ha, hua, hs, (root_pair hc ha).mp (Or.inl (Nat.minFac_dvd a))⟩,
      lt_of_not_ge fun hs => h ⟨_, hb, hub, hs, (root_pair hc hb).mp (Or.inr (Nat.minFac_dvd b))⟩⟩
  · rintro ⟨hua, hub⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rintro ⟨l, hl, _, hs, ht⟩
    rcases (root_pair hc hl).mpr ht with h | h
    · exact hua.not_ge (le_trans (Nat.minFac_le_of_dvd hl.two_le h) hs)
    · exact hub.not_ge (le_trans (Nat.minFac_le_of_dvd hl.two_le h) hs)

-- A counting argument independent of the particular sieve.
lemma count_partition {T M P A B : ℕ → Prop}
    [DecidablePred T] [DecidablePred M] [DecidablePred P] [DecidablePred A] [DecidablePred B]
    (cover : ∀ p, T p ∧ ¬ M p ↔ P p ∨ A p ∨ B p)
    (sep : ∀ p, (A p → ¬ P p) ∧ (B p → ¬ P p) ∧ (A p → ¬ B p))
    (s : Finset ℕ) :
    (s.filter T).card = ((s.filter T).filter M).card +
      ((s.filter P).card + ((s.filter A).card + (s.filter B).card)) := by
  have split_eq : (s.filter T).filter (fun p => ¬M p) =
      s.filter P ∪ (s.filter A ∪ s.filter B) := by
    rw [Finset.filter_filter, ← Finset.filter_or, ← Finset.filter_or]
    exact Finset.filter_congr fun p _ => cover p
  have dp : Disjoint (s.filter P) (s.filter A ∪ s.filter B) := by
    refine Finset.disjoint_left.mpr fun {p} hp hu => ?_
    have h := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_union.mp hu with ha | hb
    · exact (sep p).1 (Finset.mem_filter.mp ha).2 h
    · exact (sep p).2.1 (Finset.mem_filter.mp hb).2 h
  have dab : Disjoint (s.filter A) (s.filter B) := by
    refine Finset.disjoint_left.mpr fun {p} ha hb => ?_
    exact (sep p).2.2 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have h := Finset.card_filter_add_card_filter_not (s := s.filter T) M
  rw [split_eq, Finset.card_union_of_disjoint dp, Finset.card_union_of_disjoint dab] at h
  exact h.symm

lemma infinite_of_counts {T M P A B : ℕ → Prop}
    [DecidablePred T] [DecidablePred M] [DecidablePred P] [DecidablePred A] [DecidablePred B]
    (cover : ∀ p, T p ∧ ¬ M p ↔ P p ∨ A p ∨ B p)
    (sep : ∀ p, (A p → ¬ P p) ∧ (B p → ¬ P p) ∧ (A p → ¬ B p))
    (ht : {p | T p}.Infinite)
    (hm : ∀ k : ℕ, ∃ n ≥ k, 9 * (((Finset.range n).filter T).filter M).card ≤
      7 * ((Finset.range n).filter T).card)
    (ha : ∃ c : ℕ, ∀ n : ℕ, 10 * ((Finset.range n).filter A).card ≤
      ((Finset.range n).filter T).card + c)
    (hb : ∃ c : ℕ, ∀ n : ℕ, 10 * ((Finset.range n).filter B).card ≤
      ((Finset.range n).filter T).card + c) :
    {p | P p}.Infinite := by
  intro hf
  obtain ⟨ca, ha⟩ := ha
  obtain ⟨cb, hb⟩ := hb
  obtain ⟨s, hsub, hs⟩ := ht.exists_subset_card_eq (45 * hf.toFinset.card + 5 * (ca + cb) + 1)
  obtain ⟨k, hk⟩ := s.exists_nat_subset_range
  obtain ⟨n, hkn, hm⟩ := hm k
  have hl : s.card ≤ ((Finset.range n).filter T).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr
      ⟨Finset.range_mono hkn (hk hx), hsub hx⟩
  have hu : ((Finset.range n).filter P).card ≤ hf.toFinset.card :=
    Finset.card_le_card fun x hx => hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hcount := count_partition cover sep (Finset.range n)
  specialize ha n
  specialize hb n
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a236574.main := by
  intro h₁ h₂ h₃ h₄
  let T (p : ℕ) := p.Prime ∧
    prime p < (prime p ^ 3 + 2 * p ^ 3).minFac ^ 2 ∧
    prime p < (p ^ 3 + 2 * prime p ^ 3).minFac ^ 2
  let M (p : ℕ) := ∃ l : ℕ, l.Prime ∧ prime p < l ^ 2 ∧ l ≤ 2 * prime p ∧
    ∃ t : ZMod l, t ^ 3 = 2 ∧
      ((prime p : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * prime p = 0)
  let A (p : ℕ) := p.Prime ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 * prime p < r ∧ r ≤ s ∧
    r * s = prime p ^ 3 + 2 * p ^ 3 ∧ r < (p ^ 3 + 2 * prime p ^ 3).minFac
  let B (p : ℕ) := p.Prime ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 * prime p < r ∧ r ≤ s ∧
    r * s = p ^ 3 + 2 * prime p ^ 3 ∧ r < (prime p ^ 3 + 2 * p ^ 3).minFac
  let P (p : ℕ) := p.Prime ∧ (prime p ^ 3 + 2 * p ^ 3).Prime ∧
    (p ^ 3 + 2 * prime p ^ 3).Prime
  have cop : ∀ p : ℕ, p.Prime → p.Coprime (prime p) :=
    fun p hp => (Nat.coprime_primes hp (Nat.prime_nth_prime _)).mpr (indexed_lt hp).ne
  refine infinite_of_counts (T := T) (M := M) (P := P) (A := A) (B := B) ?_ ?_ ?_ h₂ h₃ h₄
  · intro p
    by_cases hp : p.Prime
    · have hg : Nat.gcd (prime p ^ 3 + 2 * p ^ 3) (p ^ 3 + 2 * prime p ^ 3) ∣ 3 := by
        rw [indexed_gcd hp]
        split <;> simp
      simp only [T, P, A, B, hp, true_and]
      exact (middle_sieve hp.two_le (indexed_lt hp) (cop p hp)).trans
        (partition_forms hp.two_le (indexed_lt hp) hg)
    · simp [T, P, A, B, hp]
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, r, s, hr, hs, _, hle, he, _⟩ ⟨_, ha, _⟩
      exact (two_primes hr hs hle he).2 ha
    · rintro ⟨_, r, s, hr, hs, _, hle, he, _⟩ ⟨_, _, hb⟩
      exact (two_primes hr hs hle he).2 hb
    · rintro ⟨_, r, s, hr, hs, _, hle, he, hu⟩ ⟨_, i, j, hi, hj, _, hij, he', hv⟩
      rw [(two_primes hi hj hij he').1] at hu
      rw [(two_primes hr hs hle he).1] at hv
      exact hu.not_ge hv.le
  · refine Set.Infinite.mono ?_ h₁
    rintro p ⟨hp, h⟩
    exact ⟨hp, (small_sieve hp.two_le (indexed_lt hp) (cop p hp)).mpr h⟩

end OMA.R_oeis_a236574_R1
