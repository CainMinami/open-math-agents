import OMAReductions.R_OeisA219055_conjecture_2_R1

-- Reduction OeisA219055.conjecture_2.R1.H1.R2 of step OeisA219055.conjecture_2.R1.H1
-- Credit: @MonMothma1ABY

/-!
Normalize both gaps to be positive and translate the target to m. For
x between m/6 and m/3 sieve x, x+6b, m-x and m-x+6a up to the cube root
of m. Each composite survivor in any one position is a product of two
primes. Counting pairs and triples of these factorizations suffices.
-/

namespace OMA.R_OeisA219055_conjecture_2_R1_H1_R2

open Finset

/-- A prime can remove at most four residue classes. Require five occupied
classes only for the stages beyond the reach of the elementary period bound. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Even m →
      ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ Nat.nthRoot 3 m →
        m/3 < (m+5)/6 + 5 * (∏ r ∈ (range p).filter Nat.Prime, r) →
        let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
          p ≤ x.minFac ∧ p ≤ (x+6*b).minFac ∧
          p ≤ (m-x).minFac ∧ p ≤ (m-x+6*a).minFac
        s.Nonempty → 4 < (s.image (fun x => x % p)).card

/-- Count marks on the four forms surviving the cube-root sieve. Each mark
is a factorization into two primes. If there are S survivors, T marks and
U unordered pairs of marks on the same survivor, require 7 T² < 20 S U
whenever there is at least one mark. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Even m →
      let z := Nat.nthRoot 3 m
      let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
        z < x.minFac ∧ z < (x+6*b).minFac ∧
        z < (m-x).minFac ∧ z < (m-x+6*a).minFac
      let c := fun t : ℕ =>
        if ∃ r ∈ Icc (z+1) t.sqrt, r.Prime ∧ r ∣ t ∧ (t/r).Prime then 1 else 0
      let k := fun x => c x + c (x+6*b) + c (m-x) + c (m-x+6*a)
      0 < (∑ x ∈ s, k x) →
        7 * (∑ x ∈ s, k x)^2 < 20 * s.card * ∑ x ∈ s, (k x).choose 2

/-- Bound triples V of marks in terms of pairs U, allowing 7 V ≤ 2 U. -/
def H3 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Even m →
      let z := Nat.nthRoot 3 m
      let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
        z < x.minFac ∧ z < (x+6*b).minFac ∧
        z < (m-x).minFac ∧ z < (m-x+6*a).minFac
      let c := fun t : ℕ =>
        if ∃ r ∈ Icc (z+1) t.sqrt, r.Prime ∧ r ∣ t ∧ (t/r).Prime then 1 else 0
      let k := fun x => c x + c (x+6*b) + c (m-x) + c (m-x+6*a)
      7 * (∑ x ∈ s, (k x).choose 3) ≤ 2 * ∑ x ∈ s, (k x).choose 2

-- Choose which endpoint to use for each sign. A zero shift repeats one endpoint.
lemma orientGap (d : ℤ) (hd : 6 ∣ d) :
    ∃ a t : ℕ, 0 < a ∧ (t = 0 ∨ t = 6*a) ∧
      ((t : ℤ) - d = 0 ∨ (t : ℤ) - d = (6*a : ℕ)) := by
  obtain ⟨z, rfl⟩ := hd
  rcases lt_trichotomy z 0 with h | h | h
  · refine ⟨(-z).toNat, 0, by omega, Or.inl rfl, Or.inr ?_⟩
    omega
  · exact ⟨1, 0, by decide, Or.inl rfl, Or.inl (by omega)⟩
  · exact ⟨z.toNat, 6*z.toNat, by omega, Or.inr rfl, Or.inl (by omega)⟩

lemma endpoints (d : ℤ) (a t x : ℕ)
    (ht : t = 0 ∨ t = 6*a)
    (hs : (t : ℤ) - d = 0 ∨ (t : ℤ) - d = (6*a : ℕ))
    (hx : x.Prime) (hx' : (x+6*a).Prime) :
    (x+t).Prime ∧ ∃ z : ℕ, z.Prime ∧ ((x+t : ℕ) : ℤ) - d = z := by
  constructor
  · rcases ht with rfl | rfl
    · exact hx
    · exact hx'
  · rcases hs with hs | hs
    · exact ⟨x, hx, by omega⟩
    · exact ⟨x+6*a, hx', by omega⟩

lemma reduceGaps
    (core : ∀ a b : ℕ, 0 < a → 0 < b →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Even m →
        ∃ x y : ℕ, x + 6*b < y ∧ x + y = m ∧
          x.Prime ∧ (x+6*b).Prime ∧ y.Prime ∧ (y+6*a).Prime) :
    OMA.R_OeisA219055_conjecture_2_R1.H1 := by
  intro u v hu hv
  obtain ⟨a,t,ha,ht,hu'⟩ := orientGap u hu
  obtain ⟨b,s,hb,hs,hv'⟩ := orientGap (-v) (dvd_neg.mpr hv)
  obtain ⟨M,hM⟩ := core a b ha hb
  refine ⟨M + t + s, fun n hn he => ?_⟩
  have hn2 := Nat.even_iff.mp he
  obtain ⟨x,y,hxy,hm,hx,hx',hy,hy'⟩ :=
    hM (n - t - s) (by omega) (Nat.even_iff.mpr (by omega))
  obtain ⟨hp,z,hz,ez⟩ := endpoints u a t y ht hu' hy hy'
  obtain ⟨hq,w,hw,ew⟩ := endpoints (-v) b s x hs hv' hx hx'
  refine ⟨y+t, x+s, z, w, by omega, hp, hq, hz, hw, ez, by omega, ?_⟩
  rw [hn2, Nat.add_zero, Nat.one_mul]
  omega

lemma sieveStep (m a b p : ℕ) (hp : 0 < p) (s : Finset ℕ)
    (hs : 4 < (s.image (fun x => x % p)).card) (hxm : ∀ x ∈ s, x ≤ m) :
    ∃ x ∈ s, ¬ p ∣ x ∧ ¬ p ∣ x+6*b ∧ ¬ p ∣ m-x ∧ ¬ p ∣ m-x+6*a := by
  let bad : Finset ℕ := {0, (p - 6*b % p) % p, m % p, (m+6*a) % p}
  have low : bad.card ≤ 4 := by
    unfold bad
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    simp
  obtain ⟨r,hr,ho⟩ := exists_mem_notMem_of_card_lt_card (low.trans_lt hs)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  have hx' := hxm _ hx
  simp only [bad, mem_insert, mem_singleton, not_or] at ho
  refine ⟨x,hx,fun h => ho.1 (Nat.dvd_iff_mod_eq_zero.mp h),?_,?_,?_⟩
  · intro h
    have hz : x + 6*b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
    have hz' : p - 6*b % p + 6*b ≡ 0 [MOD p] := by
      calc
        _ ≡ p - 6*b % p + 6*b % p [MOD p] :=
          (Nat.mod_modEq (6*b) p).symm.add_left _
        _ = p := Nat.sub_add_cancel (Nat.mod_lt _ hp).le
        _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
    exact ho.2.1 (Nat.ModEq.add_right_cancel' (6*b) (hz.trans hz'.symm))
  · intro h
    have e := ((Nat.modEq_zero_iff_dvd.mpr h).add_left x).symm
    rw [Nat.add_sub_of_le hx', add_zero] at e
    exact ho.2.2.1 e
  · intro h
    have e := ((Nat.modEq_zero_iff_dvd.mpr h).add_left x).symm
    rw [← add_assoc, Nat.add_sub_of_le hx', add_zero] at e
    exact ho.2.2.2 e

lemma smallPrimes (n : ℕ) (hn : 2 ≤ n) (h : n % 6 = 1 ∨ n % 6 = 5) :
    5 ≤ n.minFac := by
  by_contra! hd
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have ht := hp.two_le
  have hdiv := Nat.minFac_dvd n
  generalize n.minFac = p at hp ht hd hdiv
  interval_cases p
  · omega
  · omega
  · exact (by decide : ¬ Nat.Prime 4) hp

lemma startWheel (m a b : ℕ) (hm : 60 ≤ m) (he : Even m) :
    ∃ x ∈ Icc ((m + 5) / 6) (m / 3),
      5 ≤ x.minFac ∧ 5 ≤ (x+6*b).minFac ∧
      5 ≤ (m-x).minFac ∧ 5 ≤ (m-x+6*a).minFac := by
  have he' := Nat.even_iff.mp he
  have key : ∃ x : ℕ, (m+5)/6 ≤ x ∧ x ≤ m/3 ∧
      (x%6 = 1 ∨ x%6 = 5) ∧ ((m-x)%6 = 1 ∨ (m-x)%6 = 5) := by
    by_cases h : m%6 = 4
    · exact ⟨6*(m/36+1)+5, by omega⟩
    · exact ⟨6*(m/36+1)+1, by omega⟩
  obtain ⟨x,hl,hu,hx,hy⟩ := key
  refine ⟨x, mem_Icc.mpr ⟨hl,hu⟩, ?_, ?_, ?_, ?_⟩ <;> apply smallPrimes <;> omega

-- If each survivor had at least one mark, summing the four elementary cases
-- would give S + U ≤ T + V. The two bounds would then imply (2 S - T)² < 0.
lemma momentWitness (s : Finset ℕ) (k : ℕ → ℕ) (hne : s.Nonempty)
    (hk : ∀ x ∈ s, k x ≤ 4)
    (hpair : 0 < (∑ x ∈ s, k x) →
      7 * (∑ x ∈ s, k x)^2 < 20 * s.card * ∑ x ∈ s, (k x).choose 2)
    (htri : 7 * (∑ x ∈ s, (k x).choose 3) ≤ 2 * ∑ x ∈ s, (k x).choose 2) :
    ∃ x ∈ s, k x = 0 := by
  by_contra! hnone
  have hbad : ∀ x ∈ s, 1 + (k x).choose 2 ≤ k x + (k x).choose 3 := by
    intro x hx
    have hl := Nat.pos_of_ne_zero (hnone x hx)
    have hu := hk x hx
    generalize k x = i at hl hu ⊢
    interval_cases i <;> decide
  have hc := Finset.sum_le_sum hbad
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hc
  have hlin : 7 * s.card + 5 * (∑ x ∈ s, (k x).choose 2) ≤ 7 * (∑ x ∈ s, k x) := by
    omega
  have hx := Nat.mul_le_mul_left s.card hlin
  have hp : 0 < s.card := card_pos.mpr hne
  have hpos : 0 < ∑ x ∈ s, k x := by omega
  specialize hpair hpos
  zify at hpair hx
  nlinarith only [hpair, hx,
    sq_nonneg ((2 : ℤ) * s.card - (∑ x ∈ s, (k x : ℤ)))]

lemma transferRough (p D u v : ℕ)
    (hD : ∀ r : ℕ, r.Prime → r < p → r ∣ D)
    (hv : 2 ≤ v) (hvu : v ≡ u [MOD D]) (hu : p ≤ u.minFac) :
    p ≤ v.minFac := by
  by_contra! h
  have pr := Nat.minFac_prime (show v ≠ 1 by omega)
  have dv := (hvu.dvd_iff (hD _ pr h)).mp (Nat.minFac_dvd v)
  exact (not_lt_of_ge (hu.trans (Nat.minFac_le_of_dvd pr.two_le dv))) h

-- Move a survivor to the first period, then translate it by four more periods.
lemma fiveResidues (p D l u : ℕ) (hp : 5 ≤ p) (hc : p.Coprime D)
    (hD : 0 < D) (hlen : l + 5*D ≤ u) (s : Finset ℕ)
    (hs : s.Nonempty) (hi : ∀ x ∈ s, l ≤ x)
    (hper : ∀ x ∈ s, ∀ y : ℕ, l ≤ y → y ≤ u → y ≡ x [MOD D] → y ∈ s) :
    4 < (s.image (fun x => x % p)).card := by
  obtain ⟨x,hx⟩ := hs
  let c := l + (x-l) % D
  have hb : c < l+D := Nat.add_lt_add_left (Nat.mod_lt _ hD) _
  have hcx : c ≡ x [MOD D] := by
    have h := (Nat.mod_modEq (x-l) D).add_left l
    rwa [Nat.add_sub_of_le (hi x hx)] at h
  have hinj : (range 5).card ≤ (s.image (fun x => x % p)).card := by
    apply card_le_card_of_injOn (fun j => (c+j*D) % p)
    · intro j hj
      have hj' := mem_range.mp hj
      have hmul := Nat.mul_le_mul_right D (show j ≤ 4 by omega)
      have h0 : j*D ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left D j)
      have he := hcx.add h0
      rw [add_zero] at he
      exact mem_image.mpr ⟨c+j*D, hper x hx _ (by dsimp [c]; omega) (by omega) he, rfl⟩
    · intro i hi' j hj' hij
      have hi5 := mem_range.mp hi'
      have hj5 := mem_range.mp hj'
      have he : c+i*D ≡ c+j*D [MOD p] := hij
      exact (Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' c he)).eq_of_lt_of_lt
        (by omega) (by omega)
  rw [card_range] at hinj
  omega

lemma earlyWheel (m a b p : ℕ) (hm : 60 ≤ m) (hp : p.Prime) (h5 : 5 ≤ p)
    (hlen : (m+5)/6 + 5 * (∏ r ∈ (range p).filter Nat.Prime, r) ≤ m/3) :
    let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
      p ≤ x.minFac ∧ p ≤ (x+6*b).minFac ∧
      p ≤ (m-x).minFac ∧ p ≤ (m-x+6*a).minFac
    s.Nonempty → 4 < (s.image (fun x => x % p)).card := by
  intro s hs
  let D := ∏ r ∈ (range p).filter Nat.Prime, r
  have hD : 0 < D := prod_pos (fun r hr => (mem_filter.mp hr).2.pos)
  have hc : p.Coprime D := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hr',pr⟩ := mem_filter.mp hr
    exact (Nat.coprime_primes hp pr).mpr (ne_of_gt (mem_range.mp hr'))
  have hd : ∀ r : ℕ, r.Prime → r < p → r ∣ D :=
    fun r hr hl => dvd_prod_of_mem (fun i : ℕ => i) (mem_filter.mpr ⟨mem_range.mpr hl,hr⟩)
  refine fiveResidues p D _ _ h5 hc hD hlen s hs
    (fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).1) ?_
  intro x hx y hl hu hy
  obtain ⟨hix,h1,h2,h3,h4⟩ := mem_filter.mp hx
  have hxu := (mem_Icc.mp hix).2
  have he : m-y ≡ m-x [MOD D] :=
    Nat.ModEq.sub (by omega) (by omega) (Nat.ModEq.refl m) hy
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,
    transferRough _ _ _ _ hd (by omega) hy h1,
    transferRough _ _ _ _ hd (by omega) (hy.add_right (6*b)) h2,
    transferRough _ _ _ _ hd (by omega) he h3,
    transferRough _ _ _ _ hd (by omega) (he.add_right (6*a)) h4⟩

lemma reachCut (m a b : ℕ) (hm : 60 ≤ m) (he : Even m)
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ Nat.nthRoot 3 m →
      let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
        p ≤ x.minFac ∧ p ≤ (x+6*b).minFac ∧
        p ≤ (m-x).minFac ∧ p ≤ (m-x+6*a).minFac
      s.Nonempty → 4 < (s.image (fun x => x % p)).card) :
    ((Icc ((m+5)/6) (m/3)).filter fun x =>
      Nat.nthRoot 3 m < x.minFac ∧ Nat.nthRoot 3 m < (x+6*b).minFac ∧
      Nat.nthRoot 3 m < (m-x).minFac ∧ Nat.nthRoot 3 m < (m-x+6*a).minFac).Nonempty := by
  let s (p : ℕ) := (Icc ((m+5)/6) (m/3)).filter fun x =>
    p ≤ x.minFac ∧ p ≤ (x+6*b).minFac ∧
    p ≤ (m-x).minFac ∧ p ≤ (m-x+6*a).minFac
  have start : (s 5).Nonempty := by
    obtain ⟨x,hx,hf⟩ := startWheel m a b hm he
    exact ⟨x, mem_filter.mpr ⟨hx,hf⟩⟩
  have run : ∀ t : ℕ, t ≤ Nat.nthRoot 3 m + 1 → (s t).Nonempty := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨x,hx⟩ := start
      exact ⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, by simp⟩⟩
    | succ p ih =>
      intro ht
      by_cases h5 : 5 ≤ p
      · have old := ih (by omega)
        have pick : ∃ x ∈ s p, p.Prime →
            ¬ p ∣ x ∧ ¬ p ∣ x+6*b ∧ ¬ p ∣ m-x ∧ ¬ p ∣ m-x+6*a := by
          by_cases pp : p.Prime
          · obtain ⟨x,hx,hn⟩ := sieveStep m a b p pp.pos (s p) (h p pp h5 (by omega) old)
              (by
                intro x hx
                have := (mem_Icc.mp (mem_filter.mp hx).1).2
                omega)
            exact ⟨x,hx,fun _ => hn⟩
          · obtain ⟨x,hx⟩ := old
            exact ⟨x,hx,fun hp => (pp hp).elim⟩
        obtain ⟨x,hx,hn⟩ := pick
        obtain ⟨hi,h1,h2,h3,h4⟩ := mem_filter.mp hx
        have hi' := mem_Icc.mp hi
        have liftFac : ∀ z : ℕ, 2 ≤ z → p ≤ z.minFac → (p.Prime → ¬ p ∣ z) → p+1 ≤ z.minFac := by
          intro z hz hmin hnd
          by_contra! hlt
          have eq : p = z.minFac := by omega
          rw [eq] at hnd
          exact hnd (Nat.minFac_prime (by omega)) (Nat.minFac_dvd z)
        exact ⟨x, mem_filter.mpr ⟨hi,
          liftFac _ (by omega) h1 (fun hp => (hn hp).1),
          liftFac _ (by omega) h2 (fun hp => (hn hp).2.1),
          liftFac _ (by omega) h3 (fun hp => (hn hp).2.2.1),
          liftFac _ (by omega) h4 (fun hp => (hn hp).2.2.2)⟩⟩
      · obtain ⟨x,hx⟩ := start
        obtain ⟨hi,h1,h2,h3,h4⟩ := mem_filter.mp hx
        exact ⟨x,mem_filter.mpr ⟨hi, by omega⟩⟩
  exact run _ le_rfl

-- Three prime factors, counted with multiplicity, would force t > m.
lemma roughComposite (m t : ℕ) (ht : 2 ≤ t) (htm : t ≤ m)
    (hf : Nat.nthRoot 3 m < t.minFac) (hn : ¬ t.Prime) :
    ∃ r ∈ Icc (Nat.nthRoot 3 m + 1) t.sqrt, r.Prime ∧ r ∣ t ∧ (t/r).Prime := by
  have pr := Nat.minFac_prime (show t ≠ 1 by omega)
  have hu := Nat.minFac_sq_le_self (by omega : 0 < t) hn
  refine ⟨t.minFac, mem_Icc.mpr ⟨hf, Nat.le_sqrt.mpr (by simpa [pow_two] using hu)⟩,
    pr, Nat.minFac_dvd t, ?_⟩
  let v := t / t.minFac
  have htv : t.minFac * v = t := Nat.mul_div_cancel' (Nat.minFac_dvd t)
  have hv : 2 ≤ v := by
    have hlt := (Nat.not_prime_iff_minFac_lt ht).mp hn
    by_contra! h
    have hle := Nat.mul_le_mul_left t.minFac (show v ≤ 1 by omega)
    rw [htv, mul_one] at hle
    omega
  change v.Prime
  by_contra hnv
  have pv := Nat.minFac_prime (show v ≠ 1 by omega)
  have dvd : v.minFac ∣ t :=
    dvd_trans (Nat.minFac_dvd v) (show v ∣ t from ⟨t.minFac, by rw [mul_comm, htv]⟩)
  have hh : t.minFac^2 ≤ v :=
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pv.two_le dvd) 2).trans
      (Nat.minFac_sq_le_self (by omega) hnv)
  have hc : t.minFac^3 ≤ m := by
    calc
      _ = t.minFac * t.minFac^2 := by ring
      _ ≤ t.minFac * v := Nat.mul_le_mul_left _ hh
      _ = t := htv
      _ ≤ m := htm
  exact (Nat.not_le_of_lt hf) ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hc)

lemma fromMoments (a b m : ℕ) (hm : 60 ≤ m) (ha : 36*a ≤ m) (hb : 18*b < m) (he : Even m)
    (hw : ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ Nat.nthRoot 3 m →
        m/3 < (m+5)/6 + 5 * (∏ r ∈ (range p).filter Nat.Prime, r) →
        let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
          p ≤ x.minFac ∧ p ≤ (x+6*b).minFac ∧
          p ≤ (m-x).minFac ∧ p ≤ (m-x+6*a).minFac
        s.Nonempty → 4 < (s.image (fun x => x % p)).card)
    (hp :
      let z := Nat.nthRoot 3 m
      let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
        z < x.minFac ∧ z < (x+6*b).minFac ∧
        z < (m-x).minFac ∧ z < (m-x+6*a).minFac
      let c := fun t : ℕ =>
        if ∃ r ∈ Icc (z+1) t.sqrt, r.Prime ∧ r ∣ t ∧ (t/r).Prime then 1 else 0
      let k := fun x => c x + c (x+6*b) + c (m-x) + c (m-x+6*a)
      0 < (∑ x ∈ s, k x) →
        7 * (∑ x ∈ s, k x)^2 < 20 * s.card * ∑ x ∈ s, (k x).choose 2)
    (ht :
      let z := Nat.nthRoot 3 m
      let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
        z < x.minFac ∧ z < (x+6*b).minFac ∧
        z < (m-x).minFac ∧ z < (m-x+6*a).minFac
      let c := fun t : ℕ =>
        if ∃ r ∈ Icc (z+1) t.sqrt, r.Prime ∧ r ∣ t ∧ (t/r).Prime then 1 else 0
      let k := fun x => c x + c (x+6*b) + c (m-x) + c (m-x+6*a)
      7 * (∑ x ∈ s, (k x).choose 3) ≤ 2 * ∑ x ∈ s, (k x).choose 2) :
    ∃ x y : ℕ, x + 6*b < y ∧ x + y = m ∧
      x.Prime ∧ (x+6*b).Prime ∧ y.Prime ∧ (y+6*a).Prime := by
  let z := Nat.nthRoot 3 m
  let s := (Icc ((m+5)/6) (m/3)).filter fun x =>
    z < x.minFac ∧ z < (x+6*b).minFac ∧
    z < (m-x).minFac ∧ z < (m-x+6*a).minFac
  let c := fun t : ℕ =>
    if ∃ r ∈ Icc (z+1) t.sqrt, r.Prime ∧ r ∣ t ∧ (t/r).Prime then 1 else 0
  let k := fun x => c x + c (x+6*b) + c (m-x) + c (m-x+6*a)
  have hs : s.Nonempty := by
    apply reachCut m a b hm he
    intro p pr h5 hz
    rcases le_or_gt ((m+5)/6 + 5 * (∏ r ∈ (range p).filter Nat.Prime, r)) (m/3) with hl | hl
    · exact earlyWheel m a b p hm pr h5 hl
    · exact hw p pr h5 hz hl
  have hc : ∀ t, c t ≤ 1 := by
    intro t
    unfold c
    split <;> decide
  have hk : ∀ x ∈ s, k x ≤ 4 := by
    intro x _
    unfold k
    have := hc x
    have := hc (x+6*b)
    have := hc (m-x)
    have := hc (m-x+6*a)
    omega
  obtain ⟨x,hx,hzero⟩ := momentWitness s k hs hk hp ht
  have hi := mem_Icc.mp (mem_filter.mp hx).1
  have prime : ∀ t, 2 ≤ t → t ≤ m → z < t.minFac → c t = 0 → Nat.Prime t := by
    intro t hpos htm hf hzero'
    by_contra hn
    have hmark := roughComposite m t hpos htm hf hn
    unfold c at hzero'
    rw [if_pos hmark] at hzero'
    contradiction
  unfold k at hzero
  obtain ⟨h1,h2,h3,h4⟩ := (mem_filter.mp hx).2
  exact ⟨x,m-x,by omega,by omega,
    prime x (by omega) (by omega) h1 (by omega),
    prime (x+6*b) (by omega) (by omega) h2 (by omega),
    prime (m-x) (by omega) (by omega) h3 (by omega),
    prime (m-x+6*a) (by omega) (by omega) h4 (by omega)⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA219055_conjecture_2_R1.H1 := by
  intro hw hp ht
  apply reduceGaps
  intro a b ha hb
  obtain ⟨W,hW⟩ := hw a b ha hb
  obtain ⟨P,hP⟩ := hp a b ha hb
  obtain ⟨T,hT⟩ := ht a b ha hb
  refine ⟨W + P + T + 60 + 36*a + 18*b, fun m hm he => ?_⟩
  exact fromMoments a b m (by omega) (by omega) (by omega) he
    (hW m (by omega) he) (hP m (by omega) he) (hT m (by omega) he)

end OMA.R_OeisA219055_conjecture_2_R1_H1_R2
