import OMAStatements.S_mo_248276_c2

open Filter

namespace OMA.S_mo_248276_c2

private lemma factors {p a b x y : ℕ} (h : IsSolution p a b x y) :
    ∃ d e : ℕ, p ^ a * x = d + 1 ∧ p ^ a * y = e + 1 ∧
      Even d ∧ Even e ∧ d * e = p ^ (a + b) + 1 := by
  obtain ⟨hp, hop, _, _, hx, hy, hox, hoy, _, _, _, he⟩ := h
  have hpos := hp.pos
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show p ^ a * x ≠ 0 by positivity)
  obtain ⟨e, he'⟩ := Nat.exists_eq_succ_of_ne_zero (show p ^ a * y ≠ 0 by positivity)
  change p ^ a * x = d + 1 at hd
  change p ^ a * y = e + 1 at he'
  refine ⟨d, e, hd, he', ?_, ?_, ?_⟩
  · have ho := (show Odd (p ^ a) from hop.pow).mul hox
    rw [hd, Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  · have ho := (show Odd (p ^ a) from hop.pow).mul hoy
    rw [he', Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  · have hh : (d + 1) * (e + 1) = p ^ (a + b) + (d + 1) + (e + 1) := by
      rw [← hd, ← he', pow_add, ← mul_add, ← mul_add, ← he]
      ring
    nlinarith only [hh]

private lemma oddExponent {p c d e : ℕ} (hop : Odd p) (hd : Even d) (he : Even e)
    (h : d * e = p ^ c + 1) : Odd c := by
  by_contra hn
  obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hn
  obtain ⟨i, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := he
  obtain ⟨k, hk⟩ := (show Odd (p ^ t) from hop.pow)
  rw [pow_add, hk] at h
  have : 4 * (i * j) = 4 * (k * k + k) + 2 := by nlinarith only [h]
  omega

private lemma recover {p b u v : ℕ} (hp : p.Prime) (hop : Odd p) (hb : 0 < b)
    (hu : Even u) (hv : Even v) (he : u * v = p ^ (b + 1) + 1)
    (hd : p ∣ u + 1) (hn : ¬p ^ 2 ∣ u + 1) :
    ∃ x y, IsSolution p 1 b x y := by
  obtain ⟨x, hx⟩ := hd
  have hvp : p ∣ v + 1 := by
    apply (Nat.dvd_add_iff_left (show p ∣ p ^ (b + 1) from dvd_pow_self p (by omega))).mpr
    rw [show v + 1 + p ^ (b + 1) = (u + 1) * v by nlinarith only [he], hx]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨y, hy⟩ := hvp
  have hox := hu.add_one
  have hoy := hv.add_one
  rw [hx, Nat.odd_mul] at hox
  rw [hy, Nat.odd_mul] at hoy
  have hpx : p.Coprime x := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd'
    apply hn
    rw [hx, sq]
    exact Nat.mul_dvd_mul_left p hd'
  have eq : p * x * y = p ^ b + x + y := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (p * x * y) = (p * x) * (p * y) := by ring
      _ = p * (p ^ b + x + y) := by
        rw [mul_add, mul_add, ← hy, ← hx, mul_comm p (p ^ b), ← pow_succ]
        nlinarith only [he]
  have hpy : p.Coprime y := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdy
    apply hp.coprime_iff_not_dvd.mp hpx
    apply (Nat.dvd_add_iff_right (dvd_pow_self p hb.ne')).mpr
    apply (Nat.dvd_add_iff_left hdy).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_right hdy _
  have hxy : x.Coprime y := by
    have dx := Nat.gcd_dvd_left x y
    have dy := Nat.gcd_dvd_right x y
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply ((Nat.Coprime.of_dvd_left dx hpx.symm).pow_right b).eq_one_of_dvd
    apply (Nat.dvd_add_iff_left dx).mpr
    apply (Nat.dvd_add_iff_left dy).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_right dy _
  refine ⟨x, y, hp, hop, by decide, hb, ?_, ?_, hox.2, hoy.2, hpx, hpy, hxy, ?_⟩
  · by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hx
  · by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hy
  · simpa only [pow_one] using eq

/- For m = 2c - 1 the odd quotient F = (p^m + 1)/(p + 1) divides
   R = (p^(cm) + 1)/(p^c + 1). The identity below avoids any cancellation
   between p + 1 and F, which need not be coprime. -/
private lemma splitQuotient {p c m : ℕ} (hc : Odd c) (hm : Odd m)
    (hm' : m + 1 = c + c) :
    ∃ f g : ℕ, p ^ m + 1 = (p + 1) * f ∧
      p ^ (c * m) + 1 = (p ^ c + 1) * (f * g) := by
  have df : p + 1 ∣ p ^ m + 1 := by
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow p 1
  have dr : p ^ c + 1 ∣ p ^ (c * m) + 1 := by
    simpa only [one_pow, pow_mul] using hm.nat_add_dvd_pow_add_pow (p ^ c) 1
  have dq : p ^ m + 1 ∣ p ^ (c * m) + 1 := by
    rw [mul_comm c m, pow_mul]
    simpa only [one_pow] using hc.nat_add_dvd_pow_add_pow (p ^ m) 1
  obtain ⟨f, hf⟩ := df
  obtain ⟨r, hr⟩ := dr
  have hfr : f ∣ r := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos p)
    rw [← hf]
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right dq (p ^ c))).mpr
    have hpow : p ^ m * p = p ^ c * p ^ c := by rw [← pow_succ, hm', pow_add]
    have hident : (p + 1) * r + p ^ c * (p ^ (c * m) + 1) =
        (p ^ m + 1) * (p * r) + (p ^ (c * m) + 1) := by
      rw [hr]
      linear_combination r * hpow.symm
    rw [hident]
    exact dvd_add (dvd_mul_right _ _) dq
  obtain ⟨g, rfl⟩ := hfr
  exact ⟨f, g, hf, hr⟩

/- Multiplying d by f makes d*f + 1 divisible by p exactly once.
   Without this step the new first coordinate would be a multiple of p. -/
private lemma exactPower {p a x d m f : ℕ} (hp : p.Prime) (ha : 1 < a) (hm : 1 < m)
    (hd : p ^ a * x = d + 1) (hf : p ^ m + 1 = (p + 1) * f) :
    p ∣ d * f + 1 ∧ ¬p ^ 2 ∣ d * f + 1 := by
  have h : (p + 1) * (d * f + 1) = p + (d * p ^ m + p ^ a * x) := by
    calc
      _ = d * ((p + 1) * f) + (p + 1) := by ring
      _ = _ := by rw [← hf, hd]; ring
  have h2 : p ^ 2 ∣ d * p ^ m + p ^ a * x :=
    dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow p hm) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow p ha) _)
  constructor
  · apply (Nat.dvd_add_iff_right (dvd_mul_right p (d * f + 1))).mpr
    have h1 : p ∣ (p + 1) * (d * f + 1) := by
      rw [h]
      exact dvd_add (dvd_refl _) (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h2)
    simpa only [one_mul, add_mul] using h1
  · intro hh
    have h3 := dvd_mul_of_dvd_right hh (p + 1)
    rw [h] at h3
    have h4 := (Nat.dvd_add_iff_left h2).mpr h3
    have hle := Nat.le_of_dvd hp.pos h4
    nlinarith [hp.two_le]

private lemma convertExponent {p a b x y : ℕ} (h : IsSolution p a b x y) (ha : 1 < a) :
    ∃ X Y, IsSolution p 1 ((a + b) * (2 * (a + b) - 1) - 1) X Y := by
  obtain ⟨d, e, hd, _, hed, hee, hde⟩ := factors h
  obtain ⟨hp, hop, _, hb, _⟩ := h
  let c := a + b
  let m := 2 * c - 1
  have hc : Odd c := oddExponent hop hed hee hde
  have hm : Odd m := ⟨c - 1, by dsimp [m, c]; omega⟩
  have hm' : m + 1 = c + c := by dsimp [m, c]; omega
  have hml : 1 < m := by dsimp [m, c]; omega
  have hcm : 1 < c * m := by
    have : 2 ≤ c := by dsimp [c]; omega
    nlinarith
  obtain ⟨f, g, hf, hfg⟩ := splitQuotient (p := p) hc hm hm'
  have hdf := exactPower hp ha hml hd hf
  change ∃ X Y, IsSolution p 1 (c * m - 1) X Y
  apply recover hp hop (by omega) (hed.mul_right f) (hee.mul_right g) _ hdf.1 hdf.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c * m), hfg, show p ^ c + 1 = d * e from hde.symm]
  ring

private lemma propagate {p b x y : ℕ} (h : IsSolution p 1 b x y) (n : ℕ) :
    ∃ X Y, IsSolution p 1 (b + 2 * n * (b + 1)) X Y := by
  obtain ⟨d, e, hd, _, hed, hee, hde⟩ := factors h
  rw [pow_one] at hd
  obtain ⟨hp, hop, _, hb, _, _, _, _, hpx, _⟩ := h
  have hn : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hpow : p ^ (1 + b) + 1 ∣ p ^ (b + 2 * n * (b + 1) + 1) + 1 := by
    rw [show b + 2 * n * (b + 1) + 1 = (1 + b) * (2 * n + 1) by ring, pow_mul]
    simpa only [one_pow] using hn.nat_add_dvd_pow_add_pow (p ^ (1 + b)) 1
  obtain ⟨r, hr⟩ := hpow
  have hnd : ¬p ^ 2 ∣ d + 1 := by
    rw [← hd, sq]
    exact fun hdiv => hp.coprime_iff_not_dvd.mp hpx
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv)
  apply recover hp hop (by omega) hed (hee.mul_right r) _ ⟨x, hd.symm⟩ hnd
  rw [hr, ← hde, mul_assoc]

/- At fixed b, bounded primes give only finitely many tuples. -/
private lemma bounds {p a b x y : ℕ} (h : IsSolution p a b x y) :
    a ≤ b ∧ x ≤ p ^ b ∧ y ≤ p ^ b := by
  obtain ⟨hp, hop, ha, hb, hx, hy, _, _, _, _, _, he⟩ := h
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at hop
    omega
  have hpa : 3 ≤ p ^ a := hp3.trans (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have hpb : 3 ≤ p ^ b := hp3.trans (by simpa using Nat.pow_le_pow_right hp.pos hb)
  have h1 : x ≤ x * y := Nat.le_mul_of_pos_right x hy
  have h2 : y ≤ x * y := Nat.le_mul_of_pos_left y hx
  have hxy : x * y ≤ p ^ b := by
    nlinarith only [he, h1, h2, Nat.mul_le_mul_right (x * y) hpa]
  refine ⟨?_, h1.trans hxy, h2.trans hxy⟩
  by_contra! hba
  have hl : 3 * p ^ b ≤ p ^ a := by
    calc
      _ ≤ p * p ^ b := Nat.mul_le_mul_right _ hp3
      _ = p ^ (b + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right hp.pos hba
  have hz : 1 ≤ x * y := hx.trans_le h1
  nlinarith only [he, h1, h2, hz, Nat.mul_le_mul_right (x * y) hl,
    Nat.mul_le_mul_left (p ^ b) hz, Nat.mul_le_mul_right (x * y) hpb]

private lemma higherFiniteOfBound {b M : ℕ}
    (h : ∀ p a x y, 1 < a → IsSolution p a b x y → p ≤ M) :
    (higherSolutions b).Finite := by
  have ht := Set.finite_Iic (M ^ b)
  apply ((Set.finite_Iic M).prod ((Set.finite_Iic b).prod (ht.prod ht))).subset
  rintro ⟨p, a, x, y⟩ ⟨ha, hs⟩
  have hp := h p a x y ha hs
  have hpow := Nat.pow_le_pow_left hp b
  obtain ⟨hab, hx, hy⟩ := bounds hs
  exact ⟨hp, hab, hx.trans hpow, hy.trans hpow⟩

private lemma unitFiniteOfBound {b M : ℕ}
    (h : ∀ p x y, IsSolution p 1 b x y → p ≤ M) :
    (unitSolutions b).Finite := by
  have ht := Set.finite_Iic (M ^ b)
  apply ((Set.finite_Iic M).prod (ht.prod ht)).subset
  rintro ⟨p, x, y⟩ hs
  have hp := h p x y hs
  have hpow := Nat.pow_le_pow_left hp b
  obtain ⟨_, hx, hy⟩ := bounds hs
  exact ⟨hp, hx.trans hpow, hy.trans hpow⟩

private lemma exponentBounds {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    (a + b) * (2 * (a + b) - 1) - 1 ∈ Set.Ioc b (8 * b ^ 2) := by
  have hm : 1 ≤ 2 * (a + b) - 1 := by omega
  have hlo := Nat.mul_le_mul_left (a + b) hm
  have hhi := Nat.mul_le_mul (show a + b ≤ 2 * b by omega)
    (show 2 * (a + b) - 1 ≤ 4 * b by omega)
  rw [show 2 * b * (4 * b) = 8 * b ^ 2 by ring] at hhi
  rw [Set.mem_Ioc]
  omega

private lemma transfer {b : ℕ} (hi : (higherSolutions b).Infinite) :
    ∃ B : ℕ, b < B ∧ B ≤ 8 * b ^ 2 ∧ (unitSolutions B).Infinite := by
  by_contra! h
  have hf : (⋃ B ∈ Set.Ioc b (8 * b ^ 2), Prod.fst '' unitSolutions B).Finite := by
    apply (Set.finite_Ioc _ _).biUnion
    intro B hB
    exact (h B hB.1 hB.2).image _
  obtain ⟨M, hM⟩ := hf.bddAbove
  apply hi
  apply higherFiniteOfBound (M := M)
  intro p a x y ha hs
  obtain ⟨X, Y, hXY⟩ := convertExponent hs ha
  apply hM
  refine Set.mem_iUnion₂.mpr ⟨_, exponentBounds ha (bounds hs).1, ?_⟩
  exact ⟨(p, X, Y), hXY, rfl⟩

private lemma manyExponents {b : ℕ} (hi : (unitSolutions b).Infinite) (n : ℕ) :
    (unitSolutions (b + 2 * n * (b + 1))).Infinite := by
  intro hf
  obtain ⟨M, hM⟩ := (hf.image Prod.fst).bddAbove
  apply hi
  apply unitFiniteOfBound (M := M)
  intro p x y hs
  obtain ⟨X, Y, hXY⟩ := propagate hs n
  exact hM (show p ∈ Prod.fst '' unitSolutions (b + 2 * n * (b + 1)) from
    ⟨(p, X, Y), hXY, rfl⟩)

/- At b = 8, parity and 2a ≤ b force a = 3 in the higher class. -/
private lemma atEight {p a x y : ℕ} (ha : 1 < a) (hs : IsSolution p a 8 x y) :
    a = 3 := by
  have ha8 := (bounds hs).1
  obtain ⟨d, e, _, _, hd, he, hde⟩ := factors hs
  have ho := oddExponent hs.2.1 hd he hde
  obtain ⟨hp, hop, _, _, hx, hy, _, _, _, _, _, eq⟩ := hs
  rw [Nat.odd_iff] at ho hop
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  suffices a < 5 by omega
  by_contra! h5
  have hdvd : p ^ a ∣ x + y := by
    apply (Nat.dvd_add_iff_right (pow_dvd_pow p ha8)).mpr
    rw [← add_assoc, ← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hlo := Nat.le_of_dvd (show 0 < x + y by omega) hdvd
  have hpa : 4 ≤ p ^ a := by
    calc
      4 ≤ 3 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 _
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
  have hh : 9 * p ^ 8 ≤ p ^ a * p ^ a := by
    calc
      _ ≤ p ^ 2 * p ^ 8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp3 2)
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
  have hxy := Nat.add_le_add (Nat.le_mul_of_pos_right x hy) (Nat.le_mul_of_pos_left y hx)
  nlinarith only [eq, hh, Nat.mul_le_mul_left (p ^ a) hxy,
    Nat.mul_le_mul_left (p ^ a) hlo, Nat.mul_le_mul_right (x + y) hpa, pow_pos hp.pos 8]

/- Here c = 11, so B = 11 * 21 - 1 = 230. Taking n = 18 gives 8546.
   At this last exponent there is also a higher solution with p = 3 and x = 37,
   since 8546 + 3 = 83 * 103 and 998 divides 3^83 + 1. -/
private lemma sameExponent :
    ∃ b ∈ ({8, 8546} : Set ℕ),
      (higherSolutions b).Nonempty ∧ (unitSolutions b).Nonempty ∧
      ¬ ((higherSolutions b).Infinite ∧ (unitSolutions b).Finite) := by
  by_cases hf : (higherSolutions 8).Finite
  · refine ⟨8, by simp, ⟨(3, 3, 5, 49), by decide, ?_⟩, ⟨(3, 1, 3281), ?_⟩,
      fun h => h.1 hf⟩
    · change IsSolution 3 3 8 5 49
      simp only [IsSolution, Nat.odd_iff]
      decide
    · change IsSolution 3 1 8 1 3281
      simp only [IsSolution, Nat.odd_iff]
      decide
  · have hi : (unitSolutions 230).Infinite := by
      intro hfin
      obtain ⟨M, hM⟩ := (hfin.image Prod.fst).bddAbove
      apply hf
      apply higherFiniteOfBound (M := M)
      intro p a x y ha hs
      have ha3 := atEight ha hs
      subst a
      obtain ⟨X, Y, hXY⟩ := convertExponent hs ha
      exact hM (show p ∈ Prod.fst '' unitSolutions 230 from ⟨(p, X, Y), hXY, rfl⟩)
    have hi' : (unitSolutions 8546).Infinite := manyExponents hi 18
    refine ⟨8546, by simp, ⟨(3, 3, 37, (3 ^ 8546 + 37) / 998), by decide, ?_⟩,
      hi'.nonempty, fun h => hi' h.2⟩
    change IsSolution 3 3 8546 37 ((3 ^ 8546 + 37) / 998)
    simp only [IsSolution, Nat.odd_iff]
    rw [show (3 : ℕ) ^ 8546 = (3 ^ 85) ^ 100 * 3 ^ 46 by rw [← pow_mul, ← pow_add]]
    decide

private def primesAt (b : ℕ) : Set ℕ :=
  {p | ∃ a x y, IsSolution p a b x y}

private lemma finitePrimes (hf : ∀ b, (unitSolutions b).Finite) (b : ℕ) :
    (primesAt b).Finite := by
  have hh : (higherSolutions b).Finite := by
    by_contra hi
    obtain ⟨B, _, _, hB⟩ := transfer hi
    exact hB (hf B)
  apply (((hf b).image Prod.fst).union (hh.image Prod.fst)).subset
  rintro p ⟨a, x, y, hs⟩
  have ha := hs.2.2.1
  by_cases h : a = 1
  · subst a
    exact Or.inl ⟨(p, x, y), hs, rfl⟩
  · exact Or.inr ⟨(p, a, x, y), ⟨show 1 < a by omega, hs⟩, rfl⟩

/- Take the least exponent available at any prime q ≥ p, capped at p.
   The cap also makes the defining set nonempty when there is no such q. -/
private lemma growth (hf : ∀ b, (unitSolutions b).Finite) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧
      ∀ p a b x y : ℕ, IsSolution p a b x y → f p ≤ b := by
  let T (p : ℕ) : Set ℕ := {b | p ≤ b ∨ ∃ q ∈ primesAt b, p ≤ q}
  have hm (p : ℕ) : sInf (T p) ∈ T p :=
    Nat.sInf_mem ⟨p, Or.inl le_rfl⟩
  refine ⟨fun p => sInf (T p), ?_, ?_, ?_⟩
  · intro p q hpq
    apply Nat.sInf_le
    rcases hm q with h | ⟨r, hr, hqr⟩
    · exact Or.inl (hpq.trans h)
    · exact Or.inr ⟨r, hr, hpq.trans hqr⟩
  · apply tendsto_atTop.mpr
    intro k
    have hfin : (⋃ b ∈ Set.Iic k, primesAt b).Finite :=
      (Set.finite_Iic k).biUnion (fun b _ => finitePrimes hf b)
    obtain ⟨M, hM⟩ := hfin.bddAbove
    apply eventually_atTop.mpr
    refine ⟨max k (M + 1), ?_⟩
    intro p hp
    change k ≤ sInf (T p)
    rcases hm p with h | ⟨q, hq, hpq⟩
    · exact (le_max_left _ _).trans (hp.trans h)
    · by_contra! hlt
      have hqM : q ≤ M := hM (Set.mem_iUnion₂.mpr ⟨_, hlt.le, hq⟩)
      omega
  · intro p a b x y hs
    apply Nat.sInf_le
    exact Or.inr ⟨p, ⟨a, x, y, hs⟩, le_rfl⟩

end OMA.S_mo_248276_c2

open OMA.S_mo_248276_c2

theorem OMA.solution : type_of% @OMA.S_mo_248276_c2.main := by
  refine ⟨sameExponent, ?_, ?_⟩
  · intro b hi
    obtain ⟨B, hlo, hhi, hB⟩ := transfer hi
    exact ⟨B, hlo, hhi, manyExponents hB⟩
  · refine ⟨growth, ?_⟩
    rintro ⟨f, _, ht, hf⟩ b
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp ht (b + 1))
    apply unitFiniteOfBound (M := M)
    intro p x y hs
    have hl := hf p 1 b x y hs
    by_contra! h
    exact (Nat.not_succ_le_self b) ((hM p h.le).trans hl)
