import OMAStatements.S_oeis_a335226

-- Reduction oeis-a335226.R2 of A335226: Numbers m such that twice the number of unordered Goldbach partitions of 2m is less than the number of unordered Goldbach partitio
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a335226_R2

open OMA.S_oeis_a335226 Finset

/- Fix an odd prime p below 2m and put q = t - p, for t equal to 2m or 4m.
   The same set of p is used twice. When q is composite, classify it by
   whether its least prime divisor is at most the cube root of 4m.

   The two bounds below transfer an integer T between these classes.
   Its size is chosen on the scale of m / log(m)^3, with a correction
   for the odd prime divisors of m. The lemma from_balance works for
   any T. The explicit exclusions are all discharged in finite_counts. -/

/-- Bound the loss from small prime moduli. Charge p only to the first
modulus d with matching residues. The strict endpoint omits q = d. -/
def H1 : Prop :=
  ∀ m : ℕ, 22564 < m → m ∉ ([22804, 22891, 22996, 22999, 23344, 23491, 23581, 24016, 24226, 24919,
       25276, 25279, 25516, 25801, 26491, 26599, 26704, 27559, 28801, 30169,
       31126, 32236, 33214, 33529, 33796, 34072, 34114, 34228, 34831, 34966,
       35059, 35218, 35269, 35314, 35524, 35792, 35950, 36709, 37231, 37594,
       37756, 37780, 37819, 38086, 38524, 38647, 38779, 38848, 39076, 39241,
       39964, 40024, 40669, 40891, 41011, 41077, 41089, 41263, 41809, 42244,
       42808, 43393, 43531, 43594, 45769, 46549, 47704, 58054, 65656, 65992,
       66448, 67768, 70264, 70666, 71686, 72343, 82282, 83719, 85318, 89806,
       91642, 98333, 133384, 139222, 146149, 213679] : List ℕ) →
    let ps := m.primeFactors.erase 2
    let T := (9*m * ∏ r ∈ ps, (r-1)) / (2 * (Nat.clog 2 (2*m)-3)^3 * ∏ r ∈ ps, (r-2))
    let s := fun t : ℕ =>
      ∑ d ∈ range (Nat.sqrt (4*m)+1) with d.Prime ∧ d^3 ≤ 4*m,
        ((range (2*m)).filter fun p =>
          p.Prime ∧ p ≠ 2 ∧ p+d < t ∧ p % d = t % d ∧
          ∀ r ∈ range d, r.Prime → p % r ≠ t % r).card
    s (2*m) ≤ s (4*m) + T + if m.Prime then 1 else 0

/-- Gain from pairs of large prime factors, summed over the smaller
factor. The additional unit accounts for the possible partner q = 1. -/
def H2 : Prop :=
  ∀ m : ℕ, 22564 < m → m ∉ ([22867, 22952, 22978, 23119, 23539, 24263, 24602, 25163, 25741, 27502,
       28103, 28231, 28501, 29446, 29503, 30188, 30499, 30937, 32734, 44053,
       49787, 50366, 54388, 55466, 56836, 57289, 57709, 58004, 60256, 62032,
       62257] : List ℕ) →
    let ps := m.primeFactors.erase 2
    let T := (9*m * ∏ r ∈ ps, (r-1)) / (2 * (Nat.clog 2 (2*m)-3)^3 * ∏ r ∈ ps, (r-2))
    let b := fun t : ℕ =>
      ∑ a ∈ range (Nat.sqrt t+1) with a.Prime ∧ 4*m < a^3,
        ((Icc a (t/a)).filter fun b =>
          b.Prime ∧ t-a*b < 2*m ∧ (t-a*b).Prime ∧ t-a*b ≠ 2).card
    b (2*m) + T + (if (2*m-1).Prime then 1 else 0) ≤ b (4*m)

-- Reflection on the lower block counts the diagonal twice in 2 * G (2*m).
lemma reflect_pairs (P : ℕ → Prop) [DecidablePred P] (hp : ¬ P 0) (m : ℕ) :
    2 * ((range (2*m+1)).filter (fun p => P p ∧ P (2*m-p) ∧ p ≤ 2*m-p)).card =
    ((range (2*m)).filter (fun p => P p ∧ P (2*m-p))).card + if P m then 1 else 0 := by
  let s := (range (2*m)).filter (fun p => P p ∧ P (2*m-p))
  have hmem (p : ℕ) : p ∈ s ↔ p < 2*m ∧ P p ∧ P (2*m-p) := by simp [s]
  have hsmall : (range (2*m+1)).filter (fun p => P p ∧ P (2*m-p) ∧ p ≤ 2*m-p) =
      s.filter (fun p => p ≤ m) := by
    ext p
    rw [mem_filter, mem_filter, hmem, mem_range]
    constructor
    · rintro ⟨h,a,b,c⟩
      have : 2*m-p ≠ 0 := fun h0 => hp (h0 ▸ b)
      exact ⟨⟨by omega, a, b⟩, by omega⟩
    · rintro ⟨⟨h,a,b⟩,c⟩
      exact ⟨by omega, a, b, by omega⟩
  have href : (s.filter (fun p => p < m)).card = (s.filter (fun p => ¬ p ≤ m)).card := by
    refine card_bij (fun p _ => 2*m-p) ?_ ?_ ?_
    · intro p h
      rw [mem_filter, hmem] at h ⊢
      obtain ⟨⟨h1,h2,h3⟩,h4⟩ := h
      have : p ≠ 0 := fun h0 => hp (h0 ▸ h2)
      rw [show 2*m-(2*m-p)=p by omega]
      exact ⟨⟨by omega, h3, h2⟩, by omega⟩
    · intro p h q k e
      simp only [mem_filter, hmem] at h k
      omega
    · intro p h
      rw [mem_filter, hmem] at h
      obtain ⟨⟨h1,h2,h3⟩,h4⟩ := h
      refine ⟨2*m-p, ?_, by omega⟩
      rw [mem_filter, hmem, show 2*m-(2*m-p)=p by omega]
      exact ⟨⟨by omega, h3, h2⟩, by omega⟩
  have hdiag : (s.filter (fun p => p ≤ m)).filter (fun p => ¬ p < m) =
      if P m then {m} else ∅ := by
    ext p
    simp only [mem_filter, hmem]
    split_ifs with hm
    · have : m ≠ 0 := fun h0 => hp (h0 ▸ hm)
      rw [mem_singleton]
      constructor
      · rintro ⟨⟨_,_⟩,_⟩
        omega
      · rintro rfl
        rw [show 2*p-p=p by omega]
        exact ⟨⟨⟨by omega,hm,hm⟩,le_rfl⟩,by omega⟩
    · simp only [notMem_empty, iff_false]
      rintro ⟨⟨⟨_,h,_⟩,le⟩,ge⟩
      exact hm ((show p=m by omega) ▸ h)
  have hlt : (s.filter (fun p => p ≤ m)).filter (fun p => p < m) =
      s.filter (fun p => p < m) := by ext p; simp only [mem_filter]; grind
  have h1 := card_filter_add_card_filter_not (s := s) (fun p => p ≤ m)
  have h2 := card_filter_add_card_filter_not (s := s.filter (fun p => p ≤ m)) (fun p => p < m)
  rw [hlt, hdiag, href] at h2
  rw [hsmall]
  change _ = s.card + _
  split_ifs at h2 ⊢ <;> simp only [card_empty,card_singleton] at h2 <;> omega

lemma lower_block (m : ℕ) :
    2 * G (2*m) =
    ((range (2*m)).filter (fun p => (p.Prime ∧ p ≠ 2) ∧
        ((2*m-p).Prime ∧ 2*m-p ≠ 2))).card + if m.Prime ∧ m ≠ 2 then 1 else 0 := by
  simpa only [G, and_assoc] using reflect_pairs (fun p => p.Prime ∧ p ≠ 2) (fun h => by have := h.1.two_le; omega) m

lemma upper_block (m : ℕ) :
    G (4*m) =
    ((range (2*m)).filter (fun p => (p.Prime ∧ p ≠ 2) ∧
        ((4*m-p).Prime ∧ 4*m-p ≠ 2))).card := by
  unfold G
  congr 1
  ext p
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨h,a,b,c,d,e⟩
    have hne : p ≠ 2*m := by
      intro he
      have hdiv : 2 ∣ p := ⟨m,he⟩
      exact b ((Nat.prime_dvd_prime_iff_eq Nat.prime_two a).mp hdiv).symm
    exact ⟨by omega, ⟨a,b⟩, c,d⟩
  · rintro ⟨h,⟨a,b⟩,c,d⟩
    exact ⟨by omega,a,b,c,d,by omega⟩

-- For the small divisors, the first matching residue determines the index.
lemma sieve_index {t p d : ℕ} (h : p + d < t) (hd : d.Prime) :
    (p % d = t % d ∧ ∀ r < d, r.Prime → p % r ≠ t % r) ↔ (t-p).minFac = d := by
  have hl : p ≤ t := by omega
  have h1 : t-p ≠ 1 := by have := hd.two_le; omega
  have hr := Nat.minFac_prime h1
  constructor
  · rintro ⟨he,hsmall⟩
    have hdiv := (Nat.modEq_iff_dvd' hl).mp (show p ≡ t [MOD d] from he)
    have le := Nat.minFac_le_of_dvd hd.two_le hdiv
    by_contra hne
    exact hsmall _ (by omega) hr
      ((Nat.modEq_iff_dvd' hl).mpr (Nat.minFac_dvd (t-p)))
  · intro he
    refine ⟨(Nat.modEq_iff_dvd' hl).mpr (he ▸ Nat.minFac_dvd (t-p)), ?_⟩
    intro r hlt hp heq
    have hr' := Nat.minFac_le_of_dvd hp.two_le
      ((Nat.modEq_iff_dvd' hl).mp (show p ≡ t [MOD r] from heq))
    omega

-- A third prime factor at least as large as the first would exceed the bound.
lemma large_factors {q N : ℕ} (hq : 1 < q) (hN : q ≤ N) (hc : q.minFac < q)
    (h : N < q.minFac^3) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ N < a^3 ∧ q = a*b := by
  obtain ⟨b,hb⟩ := Nat.minFac_dvd q
  have ha := Nat.minFac_prime (by omega : q ≠ 1)
  have hb1 : 1 < b := by
    by_contra! h1
    interval_cases b <;> simp at hb <;> omega
  have hp := Nat.minFac_prime (by omega : b ≠ 1)
  have hd : b ∣ q := ⟨q.minFac, by rw [mul_comm]; exact hb⟩
  have hle := Nat.minFac_le_of_dvd (by omega : 2 ≤ b) hd
  refine ⟨q.minFac,b,ha,?_,hle,h,hb⟩
  by_contra hn
  have hle' := Nat.minFac_le_of_dvd hp.two_le (dvd_trans (Nat.minFac_dvd b) hd)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < b) hn
  have hsq' : q.minFac^2 ≤ b := by nlinarith
  have hmul := Nat.mul_le_mul_left q.minFac hsq'
  have : q.minFac^3 ≤ q := by
    calc
      q.minFac^3 = q.minFac * q.minFac^2 := by ring
      _ ≤ q.minFac*b := hmul
      _ = q := hb.symm
  omega

lemma factor_first {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hle : a ≤ b) :
    (a*b).minFac = a ∧ a < a*b := by
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have lt : a < a*b := by nlinarith
  have hp := Nat.minFac_prime (by omega : a*b ≠ 1)
  have hle' := Nat.minFac_le_of_dvd ha2 (dvd_mul_right a b)
  have he := hp.dvd_mul.mp (Nat.minFac_dvd (a*b))
  rw [Nat.prime_dvd_prime_iff_eq hp ha, Nat.prime_dvd_prime_iff_eq hp hb] at he
  exact ⟨by omega,lt⟩

lemma sieve_card (m t : ℕ) :
    let s := fun t : ℕ =>
      ∑ d ∈ range (Nat.sqrt (4*m)+1) with d.Prime ∧ d^3 ≤ 4*m,
        ((range (2*m)).filter fun p =>
          p.Prime ∧ p ≠ 2 ∧ p+d < t ∧ p % d = t % d ∧
          ∀ r ∈ range d, r.Prime → p % r ≠ t % r).card
    s t = ((((range (2*m)).filter (fun p => p.Prime ∧ p ≠ 2)).filter (fun p => 1 < t-p ∧ (t-p).minFac < t-p)).filter
        (fun p => (t-p).minFac^3 ≤ 4*m)).card := by
  intro s
  unfold s
  rw [← card_sigma (σ := fun _ : ℕ => ℕ) _ (fun d => (range (2*m)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ p+d < t ∧ p % d = t % d ∧ ∀ r ∈ range d, r.Prime → p % r ≠ t % r)]
  refine card_bij (fun dp _ => dp.2) ?_ ?_ ?_
  · rintro ⟨d,p⟩ h
    simp only [mem_filter,mem_sigma,mem_range] at h ⊢
    obtain ⟨⟨_,hd,hc⟩,hp,ha,h2,hl,hr⟩ := h
    have he := (sieve_index hl hd).mp hr
    have := hd.two_le
    exact ⟨⟨⟨hp,ha,h2⟩,by omega,by omega⟩,he.symm ▸ hc⟩
  · rintro ⟨d,p⟩ h ⟨e,r⟩ k he
    simp only [mem_filter,mem_sigma,mem_range] at h k he ⊢
    subst r
    obtain ⟨⟨_,hd,_⟩,_,_,_,hl,hr⟩ := h
    obtain ⟨⟨_,he,_⟩,_,_,_,hl',hr'⟩ := k
    exact Sigma.ext (((sieve_index hl hd).mp hr).symm.trans ((sieve_index hl' he).mp hr')) HEq.rfl
  · intro p h
    simp only [mem_filter,mem_range] at h
    obtain ⟨⟨⟨hp,ha,h2⟩,h1,hlt⟩,hc⟩ := h
    have hd := Nat.minFac_prime (by omega : t-p ≠ 1)
    have hs : (t-p).minFac ≤ Nat.sqrt (4*m) := by
      apply Nat.le_sqrt.mpr
      have he := Nat.le_mul_of_pos_right ((t-p).minFac^2) hd.pos
      rw [pow_succ] at hc
      rw [← sq]
      exact he.trans hc
    refine ⟨⟨(t-p).minFac,p⟩,?_,rfl⟩
    simp only [mem_filter,mem_range,mem_sigma]
    exact ⟨⟨by omega,hd,hc⟩,hp,ha,h2,by omega,(sieve_index (by omega) hd).mpr rfl⟩

lemma semiprime_card (m t : ℕ) (ht : t ≤ 4*m) :
    let b := fun t : ℕ =>
      ∑ a ∈ range (Nat.sqrt t+1) with a.Prime ∧ 4*m < a^3,
        ((Icc a (t/a)).filter fun b =>
          b.Prime ∧ t-a*b < 2*m ∧ (t-a*b).Prime ∧ t-a*b ≠ 2).card
    b t = ((((range (2*m)).filter (fun p => p.Prime ∧ p ≠ 2)).filter (fun p => 1 < t-p ∧ (t-p).minFac < t-p)).filter
        (fun p => ¬ (t-p).minFac^3 ≤ 4*m)).card := by
  intro b
  unfold b
  rw [← card_sigma (σ := fun _ : ℕ => ℕ) _ (fun a => (Icc a (t/a)).filter fun b =>
      b.Prime ∧ t-a*b < 2*m ∧ (t-a*b).Prime ∧ t-a*b ≠ 2)]
  refine card_bij (fun ab _ => t-ab.1*ab.2) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,mem_sigma,mem_Icc,mem_range] at h ⊢
    obtain ⟨⟨_,ha,hc⟩,⟨hle,_⟩,hb,hp,hq,hne⟩ := h
    have := hq.two_le
    have := ha.two_le
    obtain ⟨he,hlt⟩ := factor_first ha hb hle
    rw [show t-(t-a*b) = a*b by omega,he]
    exact ⟨⟨⟨hp,hq,hne⟩,by omega,hlt⟩,by omega⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k he
    simp only [mem_filter,mem_sigma,mem_Icc,mem_range] at h k he ⊢
    obtain ⟨⟨_,ha,_⟩,⟨hab,_⟩,hb,_,hp,_⟩ := h
    obtain ⟨⟨_,hc,_⟩,⟨hcd,_⟩,hd,_,hq,_⟩ := k
    have hl := hp.two_le
    have hr := hq.two_le
    have e : a*b = c*d := by omega
    have ea := (factor_first ha hb hab).1
    rw [e,(factor_first hc hd hcd).1] at ea
    subst c
    exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ ha.ne_zero e))
  · intro p h
    simp only [mem_filter,mem_range] at h
    obtain ⟨⟨⟨hp,ha,h2⟩,h1,hlt⟩,hc⟩ := h
    obtain ⟨a,b,ha',hb,hle,hlarge,he⟩ :=
      large_factors h1 (by omega : t-p ≤ 4*m) hlt (by omega)
    have hu : b ≤ t/a := (Nat.le_div_iff_mul_le ha'.pos).mpr (by rw [mul_comm]; omega)
    have hs : a ≤ Nat.sqrt t := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hle).trans (by omega))
    have he' : t-a*b = p := by omega
    refine ⟨⟨a,b⟩,?_,he'⟩
    simp only [mem_filter,mem_sigma,mem_Icc,mem_range,he']
    exact ⟨⟨by omega,ha',hlarge⟩,⟨hle,hu⟩,hb,hp,ha,h2⟩

-- Partition the common set of primes p according to q being prime, 1 or composite.
lemma composite_partition (m t : ℕ) (ht : 2*m ≤ t) (he : 2 ∣ t) :
    let a := ((range (2*m)).filter (fun p => p.Prime ∧ p ≠ 2))
    let g := ((range (2*m)).filter (fun p => (p.Prime ∧ p ≠ 2) ∧
      ((t-p).Prime ∧ t-p ≠ 2))).card
    g + (a.filter (fun p => t-p = 1)).card +
      (a.filter (fun p => 1 < t-p ∧ (t-p).minFac < t-p)).card = a.card := by
  intro a g
  let c := (fun p => 1 < t-p ∧ (t-p).minFac < t-p)
  let rest := a.filter fun p => ¬ c p
  have e1 : rest.filter (fun p => t-p = 1) = a.filter (fun p => t-p = 1) := by
    ext p
    simp only [rest,c,mem_filter]
    grind
  have e2 : rest.filter (fun p => ¬ t-p = 1) =
      (range (2*m)).filter (fun p => (p.Prime ∧ p ≠ 2) ∧
        ((t-p).Prime ∧ t-p ≠ 2)) := by
    ext p
    simp only [rest,c,a,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨⟨hl,hp,hn⟩,hc⟩,hu⟩
      have hle : t-p ≤ (t-p).minFac := by omega
      have heq := le_antisymm (Nat.minFac_le (by omega : 0 < t-p)) hle
      have h2 : t-p ≠ 2 := by
        intro h
        obtain ⟨r,hr⟩ := he
        have hd : 2 ∣ p := ⟨r-1,by omega⟩
        exact hn ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
      exact ⟨hl,⟨hp,hn⟩,Nat.prime_def_minFac.mpr ⟨by omega,heq⟩,h2⟩
    · rintro ⟨hl,hp,hq,_⟩
      obtain ⟨hle,heq⟩ := Nat.prime_def_minFac.mp hq
      exact ⟨⟨⟨hl,hp⟩,by omega⟩,by omega⟩
  have h1 := card_filter_add_card_filter_not (s := rest) (fun p => t-p = 1)
  rw [e1,e2] at h1
  have h2 := card_filter_add_card_filter_not (s := a) c
  change (a.filter c).card + rest.card = a.card at h2
  change (a.filter (fun p => t-p = 1)).card + g = rest.card at h1
  change g + _ + (a.filter c).card = _
  omega

lemma block_decomposition (m t : ℕ) (ht : 2*m ≤ t) (hu : t ≤ 4*m) (he : 2 ∣ t) :
    let a := ((range (2*m)).filter (fun p => p.Prime ∧ p ≠ 2))
    let s := fun t : ℕ =>
      ∑ d ∈ range (Nat.sqrt (4*m)+1) with d.Prime ∧ d^3 ≤ 4*m,
        ((range (2*m)).filter fun p =>
          p.Prime ∧ p ≠ 2 ∧ p+d < t ∧ p % d = t % d ∧
          ∀ r ∈ range d, r.Prime → p % r ≠ t % r).card
    let b := fun t : ℕ =>
      ∑ a ∈ range (Nat.sqrt t+1) with a.Prime ∧ 4*m < a^3,
        ((Icc a (t/a)).filter fun b =>
          b.Prime ∧ t-a*b < 2*m ∧ (t-a*b).Prime ∧ t-a*b ≠ 2).card
    ((range (2*m)).filter (fun p => (p.Prime ∧ p ≠ 2) ∧ ((t-p).Prime ∧ t-p ≠ 2))).card +
      (a.filter (fun p => t-p = 1)).card + (s t + b t) = a.card := by
  intro a s b
  have h := card_filter_add_card_filter_not (s := a.filter (fun p => 1 < t-p ∧ (t-p).minFac < t-p))
    (fun p => (t-p).minFac^3 ≤ 4*m)
  have hs : s t + b t = (a.filter (fun p => 1 < t-p ∧ (t-p).minFac < t-p)).card := by
    exact (congrArg₂ Nat.add (sieve_card m t) (semiprime_card m t hu)).trans h
  rw [hs]
  exact composite_partition m t ht he

lemma units_at_two_blocks (m : ℕ) (hm : 2 ≤ m) :
    let a := ((range (2*m)).filter (fun p => p.Prime ∧ p ≠ 2))
    (a.filter (fun p => 2*m-p = 1)).card = (if (2*m-1).Prime then 1 else 0) ∧
    (a.filter (fun p => 4*m-p = 1)).card = 0 := by
  intro a
  have low : a.filter (fun p => 2*m-p = 1) =
      (if (2*m-1).Prime then {2*m-1} else ∅) := by
    ext p
    simp only [mem_filter,a,mem_range]
    split_ifs with h
    · rw [mem_singleton]
      constructor
      · intro; omega
      · rintro rfl
        exact ⟨⟨by omega,h,by omega⟩,by omega⟩
    · simp only [notMem_empty,iff_false]
      rintro ⟨⟨_,hp,_⟩,he⟩
      exact h ((show p=2*m-1 by omega) ▸ hp)
  have high : a.filter (fun p => 4*m-p = 1) = ∅ := by
    ext p
    simp only [mem_filter,a,mem_range,notMem_empty,iff_false]
    omega
  rw [low,high]
  split <;> simp

lemma from_balance (m T : ℕ) (hm : 2 < m) :
    let s := fun t : ℕ =>
      ∑ d ∈ range (Nat.sqrt (4*m)+1) with d.Prime ∧ d^3 ≤ 4*m,
        ((range (2*m)).filter fun p =>
          p.Prime ∧ p ≠ 2 ∧ p+d < t ∧ p % d = t % d ∧
          ∀ r ∈ range d, r.Prime → p % r ≠ t % r).card
    let b := fun t : ℕ =>
      ∑ a ∈ range (Nat.sqrt t+1) with a.Prime ∧ 4*m < a^3,
        ((Icc a (t/a)).filter fun b =>
          b.Prime ∧ t-a*b < 2*m ∧ (t-a*b).Prime ∧ t-a*b ≠ 2).card
    s (2*m) ≤ s (4*m) + T + (if m.Prime then 1 else 0) →
    b (2*m) + T + (if (2*m-1).Prime then 1 else 0) ≤ b (4*m) →
    G (4*m) ≤ 2 * G (2*m) := by
  intro s b hs hb
  let a := ((range (2*m)).filter (fun p => p.Prime ∧ p ≠ 2))
  let g := fun t : ℕ =>
    ((range (2*m)).filter (fun p => (p.Prime ∧ p ≠ 2) ∧ ((t-p).Prime ∧ t-p ≠ 2))).card
  have h1 : g (2*m) + (a.filter (fun p => 2*m-p = 1)).card + (s (2*m) + b (2*m)) = a.card :=
    block_decomposition m (2*m) le_rfl (by omega) (dvd_mul_right 2 m)
  have h2 : g (4*m) + (a.filter (fun p => 4*m-p = 1)).card + (s (4*m) + b (4*m)) = a.card :=
    block_decomposition m (4*m) (by omega) le_rfl ⟨2*m,by omega⟩
  have hu := units_at_two_blocks m hm.le
  rw [hu.1] at h1
  rw [hu.2] at h2
  rw [lower_block,upper_block]
  change g (4*m) ≤ g (2*m) + _
  have hn : m ≠ 2 := by omega
  by_cases h : m.Prime
  · rw [if_pos ⟨h,hn⟩]
    rw [if_pos h] at hs
    omega
  · rw [if_neg (fun hp => h hp.1)]
    rw [if_neg h] at hs
    omega

/- Finite certificate. Use bit i for the candidate i in one mask, and
   bit 1000000 - i in the other. Each divisor strikes a progression
   starting at twice that divisor. We also strike 0, 1 and 2.
   Aligning the second mask by a shift tests both summands at once. -/

lemma split_bit (a b d : ℕ) (hb : b < 2^d) (i : ℕ) :
    (b + a * 2^d).testBit i = if i < d then b.testBit i else a.testBit (i-d) := by
  split_ifs with h
  · have e : (b + a * 2^d) % 2^d = b := by simp [Nat.mod_eq_of_lt hb]
    have h' := Nat.testBit_mod_two_pow (b + a * 2^d) d i
    rw [e] at h'
    simpa [h] using h'.symm
  · have e : (b + a * 2^d) / 2^d = a := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hb, zero_add]
    have h' := Nat.testBit_add (b + a * 2^d) (i-d) d
    rwa [Nat.sub_add_cancel (by omega : d ≤ i), e] at h'

lemma geom_nat (d : ℕ) (hd : 0 < d) (k : ℕ) :
    (2^(d*k)-1)/(2^d-1) = ∑ j ∈ range k, (2:ℕ)^(d*j) := by
  have hd1 : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  suffices h : (∑ j ∈ range k, (2:ℕ)^(d*j)) * (2^d-1) + 1 = 2^(d*k) by
    rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, mul_add, mul_one, pow_add]
    rw [Nat.mul_sub_left_distrib (2^(d*k)), mul_one]
    have h : 2^(d*k) ≤ (2:ℕ)^(d*k) * 2^d := Nat.le_mul_of_pos_right _ (by omega)
    omega

lemma spaced_bits (d : ℕ) (hd : 0 < d) (k : ℕ) (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    (∑ j ∈ range k, if P j then (2:ℕ)^(d*j) else 0).testBit i = true ↔
    ∃ j < k, P j ∧ i = d*j := by
  induction k generalizing P i with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', add_comm]
    have e : (∑ j ∈ range k, if P (j+1) then (2:ℕ)^(d*(j+1)) else 0) =
        (∑ j ∈ range k, if P (j+1) then (2:ℕ)^(d*j) else 0) * 2^d := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by split <;> simp [mul_add, pow_add]
    rw [e, split_bit _ _ _ (by
      have : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
      simp only [mul_zero, pow_zero]; split <;> omega)]
    by_cases h : i < d
    · rw [if_pos h]
      constructor
      · split_ifs with h0
        · rw [Nat.testBit_two_pow, decide_eq_true_eq]
          intro e0
          exact ⟨0,by omega,h0,e0.symm⟩
        · simp
      · rintro ⟨j,hj,hp,rfl⟩
        have : j = 0 := by
          by_contra hn
          have := Nat.le_mul_of_pos_right d (by omega : 0 < j)
          omega
        subst j
        simp [hp]
    · rw [if_neg h, ih (fun j => P (j+1)) (i-d)]
      constructor
      · rintro ⟨j,hj,hp,he⟩
        exact ⟨j+1,by omega,hp,by rw [mul_add,mul_one]; omega⟩
      · rintro ⟨_|j,hj,hp,he⟩
        · simp at he; omega
        · rw [mul_add,mul_one] at he
          exact ⟨j,by omega,hp,by omega⟩

lemma rep_bits (d k i : ℕ) (hd : 0 < d) :
    (((1 <<< (d*k))-1)/((1 <<< d)-1) : ℕ).testBit i = true ↔
    ∃ j < k, i = d*j := by
  simp only [Nat.shiftLeft_eq, one_mul, geom_nat d hd]
  simpa using spaced_bits d hd k (fun _ => True) i

-- Within one column modulo 20 the powers of 2 are all 1 modulo 2^20 - 1.
-- The column length is strictly smaller than the modulus.
lemma column_count (x j : ℕ) :
    ((x >>> j) &&& (((1 <<< (20 * 50001))-1)/((1 <<< 20)-1))) % 1048575 =
    ((range 50001).filter (fun k => x.testBit (j+20*k) = true)).card := by
  let P := fun k => x.testBit (j+20*k) = true
  have c : (x >>> j) &&& (((1 <<< (20 * 50001))-1)/((1 <<< 20)-1)) =
      ∑ k ∈ range 50001, if P k then (2:ℕ)^(20*k) else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [spaced_bits _ (by decide), Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
      rep_bits _ _ _ (by decide)]
    constructor
    · rintro ⟨h, k, hk, rfl⟩
      exact ⟨k,hk,h,rfl⟩
    · rintro ⟨k,hk,h,rfl⟩
      exact ⟨h,k,hk,rfl⟩
  rw [c]
  change _ = ((range 50001).filter P).card
  have b : ((range 50001).filter P).card < 1048575 := by
    have := card_filter_le (s := range 50001) P
    rw [card_range] at this
    omega
  rw [← Nat.mod_eq_of_lt b, card_filter]
  apply Nat.ModEq.sum
  intro k _
  split
  · rw [pow_mul]
    have h : 2^20 ≡ 1 [MOD 1048575] := by decide
    simpa only [one_pow] using h.pow k
  · exact Nat.ModEq.refl _

lemma count_mask (x n : ℕ) (hn : n ≤ 1000000)
    (P : ℕ → Prop) [DecidablePred P] (hp : ∀ i, x.testBit i = true ↔ i < n + 1 ∧ P i) :
    ((List.range 20).map (fun j =>
      ((x >>> j) &&& (((1 <<< (20*50001))-1)/((1 <<< 20)-1))) % 1048575)).sum =
    ((range (n+1)).filter P).card := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [column_count]
  rw [show (∑ j ∈ range 20, ((range 50001).filter (fun k => x.testBit (j+20*k) = true)).card)
      = (((range 20) ×ˢ (range 50001)).filter
          (fun jk => x.testBit (jk.1+20*jk.2) = true)).card by
    simp only [card_filter, sum_product]]
  refine card_bij (fun jk _ => jk.1+20*jk.2) ?_ ?_ ?_
  · intro jk h
    rw [mem_filter,mem_range]
    exact (hp _).mp (mem_filter.mp h).2
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k e
    simp only [mem_filter,mem_product,mem_range, Prod.mk.injEq] at h k e ⊢
    omega
  · intro i hi
    rw [mem_filter,mem_range] at hi
    refine ⟨(i%20,i/20), ?_, Nat.mod_add_div i 20⟩
    simp only [mem_filter,mem_product,mem_range,Nat.mod_add_div,hp]
    exact ⟨⟨by omega,by omega⟩,hi⟩

lemma strike_mem (ds : List ℕ) (f : ℕ → ℕ) (a i : ℕ) :
    (ds.foldr (fun d b => f d ||| b) a).testBit i = true ↔
    a.testBit i = true ∨ ∃ d ∈ ds, (f d).testBit i = true := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    grind

lemma forward_rep (d i : ℕ) (hd : 2 ≤ d) (hi : i ≤ 1000000) :
    (∃ j < 1000000 / d - 1, i = 2*d+d*j) ↔ d ∣ i ∧ d < i := by
  have hd' : 0 < d := by omega
  constructor
  · rintro ⟨j,_,rfl⟩
    exact ⟨dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _), by omega⟩
  · rintro ⟨⟨k,rfl⟩,hle⟩
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hle
    have hk' : k ≤ 1000000 / d := (Nat.le_div_iff_mul_le hd').mpr (by rwa [mul_comm])
    refine ⟨k-2,by omega,?_⟩
    calc
      d*k = d*(2+(k-2)) := by rw [show 2+(k-2)=k by omega]
      _ = _ := by ring

lemma reverse_rep (d i : ℕ) (hd : 2 ≤ d) (hi : i ≤ 1000000) :
    (∃ j < 1000000 / d - 1, 1000000-i = 1000000%d+d*j) ↔ d ∣ i ∧ d < i := by
  have e := Nat.mod_add_div 1000000 d
  have hd' : 0 < d := by omega
  constructor
  · rintro ⟨j,hj,he⟩
    have le : d*(j+2) ≤ d*(1000000/d) := Nat.mul_le_mul_left d (by omega)
    rw [mul_add,mul_two] at le
    have hi' : i = d*(1000000/d)-d*j := by omega
    exact ⟨⟨1000000/d-j,by rw [Nat.mul_sub_left_distrib]; exact hi'⟩,by omega⟩
  · rintro ⟨⟨k,rfl⟩,hle⟩
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hle
    have hk' : k ≤ 1000000 / d := (Nat.le_div_iff_mul_le hd').mpr (by rwa [mul_comm])
    refine ⟨1000000/d-k,by omega,?_⟩
    have le := Nat.mul_le_mul_left d hk'
    rw [Nat.mul_sub_left_distrib]
    omega

lemma mark_iff (i : ℕ) (hi : i ≤ 1000000) :
    ¬(i.Prime ∧ i ≠ 2) ↔
      i < 3 ∨ ∃ d ∈ List.range' 2 999, d ∣ i ∧ d < i := by
  constructor
  · intro hn
    by_cases h : i < 3
    · exact Or.inl h
    have hp : ¬ i.Prime := fun a => hn ⟨a,by omega⟩
    have hd := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hs := Nat.minFac_sq_le_self (by omega : 0 < i) hp
    have hu : i.minFac ≤ 1000 := by nlinarith
    have ht : i.minFac < i := by nlinarith
    refine Or.inr ⟨i.minFac, ?_, Nat.minFac_dvd i, ht⟩
    rw [List.mem_range']
    exact ⟨i.minFac-2,by omega,by omega⟩
  · rintro (h|⟨d,hd,hdiv,hlt⟩) ⟨hp,hne⟩
    · have := hp.two_le
      omega
    · have := (Nat.prime_def_lt.mp hp).2 d hlt hdiv
      rw [List.mem_range'] at hd
      obtain ⟨j,hj,he⟩ := hd
      omega

lemma bits_shifted (d k b i : ℕ) (hd : 2 ≤ d) :
    ((((1 <<< (d*k))-1) / ((1 <<< d)-1) : ℕ) <<< b).testBit i = true ↔
      ∃ j < k, i = b + d*j := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    rep_bits _ _ _ (by omega)]
  constructor
  · rintro ⟨hi,j,hj,he⟩
    exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨by omega,j,hj,by omega⟩

lemma draw_masks (block : ℕ → ℕ)
    (hb : ∀ d, block d = ((1 <<< (d*(1000000/d-1)))-1) / ((1 <<< d)-1)) :
    let ds := List.range' 2 999
    let f := ds.foldr (fun d a => (block d <<< (2*d)) ||| a) 7
    let r := ds.foldr (fun d a => (block d <<< (1000000%d)) ||| a) (7 <<< 999998)
    ∀ i : ℕ, i ≤ 1000000 →
      (f.testBit i = true ↔ ¬ (i.Prime ∧ i ≠ 2)) ∧
      (r.testBit (1000000-i) = true ↔ ¬ (i.Prime ∧ i ≠ 2)) := by
  intro ds f r i hi
  have h7 (j : ℕ) : (7 : ℕ).testBit j = true ↔ j < 3 := by
    rw [show (7:ℕ) = 2^3-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have hd : ∀ d ∈ ds, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'] at hd
    obtain ⟨j,_,hj⟩ := hd
    omega
  rw [mark_iff _ hi]
  constructor
  · change (ds.foldr (fun d a => (block d <<< (2*d)) ||| a) 7).testBit i = true ↔ _
    rw [strike_mem ds (fun d => block d <<< (2*d)),h7]
    apply or_congr_right
    exact exists_congr fun d => and_congr_right fun h => by
      rw [hb, bits_shifted _ _ _ _ (hd d h), forward_rep d i (hd d h) hi]
  · change (ds.foldr (fun d a => (block d <<< (1000000%d)) ||| a) (7 <<< 999998)).testBit
      (1000000-i) = true ↔ _
    rw [strike_mem ds (fun d => block d <<< (1000000%d)), Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, h7]
    apply or_congr (by omega)
    exact exists_congr fun d => and_congr_right fun h => by
      rw [hb, bits_shifted _ _ _ _ (hd d h), reverse_rep d i (hd d h) hi]

lemma read_masks (f r n : ℕ) (hn : n ≤ 1000000)
    (hm : ∀ i : ℕ, i ≤ 1000000 →
      (f.testBit i = true ↔ ¬ (i.Prime ∧ i ≠ 2)) ∧
      (r.testBit (1000000-i) = true ↔ ¬ (i.Prime ∧ i ≠ 2))) :
    let x := ((1 <<< (n/2+1))-1) ^^^ (((1 <<< (n/2+1))-1) &&& (f ||| (r >>> (1000000-n))))
    ((List.range 20).map (fun j => ((x >>> j) &&&
      (((1 <<< (20*50001))-1)/((1 <<< 20)-1))) % 1048575)).sum =
    ((range (n+1)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ (n-p).Prime ∧ n-p ≠ 2 ∧ p ≤ n-p)).card := by
  intro x
  apply count_mask x n hn
  intro i
  have h : ((1 <<< (n/2+1))-1 : ℕ).testBit i = decide (i < n/2+1) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  unfold x
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,h]
  by_cases hi : i < n/2+1
  · rw [show 1000000-n+i = 1000000-(n-i) by omega]
    have ha := (hm i (by omega)).1
    have hb := (hm (n-i) (by omega)).2
    have hle : i ≤ n-i := by omega
    have hr : i < n+1 := by omega
    simp only [hi,decide_true,Bool.true_and,Bool.true_xor, Bool.not_eq_true',
      Bool.or_eq_false_iff,hr,hle,and_true,true_and]
    grind
  · simp only [hi,decide_false,Bool.false_and,Bool.false_xor, Bool.false_eq_true, false_iff]
    rintro ⟨_,_,_,_,_,hle⟩
    omega

-- The kernel evaluates both endpoint counts and all 117 further comparisons.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma finite_counts :
  let ss : List ℕ := [22804, 22891, 22996, 22999, 23344, 23491, 23581, 24016, 24226, 24919,
       25276, 25279, 25516, 25801, 26491, 26599, 26704, 27559, 28801, 30169,
       31126, 32236, 33214, 33529, 33796, 34072, 34114, 34228, 34831, 34966,
       35059, 35218, 35269, 35314, 35524, 35792, 35950, 36709, 37231, 37594,
       37756, 37780, 37819, 38086, 38524, 38647, 38779, 38848, 39076, 39241,
       39964, 40024, 40669, 40891, 41011, 41077, 41089, 41263, 41809, 42244,
       42808, 43393, 43531, 43594, 45769, 46549, 47704, 58054, 65656, 65992,
       66448, 67768, 70264, 70666, 71686, 72343, 82282, 83719, 85318, 89806,
       91642, 98333, 133384, 139222, 146149, 213679]
  let bs : List ℕ := [22867, 22952, 22978, 23119, 23539, 24263, 24602, 25163, 25741, 27502,
       28103, 28231, 28501, 29446, 29503, 30188, 30499, 30937, 32734, 44053,
       49787, 50366, 54388, 55466, 56836, 57289, 57709, 58004, 60256, 62032,
       62257]
  2 * G (2*22564) < G (4*22564) ∧
    ∀ m ∈ ss ++ bs, G (4*m) ≤ 2 * G (2*m) := by
  intro ss bs
  let rep := fun (d k : ℕ) => ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
  let block := fun (d : ℕ) => rep d (1000000 / d - 1)
  let ds := List.range' 2 999
  let forward := ds.foldr (fun d a => (block d <<< (2*d)) ||| a) 7
  let reverse := ds.foldr (fun d a => (block d <<< (1000000 % d)) ||| a) (7 <<< 999998)
  let count := fun (n : ℕ) =>
    let x := ((1 <<< (n/2+1))-1) ^^^ (((1 <<< (n/2+1))-1) &&& (forward ||| (reverse >>> (1000000-n))))
    ((List.range 20).map (fun j => ((x >>> j) &&& rep 20 50001) % 1048575)).sum
  have hc :
    2 * count (2*22564) < count (4*22564) ∧
      (ss ++ bs).all (fun m => decide (4*m ≤ 1000000 ∧ count (4*m) ≤ 2 * count (2*m))) = true := by
    decide +kernel
  have he (n : ℕ) (hn : n ≤ 1000000) : count n = G n := by
    exact read_masks forward reverse n hn (draw_masks block (fun _ => rfl))
  constructor
  · rw [← he (2*22564) (by decide), ← he (4*22564) (by decide)]
    exact hc.1
  · intro m hm
    have h := List.all_eq_true.mp hc.2 m hm
    obtain ⟨le,lt⟩ := of_decide_eq_true h
    rw [← he (2*m) (by omega), ← he (4*m) le]
    exact lt

lemma combined (h1 : H1) (h2 : H2) :
    IsGreatest {m : ℕ | 1 ≤ m ∧ 2 * G (2 * m) < G (4 * m)} 22564 := by
  refine ⟨⟨by decide,finite_counts.1⟩,?_⟩
  rintro m ⟨_,hm⟩
  by_contra! h
  apply (not_le.mpr hm)
  let ss : List ℕ := [22804, 22891, 22996, 22999, 23344, 23491, 23581, 24016, 24226, 24919,
       25276, 25279, 25516, 25801, 26491, 26599, 26704, 27559, 28801, 30169,
       31126, 32236, 33214, 33529, 33796, 34072, 34114, 34228, 34831, 34966,
       35059, 35218, 35269, 35314, 35524, 35792, 35950, 36709, 37231, 37594,
       37756, 37780, 37819, 38086, 38524, 38647, 38779, 38848, 39076, 39241,
       39964, 40024, 40669, 40891, 41011, 41077, 41089, 41263, 41809, 42244,
       42808, 43393, 43531, 43594, 45769, 46549, 47704, 58054, 65656, 65992,
       66448, 67768, 70264, 70666, 71686, 72343, 82282, 83719, 85318, 89806,
       91642, 98333, 133384, 139222, 146149, 213679]
  let bs : List ℕ := [22867, 22952, 22978, 23119, 23539, 24263, 24602, 25163, 25741, 27502,
       28103, 28231, 28501, 29446, 29503, 30188, 30499, 30937, 32734, 44053,
       49787, 50366, 54388, 55466, 56836, 57289, 57709, 58004, 60256, 62032,
       62257]
  by_cases hmem : m ∈ ss ++ bs
  · exact finite_counts.2 m hmem
  · have hs : m ∉ ss := fun h' => hmem (List.mem_append.mpr (Or.inl h'))
    have hb : m ∉ bs := fun h' => hmem (List.mem_append.mpr (Or.inr h'))
    let ps := m.primeFactors.erase 2
    let T := (9*m * ∏ r ∈ ps, (r-1)) / (2 * (Nat.clog 2 (2*m)-3)^3 * ∏ r ∈ ps, (r-2))
    exact from_balance m T (by omega) (h1 m h hs) (h2 m h hb)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335226.main := by
  exact fun h1 h2 => combined h1 h2

end OMA.R_oeis_a335226_R2
