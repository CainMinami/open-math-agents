import OMAReductions.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1

/-!
# Introduction of primes and the dyadic obstruction

All indices are zero based. We write x, y, z for a (j+3), a (j+4), a (j+5).
Only the prefix through z is assumed. The deterministic opening uses the
certificate machinery of the parent reduction by @PythonProgrammer77.
-/

namespace OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1_H2_R1

open OMA.S_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136

variable {a : ℕ → ℕ} {j p : ℕ}

/-- A prime transmitted to the output from one of the last two inputs. -/
lemma carrier (h : IsLeast (admissible a j) (a (j+3))) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a (j+3) ∧ r ∣ a (j+1) * a (j+2) ∧ ¬ r ∣ a j := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.1.2.2.2)
  obtain ⟨ho, hi⟩ := Nat.dvd_gcd_iff.mp hd
  exact ⟨r, hr, ho, hi, hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left ho h.1.2.2.1)⟩

lemma option_of_factor {m r : ℕ} (hr : r.Prime) (hm : 0 < m) (hd : r ∣ m)
    (hi : r ∣ a (j+1) * a (j+2)) (hc : Nat.Coprime m (a j))
    (hu : ∀ i ≤ j+2, a i ≠ m) : m ∈ admissible a j := by
  exact ⟨hm, hu, hc.gcd_eq_one, hr.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd hi))⟩

lemma unused_of_factor {b m : ℕ} (hf : ∀ i < b, ¬ p ∣ a i)
    (hd : p ∣ m) (hb : j+2 < b) : ∀ i ≤ j+2, a i ≠ m := by
  intro i hi he
  exact hf i (by omega) (he.symm ▸ hd)

/-- An active r gives a comparison with r times ANY previously unseen prime. -/
lemma compare_new {r : ℕ} (h : IsLeast (admissible a j) (a (j+3)))
    (hr : r.Prime) (hi : r ∣ a (j+1) * a (j+2)) (hb : ¬ r ∣ a j)
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i) : a (j+3) ≤ r*p := by
  refine h.2 (option_of_factor hr (Nat.mul_pos hr.pos hp.pos) (dvd_mul_right r p) hi
    ((hr.coprime_iff_not_dvd.mpr hb).mul_left
      (hp.coprime_iff_not_dvd.mpr (hf j (by omega)))) ?_)
  exact unused_of_factor hf (dvd_mul_left p r) (by omega)

/-- Global introduction law. The first term containing a new prime p is
exactly r*p for a carrier r, and every smaller prime has already occurred
as a factor. The three seeds need not be in any particular order. -/
theorem first_contact (h : IsLeast (admissible a j) (a (j+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i) (hd : p ∣ a (j+3)) :
    (∃ r : ℕ, r.Prime ∧ r ∣ a (j+1) * a (j+2) ∧ a (j+3) = r*p) ∧
    ∀ q : ℕ, q.Prime → q < p → ∃ i < j+3, q ∣ a i := by
  obtain ⟨r, hr, ho, hi, hb⟩ := carrier h
  have hn : ¬ p ∣ r := by
    intro hd'
    rcases hp.dvd_mul.mp (hd'.trans hi) with ha | ha
    · exact hf (j+1) (by omega) ha
    · exact hf (j+2) (by omega) ha
  have hdiv := (hp.coprime_iff_not_dvd.mpr hn).symm.mul_dvd_of_dvd_of_dvd ho hd
  have he := le_antisymm (compare_new h hr hi hb hp hf) (Nat.le_of_dvd h.1.1 hdiv)
  refine ⟨⟨r, hr, hi, he⟩, ?_⟩
  intro q hq hl
  by_contra! hqf
  have hle := compare_new h hr hi hb hq hqf
  rw [he] at hle
  exact (not_le_of_gt hl) (Nat.le_of_mul_le_mul_left hle hr.pos)

/-- An even first contact with an odd prime also forces 2 to have been active. -/
lemma even_contact (h : IsLeast (admissible a j) (a (j+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i) (hd : p ∣ a (j+3))
    (hp2 : p ≠ 2) (hx : 2 ∣ a (j+3)) :
    a (j+3) = 2*p ∧ 2 ∣ a (j+1) * a (j+2) := by
  obtain ⟨r, hr, hi, he⟩ := (first_contact h hp hf hd).1
  rw [he] at hx
  have hr2 := (Nat.prime_two.dvd_mul.mp hx).resolve_right
    (fun h' => hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h'))
  have heq := (hr.dvd_iff_eq (by decide : 2 ≠ 1)).mp hr2
  subst r
  exact ⟨he, hi⟩

/-- Larger primes that miss the seeds cannot have arrived earlier. -/
lemma unvisited_above {n q : ℕ}
    (h : ∀ l < n, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hf : ∀ i < n, ¬ p ∣ a i)
    (hq : q.Prime) (hl : p < q) (hs : ∀ i < 3, ¬ q ∣ a i) :
    ∀ i < n, ¬ q ∣ a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hd
    by_cases hi' : i < 3
    · exact hs i hi' hd
    obtain ⟨k, rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
    obtain ⟨t, ht, hpt⟩ := (first_contact (h k (by omega)) hq
      (fun u hu => ih u hu (by omega)) hd).2 p hp hl
    exact hf t (by omega) hpt

/-- A previously chosen pure power of two puts a lower bound on every
prime still absent. Its carrier can only have been 2. -/
lemma prior_power_bound {k : ℕ} (h : IsLeast (admissible a j) (a (j+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i)
    (he : a (j+3) = 2^k) : 2^k ≤ 2*p := by
  obtain ⟨r, hr, ho, hi, hb⟩ := carrier h
  rw [he] at ho
  have heq := (Nat.prime_two.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow ho)
  have hle := compare_new h hr hi hb hp hf
  rwa [he, ← heq] at hle

open OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1 (checked_step check_part depends_on_prefix)

/- A short independent checkpoint extracted from the parent's packed opening. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma checkpoint : ∃ f : ℕ → ℕ, f 0 = 27 ∧ f 1 = 62 ∧ f 2 = 45 ∧ f 70 = 64 ∧
    f 3 = 2 ∧ f 4 = 3 ∧ f 9 = 5 ∧ f 66 = 31 ∧
    ∀ i < 68, IsLeast (admissible f i) (f (i+3)) := by
  let f := fun i : ℕ => ((242422183552797470884692096676582520772814375621745709457551663573428456889029066714231673650723419978088009869490748412377910965862309967280762356626708353687890630098459 : ℕ) >>> (8*i)) % 256
  let test := fun n : ℕ =>
    let x := f n
    let u := f (n+1) * f (n+2)
    let v := f (n+3)
    let mask := Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b ||| (2 : ℕ)^(f i)) (n+3)
    (0 < v && !mask.testBit v && Nat.gcd v x == 1 && 1 < Nat.gcd v u) &&
    Nat.rec (motive := fun _ => Bool) true (fun k b =>
      (k == 0 || mask.testBit k || !(Nat.gcd k x == 1) || !(1 < Nat.gcd k u)) && b) v
  refine ⟨f, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro i hi
  apply checked_step
  change test i = true
  have ht : (List.range' 0 68).all test = true := by
    dsimp only [test, f]
    as_aux_lemma => decide +kernel
  exact check_part test 0 68 ht i (by omega) hi

lemma opening_values {n : ℕ} (hn : 68 ≤ n)
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < n, IsLeast (admissible a l) (a (l+3))) :
    a 70 = 64 ∧ a 3 = 2 ∧ a 4 = 3 ∧ a 9 = 5 ∧ a 66 = 31 := by
  obtain ⟨f, h₀, h₁, h₂, he, h3, h4, h9, h66, h⟩ := checkpoint
  suffices ∀ i ≤ 70, a i = f i from
    ⟨(this 70 le_rfl).trans he, (this 3 (by decide)).trans h3, (this 4 (by decide)).trans h4,
      (this 9 (by decide)).trans h9, (this 66 (by decide)).trans h66⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hs : i < 3
    · interval_cases i
      · exact ha.trans h₀.symm
      · exact hb.trans h₁.symm
      · exact hc.trans h₂.symm
    obtain ⟨l, rfl⟩ : ∃ l, i = l+3 := ⟨i-3, by omega⟩
    have hg := hist l (by omega)
    rw [depends_on_prefix (f := a) (g := f) l (fun t ht => ih t (by omega) (by omega))] at hg
    exact hg.unique (h l (by omega))

/-- At the dyadic threshold immediately above p there is no equality at
the upper end, since p itself is an odd prime. -/
lemma dyadic (hp : p.Prime) (hl : 2 < p) :
    ∃ k : ℕ, p < 2^k ∧ 2^k < 2*p := by
  have hex : ∃ k : ℕ, p < 2^k := ⟨p, Nat.lt_two_pow_self⟩
  have hgt := Nat.find_spec hex
  have hk : Nat.find hex ≠ 0 := by
    intro he
    rw [he, pow_zero] at hgt
    omega
  obtain ⟨k, he⟩ : ∃ k, Nat.find hex = k+1 := ⟨Nat.find hex - 1, by omega⟩
  have hle : 2^k ≤ p := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  have hne : 2^k ≠ p := by
    intro heq
    have hd : p ∣ 2^k := by rw [heq]
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
    omega
  refine ⟨Nat.find hex, hgt, ?_⟩
  rw [he, pow_succ]
  omega

lemma support_coprime {x m b : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ m → q ∣ x) (hc : Nat.Coprime x b) :
    Nat.Coprime m b := by
  apply Nat.coprime_of_dvd
  intro q hq hqm
  exact hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (hs q hq hqm) hc)

/-- Every larger pure power of 2 is missing before a prime introduction. -/
lemma unused_dyadic {k : ℕ} (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i)
    (hl : 31 < p) (ht : p < 2^k) : ∀ i < j+3, a i ≠ 2 * 2^k := by
  intro i hi he
  by_cases hi' : i < 3
  · interval_cases i <;> omega
  obtain ⟨l, rfl⟩ : ∃ l, i = l+3 := ⟨i-3, by omega⟩
  rw [← pow_succ'] at he
  have hh := prior_power_bound (hist l (by omega)) hp (fun t ht' => hf t (by omega)) he
  rw [pow_succ] at hh
  omega

lemma prime_seed {q : ℕ} (hq : q.Prime) (hl : 31 < q)
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45) :
    ∀ i < 3, ¬ q ∣ a i := by
  intro i hi
  interval_cases i
  · rw [ha]
    exact fun hd => (by omega : ¬ q ≤ 27) (Nat.le_of_dvd (by decide) hd)
  · rw [hb, show (62 : ℕ) = 2*31 by decide]
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by decide) h
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega
  · rw [hc, show (45 : ℕ) = 5*9 by decide]
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by decide) h
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega

/-- At an even first contact the middle term, if blocked, is p itself. -/
lemma middle_prime (h : IsLeast (admissible a (j+1)) (a (j+4)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i)
    (hx : a (j+3) = 2*p) (hy : ¬ 2 ∣ a (j+4))
    (hs : ∀ q : ℕ, q.Prime → q ∣ a (j+4) → q ∣ a (j+3)) :
    a (j+4) = p := by
  have hp0 := hp.pos
  have hpx : p ∣ a (j+3) := hx.symm ▸ dvd_mul_left p 2
  have hle : a (j+4) ≤ p := by
    apply h.2
    refine option_of_factor hp hp0 (dvd_refl _) (dvd_mul_of_dvd_right hpx _)
      (hp.coprime_iff_not_dvd.mpr (hf (j+1) (by omega))) ?_
    intro i hi he
    rcases lt_or_eq_of_le hi with ht | rfl
    · exact hf i ht (by rw [he])
    · change a (j+3) = p at he
      omega
  obtain ⟨q, hq, hd, _, _⟩ := carrier h
  have hdiv := hs q hq hd
  rw [hx] at hdiv
  have hq2 : ¬ q ∣ 2 := fun hh => hy ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hh ▸ hd)
  have he := (hp.dvd_iff_eq hq.ne_one).mp ((hq.dvd_mul.mp hdiv).resolve_left hq2)
  exact le_antisymm hle (Nat.le_of_dvd h.1.1 (he.symm ▸ hd))

/-- At z, any unused even below it would have to share a factor with d.
There is no dependence on y apart from its parity. -/
lemma covered_below (h : IsLeast (admissible a (j+2)) (a (j+5)))
    (hx : 2 ∣ a (j+3)) (hy : ¬ 2 ∣ a (j+4)) (hz : 2 ∣ a (j+5))
    {u : ℕ} (hu : 0 < u) (hlt : 2*u < a (j+5)) (hc : Nat.Coprime u (a (j+2))) :
    ∃ i ≤ j+3, a i = 2*u := by
  have ho := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left hz h.1.2.2.1)
  by_contra! hn
  apply (not_le_of_gt hlt)
  apply h.2
  refine option_of_factor Nat.prime_two (by omega) (dvd_mul_right 2 u)
    (dvd_mul_of_dvd_left hx _) ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).mul_left hc) ?_
  intro i hi he
  rcases lt_or_eq_of_le hi with ht | rfl
  · exact hn i (by omega) he
  · exact hy (he.symm ▸ dvd_mul_right 2 u)

/-- The power above x is available when z is chosen, even if the earlier
history contained parity defects. -/
lemma dyadic_cap {k : ℕ}
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i)
    (hl : 31 < p) (ht : p < 2^k)
    (hx : a (j+3) = 2*p) (hy : ¬ 2 ∣ a (j+4)) (hz : 2 ∣ a (j+5)) :
    a (j+5) ≤ 2 * 2^k := by
  have hh := hist (j+2) (by omega)
  have h2 : 2 ∣ a (j+3) := by rw [hx]; exact dvd_mul_right _ _
  have ho : Nat.Coprime 2 (a (j+2)) := Nat.Coprime.of_dvd_left hz hh.1.2.2.1
  apply hh.2
  refine option_of_factor Nat.prime_two (by omega) (dvd_mul_right _ _) (dvd_mul_of_dvd_left h2 _)
    (ho.mul_left (ho.pow_left k)) ?_
  intro i hi he
  by_cases hi' : i < j+3
  · exact unused_dyadic ha hb hc hist hp hf hl ht i hi' he
  rcases show i = j+3 ∨ i = j+4 by omega with rfl | rfl
  · omega
  · apply hy
    rw [he]
    exact dvd_mul_right _ _

/-- A blocked even z is strictly larger than x when 2 was active at x.
Indeed z was already eligible when x was selected. -/
lemma next_larger (h : IsLeast (admissible a j) (a (j+3)))
    (h' : IsLeast (admissible a (j+2)) (a (j+5)))
    (hi : 2 ∣ a (j+1) * a (j+2)) (hz : 2 ∣ a (j+5))
    (hs : ∀ q : ℕ, q.Prime → q ∣ a (j+5) → q ∣ a (j+3)) :
    a (j+3) < a (j+5) := by
  refine lt_of_le_of_ne (h.2 ?_) (h'.1.2.1 (j+3) (by omega))
  exact option_of_factor Nat.prime_two h'.1.1 hz hi (support_coprime hs h.1.2.2.1)
    (fun i hi' => h'.1.2.1 i (by omega))

lemma only_dyadic {k z : ℕ} (hp : p.Prime) (hl : 2 < p)
    (ht : 2^k < 2*p) (hz : 2 ∣ z) (hlo : 2*p < z) (hhi : z ≤ 2 * 2^k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∣ 2*p) :
    z = 2 * 2^k := by
  have hnp : ¬ p ∣ z := by
    intro hd
    obtain ⟨r, hr⟩ := hz
    rw [hr] at hd
    have hpr : p ∣ r := (hp.dvd_mul.mp hd).resolve_left
      (fun h' => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h'))
    obtain ⟨s, hs'⟩ := hpr
    have hs1 : 1 < s := by
      by_contra! hle
      interval_cases s <;> simp at hs' <;> omega
    have hh := Nat.mul_le_mul_left p (show 2 ≤ s by omega)
    omega
  have hd : z ∣ 2^z := by
    apply (Nat.dvd_pow_self_iff (by omega) (by decide : 2 ≠ 0)).mpr
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    refine Nat.mem_primeFactors.mpr ⟨hqp, ?_, by decide⟩
    rcases hqp.dvd_mul.mp (hs q hqp hqd) with hh | hh
    · exact hh
    · exact (hnp (((hp.dvd_iff_eq hqp.ne_one).mp hh).symm ▸ hqd)).elim
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hke : k < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ e by omega)
  rw [pow_succ] at hh
  omega

lemma last_prime {t : ℕ}
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i) (hl : 31 < p)
    (hx : a (j+3) = 2*p)
    (hcover : ∀ u, 0 < u → u < t → Nat.Coprime u (a (j+2)) → ∃ i ≤ j+3, a i = 2*u) :
    ∀ q : ℕ, q.Prime → q < t → q ≤ p := by
  intro q hq hqt
  by_contra! hpq
  have hqf := unvisited_above hist hp hf hq hpq (prime_seed hq (by omega) ha hb hc)
  obtain ⟨i, hi, he⟩ := hcover q hq.pos hqt
    (hq.coprime_iff_not_dvd.mpr (hqf (j+2) (by omega)))
  rcases lt_or_eq_of_le hi with hi' | rfl
  · apply hqf i hi'
    rw [he]
    exact dvd_mul_left _ _
  · omega

/-- A stop at a first contact is rigid. The exponent k describes the
unique dyadic half-threshold. The final clause concerns only history
through x and the odd blocker two places before z. -/
theorem fresh_stop (hn : 71 ≤ j+3)
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hx : 2 ∣ a (j+3)) (hy : ¬ 2 ∣ a (j+4)) (hz : 2 ∣ a (j+5))
    (hys : ∀ q : ℕ, q.Prime → q ∣ a (j+4) → q ∣ a (j+3))
    (hzs : ∀ q : ℕ, q.Prime → q ∣ a (j+5) → q ∣ a (j+3))
    (hp : p.Prime) (hd : p ∣ a (j+3)) (hf : ∀ i < j+3, ¬ p ∣ a i) :
    31 < p ∧ a (j+3) = 2*p ∧ a (j+4) = p ∧
    ∃ k : ℕ, p < 2^k ∧ 2^k < 2*p ∧ a (j+5) = 2 * 2^k ∧
      (∀ q : ℕ, q.Prime → q < 2^k → q ≤ p) ∧
      ∀ u, 0 < u → u < 2^k → Nat.Coprime u (a (j+2)) → ∃ i ≤ j+3, a i = 2*u := by
  have h70 : a (67+3) = 2^6 := (opening_values (by omega) ha hb hc hist).1
  have h64 := prior_power_bound (hist 67 (by omega)) hp (fun i hi => hf i (by omega)) h70
  have hl : 31 < p := by omega
  have h := hist j (by omega)
  have h' := hist (j+2) (by omega)
  obtain ⟨he, hi⟩ := even_contact h hp hf hd (by omega) hx
  have he' := middle_prime (hist (j+1) (by omega)) hp hf he hy hys
  obtain ⟨k, hk, hlt⟩ := dyadic hp (by omega)
  have hlo := next_larger h h' hi hz hzs
  have hhi := dyadic_cap ha hb hc hist hp hf hl hk he hy hz
  have hez := only_dyadic hp (by omega) hlt hz (by omega) hhi
    (fun q hq hqd => he ▸ hzs q hq hqd)
  have cover : ∀ u, 0 < u → u < 2^k → Nat.Coprime u (a (j+2)) →
      ∃ i ≤ j+3, a i = 2*u :=
    fun _ hu hut hcop => covered_below h' hx hy hz hu (by omega) hcop
  exact ⟨hl, he, he', k, hk, hlt, hez, last_prime ha hb hc hist hp hf hl he cover, cover⟩

/-- An exact stopping test. An escaping prime supplies an unused power,
and every legal output supplies an escaping prime. -/
theorem stop_iff :
    ¬ (admissible a j).Nonempty ↔
    ((∀ q : ℕ, q.Prime → q ∣ a (j+1) → q ∣ a j) ∧
     (∀ q : ℕ, q.Prime → q ∣ a (j+2) → q ∣ a j)) := by
  constructor
  · intro h
    constructor
    · intro q hq hd
      by_contra hn
      exact h (OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1.unused_power
        hq hn (dvd_mul_of_dvd_left hd _))
    · intro q hq hd
      by_contra hn
      exact h (OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1.unused_power
        hq hn (dvd_mul_of_dvd_right hd _))
  · rintro ⟨hs, ht⟩ ⟨m, _, _, hcop, hg⟩
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    obtain ⟨hqm, hqi⟩ := Nat.dvd_gcd_iff.mp hd
    exact (hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hqm hcop))
      ((hq.dvd_mul.mp hqi).elim (hs q hq) (ht q hq))

/-- For any multiplier strictly between p and the half-threshold, a
terminal first contact forces a specific obstruction. Either it is
blocked by d or its double was chosen after three odd inputs. -/
theorem gap_obstruction {t u : ℕ}
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i) (hl : 31 < p)
    (hx : a (j+3) = 2*p)
    (hcover : ∀ v, 0 < v → v < t → Nat.Coprime v (a (j+2)) → ∃ i ≤ j+3, a i = 2*v)
    (hu : p < u) (hut : u < t) :
    ¬ Nat.Coprime u (a (j+2)) ∨
      ∃ i, i+3 < j+3 ∧ a (i+3) = 2*u ∧ ¬ 2 ∣ a i ∧ ¬ 2 ∣ a (i+1) ∧ ¬ 2 ∣ a (i+2) := by
  by_cases hcop : Nat.Coprime u (a (j+2))
  · right
    obtain ⟨l, hle, he⟩ := hcover u (by omega) hut hcop
    have hlt : l < j+3 := lt_of_le_of_ne hle (by intro h; rw [h] at he; omega)
    have hl3 : 3 ≤ l := by
      by_contra! h
      interval_cases l <;> omega
    obtain ⟨i, rfl⟩ : ∃ i, l = i+3 := ⟨l-3, by omega⟩
    have h := hist i (by omega)
    have h2 : 2 ∣ a (i+3) := by rw [he]; exact dvd_mul_right _ _
    have ho := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h2 h.1.2.2.1)
    have hn : ¬ 2 ∣ a (i+1) * a (i+2) := by
      intro hi
      have hm := compare_new h Nat.prime_two hi ho hp (fun v hv => hf v (by omega))
      omega
    exact ⟨i, hlt, he, ho, fun hd => hn (dvd_mul_of_dvd_left hd _),
      fun hd => hn (dvd_mul_of_dvd_right hd _)⟩
  · exact Or.inl hcop

/-- Below p, every still unused double must meet BOTH odd blockers.
This applies in particular when the dyadic gap above p is empty. -/
lemma lower_hole {t u : ℕ}
    (h : IsLeast (admissible a j) (a (j+3)))
    (hi : 2 ∣ a (j+1) * a (j+2)) (hx : a (j+3) = 2*p)
    (hcover : ∀ v, 0 < v → v < t → Nat.Coprime v (a (j+2)) → ∃ i ≤ j+3, a i = 2*v)
    (ht : p < t) (hu : 0 < u) (hup : u < p) (hnew : ∀ i ≤ j+3, a i ≠ 2*u) :
    ¬ Nat.Coprime u (a j) ∧ ¬ Nat.Coprime u (a (j+2)) := by
  constructor
  · intro hc
    have h2 : 2 ∣ a (j+3) := by rw [hx]; exact dvd_mul_right _ _
    have ho : Nat.Coprime 2 (a j) := Nat.Coprime.of_dvd_left h2 h.1.2.2.1
    have hle : a (j+3) ≤ 2*u := h.2 (option_of_factor Nat.prime_two
      (by omega) (dvd_mul_right _ _) hi (ho.mul_left hc) (fun i hi' => hnew i (by omega)))
    omega
  · intro hc
    obtain ⟨i, hi', he⟩ := hcover u hu (by omega) hc
    exact hnew i hi' he

/-- For an even first contact, the whole terminal condition can be tested
on the history ending at x. The odd obstruction uses the blocker c,
and the even obstruction uses the blocker d. -/
theorem first_stop_iff {k : ℕ}
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hf : ∀ i < j+3, ¬ p ∣ a i)
    (hl : 31 < p) (hk : p < 2^k) (hlt : 2^k < 2*p)
    (hx : a (j+3) = 2*p) (hy : ¬ 2 ∣ a (j+4)) (hz : 2 ∣ a (j+5)) :
    ¬ (admissible a (j+3)).Nonempty ↔
    ((∀ m, 0 < m → m < p → ¬ 2 ∣ m → Nat.Coprime m (a (j+1)) →
        1 < Nat.gcd m (a (j+2)) → ∃ i ≤ j+3, a i = m) ∧
      ∀ u, 0 < u → u < 2^k → Nat.Coprime u (a (j+2)) → ∃ i ≤ j+3, a i = 2*u) := by
  rw [stop_iff]
  have hx2 : 2 ∣ a (j+3) := by rw [hx]; exact dvd_mul_right _ _
  have hxp : p ∣ a (j+3) := by rw [hx]; exact dvd_mul_left _ _
  have hm := hist (j+1) (by omega)
  have he := hist (j+2) (by omega)
  have hhi := dyadic_cap ha hb hc hist hp hf hl hk hx hy hz
  constructor
  · rintro ⟨hys, hzs⟩
    have hyp := middle_prime hm hp hf hx hy hys
    have hi := (even_contact (hist j (by omega)) hp hf hxp (by omega) hx2).2
    have hlo := next_larger (hist j (by omega)) he hi hz hzs
    have hez := only_dyadic hp (by omega) hlt hz (by omega) hhi
      (fun q hq hqd => hx ▸ hzs q hq hqd)
    refine ⟨?_, fun _ hu hut hcop => covered_below he hx2 hy hz hu (by omega) hcop⟩
    intro m hpos hmp _ hcop hg
    by_contra! hnew
    obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    obtain ⟨hd, hd'⟩ := Nat.dvd_gcd_iff.mp hdiv
    have hle : a (j+4) ≤ m := hm.2
      (option_of_factor hq hpos hd (dvd_mul_of_dvd_left hd' _) hcop hnew)
    omega
  · rintro ⟨oddCover, evenCover⟩
    constructor
    · intro q hq hqd
      have hle : a (j+4) ≤ p := by
        apply hm.2
        refine option_of_factor hp hp.pos (dvd_refl _) (dvd_mul_of_dvd_right hxp _)
          (hp.coprime_iff_not_dvd.mpr (hf (j+1) (by omega))) ?_
        intro i hi hi'
        rcases lt_or_eq_of_le hi with ht | rfl
        · exact hf i ht (by rw [hi'])
        · change a (j+3) = p at hi'
          omega
      rcases lt_or_eq_of_le hle with hylt | hyp
      · obtain ⟨r, hr, hrm, hri, _⟩ := carrier hm
        change r ∣ a (j+2) * a (j+3) at hri
        rcases hr.dvd_mul.mp hri with hrd | hrx
        · have hg := hr.one_lt.trans_le (Nat.le_of_dvd
            (Nat.gcd_pos_of_pos_left (a (j+2)) hm.1.1) (Nat.dvd_gcd hrm hrd))
          obtain ⟨i, hi, hiy⟩ := oddCover _ hm.1.1 hylt hy hm.1.2.2.1 hg
          exact (hm.1.2.1 i hi hiy).elim
        · rw [hx] at hrx
          rcases hr.dvd_mul.mp hrx with hr2 | hrp
          · have hr' := (Nat.prime_two.dvd_iff_eq hr.ne_one).mp hr2
            exact (hy (hr' ▸ hrm)).elim
          · have hr' := (hp.dvd_iff_eq hr.ne_one).mp hrp
            have : r ≤ a (j+4) := Nat.le_of_dvd hm.1.1 hrm
            omega
      · rw [hyp] at hqd
        exact hqd.trans hxp
    · intro q hq hqd
      have heq : a (j+5) = 2 * 2^k := by
        by_contra hne
        obtain ⟨u, hu⟩ := hz
        have hpz : 0 < a (j+5) := he.1.1
        have hcop : Nat.Coprime u (a (j+2)) :=
          Nat.Coprime.of_dvd_left (by rw [hu]; exact dvd_mul_left _ _) he.1.2.2.1
        obtain ⟨i, hi, hi'⟩ := evenCover u (by omega) (by omega) hcop
        exact he.1.2.1 i (by omega) (hi'.trans hu.symm)
      rw [heq, ← pow_succ'] at hqd
      exact (hq.dvd_of_dvd_pow hqd).trans hx2

/-- A necessary interval count for a covered dyadic window. The right
side counts used values and charges each forbidden multiplier to a prime
factor of d. Intersections can only increase this upper estimate. -/
theorem cover_count {t d l n : ℕ} (hd : 0 < d) (hl : 0 < l)
    (hcover : ∀ u, 0 < u → u < t → Nat.Coprime u d → ∃ i ≤ n, a i = 2*u) :
    t - l ≤ ((Finset.Ico l t).filter
      (fun u => 2*u ∈ (Finset.range (n+1)).image a)).card +
      ∑ q ∈ d.primeFactors, ((Finset.Ico l t).filter (fun u => q ∣ u)).card := by
  let U := (Finset.Ico l t).filter (fun u => 2*u ∈ (Finset.range (n+1)).image a)
  let V := fun q : ℕ => (Finset.Ico l t).filter (fun u => q ∣ u)
  have hsub : Finset.Ico l t ⊆ U ∪ d.primeFactors.biUnion V := by
    intro u hu
    obtain ⟨hul, hut⟩ := Finset.mem_Ico.mp hu
    apply Finset.mem_union.mpr
    by_cases h : Nat.Coprime u d
    · obtain ⟨i, hi, he⟩ := hcover u (by omega) hut h
      exact Or.inl (Finset.mem_filter.mpr ⟨hu,
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), he⟩⟩)
    · obtain ⟨q, hq, hqu, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact Or.inr (Finset.mem_biUnion.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, hd.ne'⟩,
        Finset.mem_filter.mpr ⟨hu, hqu⟩⟩)
  rw [← Nat.card_Ico]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

/-- The squarefree part of any supported divisor divides the blocker. -/
lemma sf_transfer {x y s : ℕ} (hx : 0 < x) (hs : Squarefree s) (hd : s ∣ y)
    (h : ∀ q : ℕ, q.Prime → q ∣ y → q ∣ x) : s ∣ x := by
  have sub : s.primeFactors ⊆ x.primeFactors := by
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqp, h q hqp (hqd.trans hd), hx.ne'⟩
  have hh := Nat.prod_primeFactors_dvd x
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub) hh

/-- A blocked large odd middle term forces a nontrivial square in y.
In y=b²s with s squarefree, s divides x and b shares a prime with x. -/
lemma high_middle {x y : ℕ} (hx : 0 < x) (hex : 2 ∣ x)
    (hy : 0 < y) (hoy : ¬ 2 ∣ y) (hlt : x < 2*y)
    (h : ∀ q : ℕ, q.Prime → q ∣ y → q ∣ x) :
    ∃ b s : ℕ, 1 < b ∧ b^2*s = y ∧ Squarefree s ∧ s ∣ x ∧ 1 < Nat.gcd b x := by
  obtain ⟨s, b, _, hb, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hy
  have hsd : s ∣ x := sf_transfer hx hs (by rw [← he]; exact dvd_mul_left _ _) h
  have hb' : 1 < b := by
    by_contra! hsmall
    have h1 : b = 1 := by omega
    rw [h1, one_pow, one_mul] at he
    have hyd := he ▸ hsd
    have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hoy).mul_dvd_of_dvd_of_dvd hex hyd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hx h2)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hb')
  have hqy : q ∣ y := by
    rw [← he]
    exact dvd_mul_of_dvd_left (hqd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  exact ⟨b, s, hb', he, hs, hsd, hq.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ hb) (Nat.dvd_gcd hqd (h q hq hqy)))⟩

/-- A blocked z has every squarefree divisor supported by the gap itself. -/
lemma gap_sieve {x z : ℕ} (hx : 0 < x) (hne : x ≠ z)
    (h : ∀ q : ℕ, q.Prime → q ∣ z → q ∣ x) :
    ∀ s : ℕ, Squarefree s → s ∣ z → s ≤ (x-z) + (z-x) := by
  intro s hs hd
  have hdx := sf_transfer hx hs hd h
  exact Nat.le_of_dvd (by omega) (dvd_add (Nat.dvd_sub hdx hd) (Nat.dvd_sub hd hdx))

/-- Every prime occurring in one of the seeds has already appeared as a
value by time 66. Therefore a late prime output misses all three seeds. -/
lemma late_prime {n : ℕ} (hn : 68 ≤ n)
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < n, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hnew : ∀ i ≤ n, a i ≠ p) :
    ∀ i < 3, ¬ p ∣ a i := by
  obtain ⟨_, h3, h4, h9, h66⟩ := opening_values hn ha hb hc hist
  have hne (i q : ℕ) (hi : i ≤ n) (he : a i = q) (hq : q.Prime) : ¬ p ∣ q :=
    fun hd => hnew i hi (he.trans ((hq.dvd_iff_eq hp.ne_one).mp hd))
  have h2 := hne 3 2 (by omega) h3 Nat.prime_two
  have h3' := hne 4 3 (by omega) h4 (by decide)
  have h5 := hne 9 5 (by omega) h9 (by decide)
  have h31 := hne 66 31 (by omega) h66 (by decide)
  intro i hi hd
  interval_cases i
  · rw [ha, show (27 : ℕ) = 3^3 by decide] at hd
    exact h3' (hp.dvd_of_dvd_pow hd)
  · rw [hb, show (62 : ℕ) = 2*31 by decide] at hd
    exact (hp.dvd_mul.mp hd).elim h2 h31
  · rw [hc, show (45 : ℕ) = 3^2*5 by decide] at hd
    exact (hp.dvd_mul.mp hd).elim (fun h => h3' (hp.dvd_of_dvd_pow h)) h5

/-- A prime that first appears as a factor, but is still absent as a
value after two further choices, forces BOTH choices below that prime. -/
lemma double_dip {u : ℕ}
    (h : ∀ l ≤ u+2, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hd : p ∣ a (u+3)) (hf : ∀ i < u+3, ¬ p ∣ a i)
    (hnew : ∀ i ≤ u+5, a i ≠ p) : a (u+4) < p ∧ a (u+5) < p := by
  constructor
  · refine lt_of_le_of_ne ((h (u+1) (by omega)).2 ?_) (hnew _ (by omega))
    exact option_of_factor hp hp.pos (dvd_refl _) (dvd_mul_of_dvd_right hd _)
      (hp.coprime_iff_not_dvd.mpr (hf (u+1) (by omega))) (fun i hi => hnew i (by omega))
  · refine lt_of_le_of_ne ((h (u+2) le_rfl).2 ?_) (hnew _ le_rfl)
    exact option_of_factor hp hp.pos (dvd_refl _) (dvd_mul_of_dvd_left hd _)
      (hp.coprime_iff_not_dvd.mpr (hf (u+2) (by omega))) (fun i hi => hnew i (by omega))

/-- At a late prime middle term p supported on x, p is either introduced
by x, or there is a strictly earlier first contact with a double dip.
Contact at the position immediately before x is ruled out by greed at x. -/
theorem prime_alternative (hn : 68 ≤ j+3)
    (ha : a 0 = 27) (hb : a 1 = 62) (hc : a 2 = 45)
    (hist : ∀ l < j+3, IsLeast (admissible a l) (a (l+3)))
    (hp : p.Prime) (hd : p ∣ a (j+3)) (he : a (j+4) = p) :
    (∀ i < j+3, ¬ p ∣ a i) ∨
    ∃ u, u+5 ≤ j+3 ∧ p ∣ a (u+3) ∧ (∀ i < u+3, ¬ p ∣ a i) ∧
      a (u+4) < p ∧ a (u+5) < p := by
  have hnew : ∀ i ≤ j+3, a i ≠ p :=
    fun i hi hi' => (hist (j+1) (by omega)).1.2.1 i hi (hi'.trans he.symm)
  have hs := late_prime hn ha hb hc hist hp hnew
  have hd' : ¬ p ∣ a (j+2) := by
    intro h
    have hx := hist j (by omega)
    have hl : a (j+3) ≤ p :=
      hx.2 (option_of_factor hp hp.pos (dvd_refl _) (dvd_mul_of_dvd_right h _)
        (Nat.Coprime.of_dvd_left hd hx.1.2.2.1) (fun i hi => hnew i (by omega)))
    exact hnew (j+3) le_rfl (le_antisymm hl (Nat.le_of_dvd hx.1.1 hd))
  by_cases hf : ∀ i < j+3, ¬ p ∣ a i
  · exact Or.inl hf
  right
  push Not at hf
  obtain ⟨hi, hpi⟩ := Nat.find_spec hf
  have hmin : ∀ t < Nat.find hf, ¬ p ∣ a t :=
    fun t ht ht' => Nat.find_min hf ht ⟨by omega, ht'⟩
  have hl : 3 ≤ Nat.find hf := le_of_not_gt (fun h => hs _ h hpi)
  have hne : Nat.find hf ≠ j+2 := by
    intro h
    rw [h] at hpi
    exact hd' hpi
  obtain ⟨u, hu⟩ : ∃ u, Nat.find hf = u+3 := ⟨Nat.find hf - 3, by omega⟩
  rw [hu] at hpi hmin
  refine ⟨u, by omega, hpi, hmin, ?_⟩
  exact double_dip (fun l hl' => hist l (by omega)) hp hpi hmin (fun i hi' => hnew i (by omega))

/- The remaining estimates. No one of them assumes alternation on an
interval. The fourth estimate only refers to the history ending at x. -/

/-- A blocked drop to at most half the last even value forces a prime. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 920 ≤ n → a 0 = 27 → a 1 = 62 → a 2 = 45 →
    (∀ l < n, IsLeast (admissible a l) (a (l+3))) →
    2 ∣ a n → ¬ 2 ∣ a (n+1) → 2 ∣ a (n+2) →
    (∀ q : ℕ, q.Prime → q ∣ a (n+1) → q ∣ a n) →
    2 * a (n+1) ≤ a n →
    (a (n+1)).Prime

/-- At least one of the first two replies to a newly introduced prime
reaches its size. This prediction makes no parity assumptions. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (u p : ℕ), a 0 = 27 → a 1 = 62 → a 2 = 45 →
    (∀ l ≤ u+2, IsLeast (admissible a l) (a (l+3))) →
    p.Prime → p ∣ a (u+3) → (∀ i < u+3, ¬ p ∣ a i) →
    p ≤ max (a (u+4)) (a (u+5))

/-- Separation of square factors. Test only the squarefree part of y and
one common factor of its square root part. The estimate on z is numerical. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 920 ≤ n → a 0 = 27 → a 1 = 62 → a 2 = 45 →
    (∀ l < n, IsLeast (admissible a l) (a (l+3))) →
    2 ∣ a n → ¬ 2 ∣ a (n+1) → 2 ∣ a (n+2) → a n < 2 * a (n+1) →
    ∀ b s : ℕ, 1 < b → b^2*s = a (n+1) → Squarefree s → s ∣ a n → 1 < Nat.gcd b (a n) →
    ∃ r : ℕ, Squarefree r ∧ r ∣ a (n+2) ∧ (a n - a (n+2)) + (a (n+2) - a n) < r

/-- A sieve on a suffix of [1,2^k). Only the last prime below 2^k can
trigger this test. Multiple charges are counted with multiplicity. -/
def H4 : Prop :=
  ∀ (a : ℕ → ℕ) (j p k : ℕ), 920 ≤ j+3 → a 0 = 27 → a 1 = 62 → a 2 = 45 →
    (∀ l ≤ j, IsLeast (admissible a l) (a (l+3))) →
    31 < p → p.Prime → p < 2^k → 2^k < 2*p →
    (∀ q : ℕ, q.Prime → q < 2^k → q ≤ p) →
    (∀ i < j+3, ¬ p ∣ a i) → a (j+3) = 2*p → ¬ 2 ∣ a (j+2) →
    ∃ l, 0 < l ∧ l < 2^k ∧
      ((Finset.Ico l (2^k)).filter
        (fun u => 2*u ∈ (Finset.range (j+4)).image a)).card +
        (∑ q ∈ (a (j+2)).primeFactors,
          ((Finset.Ico l (2^k)).filter (fun u => q ∣ u)).card) < 2^k - l

theorem main : H1 → H2 → H3 → H4 → OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1.H2 := by
  intro hdrop hpair hsep hsieve a n hn ha hb hc hist hx hy hz hys
  by_contra! hzs
  obtain ⟨j, rfl⟩ : ∃ j, n = j+3 := ⟨n-3, by omega⟩
  have hx0 := (hist j (by omega)).1.1
  have hlast := hist (j+2) (by omega)
  by_cases hsmall : 2 * a (j+4) ≤ a (j+3)
  · let p := a (j+4)
    have hp : p.Prime := hdrop a (j+3) hn ha hb hc hist hx hy hz hys hsmall
    have hd := hys p hp (dvd_refl _)
    have hf : ∀ i < j+3, ¬ p ∣ a i := by
      rcases prime_alternative (by omega) ha hb hc hist hp hd rfl with hh | ⟨u, hu, hd', hf', h₁, h₂⟩
      · exact hh
      · have hh := hpair a u p ha hb hc (fun l hl => hist l (by omega)) hp hd' hf'
        exact (not_le_of_gt (max_lt h₁ h₂) hh).elim
    obtain ⟨hl, he, _, k, hk, ht, _, hmax, hcover⟩ :=
      fresh_stop (by omega) ha hb hc hist hx hy hz hys hzs hp hd hf
    have hod := Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hz hlast.1.2.2.1)
    obtain ⟨l, hl0, _, hlt⟩ := hsieve a j p k hn ha hb hc (fun i hi => hist i (by omega))
      hl hp hk ht hmax hf he hod
    have hpos : 0 < a (j+2) := by
      by_contra! heq
      exact hod (by rw [show a (j+2) = 0 by omega]; exact dvd_zero _)
    exact (not_le_of_gt hlt) (cover_count hpos hl0 hcover)
  · have hgt := lt_of_not_ge hsmall
    obtain ⟨b, s, hbl, he, hsf, hsd, hg⟩ := high_middle hx0 hx
      (hist (j+1) (by omega)).1.1 hy hgt hys
    obtain ⟨r, hr, hrd, hlt⟩ := hsep a (j+3) hn ha hb hc hist hx hy hz hgt b s hbl he hsf hsd hg
    exact (not_le_of_gt hlt) (gap_sieve hx0 (hlast.1.2.1 (j+3) (by omega)) hzs r hr hrd)

end OMA.R_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136_R1_H2_R1
