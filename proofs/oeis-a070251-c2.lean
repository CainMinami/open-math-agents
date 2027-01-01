import OMAStatements.S_oeis_a070251_c2
open OMA.S_oeis_a070251_c2

private lemma upper {n k d : ℕ} (hd : 1 < d) (hk : d ∣ k) (hn : d ∣ n)
    (hlt : k < n) (hbig : n < 2*k) : k ∈ factors n := by
  have hp : 0 < k := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hlt.le⟩,
    hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp) (Nat.dvd_gcd hk hn)), ?_⟩
  rintro ⟨m, hm⟩
  rcases show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega with h | h | h
  · simp [h] at hm
    omega
  · simp [h] at hm
    omega
  · nlinarith

private lemma pairDvd {n i j : ℕ} (hi : i ∈ factors n) (hj : j ∈ factors n)
    (hne : i ≠ j) : i*j ∣ a n := by
  have h : ({i,j} : Finset ℕ) ⊆ factors n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  simpa [a, hne] using Finset.prod_dvd_prod_of_subset _ _ (fun k : ℕ => k) h

private lemma first {x y : ℕ} (hx : 1 < x) (hy : 2 < y) :
    x*y-x ∈ factors (x*y) := by
  have : x*2 < x*y := by gcongr
  exact upper hx (Nat.dvd_sub (dvd_mul_right x y) (dvd_refl x)) (dvd_mul_right x y)
    (by omega) (by omega)

private lemma repeated {x y : ℕ} (hx : 1 < x) (hy : 4 < y) :
    x^2 ∣ a (x*y) := by
  have : x*4 < x*y := by gcongr
  have h := Nat.dvd_sub (dvd_mul_right x y) (dvd_mul_right x 2)
  have h₂ : x*y-x*2 ∈ factors (x*y) :=
    upper hx h (dvd_mul_right x y) (by omega) (by omega)
  rw [sq]
  exact dvd_trans (mul_dvd_mul (Nat.dvd_sub (dvd_mul_right x y) (dvd_refl x)) h)
    (pairDvd (first hx (by omega)) h₂ (by omega))

private lemma largeFactors {x y : ℕ} (hx : 2 < x) (hy : 2 < y) (hn : 9 < x*y) :
    x*y ∣ a (x*y) := by
  by_cases h : x = y
  · subst y
    by_cases h4 : x = 4
    · subst x
      decide +kernel
    have hx5 : 4 < x := by
      by_contra! hh
      have : x = 3 := by omega
      subst x
      norm_num at hn
    simpa [sq] using repeated (show 1 < x by omega) hx5
  have h₁ := first (show 1 < x by omega) hy
  have h₂ := first (show 1 < y by omega) hx
  rw [mul_comm y x] at h₂
  have : x*2 < x*y := by gcongr
  have : y*2 < x*y := by nlinarith
  exact dvd_trans (mul_dvd_mul (Nat.dvd_sub (dvd_mul_right x y) (dvd_refl x))
    (Nat.dvd_sub (dvd_mul_left y x) (dvd_refl y))) (pairDvd h₁ h₂ (by omega))

private lemma splitComposite {n : ℕ} (hn : 1 < n) (np : ¬ Nat.Prime n) :
    ∃ x y : ℕ, 1 < x ∧ x ≤ y ∧ n = x*y := by
  rw [Nat.prime_def_lt] at np
  push Not at np
  obtain ⟨x, hlt, hd, hx⟩ := np hn
  obtain ⟨y, rfl⟩ := hd
  have hx' : 1 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this] at hn
  have hy : 1 < y := by
    by_contra! h
    nlinarith
  rcases le_total x y with h | h
  · exact ⟨x,y,hx',h,rfl⟩
  · exact ⟨y,x,hy,h,mul_comm _ _⟩

private lemma divides {n : ℕ} (hn : 9 < n) (np : ¬ Nat.Prime n)
    (ne : ¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2*p) : n ∣ a n := by
  obtain ⟨x,y,hx,hxy,rfl⟩ := splitComposite (by omega) np
  by_cases h : x = 2
  · subst x
    have ny : ¬ Nat.Prime y := fun hy => ne ⟨y,hy,hy.odd_of_ne_two (by omega),rfl⟩
    obtain ⟨u,v,hu,huv,rfl⟩ := splitComposite (by omega) ny
    rw [← mul_assoc] at hn ⊢
    apply largeFactors (by omega) _ hn
    by_contra! hv
    have : u = 2 := by omega
    subst u
    omega
  exact largeFactors (by omega) (by omega) hn

private lemma sqfreeOnly (n : ℕ) (ha : 1 < a n) (hs : Squarefree (a n)) : a n = 6 := by
  by_cases small : n ≤ 9
  · revert ha hs
    interval_cases n <;> decide +kernel
  have np : ¬ Nat.Prime n := by
    intro hp
    have he : factors n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hi,hg,hd⟩ := Finset.mem_filter.mp hk
      have he := ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_right k n)).resolve_left (by omega)
      have hkn := Nat.gcd_dvd_left k n
      rw [he] at hkn
      have hle := Finset.mem_Icc.mp hi
      exact hd (dvd_of_eq (le_antisymm hle.2 (Nat.le_of_dvd hle.1 hkn)))
    simp [a,he] at ha
  obtain ⟨x,y,hx,hxy,rfl⟩ := splitComposite (by omega) np
  by_cases hy : 4 < y
  · have hu := hs x (by simpa [sq] using repeated hx hy)
    rw [Nat.isUnit_iff] at hu
    omega
  have hh : x*y = 12 ∨ x*y = 16 := by
    interval_cases y <;> interval_cases x <;> omega
  rcases hh with h | h <;> rw [h] at hs <;> exfalso <;> revert hs <;> decide +kernel

private lemma exceptional (p : ℕ) (hp : Nat.Prime p) (hlt : 3 < p) :
    1 < Nat.gcd (2*p) (a (2*p)) ∧ ¬ p ∣ a (2*p) ∧
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ a (2*p) ∧ ¬ q ∣ 2*p := by
  have h3 : ¬ 3 ∣ 2*p := by
    intro h
    have h' := ((show Nat.Prime 3 by decide).dvd_mul.mp h).resolve_left (by decide)
    rcases (Nat.dvd_prime hp).mp h' with h | h <;> omega
  have h6 : 6 ∈ factors (2*p) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩, ?_,
      fun h => h3 (dvd_trans (by decide : 3 ∣ 6) h)⟩
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 6))
      (Nat.dvd_gcd (by decide : 2 ∣ 6) (dvd_mul_right 2 p))
  have hd : 6 ∣ a (2*p) := Finset.dvd_prod_of_mem (fun k => k) h6
  refine ⟨Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.dvd_gcd (dvd_mul_right 2 p) (dvd_trans (by decide : 2 ∣ 6) hd)), ?_,
    3, by decide, dvd_trans (by decide : 3 ∣ 6) hd, h3⟩
  intro h
  obtain ⟨k,hk,hpk⟩ := (hp.prime.dvd_finsetProd_iff (fun k : ℕ => k)).mp h
  obtain ⟨hi,_,hn⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  change p ∣ k at hpk
  obtain ⟨m,rfl⟩ := hpk
  have hm : m ≤ 2 := by nlinarith
  interval_cases m
  · simp at hl
  · exact hn (by simp)
  · exact hn (dvd_of_eq (mul_comm p 2))

private lemma powerful35 : 4 < a 35 ∧ IsPowerful (a 35) := by
  rw [show a 35 = 2^7*3^3*5^6*7^3 by decide +kernel]
  refine ⟨by decide, by decide, ?_⟩
  intro p hp hd
  simp only [hp.dvd_mul] at hd
  rcases hd with ((h | h) | h) | h
  · have := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
    rw [this.resolve_left hp.ne_one]
    decide
  · have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h)
    rw [this.resolve_left hp.ne_one]
    decide
  · have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h)
    rw [this.resolve_left hp.ne_one]
    decide
  · have := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (hp.dvd_of_dvd_pow h)
    rw [this.resolve_left hp.ne_one]
    decide


private lemma initialPrimes (n q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hrq : r < q) (hd : q ∣ a n) : r ∣ a n := by
  obtain ⟨k,hk,hqk⟩ := (hq.prime.dvd_finsetProd_iff (fun k : ℕ => k)).mp hd
  change q ∣ k at hqk
  obtain ⟨hi,hg,hnd⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hkn : k < n := lt_of_le_of_ne hu (fun h => hnd (dvd_of_eq h))
  have hqk' : q < k := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hl hqk) ?_
    rintro rfl
    have h := ((Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q n)).resolve_left (by omega)
    exact hnd (h ▸ Nat.gcd_dvd_right q n : q ∣ n)
  have h2 : 2*q ≤ k := by
    obtain ⟨m,hm⟩ := hqk
    have : 2 ≤ m := by
      by_contra! h
      nlinarith
    nlinarith
  by_cases hn : r ∣ n
  · have h := Nat.dvd_sub hn (dvd_refl r)
    exact dvd_trans h (Finset.dvd_prod_of_mem (fun i => i)
      (upper hr.one_lt h hn (by have := hr.pos; omega) (by omega)))
  obtain ⟨d,hd1,hdn,hsize⟩ : ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ q*d ≤ n := by
    by_cases h : q ∣ n
    · obtain ⟨d,he⟩ := h
      refine ⟨d, ?_, by rw [he]; exact dvd_mul_left d q, he.ge⟩
      by_contra! hh
      nlinarith
    have hc : Nat.Coprime q (Nat.gcd k n) :=
      hq.coprime_iff_not_dvd.mpr (fun he => h (dvd_trans he (Nat.gcd_dvd_right k n)))
    exact ⟨_, hg, Nat.gcd_dvd_right k n,
      (Nat.le_of_dvd hl (hc.mul_dvd_of_dvd_of_dvd hqk (Nat.gcd_dvd_left k n))).trans hu⟩
  have hm : r*d ∈ factors n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos (by omega),
      (Nat.mul_le_mul_right d hrq.le).trans hsize⟩, ?_,
      fun h => hn (dvd_trans (dvd_mul_right r d) h)⟩
    exact hd1.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd (dvd_mul_left d r) hdn))
  exact dvd_trans (dvd_mul_right r d) (Finset.dvd_prod_of_mem (fun i => i) hm)

theorem OMA.solution : type_of% @OMA.S_oeis_a070251_c2.main := by
  refine ⟨⟨by decide +kernel, by decide, ?_⟩, ⟨35,powerful35⟩, by decide +kernel,
    sqfreeOnly, fun _ => divides, initialPrimes, exceptional⟩
  intro p hp hd
  have h := hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd)
  rw [((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one]
  decide
