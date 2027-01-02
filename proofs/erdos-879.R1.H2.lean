import OMAReductions.R_erdos_879_R1

-- Step erdos-879.R1.H2. Reduction erdos-879.R1 by @joseantoniovegaruiz2.
-- Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Construction: given the partner map q, take the products p * q p over the small primes p
-- (p * p < n), together with every prime below n that is neither a small prime nor a partner.
-- These numbers are pairwise coprime and lie in [1, n], and their sum equals H(n) minus n times
-- (number of primes p with p * p <= n, minus one, minus the number of small primes) minus the
-- total deficit. At most one prime p has p * p = n, so this is at least H(n) - n - deficit.

open Finset in
theorem OMA.solution : OMA.R_erdos_879_R1.H2 := by
  intro n q hgood hinj
  set Ps := (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n)
  have hPr : ∀ p ∈ Ps, p.Prime ∧ p * p < n := fun p hp =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have hg : ∀ p ∈ Ps, (q p).Prime ∧ p * q p ≤ n ∧ (q p = p ∨ Nat.sqrt n < q p) :=
    fun p hp => hgood p (hPr p hp).1 (hPr p hp).2
  have hi : ∀ p ∈ Ps, ∀ p' ∈ Ps, q p = q p' → p = p' :=
    fun p hp p' hp' => hinj p p' (hPr p hp).1 (hPr p hp).2 (hPr p' hp').1 (hPr p' hp').2
  -- a small prime is never the partner of another small prime
  have hne : ∀ p ∈ Ps, ∀ p' ∈ Ps, p ≠ p' → p ≠ q p' := fun p hp p' hp' _ => by
    have := Nat.le_sqrt.2 (hPr p hp).2.le
    have := (hg p' hp').2.2
    omega
  have cop : ∀ p ∈ Ps, ∀ p' ∈ Ps, p ≠ p' → Nat.Coprime (p * q p) (p' * q p') := by
    intro p hp p' hp' h
    have a := (hPr p hp).1
    have b := (hg p hp).1
    have c := (hPr p' hp').1
    have d := (hg p' hp').1
    exact .mul_left
      (.mul_right ((Nat.coprime_primes a c).2 h)
        ((Nat.coprime_primes a d).2 (hne p hp p' hp' h)))
      (.mul_right ((Nat.coprime_primes b c).2 (hne p' hp' p hp h.symm).symm)
        ((Nat.coprime_primes b d).2 (mt (hi p hp p' hp') h)))
  set F := Ps.filter (fun p => q p ≠ p)
  set Pr := (range n).filter Nat.Prime
  set R := Pr \ (Ps ∪ F.image q)
  set M := Ps.image (fun p => p * q p)
  have disPQ : Disjoint Ps (F.image q) := disjoint_left.2 fun x hx hxQ => by
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hxQ
    obtain ⟨hp, hqp⟩ := mem_filter.1 hpF
    exact hne _ hx p hp hqp rfl
  have hTPr : Ps ∪ F.image q ⊆ Pr := union_subset
    (fun x hx => mem_filter.2 ⟨mem_range.2 ((Nat.le_mul_self x).trans_lt (hPr x hx).2), (hPr x hx).1⟩)
    (image_subset_iff.2 fun p hpF => by
      have hp := (mem_filter.1 hpF).1
      exact mem_filter.2 ⟨mem_range.2 ((lt_mul_of_one_lt_left (hg p hp).1.pos
        (hPr p hp).1.one_lt).trans_le (hg p hp).2.1), (hg p hp).1⟩)
  have sumR := sum_sdiff (f := fun x => x) hTPr
  rw [sum_union disPQ,
    sum_image fun p hp p' hp' => hi p (mem_filter.1 hp).1 p' (mem_filter.1 hp').1] at sumR
  have injM : ∀ p ∈ Ps, ∀ p' ∈ Ps, p * q p = p' * q p' → p = p' := fun p hp p' hp' h =>
    by_contra fun e => Nat.not_coprime_of_dvd_of_dvd (hPr p hp).1.one_lt (dvd_mul_right p _)
      (h ▸ dvd_mul_right p _) (cop p hp p' hp' e)
  have disMR : Disjoint M R := disjoint_left.2 fun x hx hxR => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact Nat.not_prime_mul (hPr p hp).1.ne_one (hg p hp).1.ne_one
      (mem_filter.1 (mem_sdiff.1 hxR).1).2
  -- primes of R avoid every small prime and every partner
  have hRp : ∀ r ∈ R, r.Prime ∧ ∀ p ∈ Ps, r ≠ p ∧ r ≠ q p := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hr
    refine ⟨(mem_filter.1 h1).2, fun p hp => ⟨?_, ?_⟩⟩ <;> rintro rfl <;> apply h2
    · exact mem_union_left _ hp
    by_cases e : q p = p
    · exact mem_union_left _ (e.symm ▸ hp)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hp, e⟩))
  have copRM : ∀ r ∈ R, ∀ p ∈ Ps, Nat.Coprime r (p * q p) := fun r hr p hp =>
    have h := hRp r hr
    .mul_right ((Nat.coprime_primes h.1 (hPr p hp).1).2 (h.2 p hp).1)
      ((Nat.coprime_primes h.1 (hg p hp).1).2 (h.2 p hp).2)
  have hSsub : M ∪ R ⊆ Icc 1 n := union_subset
    (image_subset_iff.2 fun p hp =>
      mem_Icc.2 ⟨Nat.mul_pos (hPr p hp).1.pos (hg p hp).1.pos, (hg p hp).2.1⟩)
    fun x hx => by
      have h := mem_filter.1 (mem_sdiff.1 hx).1
      exact mem_Icc.2 ⟨h.2.pos, (mem_range.1 h.1).le⟩
  have hSpw : (↑(M ∪ R) : Set ℕ).Pairwise Nat.Coprime := by
    rw [coe_union, coe_image, Set.pairwise_union]
    refine ⟨Set.Pairwise.image cop,
      fun x hx y hy => (Nat.coprime_primes (hRp x hx).1 (hRp y hy).1).2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ y hy -
    exact ⟨(copRM y hy p hp).symm, copRM y hy p hp⟩
  have hGS : ∑ x ∈ M ∪ R, x ≤ OMA.S_erdos_879.G n :=
    le_csSup ⟨∑ a ∈ Icc 1 n, a, by rintro _ ⟨_, h, -, rfl⟩; exact sum_le_sum_of_subset h⟩
      ⟨_, hSsub, hSpw, rfl⟩
  rw [sum_union disMR, sum_image injM] at hGS
  -- the count of primes up to the square root exceeds the count of small primes by at most one
  have hcard : (Nat.primesLE (Nat.sqrt n)).card ≤ Ps.card + 1 := by
    rw [← card_filter_add_card_filter_not (fun p => p * p < n)]
    refine Nat.add_le_add_left (card_le_one.2 fun a ha b hb => ?_) _
    simp [Nat.mem_primesLE, Nat.le_sqrt] at ha hb
    exact Nat.mul_self_inj.1 (by omega)
  -- assemble in the reals
  rw [OMA.S_erdos_879.H, ← Nat.primesLE_card_eq_primeCounting,
    sum_congr rfl (g := fun p => (n : ℝ) + p + (if q p ≠ p then (q p : ℝ) else 0) - p * q p) ?_,
    sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
  · rify at sumR hGS hcard ⊢
    linarith [mul_le_mul_of_nonneg_left hcard n.cast_nonneg]
  intro p _
  by_cases e : q p = p <;> simp [e]
