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
  set Ps := (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n) with hPs
  have memPs : ∀ p, p ∈ Ps ↔ p.Prime ∧ p * p < n := by
    intro p
    rw [hPs, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨-, hp⟩, h⟩; exact ⟨hp, h⟩
    · rintro ⟨hp, h⟩; exact ⟨⟨Nat.le_sqrt.2 h.le, hp⟩, h⟩
  have hPr : ∀ p ∈ Ps, p.Prime ∧ p * p < n := fun p hp => (memPs p).1 hp
  have hsq : ∀ p ∈ Ps, p ≤ Nat.sqrt n := fun p hp => Nat.le_sqrt.2 (hPr p hp).2.le
  have hg : ∀ p ∈ Ps, (q p).Prime ∧ p * q p ≤ n ∧ (q p = p ∨ Nat.sqrt n < q p) :=
    fun p hp => hgood p (hPr p hp).1 (hPr p hp).2
  have hi : ∀ p ∈ Ps, ∀ p' ∈ Ps, q p = q p' → p = p' :=
    fun p hp p' hp' h => hinj p p' (hPr p hp).1 (hPr p hp).2 (hPr p' hp').1 (hPr p' hp').2 h
  -- a small prime is never the partner of another small prime
  have hne : ∀ p ∈ Ps, ∀ p' ∈ Ps, p ≠ p' → p ≠ q p' := by
    intro p hp p' hp' h
    rcases (hg p' hp').2.2 with e | e
    · rw [e]; exact h
    · exact (lt_of_le_of_lt (hsq p hp) e).ne
  have cop : ∀ p ∈ Ps, ∀ p' ∈ Ps, p ≠ p' → Nat.Coprime (p * q p) (p' * q p') := by
    intro p hp p' hp' h
    have a := (hPr p hp).1
    have b := (hg p hp).1
    have c := (hPr p' hp').1
    have d := (hg p' hp').1
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.mul_right ((Nat.coprime_primes a c).2 h)
        ((Nat.coprime_primes a d).2 (hne p hp p' hp' h))
    · exact Nat.Coprime.mul_right
        ((Nat.coprime_primes b c).2 (fun e => hne p' hp' p hp (Ne.symm h) e.symm))
        ((Nat.coprime_primes b d).2 (fun e => h (hi p hp p' hp' e)))
  set F := Ps.filter (fun p => q p ≠ p) with hF
  set Q := F.image q with hQ
  set T := Ps ∪ Q with hT
  set Pr := (range n).filter Nat.Prime with hPrs
  set R := Pr \ T with hR
  set M := Ps.image (fun p => p * q p) with hM
  set S := M ∪ R with hS
  have hFPs : ∀ p ∈ F, p ∈ Ps := fun p hp => (mem_filter.1 hp).1
  have disPQ : Disjoint Ps Q := by
    rw [Finset.disjoint_left]
    intro x hx hxQ
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hxQ
    have hp := hFPs p hpF
    have hqp : q p ≠ p := (mem_filter.1 hpF).2
    have h1 : Nat.sqrt n < q p := ((hg p hp).2.2).resolve_left hqp
    have h2 := Nat.sqrt_lt.1 h1
    have h3 := (hPr _ hx).2
    omega
  have sumQ : ∑ x ∈ Q, x = ∑ p ∈ F, q p :=
    sum_image (fun p hp p' hp' h => hi p (hFPs p hp) p' (hFPs p' hp') h)
  have hTPr : T ⊆ Pr := by
    intro x hx
    rw [mem_filter, mem_range]
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h1, h2⟩ := hPr x hx
      refine ⟨?_, h1⟩
      have := h1.two_le
      nlinarith
    · obtain ⟨p, hpF, rfl⟩ := mem_image.1 hx
      have hp := hFPs p hpF
      obtain ⟨h1, h2, -⟩ := hg p hp
      refine ⟨?_, h1⟩
      have := h1.two_le
      have := (hPr p hp).1.two_le
      nlinarith
  have sumR : ∑ x ∈ R, x + (∑ x ∈ Ps, x + ∑ p ∈ F, q p) = ∑ x ∈ Pr, x := by
    rw [← sumQ, ← sum_union disPQ]
    exact sum_sdiff hTPr
  have injM : ∀ p ∈ Ps, ∀ p' ∈ Ps, p * q p = p' * q p' → p = p' := by
    intro p hp p' hp' h
    by_contra hpp
    have h1 := cop p hp p' hp' hpp
    rw [← h] at h1
    have h2 := (Nat.coprime_self _).1 h1
    have := (hPr p hp).1.two_le
    have := (hg p hp).1.two_le
    nlinarith
  have sumM : ∑ x ∈ M, x = ∑ p ∈ Ps, p * q p := sum_image injM
  have disMR : Disjoint M R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    have hpr : (p * q p).Prime := (mem_filter.1 (mem_sdiff.1 hxR).1).2
    rcases Nat.prime_mul_iff.1 hpr with ⟨-, e⟩ | ⟨-, e⟩
    · exact (hg p hp).1.one_lt.ne' e
    · exact (hPr p hp).1.one_lt.ne' e
  have sumS : ∑ x ∈ S, x = ∑ x ∈ M, x + ∑ x ∈ R, x := sum_union disMR
  -- primes of R avoid every small prime and every partner
  have hRp : ∀ r ∈ R, r.Prime ∧ ∀ p ∈ Ps, r ≠ p ∧ r ≠ q p := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hr
    refine ⟨(mem_filter.1 h1).2, fun p hp => ⟨?_, ?_⟩⟩
    · rintro rfl; exact h2 (mem_union_left _ hp)
    · rintro rfl
      by_cases e : q p = p
      · rw [e] at h2; exact h2 (mem_union_left _ hp)
      · exact h2 (mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨hp, e⟩, rfl⟩))
  have copRM : ∀ r ∈ R, ∀ p ∈ Ps, Nat.Coprime r (p * q p) := by
    intro r hr p hp
    obtain ⟨h1, h2⟩ := hRp r hr
    exact Nat.Coprime.mul_right ((Nat.coprime_primes h1 (hPr p hp).1).2 (h2 p hp).1)
      ((Nat.coprime_primes h1 (hg p hp).1).2 (h2 p hp).2)
  have hSsub : S ⊆ Icc 1 n := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      have := (hPr p hp).1.two_le
      have := (hg p hp).1.two_le
      exact ⟨by nlinarith, (hg p hp).2.1⟩
    · have h1 := (mem_filter.1 (mem_sdiff.1 hx).1)
      have := h1.2.two_le
      have := mem_range.1 h1.1
      omega
  have hSpw : (S : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    rw [mem_coe] at hx hy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hy
      exact cop p hp p' hp' (fun e => hxy (by rw [e]))
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact (copRM y hy p hp).symm
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      exact copRM x hx p hp
    · exact (Nat.coprime_primes (hRp x hx).1 (hRp y hy).1).2 hxy
  have hbdd : BddAbove {s : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧
      (S : Set ℕ).Pairwise Nat.Coprime ∧ ∑ a ∈ S, a = s} := by
    refine ⟨∑ a ∈ Icc 1 n, a, ?_⟩
    rintro s ⟨S', hS', -, rfl⟩
    exact sum_le_sum_of_subset hS'
  have hGS : ∑ x ∈ S, x ≤ OMA.S_erdos_879.G n := le_csSup hbdd ⟨S, hSsub, hSpw, rfl⟩
  -- the count of primes up to the square root exceeds the count of small primes by at most one
  have hcard : (Nat.primesLE (Nat.sqrt n)).card ≤ Ps.card + 1 := by
    have e : Ps.card + ((Nat.primesLE (Nat.sqrt n)).filter (fun p => ¬ p * p < n)).card =
        (Nat.primesLE (Nat.sqrt n)).card :=
      card_filter_add_card_filter_not (s := Nat.primesLE (Nat.sqrt n)) (fun p => p * p < n)
    have h1 : ((Nat.primesLE (Nat.sqrt n)).filter (fun p => ¬ p * p < n)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      have a1 := Nat.le_sqrt.1 (Nat.mem_primesLE.1 ha1).1
      have b1 := Nat.le_sqrt.1 (Nat.mem_primesLE.1 hb1).1
      have : a * a = b * b := by omega
      exact Nat.mul_self_inj.1 this
    omega
  -- assemble in the reals
  have hH : (OMA.S_erdos_879.H n : ℝ) =
      (∑ x ∈ Pr, (x : ℝ)) + (n : ℝ) * ((Nat.primesLE (Nat.sqrt n)).card : ℝ) := by
    rw [OMA.S_erdos_879.H, ← Nat.primesLE_card_eq_primeCounting]
    push_cast
    rfl
  have hD : ∑ p ∈ Ps, (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
        else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ)) =
      (Ps.card : ℝ) * n + ∑ p ∈ Ps, (p : ℝ) + ∑ p ∈ F, (q p : ℝ) -
        ∑ p ∈ Ps, (p : ℝ) * (q p : ℝ) := by
    have e1 : ∀ p ∈ Ps, (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
        else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ)) =
        (n : ℝ) + (p : ℝ) + (if q p ≠ p then (q p : ℝ) else 0) - (p : ℝ) * (q p : ℝ) := by
      intro p _
      by_cases e : q p = p
      · rw [if_pos e, if_neg (not_not.2 e), e]; ring
      · rw [if_neg e, if_pos e]
    rw [sum_congr rfl e1, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← sum_filter]
  have hnat := congrArg (fun m : ℕ => (m : ℝ)) sumR
  have hS' := congrArg (fun m : ℕ => (m : ℝ)) sumS
  have hM' := congrArg (fun m : ℕ => (m : ℝ)) sumM
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hnat hS' hM'
  have hGS' : ((∑ x ∈ S, x : ℕ) : ℝ) ≤ (OMA.S_erdos_879.G n : ℝ) := by exact_mod_cast hGS
  have hcard' : ((Nat.primesLE (Nat.sqrt n)).card : ℝ) ≤ (Ps.card : ℝ) + 1 := by
    exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at hGS'
  have hnB := mul_le_mul_of_nonneg_left hcard' hn0
  rw [hH, hD]
  linarith
