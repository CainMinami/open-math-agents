import OMAStatements.S_oeis_a355706

-- Reduction oeis-a355706.R1 of A355706: Indices k of partition function p where p(k) is a twin prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a355706_R1

open OMA.S_oeis_a355706 (partNum)
open ArithmeticFunction

/-- Infinitely many indices pass a joint sieve by divisors up to the fifth roots.
Each entry may still have as many as four prime factors, counted with multiplicity. -/
def H1 : Prop :=
  {k : ℕ | 6 ≤ k ∧
    let a := partNum k
    let b := if a % 3 = 1 then a - 2 else a + 2
    ∀ d : ℕ, 2 ≤ d → (d ^ 5 ≤ a → ¬ d ∣ a) ∧ (d ^ 5 ≤ b → ¬ d ∣ b)}.Infinite

/-- Let F be the fifth-root survivors, R the cube-root survivors and T = F ∖ R
in a prefix. The excess of twice the size of R over the size of T grows without
bound as the size of F grows. This tests only divisors up to the cube roots. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ N : ℕ,
    let sift := fun e : ℕ => (Finset.Icc 6 N).filter fun k =>
      let a := partNum k
      let b := if a % 3 = 1 then a - 2 else a + 2
      a < a.minFac ^ e ∧ b < b.minFac ^ e
    C < (sift 5).card → (sift 5 \ sift 3).card + L ≤ 2 * (sift 3).card

/-- Among cube-root survivors, count positive Liouville signs on the partition
value. Four times this count is at most the number lost between the two cutoffs
plus a bounded error. Both counts concern only pairs with a composite entry. -/
def H3 : Prop :=
  ∃ c : ℕ, ∀ N : ℕ,
    let sift := fun e : ℕ => (Finset.Icc 6 N).filter fun k =>
      let a := partNum k
      let b := if a % 3 = 1 then a - 2 else a + 2
      a < a.minFac ^ e ∧ b < b.minFac ^ e
    4 * ((sift 3).filter (fun k => liouville (partNum k) = 1)).card ≤
      (sift 5 \ sift 3).card + c

/-- The corresponding bound for positive Liouville signs on the selected neighbor.
The error constant may differ from the one on the partition side. -/
def H4 : Prop :=
  ∃ c : ℕ, ∀ N : ℕ,
    let sift := fun e : ℕ => (Finset.Icc 6 N).filter fun k =>
      let a := partNum k
      let b := if a % 3 = 1 then a - 2 else a + 2
      a < a.minFac ^ e ∧ b < b.minFac ^ e
    4 * ((sift 3).filter (fun k =>
      let a := partNum k
      liouville (if a % 3 = 1 then a - 2 else a + 2) = 1)).card ≤
      (sift 5 \ sift 3).card + c

-- Distinguish the partitions j + 1 + ... + 1 by their number of parts.
lemma partition_lower (n : ℕ) : n ≤ partNum n := by
  let f : Fin n → Nat.Partition n := fun i =>
    { parts := (i.val + 1) ::ₘ Multiset.replicate (n - (i.val + 1)) 1
      parts_pos := by
        intro a ha
        rcases Multiset.mem_cons.mp ha with he | h
        · omega
        · have : a = 1 := Multiset.eq_of_mem_replicate h
          omega
      parts_sum := by
        rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg (fun p : Nat.Partition n => p.parts.card) h
    simp [f] at h'
    omega
  simpa [partNum] using Fintype.card_le_of_injective f hf

lemma fifth_power_test {x : ℕ} (hx : 2 ≤ x) :
    (∀ d : ℕ, 2 ≤ d → d ^ 5 ≤ x → ¬ d ∣ x) ↔ x < x.minFac ^ 5 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun hle =>
      h _ (Nat.minFac_prime (n := x) (by omega)).two_le hle (Nat.minFac_dvd x))
  · intro hr d hd he hdvd
    have : x.minFac ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hd hdvd) 5
    omega

lemma many_coarse (h : H1) (M : ℕ) :
    ∃ N : ℕ, M < ((Finset.Icc 6 N).filter fun k =>
      let a := partNum k
      let b := if a % 3 = 1 then a - 2 else a + 2
      a < a.minFac ^ 5 ∧ b < b.minFac ^ 5).card := by
  unfold H1 at h
  obtain ⟨s, hs, hcard⟩ := h.exists_subset_card_eq (M + 1)
  refine ⟨s.sup id, lt_of_lt_of_le (show M < s.card by omega) (Finset.card_le_card ?_)⟩
  intro k hk
  obtain ⟨hk6, hx⟩ := hs hk
  have hp : 6 ≤ partNum k := hk6.trans (partition_lower k)
  have hq : 2 ≤ (if partNum k % 3 = 1 then partNum k - 2 else partNum k + 2) := by
    split <;> omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk6, Finset.le_sup (f := id) hk⟩, ?_⟩
  exact ⟨(fifth_power_test (x := partNum k) (by omega)).mp (fun d hd => (hx d hd).1),
    (fifth_power_test hq).mp (fun d hd => (hx d hd).2)⟩

lemma select_neighbor {p : ℕ} (hp : 5 < p) :
    p.Prime ∧ ((p + 2).Prime ∨ (p - 2).Prime) ↔
    p.Prime ∧ (if p % 3 = 1 then p - 2 else p + 2).Prime := by
  have hdiv : ∀ q : ℕ, 3 < q → q.Prime → q % 3 ≠ 0 := by
    intro q hq hq' h
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have h3 := hq'.eq_one_or_self_of_dvd _ hd
    omega
  split
  · constructor
    · rintro ⟨h, h' | h'⟩
      · have := hdiv (p + 2) (by omega) h'
        omega
      · exact ⟨h, h'⟩
    · exact fun h => ⟨h.1, Or.inr h.2⟩
  · constructor
    · rintro ⟨h, h' | h'⟩
      · exact ⟨h, h'⟩
      · have := hdiv p (by omega) h
        have h2 := hdiv (p - 2) (by omega) h'
        omega
    · exact fun h => ⟨h.1, Or.inl h.2⟩

-- The quotient by the least factor must be prime, since one more
-- factorization would make the original number at least its least factor cubed.
lemma rough_composite {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 3)
    (hn : ¬ x.Prime) : cardFactors x = 2 := by
  have hd := Nat.minFac_dvd x
  have hp := Nat.minFac_prime (n := x) (by omega)
  have hp2 := hp.two_le
  have hq : 2 ≤ x / x.minFac := hp2.trans (Nat.minFac_le_div (by omega) hn)
  have hqp : (x / x.minFac).Prime := by
    by_contra h
    have hq2 := Nat.minFac_sq_le_self (by omega) h
    have hmq := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (n := x / x.minFac) (by omega)).two_le
      ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd))
    have hh : x.minFac ^ 2 ≤ x / x.minFac :=
      (Nat.pow_le_pow_left hmq 2).trans hq2
    apply (not_le_of_gt hr)
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_cancel' hd).le
  calc
    cardFactors x = cardFactors (x.minFac * (x / x.minFac)) :=
      congrArg _ (Nat.mul_div_cancel' hd).symm
    _ = 2 := by
      rw [cardFactors_mul (by omega) (by omega), cardFactors_eq_one_iff_prime.mpr hp,
        cardFactors_eq_one_iff_prime.mpr hqp]

lemma rough_sign {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 3) :
    liouville x = 1 ↔ ¬ x.Prime := by
  rw [liouville_apply (by omega)]
  by_cases hp : x.Prime
  · rw [cardFactors_eq_one_iff_prime.mpr hp]
    norm_num [hp]
  · rw [rough_composite hx hr hp]
    norm_num [hp]

-- A pair with two composite entries may be counted in both exceptional sets.
lemma survivor_bound (s : Finset ℕ)
    (hs : ∀ k ∈ s, 6 ≤ k ∧
      let a := partNum k
      let b := if a % 3 = 1 then a - 2 else a + 2
      a < a.minFac ^ 3 ∧ b < b.minFac ^ 3) :
    s.card ≤
      (s.filter (fun k => liouville (partNum k) = 1)).card +
      (s.filter (fun k =>
        let a := partNum k
        liouville (if a % 3 = 1 then a - 2 else a + 2) = 1)).card +
      (s.filter (fun k => (partNum k).Prime ∧
        ((partNum k + 2).Prime ∨ (partNum k - 2).Prime))).card := by
  let A := s.filter (fun k => liouville (partNum k) = 1)
  let B := s.filter (fun k =>
    let a := partNum k
    liouville (if a % 3 = 1 then a - 2 else a + 2) = 1)
  let G := s.filter (fun k => (partNum k).Prime ∧
    ((partNum k + 2).Prime ∨ (partNum k - 2).Prime))
  have cover : s ⊆ A ∪ B ∪ G := by
    intro k hk
    obtain ⟨hk6, ha, hb⟩ := hs k hk
    have hka := partition_lower k
    have hk5 : 5 < partNum k := by omega
    have hkq : 2 ≤ (if partNum k % 3 = 1 then partNum k - 2 else partNum k + 2) := by
      split <;> omega
    simp only [Finset.mem_union, A, B, G, Finset.mem_filter, hk, true_and]
    rw [rough_sign (by omega) ha, rough_sign hkq hb, select_neighbor hk5]
    exact or_iff_not_imp_left.mpr fun h =>
      ⟨not_not.mp (not_or.mp h).1, not_not.mp (not_or.mp h).2⟩
  calc
    _ ≤ (A ∪ B ∪ G).card := Finset.card_le_card cover
    _ ≤ (A ∪ B).card + G.card := Finset.card_union_le _ _
    _ ≤ A.card + B.card + G.card := Nat.add_le_add_right (Finset.card_union_le _ _) _

-- The loss count t cancels, so any unbounded excess forces unboundedly many hits.
lemma error_bound {r t a b g L u v : ℕ}
    (h : r ≤ a + b + g) (ht : t + L ≤ 2 * r)
    (ha : 4 * a ≤ t + u) (hb : 4 * b ≤ t + v) :
    2 * L ≤ 4 * g + u + v := by
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a355706.main := by
  intro h₁ h₂ h₃ h₄
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨u, hu⟩ := h₃
  obtain ⟨v, hv⟩ := h₄
  let L := 2 * (M + 1) + u + v + 1
  obtain ⟨C, hC⟩ := h₂ L
  obtain ⟨N, hN⟩ := many_coarse h₁ C
  let sift := fun e : ℕ => (Finset.Icc 6 N).filter fun k =>
    let a := partNum k
    let b := if a % 3 = 1 then a - 2 else a + 2
    a < a.minFac ^ e ∧ b < b.minFac ^ e
  let G := (sift 3).filter (fun k => (partNum k).Prime ∧
    ((partNum k + 2).Prime ∨ (partNum k - 2).Prime))
  have cover := survivor_bound (sift 3) (by
    intro k hk
    obtain ⟨hI, hx⟩ := Finset.mem_filter.mp hk
    exact ⟨(Finset.mem_Icc.mp hI).1, hx⟩)
  have hbig : 2 * L ≤ 4 * G.card + u + v :=
    error_bound cover (hC N hN) (hu N) (hv N)
  by_contra hnone
  have small : G ⊆ Finset.range (M + 1) := by
    intro k hk
    have hgood := (Finset.mem_filter.mp hk).2
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (le_of_not_gt fun h => hnone ⟨k, hgood, h⟩)
  have hsmall := Finset.card_le_card small
  rw [Finset.card_range] at hsmall
  dsimp only [L] at hbig
  omega

end OMA.R_oeis_a355706_R1
