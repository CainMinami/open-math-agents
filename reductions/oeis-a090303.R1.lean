import OMAStatements.S_oeis_a090303

-- Reduction oeis-a090303.R1 of A090303: Begin with n and consider numbers obtained by successively subtracting 2,3,5,7,11,...; a(n) = largest prime that arises, i.e., lar
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a090303_R1

open Finset OMA.S_oeis_a090303

-- Take the longest even prefix with S r at most half of n. Consecutive
-- residuals have opposite parity. The baseline X starts with k odd
-- residuals and multiplies by the sieve densities for odd primes up to
-- the fifth root. The Liouville sign counts prime factors with multiplicity.
-- A surviving odd-length factorization has length one or three.
-- The finite inequality prime_count_bound below is unconditional.

-- Bound the sum of positive deviations from the expected removal rate at each small prime.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k →
    2 * S (2 * k) ≤ n → n < 2 * S (2 * k + 2) →
    let I := Icc 1 (2 * k)
    let P := (Icc 3 n).filter fun p => p.Prime ∧ p ^ 5 ≤ n
    let X := (k : ℚ) * ∏ p ∈ P, (1 - 1 / (p : ℚ))
    let f := fun r => (n - S r).minFac
    8 * (∑ p ∈ P, max (0 : ℚ) (((I.filter fun r => f r = p).card : ℚ) -
      ((I.filter fun r => p ≤ f r).card : ℚ) / p)) < X

-- Bound the Liouville sum over the odd residuals before sieving by odd primes.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k →
    2 * S (2 * k) ≤ n → n < 2 * S (2 * k + 2) →
    let I := Icc 1 (2 * k)
    let P := (Icc 3 n).filter fun p => p.Prime ∧ p ^ 5 ≤ n
    let X := (k : ℚ) * ∏ p ∈ P, (1 - 1 / (p : ℚ))
    let L := fun r => if (n - S r).primeFactorsList.length % 2 = 1 then (-1 : ℚ) else 1
    8 * (∑ r ∈ I.filter (fun r => 2 < (n - S r).minFac), L r) ≤ X

-- Bound positive Liouville sums on the cofactors in the discarded classes.
def H3 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k →
    2 * S (2 * k) ≤ n → n < 2 * S (2 * k + 2) →
    let I := Icc 1 (2 * k)
    let P := (Icc 3 n).filter fun p => p.Prime ∧ p ^ 5 ≤ n
    let X := (k : ℚ) * ∏ p ∈ P, (1 - 1 / (p : ℚ))
    let L := fun x : ℕ => if x.primeFactorsList.length % 2 = 1 then (-1 : ℚ) else 1
    8 * (∑ p ∈ P, max 0 (∑ r ∈ I.filter (fun r => (n - S r).minFac = p),
      L ((n - S r) / p))) ≤ X

-- Bound representations by three ordered rough factors, allowing composite factors.
def H4 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k →
    2 * S (2 * k) ≤ n → n < 2 * S (2 * k + 2) →
    let I := Icc 1 (2 * k)
    let P := (Icc 3 n).filter fun p => p.Prime ∧ p ^ 5 ≤ n
    let X := (k : ℚ) * ∏ p ∈ P, (1 - 1 / (p : ℚ))
    let Q := (Icc 2 n).filter fun x => n < x.minFac ^ 5
    let T := (Q ×ˢ (Q ×ˢ Q)).filter fun t =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ n - t.1 * t.2.1 * t.2.2 ∈ I.image S
    16 * (T.card : ℚ) ≤ 5 * X

lemma sum_step (r : ℕ) : S (r + 1) = S r + Nat.nth Nat.Prime r := by
  simp [S, Finset.sum_range_succ]

lemma sum_mono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [sum_step]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime r).pos

lemma sum_lower (r : ℕ) : 2 * r ≤ S r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_step]
    have := (Nat.prime_nth_prime r).two_le
    omega

lemma adjacent_collision {n r d : ℕ} (hd : d.Prime) (h : S (r + 1) ≤ n)
    (h₁ : d ∣ n - S r) (h₂ : d ∣ n - S (r + 1)) :
    d = Nat.nth Nat.Prime r := by
  have eq : Nat.nth Nat.Prime r + (n - S (r + 1)) = n - S r := by
    rw [sum_step] at h ⊢
    omega
  have dvd : d ∣ Nat.nth Nat.Prime r :=
    (Nat.dvd_add_iff_left h₂).mpr (by rwa [eq])
  exact ((Nat.dvd_prime (Nat.prime_nth_prime r)).mp dvd).resolve_left hd.ne_one

lemma adjacent_odd {n r : ℕ} (hr : 1 ≤ r) (h : S (r + 1) ≤ n) :
    ¬2 ∣ n - S r ∨ ¬2 ∣ n - S (r + 1) := by
  by_cases h₁ : 2 ∣ n - S r
  · refine Or.inr (fun h₂ => ?_)
    have hp := adjacent_collision Nat.prime_two h h₁ h₂
    have hlt := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
      (show 0 < r by omega)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    omega
  · exact Or.inl h₁

lemma prefix_exists {n : ℕ} (hn : 2 * S 2 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ 2 * S (2 * k) ≤ n ∧ n < 2 * S (2 * k + 2) := by
  have hex : ∃ j : ℕ, n < 2 * S (2 * j + 2) := by
    exact ⟨n, by have := sum_lower (2 * n + 2); omega⟩
  let k := Nat.find hex
  have hk : n < 2 * S (2 * k + 2) := Nat.find_spec hex
  have hpos : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    simp [h0] at hk
    omega
  refine ⟨k, hpos, ?_, hk⟩
  have hmin : ¬ n < 2 * S (2 * (k - 1) + 2) :=
    Nat.find_min hex (show k - 1 < k by omega)
  rw [show 2 * (k - 1) + 2 = 2 * k by omega] at hmin
  omega

lemma half_odd {n k : ℕ} (hn : 4 ≤ n) (hk : 2 * S (2 * k) ≤ n) :
    k ≤ ((Icc 1 (2 * k)).filter fun r => 2 < (n - S r).minFac).card := by
  let g : ℕ → ℕ := fun j => if 2 ∣ n - S (2 * j + 1) then 2 * j + 2 else 2 * j + 1
  have hg (j : ℕ) : 2 * j + 1 ≤ g j ∧ g j ≤ 2 * j + 2 := by
    unfold g
    split <;> omega
  refine (card_range k).symm.le.trans ?_
  apply Finset.card_le_card_of_injOn g
  · intro j hj
    have hj' : j < k := mem_range.mp hj
    have hb := hg j
    have ht := sum_mono.monotone (show 2 * j + 1 + 1 ≤ 2 * k by omega)
    have he := sum_mono.monotone (show g j ≤ 2 * k by omega)
    have hnd : ¬ 2 ∣ n - S (g j) := by
      unfold g
      split
      · rename_i hd
        exact (adjacent_odd (n := n) (r := 2 * j + 1) (by omega) (by omega)).resolve_left
          (not_not.mpr hd)
      · assumption
    have hm := (Nat.minFac_prime (show n - S (g j) ≠ 1 by omega)).two_le
    have hd := Nat.minFac_dvd (n - S (g j))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    by_contra! h
    rw [show (n - S (g j)).minFac = 2 by omega] at hd
    exact hnd hd
  · intro i _ j _ he
    have hi := hg i
    have hj := hg j
    omega

-- Inserting the largest prime p discards the indices with f i equal to p.
-- The current count times the density loses at most the positive excess.
lemma sieve_lower (I : Finset ℕ) (f : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 < p) :
    (((I.filter fun i => 2 < f i).card : ℚ) * ∏ p ∈ P, (1 - 1 / (p : ℚ))) ≤
      (((I.filter fun i => 2 < f i ∧ f i ∉ P).card : ℚ) +
        ∑ p ∈ P, max (0 : ℚ) (((I.filter fun i => f i = p).card : ℚ) -
          ((I.filter fun i => p ≤ f i).card : ℚ) / p)) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p P hp ih =>
    have hp2 := hP p (mem_insert_self p P)
    have hpP : p ∉ P := fun h => lt_irrefl _ (hp p h)
    specialize ih (fun x hx => hP x (mem_insert_of_mem hx))
    let B := I.filter fun i => 2 < f i ∧ f i ∉ P
    have hsub : (I.filter fun i => p ≤ f i) ⊆ B := by
      intro i hi
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, hp2.trans_le hi', fun h => (hp _ h).not_ge hi'⟩
    have hcount : (I.filter fun i => f i = p).card +
        (I.filter fun i => 2 < f i ∧ f i ∉ insert p P).card = B.card := by
      have eq : B.filter (fun i => f i = p) = I.filter (fun i => f i = p) := by
        ext i
        simp only [B, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact ⟨hp2, hpP⟩⟩, h.2⟩⟩
      have ne : B.filter (fun i => ¬f i = p) =
          I.filter (fun i => 2 < f i ∧ f i ∉ insert p P) := by
        ext i
        simp only [B, mem_filter, mem_insert]
        tauto
      rw [← eq, ← ne, card_filter_add_card_filter_not]
    have hb : (((I.filter fun i => p ≤ f i).card : ℚ) / p) ≤ (B.card : ℚ) / p :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
    have hrat : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have hd : 0 ≤ (1:ℚ) - 1 / p := sub_nonneg.mpr
      ((div_le_iff₀ (by linarith : (0:ℚ) < p)).mpr (by linarith))
    let E := ∑ q ∈ P, max (0 : ℚ) (((I.filter fun i => f i = q).card : ℚ) -
        ((I.filter fun i => q ≤ f i).card : ℚ) / q)
    have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hf : (B.card + E) * (1 - 1 / (p : ℚ)) ≤ B.card + E - B.card / (p : ℚ) := by
      have he : 0 ≤ E / (p:ℚ) := div_nonneg hE (by positivity)
      simp only [div_eq_mul_inv] at he ⊢
      linarith
    rw [prod_insert hpP, sum_insert hpP, mul_left_comm, mul_comm (1 - _)]
    refine (mul_le_mul_of_nonneg_right ih hd).trans (hf.trans ?_)
    have hc : ((I.filter fun i => f i = p).card : ℚ) +
        (I.filter fun i => 2 < f i ∧ f i ∉ insert p P).card = B.card := by
      exact_mod_cast hcount
    have he := le_max_right (0:ℚ) (((I.filter fun i => f i = p).card : ℚ) -
        ((I.filter fun i => p ≤ f i).card : ℚ) / p)
    dsimp [E]
    linarith

lemma bias_bound (I : Finset ℕ) (f : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 < p) (L : ℕ → ℚ) :
    (∑ i ∈ I.filter (fun i => 2 < f i ∧ f i ∉ P), L i) ≤
      (∑ i ∈ I.filter (fun i => 2 < f i), L i) +
        ∑ p ∈ P, max 0 (-(∑ i ∈ I.filter (fun i => f i = p), L i)) := by
  let A := I.filter fun i => 2 < f i
  have heq (p : ℕ) (hp : p ∈ P) :
      A.filter (fun i => f i = p) = I.filter (fun i => f i = p) := by
    ext i
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact hP p hp⟩, h.2⟩⟩
  have hle : (∑ p ∈ P, -(∑ i ∈ A.filter (fun i => f i = p), L i)) ≤
        ∑ p ∈ P, max 0 (-(∑ i ∈ I.filter (fun i => f i = p), L i)) := by
    refine sum_le_sum fun p hp => ?_
    rw [heq p hp]
    exact le_max_right _ _
  rw [sum_neg_distrib, sum_fiberwise_eq_sum_filter A P f L] at hle
  have hs := sum_filter_add_sum_filter_not A (fun i => f i ∈ P) L
  rw [← filter_filter (fun i => 2 < f i) (fun i => f i ∉ P)]
  change (∑ i ∈ A.filter (fun i => f i ∉ P), L i) ≤ (∑ i ∈ A, L i) + _
  linarith

lemma sign_count (I : Finset ℕ) (l : ℕ → ℕ) :
    (I.card : ℚ) = (∑ i ∈ I, if l i % 2 = 1 then (-1 : ℚ) else 1) +
      2 * ((I.filter fun i => l i % 2 = 1).card : ℚ) := by
  rw [← sum_boole, Finset.mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ I, (1:ℚ) := by simp
    _ = _ := by
      refine sum_congr rfl (fun i _ => ?_)
      split <;> norm_num

lemma parity_after_div {m p : ℕ} (hm : 2 ≤ m) (hp : m.minFac = p) :
    -(if m.primeFactorsList.length % 2 = 1 then (-1:ℚ) else 1) =
      (if (m / p).primeFactorsList.length % 2 = 1 then (-1:ℚ) else 1) := by
  have hpr : p.Prime := hp ▸ Nat.minFac_prime (show m ≠ 1 by omega)
  have hdiv : p ∣ m := hp ▸ Nat.minFac_dvd m
  have he : p * (m / p) = m := Nat.mul_div_cancel' hdiv
  have hq : m / p ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    omega
  have hlen := (Nat.perm_primeFactorsList_mul hpr.ne_zero hq).length_eq
  rw [he, List.length_append, Nat.primeFactorsList_prime hpr, List.length_singleton] at hlen
  split <;> split <;> first | omega | norm_num

lemma loss_eq (n : ℕ) (I : Finset ℕ) (P : Finset ℕ) (hn : ∀ i ∈ I, 2 ≤ n - S i) :
    (∑ p ∈ P, max 0 (-(∑ r ∈ I.filter (fun r => (n - S r).minFac = p),
      if (n - S r).primeFactorsList.length % 2 = 1 then (-1:ℚ) else 1))) =
    (∑ p ∈ P, max 0 (∑ r ∈ I.filter (fun r => (n - S r).minFac = p),
      if ((n - S r) / p).primeFactorsList.length % 2 = 1 then (-1:ℚ) else 1)) := by
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun r hr =>
    parity_after_div (hn r (mem_filter.mp hr).1) (mem_filter.mp hr).2

lemma three_factors {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (h5 : n < m.minFac ^ 5) (ho : m.primeFactorsList.length % 2 = 1)
    (hc : ¬m.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≤ b ∧ b ≤ c ∧
      n < a ^ 5 ∧ m = a * b * c := by
  have hm0 : m ≠ 0 := by omega
  have hp := Nat.prod_primeFactorsList hm0
  have hd (p : ℕ) (h : p ∈ m.primeFactorsList) : m.minFac ≤ p := by
    obtain ⟨hpr, hdiv⟩ := (Nat.mem_primeFactorsList hm0).mp h
    exact Nat.minFac_le_of_dvd hpr.two_le hdiv
  have hlen : m.primeFactorsList.length < 5 := by
    by_contra! h
    have hle := List.pow_card_le_prod m.primeFactorsList m.minFac hd
    rw [hp] at hle
    exact (not_le_of_gt h5)
      ((Nat.pow_le_pow_right (Nat.minFac_pos m) h).trans (hle.trans hmn))
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  have hpr (p : ℕ) (h : p ∈ m.primeFactorsList) := Nat.prime_of_mem_primeFactorsList h
  generalize m.primeFactorsList = l at hp hd hs ho hlen hpr
  match l with
  | [] => simp at ho
  | [a] =>
    simp at hp
    exact (hc (hp ▸ hpr a (by simp))).elim
  | [a, b] => simp at ho
  | [a, b, c] =>
    have ha := hpr a (by simp)
    have hb := hpr b (by simp)
    have hc' := hpr c (by simp)
    simp only [List.pairwise_cons] at hs
    refine ⟨a, b, c, ha, hb, hc', hs.1 b (by simp), hs.2.1 c (by simp), ?_, ?_⟩
    · exact h5.trans_le (Nat.pow_le_pow_left (hd a (by simp)) _)
    · simpa [mul_assoc] using hp.symm
  | [a, b, c, d] => simp at ho
  | _::_::_::_::_::_ => simp at hlen; omega

-- Map each surviving composite of odd factor count to its value. Strict
-- growth makes this injective, and its sorted factors give a triple in T.
lemma triple_bound (n : ℕ) (I : Finset ℕ) (hn : ∀ i ∈ I, 2 ≤ n - S i) :
    let P := (Icc 3 n).filter fun p => p.Prime ∧ p ^ 5 ≤ n
    let R := I.filter fun i => 2 < (n - S i).minFac ∧ (n - S i).minFac ∉ P
    let U := R.filter fun i => (n - S i).primeFactorsList.length % 2 = 1
    let Q := (Icc 2 n).filter fun x => n < x.minFac ^ 5
    let T := (Q ×ˢ (Q ×ˢ Q)).filter fun t =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ n - t.1 * t.2.1 * t.2.2 ∈ I.image S
    U.card ≤ (U.filter fun i => (n - S i).Prime).card + T.card := by
  intro P R U Q T
  let C := U.filter fun i => ¬(n - S i).Prime
  have hI {i : ℕ} (hi : i ∈ C) : i ∈ I :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  have hinj : Set.InjOn (fun i => n - S i) (C : Set ℕ) := by
    intro i hi j hj he
    have hi' := hn i (hI hi)
    have hj' := hn j (hI hj)
    apply sum_mono.injective
    change n - S i = n - S j at he
    omega
  have hsub : C.image (fun i => n - S i) ⊆ T.image (fun t => t.1 * t.2.1 * t.2.2) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hmi := hn i (hI hi)
    obtain ⟨hu, hc⟩ := mem_filter.mp hi
    obtain ⟨hr, ho⟩ := mem_filter.mp hu
    obtain ⟨-, hf, hnp⟩ := mem_filter.mp hr
    have h5 : n < (n - S i).minFac ^ 5 := by
      by_contra! h
      have hle := Nat.le_self_pow (show 5 ≠ 0 by decide) (n - S i).minFac
      exact hnp (mem_filter.mpr ⟨mem_Icc.mpr ⟨hf, hle.trans h⟩,
        Nat.minFac_prime (by omega), h⟩)
    obtain ⟨a, b, c, ha, hb, hc', hab, hbc, hpow, he⟩ :=
      three_factors hmi (Nat.sub_le n (S i)) h5 ho hc
    have hcn : c ≤ n := by
      have hdiv : c ∣ n - S i := he.symm ▸ dvd_mul_left c (a * b)
      exact (Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _)
    have hQ (x : ℕ) (hx : x.Prime) (hax : a ≤ x) (hxc : x ≤ c) : x ∈ Q := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hx.two_le, hxc.trans hcn⟩, ?_⟩
      rw [hx.minFac_eq]
      exact hpow.trans_le (Nat.pow_le_pow_left hax 5)
    refine mem_image.mpr ⟨(a, b, c), ?_, he.symm⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hQ a ha le_rfl (hab.trans hbc),
      mem_product.mpr ⟨hQ b hb hab hbc, hQ c hc' (hab.trans hbc) le_rfl⟩⟩, hab, hbc, ?_⟩
    exact mem_image.mpr ⟨i, hI hi, show S i = n - a * b * c by omega⟩
  have hcnt := (card_le_card hsub).trans card_image_le
  rw [card_image_iff.mpr hinj] at hcnt
  exact (card_filter_add_card_filter_not (s := U) (fun i => (n - S i).Prime)).symm.le.trans
    (Nat.add_le_add_left hcnt _)

-- A finite lower bound on twice the number of prime hits. It applies to any
-- even prefix with S r at most half of n for every index r.
lemma prime_count_bound (n k : ℕ) (hn : 4 ≤ n) (hk₀ : 2 * S (2 * k) ≤ n) :
    let I := Icc 1 (2 * k)
    let P := (Icc 3 n).filter fun p => p.Prime ∧ p ^ 5 ≤ n
    let D := ∏ p ∈ P, (1 - 1 / (p : ℚ))
    let f := fun r => (n - S r).minFac
    let L := fun x : ℕ => if x.primeFactorsList.length % 2 = 1 then (-1 : ℚ) else 1
    let Q := (Icc 2 n).filter fun x => n < x.minFac ^ 5
    let T := (Q ×ˢ (Q ×ˢ Q)).filter fun t =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ n - t.1 * t.2.1 * t.2.2 ∈ I.image S
    let E := ∑ p ∈ P, max (0 : ℚ) (((I.filter fun r => f r = p).card : ℚ) -
      ((I.filter fun r => p ≤ f r).card : ℚ) / p)
    let B := ∑ r ∈ I.filter (fun r => 2 < f r), L (n - S r)
    let C := ∑ p ∈ P, max 0 (∑ r ∈ I.filter (fun r => f r = p), L ((n - S r) / p))
    (k:ℚ) * D ≤ E + B + C + 2 * T.card + 2 * (I.filter fun r => (n - S r).Prime).card := by
  intro I P D f L Q T E B C
  let l := fun r => (n - S r).primeFactorsList.length
  let R := I.filter fun r => 2 < f r ∧ f r ∉ P
  let U := R.filter fun r => l r % 2 = 1
  have hI (i : ℕ) (hi : i ∈ I) : 2 ≤ n - S i := by
    have := sum_mono.monotone (mem_Icc.mp hi).2
    omega
  have hP (p : ℕ) (hp : p ∈ P) : 2 < p :=
    (mem_Icc.mp (mem_filter.mp hp).1).1
  have hD : 0 ≤ D := by
    refine prod_nonneg fun p hp => ?_
    have h : (1 : ℚ) < p := by exact_mod_cast (show 1 < p from lt_trans (by decide) (hP p hp))
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ) < p)).mpr (by linarith))
  have hbase : (k:ℚ) ≤ (I.filter fun i => 2 < f i).card := by
    exact_mod_cast (half_odd hn hk₀)
  have hlo : (k:ℚ) * D ≤ (R.card : ℚ) + E :=
    (mul_le_mul_of_nonneg_right hbase hD).trans (sieve_lower I f P hP)
  have hb : (∑ i ∈ R, L (n - S i)) ≤ B + C := by
    have he := bias_bound I f P hP (fun i => L (n - S i))
    dsimp only [L, f] at he
    rw [loss_eq n I P hI] at he
    exact he
  have hs : (R.card : ℚ) = (∑ i ∈ R, L (n - S i)) + 2 * (U.card : ℚ) := sign_count R l
  have hUI : U ⊆ I := (filter_subset _ R).trans (filter_subset _ I)
  have hu : U.card ≤ (U.filter fun i => (n - S i).Prime).card + T.card :=
    triple_bound n I hI
  have hu' : (U.card : ℚ) ≤ (I.filter fun i => (n - S i).Prime).card + (T.card : ℚ) := by
    exact_mod_cast hu.trans (Nat.add_le_add_right
      (card_le_card (filter_subset_filter (fun i => (n - S i).Prime) hUI)) T.card)
  linarith only [hlo, hb, hs, hu']

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a090303.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ⟨N₃, h₃⟩ ⟨N₄, h₄⟩
  apply (Set.finite_lt_nat (N₁ + N₂ + N₃ + N₄ + 4 + 2 * S 2)).subset
  intro n hn
  obtain ⟨_, hnone⟩ := hn
  change n < _
  by_contra! hlarge
  obtain ⟨k, hk, hk₀, hk₁⟩ := prefix_exists (n := n) (by omega)
  specialize h₁ n (by omega) k hk hk₀ hk₁
  specialize h₂ n (by omega) k hk hk₀ hk₁
  specialize h₃ n (by omega) k hk hk₀ hk₁
  specialize h₄ n (by omega) k hk hk₀ hk₁
  have hpos : 0 < ((Icc 1 (2 * k)).filter fun r => (n - S r).Prime).card := by
    have hb := prime_count_bound n k (by omega) hk₀
    dsimp only at h₁ h₂ h₃ h₄ hb
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero] at hb
    linarith only [hb, h₁, h₂, h₃, h₄]
  obtain ⟨r, hr⟩ := card_pos.mp hpos
  obtain ⟨hr, hit⟩ := mem_filter.mp hr
  exact hnone ⟨r, (mem_Icc.mp hr).1, hit⟩

end OMA.R_oeis_a090303_R1
