import OMAStatements.S_oeis_a339579
import Mathlib

-- Reduction oeis-a339579.R2 of A339579
-- Credit: @MonMothma1ABY

/-!
For each even length k, sieve the k forms at their individual cube roots.
The entries that survive are primes and products of two primes, including
squares. Count a prime as +1 and a product of two primes as -1.

F is the running surplus at position zero among these rows. H1 only
concerns that one position. At sufficiently high records of F, H2 bounds
the loss from the remaining single positions together. H3 asks for one
lower bound per proper odd degree using just the histogram of the number
of negative entries. Neither estimate requires nonnegative sums.

For a row with j negatives the coefficient of degree r in
(1-x)^j (1+x)^(k-j) is the sum of the products of r distinct signs.
Their odd-degree sum is zero on every mixed row, positive on the
all-prime row and negative on the all-semiprime row. Even k removes
the full correlation. There are exactly k/2 allowances of 2F/k, and
a first passage of F synchronizes all the bounds.

The three estimates are hypotheses. They play different roles.
on abstract rows, repeating alternating signs beginning with + makes
F unbounded and every higher odd coefficient zero, but violates H2.
Turning the second sign to + makes the tail sum positive while some
higher odd estimate must fail. Both models use only mixed rows.
-/

namespace OMA.R_oeis_a339579_R2

open Finset
open scoped Classical

/-- Unbounded excess in the first position alone. The sieve in the
other positions makes no distinction between one and two factors. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k →
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  let w := fun (n i : ℕ) => -((-1 : ℤ) ^ (n * 2^i - 1).primeFactorsList.length)
  let F := fun X => ∑ n ∈ R X, w n 0
  ∀ b : ℤ, ∃ X, b < F X

/-- At sufficiently high records for F, the sum over the remaining
individual positions can lose strictly less than 2F/k. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k →
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  let w := fun (n i : ℕ) => -((-1 : ℤ) ^ (n * 2^i - 1).primeFactorsList.length)
  let F := fun X => ∑ n ∈ R X, w n 0
  ∃ c : ℤ, ∀ X, c < F X → (∀ Y < X, F Y < F X) →
    0 < 2 * F X + (k : ℤ) * ∑ n ∈ R X, ∑ i ∈ (range k).erase 0, w n i

/-- A separate one-sided estimate for each proper odd order r at least
three. Only the sum over the positions is needed at that order. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k → ∀ r : ℕ, 3 ≤ r → r < k → Odd r →
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  let w := fun (n i : ℕ) => -((-1 : ℤ) ^ (n * 2^i - 1).primeFactorsList.length)
  let F := fun X => ∑ n ∈ R X, w n 0
  let J := fun n => ((range k).filter fun i => w n i = -1).card
  ∃ c : ℤ, ∀ X, c < F X → (∀ Y < X, F Y < F X) →
    0 < 2 * F X + (k : ℤ) * ∑ n ∈ R X,
      ((1 - Polynomial.X : Polynomial ℤ)^(J n) * (1 + Polynomial.X)^(k-J n)).coeff r

/-- Strictness is needed here because prime cubes have three factors. -/
theorem pair_of_rough {m : ℕ} (hm : 1 < m)
    (hr : m < m.minFac ^ 3) (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ : p ∣ m := Nat.minFac_dvd _
  have hq1 : q ≠ 1 := by
    intro he
    rw [he,mul_one] at hq
    exact hc (hq.symm ▸ hp)
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega,mul_zero] at hq
    omega
  refine ⟨p,q,hp,?_,hq⟩
  by_contra h
  have hl : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      (dvd_trans (Nat.minFac_dvd _) (by rw [hq]; exact dvd_mul_left _ _))
  have hsq : p^2 ≤ q := (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self hq0 h)
  have hle : p^3 ≤ m := calc
    p^3 = p * p^2 := by ring
    _ ≤ p * q := Nat.mul_le_mul_left _ hsq
    _ = m := hq.symm
  exact hr.not_ge hle

theorem sign_of_rough {m : ℕ} (hm : 1 < m)
    (hr : m < m.minFac^3) :
    -((-1 : ℤ)^m.primeFactorsList.length) = if m.Prime then 1 else -1 := by
  split
  · next hp => simp [Nat.primeFactorsList_prime hp]
  · next hc =>
      obtain ⟨p,q,hp,hq,rfl⟩ := pair_of_rough hm hr hc
      rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq]
      simp [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]

/-- In the difference of the two generating products every even degree
vanishes. In particular for even k the degree k term is absent. -/
theorem odd_expansion (s : Finset ℕ) (w : ℕ → ℤ) :
    (∏ i ∈ s, (1+w i)) - (∏ i ∈ s, (1 + -w i)) =
      2 * ∑ t ∈ s.powerset.filter (fun t => Odd t.card), ∏ i ∈ t, w i := by
  rw [prod_one_add,prod_one_add,← sum_sub_distrib,sum_filter,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_neg]
  rcases Nat.even_or_odd t.card with h|h
  · rw [if_neg (Nat.not_odd_iff_even.mpr h), h.neg_one_pow]
    ring
  · rw [if_pos h, h.neg_one_pow]
    ring

theorem odd_layers {k : ℕ} (hk : Even k) (w : ℕ → ℤ) :
    (∑ t ∈ (range k).powerset.filter (fun t => Odd t.card), ∏ i ∈ t, w i) =
    ∑ r ∈ (range k).filter Odd, ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w i := by
  have ht : ∀ t ∈ (range k).powerset.filter (fun t => Odd t.card),
      t.card ∈ (range k).filter Odd := by
    intro t h
    obtain ⟨ht,ho⟩ := mem_filter.mp h
    have hl := card_le_card (mem_powerset.mp ht)
    rw [card_range] at hl
    exact mem_filter.mpr ⟨mem_range.mpr (hl.lt_of_ne (fun he =>
      (Nat.not_odd_iff_even.mpr hk) (he ▸ ho))),ho⟩
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨_,hodd⟩ := mem_filter.mp hr
  have e : ((range k).powerset.filter (fun t => Odd t.card)).filter
      (fun t => t.card = r) = (range k).powersetCard r := by
    ext t
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hodd⟩,h.2⟩⟩
  rw [e]

theorem one_layer {k : ℕ} (hk : 0 < k) (w : ℕ → ℤ) :
    (∑ t ∈ (range k).powersetCard 1, ∏ i ∈ t, w i) =
    w 0 + ∑ i ∈ (range k).erase 0, w i := by
  rw [powersetCard_one, sum_map, add_sum_erase _ _ (mem_range.mpr hk)]
  simp

/-- A whole order of correlations is just one coefficient determined
by the number j of negative entries. No separate estimate for a fixed
tuple of r positions is needed. -/
theorem histogram (k r : ℕ) (w : ℕ → ℤ)
    (hs : ∀ i ∈ range k, w i = -1 ∨ w i = 1) :
    let j := ((range k).filter fun i => w i = -1).card
    ((1 - Polynomial.X : Polynomial ℤ)^j * (1 + Polynomial.X)^(k-j)).coeff r =
      ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w i := by
  let A := (range k).filter fun i => w i = -1
  let B := (range k).filter fun i => ¬ w i = -1
  have hB : k - A.card = B.card := by
    have h := card_filter_add_card_filter_not (s := range k) (fun i => w i = -1)
    rw [card_range] at h
    change A.card + B.card = k at h
    omega
  let f := fun i => Polynomial.C (w i) * Polynomial.X
  have hA' : (∏ i ∈ A, (1 + f i)) = (1 - Polynomial.X)^A.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f,(mem_filter.mp hi).2,sub_eq_add_neg]
  have hB' : (∏ i ∈ B, (1 + f i)) = (1 + Polynomial.X)^B.card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    simp [f,(hs i h).resolve_left h']
  have hp : (∏ i ∈ A, (1+f i)) * (∏ i ∈ B, (1+f i)) =
      ∏ i ∈ range k, (1+f i) :=
    prod_filter_mul_prod_filter_not _ (fun i => w i = -1) _
  dsimp only
  rw [hB, ← hA', ← hB', hp, prod_one_add, Polynomial.finsetSum_coeff,
    powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [f, prod_mul_distrib, prod_const, ← map_prod, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm (a := r)]

/-- A failing row has nonpositive total odd-degree contribution.
Single out the first position and pool the others by degree. -/
theorem row_bound {k : ℕ} (hk : 4 ≤ k) (he : Even k) (w : ℕ → ℤ)
    (hw : ∀ i ∈ range k, w i ≤ 1) (hf : ∃ i ∈ range k, w i = -1) :
    w 0 + (∑ r ∈ (range k).filter Odd,
      if r = 1 then ∑ i ∈ (range k).erase 0, w i
      else ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w i) ≤ 0 := by
  have hzero : (∏ i ∈ range k, (1+w i)) = 0 := by
    obtain ⟨i,hi,hw'⟩ := hf
    exact prod_eq_zero hi (by simp [hw'])
  have hpos : 0 ≤ ∏ i ∈ range k, (1 + -w i) :=
    prod_nonneg fun i hi => by have := hw i hi; omega
  have h := odd_expansion (range k) w
  rw [hzero, odd_layers he] at h
  have h₁ : 1 ∈ (range k).filter Odd := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by decide⟩
  have hsplit : (∑ r ∈ (range k).filter Odd, ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w i) =
      w 0 + ∑ r ∈ (range k).filter Odd,
      if r = 1 then ∑ i ∈ (range k).erase 0, w i
      else ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w i := by
    rw [← add_sum_erase _ _ h₁, ← add_sum_erase ((range k).filter Odd)
      (fun r => if r = 1 then ∑ i ∈ (range k).erase 0, w i
        else ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w i) h₁]
    rw [one_layer (by omega) w, if_pos rfl, add_assoc]
    congr 2
    exact sum_congr rfl fun r hr => (if_neg (mem_erase.mp hr).1).symm
  rw [hsplit] at h
  omega

theorem odd_count {k : ℕ} (he : Even k) :
    2 * ((range k).filter Odd).card = k := by
  obtain ⟨j,rfl⟩ := he
  induction j with
  | zero => simp
  | succ j ih =>
    have he : ¬ Odd (j+j) := Nat.not_odd_iff_even.mpr ⟨j,rfl⟩
    have ho : Odd (j+j+1) := ⟨j,by omega⟩
    rw [show (j+1)+(j+1) = j+j+1+1 by omega, range_add_one, range_add_one,
      filter_insert, if_pos ho, filter_insert, if_neg he, card_insert_of_notMem]
    · omega
    · simp

/-- Pick the first cutoff clearing all the thresholds. Since it is a
record for F, the k/2 loss estimates apply at this same cutoff. -/
theorem pool {k : ℕ} (hk : 4 ≤ k) (he : Even k) (F : ℕ → ℤ) (L : ℕ → ℕ → ℤ)
    (grow : ∀ b : ℤ, ∃ X, b < F X)
    (loss : ∀ r ∈ (range k).filter Odd, ∃ c : ℤ, ∀ X, c < F X →
      (∀ Y < X, F Y < F X) → 0 < 2 * F X + (k : ℤ) * L X r) :
    ∃ X, 0 < F X + ∑ r ∈ (range k).filter Odd, L X r := by
  let D := (range k).filter Odd
  choose! c hc using loss
  let b := ∑ r ∈ D, |c r|
  let X := Nat.find (grow b)
  have hx : b < F X := Nat.find_spec (grow b)
  have hrec : ∀ Y < X, F Y < F X := by
    intro Y hY
    exact (le_of_not_gt (Nat.find_min (grow b) hY)).trans_lt hx
  have hall : ∀ r ∈ D, 0 < 2 * F X + (k : ℤ) * L X r := by
    intro r hr
    have hle : c r ≤ b :=
      (le_abs_self _).trans (single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) hr)
    exact hc r hr X (hle.trans_lt hx) hrec
  have hne : D.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩⟩
  have hs := sum_pos hall hne
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hs
  have hd : (2 : ℤ) * D.card = k := by exact_mod_cast odd_count he
  have hp : 0 < (k : ℤ) * (F X + ∑ r ∈ D, L X r) := by
    rw [mul_add, show (k : ℤ) * F X = D.card * (2 * F X) by rw [← hd]; ring]
    exact hs
  exact ⟨X, pos_of_mul_pos_right hp (Int.natCast_nonneg _)⟩

theorem prime_block (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (k : ℕ) (hk : 4 ≤ k) (he : Even k) :
    ∃ n ≥ 4, ∀ i < k, (n * 2^i - 1).Prime := by
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  let w := fun (n i : ℕ) => -((-1 : ℤ) ^ (n * 2^i - 1).primeFactorsList.length)
  let F := fun X => ∑ n ∈ R X, w n 0
  let layer := fun n r =>
    if r = 1 then ∑ i ∈ (range k).erase 0, w n i
    else ∑ t ∈ (range k).powersetCard r, ∏ i ∈ t, w n i
  let L := fun X r => ∑ n ∈ R X, layer n r
  have loss : ∀ r ∈ (range k).filter Odd, ∃ c : ℤ, ∀ X, c < F X → (∀ Y < X, F Y < F X) →
      0 < 2 * F X + (k : ℤ) * L X r := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    by_cases h : r = 1
    · subst r
      simpa only [L,layer,if_true] using h₂ k hk he
    · have h3 : 3 ≤ r := by obtain ⟨j,hj⟩ := ho; omega
      obtain ⟨c,hc⟩ := h₃ k hk he r h3 (mem_range.mp hr) ho
      refine ⟨c, fun X hx hrec => ?_⟩
      have hsign (n : ℕ) (i : ℕ) (_ : i ∈ range k) : w n i = -1 ∨ w n i = 1 := by
        dsimp [w]
        rcases Nat.even_or_odd (n * 2^i - 1).primeFactorsList.length with h'|h' <;>
          simp [h'.neg_one_pow]
      have hL : L X r = ∑ n ∈ R X,
          ((1 - Polynomial.X : Polynomial ℤ)^((range k).filter fun i => w n i = -1).card *
          (1 + Polynomial.X)^(k-((range k).filter fun i => w n i = -1).card)).coeff r := by
        refine sum_congr rfl fun n _ => ?_
        exact (if_neg h).trans (histogram k r (w n) (hsign n)).symm
      rw [hL]
      exact hc X hx hrec
  obtain ⟨X,hX⟩ := pool hk he F L (h₁ k hk he) loss
  by_contra! hbad
  have hs : ∀ n ∈ R X, w n 0 + ∑ r ∈ (range k).filter Odd, layer n r ≤ 0 := by
    intro n hn
    obtain ⟨hn,hrough⟩ := mem_filter.mp hn
    have h4 := (mem_Icc.mp hn).1
    have hw (i : ℕ) (hi : i < k) :
        w n i = if (n * 2^i - 1).Prime then 1 else -1 := by
      have hl : n ≤ n * 2^i := Nat.le_mul_of_pos_right _ (by positivity)
      exact sign_of_rough (by omega) (hrough i hi)
    apply row_bound hk he
    · intro i hi
      rw [hw i (mem_range.mp hi)]
      split <;> omega
    · obtain ⟨i,hi,hc⟩ := hbad n h4
      exact ⟨i,mem_range.mpr hi,by rw [hw i hi,if_neg hc]⟩
  have h := sum_nonpos hs
  rw [sum_add_distrib, sum_comm (s := R X) (t := (range k).filter Odd)] at h
  exact hX.not_ge h

/-- The first form is one less than n. At a prime start it divides
the form with exponent n-2, where the latter is strictly larger.
This is the Fermat argument of Peter Schorn on OEIS A063377, also
used in the first reduction by @huynd2210. -/
theorem composite_exists (n : ℕ) (hn : 4 ≤ n) :
    ∃ i : ℕ, 1 < n*2^i-1 ∧ ¬ (n*2^i-1).Prime := by
  by_cases h : (n-1).Prime
  · let p := n-1
    have hp : p.Prime := h
    have he : n = p+1 := by dsimp [p]; omega
    have hp2 : 2 < p := by omega
    let _ : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2)
    have hv : (↑(n * 2^(p-1) : ℕ) : ZMod p) = ↑(1 : ℕ) := by
      rw [he]
      push_cast
      simp [ZMod.pow_card_sub_one_eq_one h2]
    have hd : p ∣ n * 2^(p-1) - 1 :=
      ((ZMod.natCast_eq_natCast_iff _ _ p).mp hv).symm.dvd'
    have hlt : n * 1 < n * 2^(p-1) :=
      Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ (by decide) (by omega)) (by omega)
    refine ⟨p-1, by omega, fun hq => ?_⟩
    have := (Nat.dvd_prime_two_le hq hp.two_le).mp hd
    omega
  · exact ⟨0, by simpa using (show 1 < n-1 ∧ ¬ (n-1).Prime from ⟨by omega,h⟩)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a339579.main := by
  intro h₁ h₂ h₃ B
  obtain ⟨n,hn,h⟩ := prime_block h₁ h₂ h₃ ((B+2)+(B+2))
    (by omega) ⟨B+2,rfl⟩
  refine ⟨n,by omega,?_⟩
  have hnemp : {i : ℕ | 1 < n*2^i-1 ∧ ¬ (n*2^i-1).Prime}.Nonempty :=
    composite_exists n hn
  have hfail : ¬(n*2^(OMA.S_oeis_a339579.a n)-1).Prime := (Nat.sInf_mem hnemp).2
  by_contra! hb
  exact hfail (h _ (by omega))

end OMA.R_oeis_a339579_R2
