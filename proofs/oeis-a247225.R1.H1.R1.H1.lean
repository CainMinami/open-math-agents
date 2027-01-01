import OMAReductions.R_oeis_a247225_R1_H1_R1

/-!
# Two-prime escape for the lag-three greedy sequence A247225

We prove the conclusion even without the missing-value hypothesis.
The argument has three stages.

* Uniform size control. A truncated sieve counts multiples of any
  prime factor of the term three places back (the anchor) which are
  coprime to the two blockers. A large new term forces many of those
  multiples to be used already. A second moment and a count of pairs
  of prime factors bound the number of possible anchors. Descending
  first at large scales and then using average bounds on the blockers
  gives tightness on simultaneous prefixes.
* Per-class cutoffs. Fix a modulus made from the small primes other
  than p and q. If a class still has many holes, all but a few anchors
  share a prime with many of those holes, by two applications of the
  variance bound. The large prime factors of typical blockers cannot
  cover them all. Thus whenever the small primes allow a class, a
  typical choice is at most its cutoff. Almost all values of that
  class below the cutoff have already been used.
* Suppose every late adjacent pair meets p or q. Every four late terms
  then include a q-multiple. Comparing the q-only class to the class
  avoiding both primes forces p=2 and q=3. Comparing the latter class to
  the p-only class forces many indices j with
      a(j+2) ≤ f(a(j−1) % M) < a(j−1)
  for one common family of cutoffs f. Each of a finite number of widely
  separated epochs needs a positive fraction of all M residues with its
  own disjoint range of heights, a contradiction.

Credit for the sequence statement goes to Sudharsan Rajendiran.
The two-prime reduction is by @science-prince. Source attributions
for reused elementary Lean lemmas are given in the relevant sections.
-/

/-!
# A sieve for short initial segments

The elementary Chebyshev bound is adapted from @ordinarybob's
oeis-a387231-c2.R3.H3 (commit 0bf3dce4f1bc6c9fbb17597edcb6bcc5bad6967b).
The progression and truncated inclusion-exclusion lemmas are reused from
our oeis-a387231-c2.R3.H4.R1.H3 argument.
-/

namespace LagThree
open Finset
private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {N : ℕ}
    (hP : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hP a (Finset.mem_insert_self a s)
    have haD : a ∣ N := hD a (Finset.mem_insert_self a s)
    have hsD : (∏ p ∈ s, p) ∣ N :=
      ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
         (fun p hp => hD p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := hP p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (haP.coprime_iff_not_dvd).mpr
        (fun hd => hne ((hpP.eq_one_or_self_of_dvd a hd).resolve_left haP.ne_one))
    exact hcop.mul_dvd_of_dvd_of_dvd haD hsD

private lemma prime_dvd_central_binom {M p : ℕ} (hp : p.Prime) (hlo : M < p) (hhi : p ≤ 2 * M) :
    p ∣ (2 * M).choose M := by
  have hmul : (2 * M).choose M * M.factorial * M.factorial = (2 * M).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
    simpa [show 2 * M - M = M by omega] using h
  have hdvd : p ∣ (2 * M).factorial := hp.dvd_factorial.mpr hhi
  have hndvd : ¬ p ∣ M.factorial := mt hp.dvd_factorial.mp (not_le.mpr hlo)
  rw [← hmul] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hndvd
  · exact absurd h2 hndvd

lemma dyadic_primes_bound (j : ℕ) :
    j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  set M : ℕ := 2 ^ j
  set P : Finset ℕ := (Finset.Ioc M (2 * M)).filter Nat.Prime
  have h2M : 2 * M = 2 ^ (j + 1) := by
    dsimp [M]
    rw [pow_succ, mul_comm]
  have hPeq : ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) = P := by
    simp [P, M, h2M]
  rw [hPeq]
  have hchoose_pos : 0 < (2 * M).choose M := Nat.choose_pos (by omega)
  have hchoose_le : (2 * M).choose M ≤ 2 ^ (2 * M) := by
    have hsum : ∑ i ∈ Finset.range (2 * M + 1), (2 * M).choose i = 2 ^ (2 * M) :=
      Nat.sum_range_choose (2 * M)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * M).choose M := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => ?_)
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    exact prime_dvd_central_binom hmem.2 hIoc.1 hIoc.2
  have hprod_le : (∏ p ∈ P, p) ≤ 2 ^ (2 * M) :=
    (Nat.le_of_dvd hchoose_pos hprod_dvd).trans hchoose_le
  have hpow_le : M ^ P.card ≤ ∏ p ∈ P, p := by
    calc
      M ^ P.card = ∏ _p ∈ P, M := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp =>
        le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have h2pow : 2 ^ (j * P.card) ≤ 2 ^ (2 * M) := by
    calc
      2 ^ (j * P.card) = M ^ P.card := by dsimp [M]; rw [pow_mul]
      _ ≤ 2 ^ (2 * M) := hpow_le.trans hprod_le
  have hle : j * P.card ≤ 2 * M := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  simpa [h2M] using hle

private lemma sum_two_pow_succ_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), 2 ^ (j + 1) ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have : 4 * 2 ^ (k + 1) = 8 * 2 ^ k := by ring
    omega

lemma chebyshev_upper (X : ℕ) :
    (Nat.log 2 X + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card ≤ 20 * X := by
  by_cases hX4 : X < 4
  · interval_cases X <;> decide
  have hX : 4 ≤ X := by omega
  set k : ℕ := Nat.log 2 X
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ X)
  have h2k_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hX_lt : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  set h : ℕ := k / 2
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆
      Finset.Icc 1 (2 ^ h) ∪
        (Finset.Icc h k).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ 2 ^ h
    · left
      exact Finset.mem_Icc.mpr ⟨hIcc.1, hsmall⟩
    · right
      have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
        · have hlt : Nat.log 2 (p - 1) < k + 1 :=
            Nat.log_lt_of_lt_pow (by omega) (by omega : p - 1 < 2 ^ (k + 1))
          omega
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hmem.2⟩
        · have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
          omega
        · have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
          omega
  have hcard_le : ((Finset.Icc 1 X).filter Nat.Prime).card ≤
      2 ^ h + ∑ j ∈ Finset.Icc h k, ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
    calc
      ((Finset.Icc 1 X).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (2 ^ h) ∪
              (Finset.Icc h k).biUnion
                (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (2 ^ h)).card +
            ((Finset.Icc h k).biUnion
              (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 ^ h + ∑ j ∈ Finset.Icc h k,
            ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        have hc1 : (Finset.Icc 1 (2 ^ h)).card = 2 ^ h := by simp
        rw [hc1]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hfirst : h * 2 ^ h ≤ X := by
    have h1 : h ≤ 2 ^ h := le_of_lt Nat.lt_two_pow_self
    calc
      h * 2 ^ h ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (h + h) := (pow_add 2 h h).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ X := h2k_le
  have hsecond : h * ∑ j ∈ Finset.Icc h k,
      ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 4 * X := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.Icc h k, h * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
          ≤ ∑ j ∈ Finset.Icc h k, j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).1
      _ ≤ ∑ j ∈ Finset.Icc h k, 2 ^ (j + 1) := by
        refine Finset.sum_le_sum fun j _ => dyadic_primes_bound j
      _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ (j + 1) := by
        refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
        rw [Finset.mem_range]
        have := (Finset.mem_Icc.mp hj).2
        omega
      _ ≤ 4 * 2 ^ k := sum_two_pow_succ_le k
      _ ≤ 4 * X := Nat.mul_le_mul_left 4 h2k_le
  have hmul_h : h * ((Finset.Icc 1 X).filter Nat.Prime).card ≤ 5 * X := by
    calc
      h * ((Finset.Icc 1 X).filter Nat.Prime).card
          ≤ h * (2 ^ h + ∑ j ∈ Finset.Icc h k,
              ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left h hcard_le
      _ = h * 2 ^ h + h * ∑ j ∈ Finset.Icc h k,
              ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := Nat.mul_add _ _ _
      _ ≤ X + 4 * X := Nat.add_le_add hfirst hsecond
      _ = 5 * X := by ring
  have hk_le_4h : k + 1 ≤ 4 * h := by omega
  calc
    (k + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card
        ≤ (4 * h) * ((Finset.Icc 1 X).filter Nat.Prime).card := Nat.mul_le_mul_right _ hk_le_4h
    _ = 4 * (h * ((Finset.Icc 1 X).filter Nat.Prime).card) := by ring
    _ ≤ 4 * (5 * X) := Nat.mul_le_mul_left 4 hmul_h
    _ = 20 * X := by ring
noncomputable def weight (F : Finset ℕ) : ℝ := ∑ p ∈ F, 1 / (p:ℝ)

lemma weight_nn (F : Finset ℕ) : 0 ≤ weight F := by unfold weight; positivity

lemma weight_mono {F G : Finset ℕ} (h : F ⊆ G) : weight F ≤ weight G :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section
def mass {α : Type} (X : Finset α) : ℝ := X.card
variable {α β : Type}

@[simp] lemma mass_empty : mass (∅ : Finset α) = 0 := by simp [mass]
lemma mass_nn (X : Finset α) : 0 ≤ mass X := Nat.cast_nonneg _
lemma mass_mono {X Y : Finset α} (h : X ⊆ Y) : mass X ≤ mass Y :=
  Nat.cast_le.mpr (card_le_card h)
lemma mass_union [DecidableEq α] {X Y : Finset α} (h : Disjoint X Y) :
    mass (X ∪ Y) = mass X + mass Y := by
  simp [mass, card_union_of_disjoint h]
lemma mass_union_le [DecidableEq α] (X Y : Finset α) : mass (X ∪ Y) ≤ mass X + mass Y := by
  unfold mass
  exact_mod_cast card_union_le X Y
lemma mass_sub [DecidableEq α] {X Y Z : Finset α} (h : X ⊆ Y ∪ Z) :
    mass X ≤ mass Y + mass Z := (mass_mono h).trans (mass_union_le _ _)
lemma mass_image_le [DecidableEq β] (f : α → β) (X : Finset α) : mass (X.image f) ≤ mass X :=
  Nat.cast_le.mpr card_image_le
lemma mass_inj {X : Finset α} {Y : Finset β} {f : α → β}
    (h : ∀ n ∈ X, f n ∈ Y) (hi : Set.InjOn f ↑X) : mass X ≤ mass Y :=
  Nat.cast_le.mpr (card_le_card_of_injOn f h hi)
lemma mass_prod (X : Finset α) (Y : Finset β) : mass (X ×ˢ Y) = mass X * mass Y := by
  simp [mass]
lemma mass_filter_add (X : Finset α) (P : α → Prop) [DecidablePred P] [∀ x, Decidable (¬ P x)] :
    mass (X.filter P) + mass (X.filter fun i => ¬ P i) = mass X := by
  unfold mass
  exact_mod_cast card_filter_add_card_filter_not P
lemma mass_split [DecidableEq β] {X : Finset α} {Y Z : Finset β} {f : α → β}
    (h : ∀ n ∈ X, f n ∈ Y ∨ f n ∈ Z) (hi : Set.InjOn f ↑X) :
    mass X ≤ mass Y + mass Z :=
  (mass_inj (Y := Y ∪ Z) (fun n hn => mem_union.mpr (h n hn)) hi).trans (mass_union_le _ _)
lemma mass_biUnion_le [DecidableEq α] {X : Finset α} {s : Finset β} {f : β → Finset α}
    (h : ∀ x ∈ X, ∃ i ∈ s, x ∈ f i) :
    mass X ≤ ∑ i ∈ s, mass (f i) := by
  have sub : X ⊆ s.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  refine (mass_mono sub).trans ?_
  simp only [mass, ← Nat.cast_sum, Nat.cast_le]
  exact card_biUnion_le
lemma mass_cover [DecidableEq α] {X : Finset α} {s : Finset β} {f : β → Finset α} {g : β → ℝ}
    (h : ∀ x ∈ X, ∃ i ∈ s, x ∈ f i)
    (hbound : ∀ i ∈ s, mass (f i) ≤ g i) :
    mass X ≤ ∑ i ∈ s, g i :=
  (mass_biUnion_le h).trans (sum_le_sum hbound)
lemma mass_cover_const [DecidableEq α] {X : Finset α} {s : Finset β} {f : β → Finset α} {C : ℝ}
    (h : ∀ x ∈ X, ∃ i ∈ s, x ∈ f i)
    (hbound : ∀ i ∈ s, mass (f i) ≤ C) :
    mass X ≤ mass s * C := by
  simpa [mass] using mass_cover (g:=fun _ => C) h hbound

def seg (a L : ℕ) := Ico a (a+L)
def prog (a L d v : ℕ) := (seg a L).filter fun n => n ≡ v [MOD d]
@[simp] lemma mem_seg {a L n : ℕ} : n ∈ seg a L ↔ a ≤ n ∧ n < a+L := mem_Ico
@[simp] lemma mem_prog {a L d v n : ℕ} :
    n ∈ prog a L d v ↔ n ∈ seg a L ∧ n ≡ v [MOD d] := mem_filter
@[simp] lemma mass_seg (a L : ℕ) : mass (seg a L) = L := by simp [seg,mass]
@[simp] lemma prog_one (a L v : ℕ) : prog a L 1 v = seg a L := by
  ext n
  simp [Nat.ModEq, Nat.mod_one]
@[simp] lemma mass_Icc_one (n : ℕ) : mass (Icc 1 n) = n := by simp [mass]

lemma prog_est (a L v : ℕ) {d : ℕ} (hd : 0 < d) :
    |mass (prog a L d v) - (L:ℝ)/d| ≤ 1 := by
  have h : |((prog a L d v).card : ℚ) - (L:ℚ)/d| ≤ 1 := by
    have e : ((prog a L d v).card : ℤ) =
        max (⌈(((a+L:ℕ):ℚ) - v) / d⌉ - ⌈((a:ℚ) - v) / d⌉) 0 :=
      Nat.Ico_filter_modEq_card _ _ hd v
    rw [← Int.cast_natCast (R:=ℚ), e, Int.cast_max, Int.cast_sub, Int.cast_zero]
    have eq : (((a+L:ℕ):ℚ) - v)/d = ((a:ℚ)-v)/d + (L:ℚ)/d := by push_cast; ring
    rw [eq]
    generalize (((a:ℚ)-v)/d) = t
    have hpos : 0 ≤ (L:ℚ)/d := by positivity
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    constructor
    · exact le_max_of_le_left (by linarith [Int.ceil_lt_add_one t,Int.le_ceil (t+(L:ℚ)/d)])
    · exact max_le (by linarith [Int.ceil_lt_add_one (t+(L:ℚ)/d),Int.le_ceil t]) (by positivity)
  unfold mass
  simpa using (Rat.cast_le (K:=ℝ)).mpr h

lemma prog_lo (a L v : ℕ) {d : ℕ} (hd : 0 < d) :
    (L:ℝ)/d - 1 ≤ mass (prog a L d v) := by linarith [(abs_le.mp (prog_est a L v hd)).1]
lemma prog_hi (a L v : ℕ) {d : ℕ} (hd : 0 < d) :
    mass (prog a L d v) ≤ (L:ℝ)/d + 1 := by linarith [(abs_le.mp (prog_est a L v hd)).2]

lemma crt_iff {d p v b n : ℕ} (hc : d.Coprime p) :
    n ≡ Nat.chineseRemainder hc v b [MOD d*p] ↔
      n ≡ v [MOD d] ∧ n ≡ b [MOD p] := by
  constructor
  · intro h
    exact ⟨(h.of_mul_right _).trans (Nat.chineseRemainder hc v b).prop.1,
           (h.of_mul_left _).trans (Nat.chineseRemainder hc v b).prop.2⟩
  · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2
end
end LagThree

/-! ## 4. A truncated sieve for arbitrary residue classes -/

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def PrimeSet (F : Finset ℕ) := ∀ p ∈ F, Nat.Prime p
def independent (d : ℕ) (F : Finset ℕ) := ∀ p ∈ F, Nat.Coprime d p
def pass (b : ℕ → ℕ) (F : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ F, ¬ n ≡ b p [MOD p]
def sift (a L d v : ℕ) (b : ℕ → ℕ) (F : Finset ℕ) :=
  (prog a L d v).filter (pass b F)
def density (F : Finset ℕ) : ℝ := ∏ p ∈ F, (1 - 1 / (p:ℝ))

lemma density_bounds {F : Finset ℕ} (hp : PrimeSet F) :
    0 ≤ density F ∧ density F ≤ 1 := by
  have h : ∀ p ∈ F, 0 ≤ 1 - 1 / (p:ℝ) := by
    intro p h
    have ha : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_lt.le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) ha |>.trans (by norm_num))
  exact ⟨prod_nonneg h, prod_le_one h fun _ _ => sub_le_self _ (by positivity)⟩

lemma sift_insert (a L d v p : ℕ) (b : ℕ → ℕ) (F : Finset ℕ) (hc : d.Coprime p) :
    mass (sift a L d v b (insert p F)) =
      mass (sift a L d v b F) -
      mass (sift a L (d*p) (Nat.chineseRemainder hc v (b p)) b F) := by
  let U := sift a L d v b F
  have e1 : sift a L d v b (insert p F) = U.filter fun n => ¬ n ≡ b p [MOD p] := by
    ext n
    simp only [U,sift,mem_filter, pass, forall_mem_insert]
    tauto
  have e2 : sift a L (d*p) (Nat.chineseRemainder hc v (b p)) b F =
      U.filter fun n => n ≡ b p [MOD p] := by
    ext n
    simp only [U,sift,mem_filter,mem_prog,crt_iff hc]
    tauto
  rw [e1,e2,eq_sub_iff_add_eq,add_comm]
  exact mass_filter_add _ _

lemma binom_step (m k : ℕ) :
    ((m:ℝ)+1)^(k+1) + ((m:ℝ)+1)^k ≤ ((m:ℝ)+1+1)^(k+1) := by
  have h := pow_add_mul_le_add_pow (a:=(m:ℝ)+1) (b:=1) (by positivity) (by positivity) (k+1)
  simp only [Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one] at h
  linarith [show 0 ≤ (k:ℝ)*((m:ℝ)+1)^k by positivity]

lemma fac_step (k : ℕ) {r t w : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    r * (w^(k+1)/(k+1).factorial) + (r*t)*(w^k/k.factorial) ≤
      r * ((w+t)^(k+1)/(k+1).factorial) := by
  have h := pow_add_mul_le_add_pow hw (show 0 ≤ 2*w+t by positivity) (k+1)
  simp only [Nat.add_sub_cancel] at h
  calc
    _ = r * ((w^(k+1) + ((k+1:ℕ):ℝ) * w^k * t)/(k+1).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h0 : 0 < (k.factorial:ℝ) := by positivity
      have h1 : 0 < ((k+1:ℕ):ℝ) := by positivity
      field_simp
    _ ≤ _ := by gcongr

/-! The truncation estimate follows by induction directly on the sieve. At depth
zero the trivial count suffices. The excluded residue has one fewer free level.
Thus no hypothesis on the size of the product of all sieving primes is needed. -/
lemma sift_est (a L : ℕ) (b : ℕ → ℕ) {F : Finset ℕ} (hF : PrimeSet F)
    (d v k : ℕ) (hd : 0 < d) (hc : independent d F) :
    |mass (sift a L d v b F) - (L:ℝ)/d * density F| ≤
      (mass F+1)^k + (L:ℝ)/d*(weight F^k/k.factorial) := by
  induction F using Finset.induction_on generalizing d v k with
  | empty =>
    have es : sift a L d v b ∅ = prog a L d v := by ext; simp [sift,pass]
    rw [es]
    simpa [sift,pass,density,weight] using
      (prog_est a L v hd).trans (show (1:ℝ) ≤ 1 + (L:ℝ)/d*(0^k/k.factorial) by
        exact le_add_of_nonneg_right (by positivity))
  | @insert p F hn ih =>
    have hp := hF p (mem_insert_self p F)
    have hF' : PrimeSet F := fun q hq => hF q (mem_insert_of_mem hq)
    have hdp := hc p (mem_insert_self p F)
    have hc' : independent d F := fun q hq => hc q (mem_insert_of_mem hq)
    cases k with
    | zero =>
      have hmod := (mass_mono (filter_subset (pass b (insert p F)) (prog a L d v))).trans
        (prog_hi a L v hd)
      have hpos := mass_nn (sift a L d v b (insert p F))
      have hl := density_bounds hF
      have hh : 0 ≤ (L:ℝ)/d := by positivity
      rw [pow_zero,pow_zero,Nat.factorial_zero,Nat.cast_one, div_one,mul_one,abs_le]
      change mass (sift _ _ _ _ _ _) ≤ _ at hmod
      constructor
      · linarith [mul_le_mul_of_nonneg_left hl.2 hh]
      · linarith [mul_nonneg hh hl.1]
    | succ k =>
      have hcp : independent (d*p) F := by
        intro q hq
        exact Nat.coprime_mul_iff_left.mpr
          ⟨hc' q hq, (Nat.coprime_primes hp (hF' q hq)).mpr (fun e => hn (e ▸ hq))⟩
      have h1 := ih hF' d v (k+1) hd hc'
      have h2 := ih hF' (d*p) (Nat.chineseRemainder hdp v (b p)) k (Nat.mul_pos hd hp.pos) hcp
      have he : density (insert p F) = (1-1/(p:ℝ))*density F := prod_insert hn
      have hw : weight (insert p F) = weight F + 1/(p:ℝ) := by
        unfold weight
        rw [sum_insert hn,add_comm]
      have hm : mass (insert p F) = mass F+1 := by simp [mass,hn]
      have heq : (L:ℝ)/((d*p:ℕ):ℝ) = (L:ℝ)/d * (1/(p:ℝ)) := by push_cast; ring
      rw [heq] at h2
      rw [sift_insert a L d v p b F hdp, he, hw, hm]
      have hb := binom_step F.card k
      have hf := fac_step k (show 0 ≤ (L:ℝ)/d by positivity)
        (show 0 ≤ 1/(p:ℝ) by positivity) (weight_nn F)
      rw [abs_le] at h1 h2 ⊢
      change (mass F+1)^(k+1) + _ ≤ _ at hb
      change _ ≤ (mass F+1+1)^(k+1) at hb
      change (mass F+1)^(k+1) + (mass F+1)^k ≤ _ at hb
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hb,hf]
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

lemma weight_cap {S : Finset ℕ} {A : ℕ} (ha : 0 < A) (hs : ∀ p ∈ S, A ≤ p) :
    weight S ≤ mass S / A := by
  have hp : (0:ℝ) < A := by positivity
  calc
    _ ≤ ∑ _p ∈ S, 1 / (A:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le hp (by exact_mod_cast hs p h)
    _ = _ := by simp [mass, div_eq_mul_inv]

lemma weight_union_le (S T : Finset ℕ) : weight (S ∪ T) ≤ weight S + weight T := by
  unfold weight
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (by positivity)

lemma weight_cover {F S T : Finset ℕ} (h : ∀ p ∈ F, p ∈ S ∨ p ∈ T) :
    weight F ≤ weight S + weight T :=
  (weight_mono (fun p hp => mem_union.mpr (h p hp))).trans (weight_union_le _ _)

lemma weight_slab (j u : ℕ) (hj : 1 ≤ j) :
    weight ((Ioc (2^j) (2^(j+u))).filter Nat.Prime) ≤ 2 * (u:ℝ) / j := by
  induction u with
  | zero => simp [weight]
  | succ u ih =>
    let P := (Ioc (2^(j+u)) (2^(j+u+1))).filter Nat.Prime
    have hh : j * P.card ≤ 2^(j+u+1) :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right j u)).trans (dyadic_primes_bound (j+u))
    have hc : (j:ℝ) * mass P ≤ 2^(j+u+1) := by unfold mass; exact_mod_cast hh
    have hp : weight P ≤ 2 / (j:ℝ) := by
      apply (weight_cap (A:=2^(j+u)) (by positivity)
        (fun p h => (mem_Ioc.mp (mem_filter.mp h).1).1.le)).trans
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [pow_succ] at hc
      linarith only [hc]
    refine (weight_cover (S:=(Ioc (2^j) (2^(j+u))).filter Nat.Prime) (T:=P) ?_).trans ?_
    · intro p h
      simp only [P,mem_filter,mem_Ioc,← add_assoc] at h ⊢
      rcases le_or_gt p (2^(j+u)) with ho|ho
      · exact Or.inl ⟨⟨h.1.1,ho⟩,h.2⟩
      · exact Or.inr ⟨⟨ho,h.1.2⟩,h.2⟩
    · push_cast
      apply (add_le_add ih hp).trans
      exact le_of_eq (by ring)

lemma pf_primes (B : ℕ) : PrimeSet B.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1

lemma pf_card {B e : ℕ} (hB : 0 < B) (he : B ≤ 2^e) :
    B.primeFactors.card ≤ e := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^B.primeFactors.card = ∏ _p ∈ B.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ B.primeFactors, p := prod_le_prod' fun p h => (pf_primes B p h).two_le
    _ ≤ B := Nat.le_of_dvd hB (Nat.prod_primeFactors_dvd B)
    _ ≤ _ := he

/-- We will make estimates simultaneously over every fixed finite list
of multiples of a common prefix length. The extra room between the
powers 63 and 65 lets us use the same parameters throughout the list. -/
structure Scale (z N : ℕ) : Prop where
  large : 1024 ≤ z
  lower : 2^(z^63) ≤ N
  upper : N ≤ 2^(z^65)
  harmonic : ∀ B : ℕ, 0 < B → B ≤ N^8 → (weight B.primeFactors)^2 * 4 ≤ z ∧
    Real.exp (2 * weight B.primeFactors) ≤ z / (4:ℝ)

lemma small_harmonic {l : ℕ} {F : Finset ℕ}
    (hl : 16 * (weight ((Icc 1 (2^4096)).filter Nat.Prime) + 1) ≤ (l:ℝ))
    (hp : PrimeSet F) (hc : F.card ≤ (2^l)^80) : weight F ≤ (l:ℝ)/8 := by
  let T := F.filter fun p => 2^(4096 + 80*l) < p
  have hm : mass T ≤ (2:ℝ)^(4096 + 80*l) := by
    suffices T.card ≤ 2^(4096 + 80*l) by unfold mass; exact_mod_cast this
    calc
      _ ≤ F.card := card_filter_le _ _
      _ ≤ (2^l)^80 := hc
      _ ≤ _ := by
        rw [← pow_mul, mul_comm l]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : weight T ≤ 1 := by
    apply (weight_cap (A:=2^(4096+80*l)) (by positivity)
      (fun p h => (mem_filter.mp h).2.le)).trans
    push_cast
    simpa using (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(4096 + 80*l))).mpr
      (show mass T ≤ 1 * 2^(4096 + 80*l) by rwa [one_mul])
  let P := (Icc 1 (2^4096)).filter Nat.Prime
  let Q := (Ioc (2^4096) (2^(4096+80*l))).filter Nat.Prime
  have hq : weight Q ≤ 2 * ((80*l:ℕ):ℝ)/4096 := by
    simpa only [Nat.cast_ofNat] using weight_slab 4096 (80*l) (by decide)
  have hs : weight F ≤ weight (P ∪ Q) + weight T := by
    apply weight_cover
    intro p h
    by_cases h1 : p ≤ 2^4096
    · exact Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(hp p h).pos,h1⟩,hp p h⟩)))
    rcases le_or_gt p (2^(4096+80*l)) with h2|h2
    · exact Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨lt_of_not_ge h1,h2⟩,hp p h⟩)))
    · exact Or.inr (mem_filter.mpr ⟨h,h2⟩)
  change 16 * (weight P + 1) ≤ (l:ℝ) at hl
  push_cast at hq
  linarith only [hs,weight_union_le P Q,ht,hq,hl,Nat.cast_nonneg (α:=ℝ) l]

lemma sq_le_two_pow {l : ℕ} (hl : 4 ≤ l) : l^2 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ _ l]
    nlinarith

lemma exp_quarter {l : ℕ} (hl : 4 ≤ l) : Real.exp (l * (1/4:ℝ)) * 4 ≤ 2^l := by
  have ht : Real.exp (1/4) ≤ 4/3 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [Real.exp_nat_mul]
  induction l, hl using Nat.le_induction with
  | base =>
    have he := pow_le_pow_left₀ (Real.exp_pos _).le ht 4
    norm_num at he ⊢
    linarith
  | succ l hl ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,mul_le_mul_of_nonneg_left (ht.trans (show (4:ℝ)/3 ≤ 2 by norm_num))
      (show (0:ℝ) ≤ Real.exp (1/4)^l by positivity)]

lemma scale_of_power {l N : ℕ} (hl : 16 ≤ l)
    (hl' : 16 * (weight ((Icc 1 (2^4096)).filter Nat.Prime) + 1) ≤ (l:ℝ))
    (hn : 2^((2^l)^63) ≤ N) (hn' : N ≤ 2^((2^l)^65)) : Scale (2^l) N := by
  have hz : 1024 ≤ 2^l := (show 1024 ≤ 2^10 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hz,hn,hn',?_⟩
  intro B hb hB
  have hc : B.primeFactors.card ≤ (2^l)^80 := by
    apply pf_card hb
    apply hB.trans
    calc
      N^8 ≤ (2^((2^l)^65))^8 := Nat.pow_le_pow_left hn' 8
      _ ≤ 2^((2^l)^80) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        rw [show (80:ℕ)=65+15 by rfl,pow_add]
        exact Nat.mul_le_mul_left _ ((show 8 ≤ 2^l by omega).trans
          (Nat.le_self_pow (by decide) _))
  have hw := small_harmonic hl' (pf_primes B) hc
  constructor
  · have hh : (l:ℝ)^2 ≤ 2^l := by exact_mod_cast sq_le_two_pow (show 4 ≤ l by omega)
    push_cast
    nlinarith only [hh,pow_le_pow_left₀ (weight_nn _) hw 2,sq_nonneg (l:ℝ)]
  · push_cast
    rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (show 2 * weight B.primeFactors ≤ l * (1/4:ℝ) by linarith)) (by norm_num)).trans
        (exp_quarter (by omega))

lemma common_scale (A B : ℕ) : ∃ N z : ℕ, B ≤ z ∧ B ≤ N ∧ ∀ j : ℕ, 1 ≤ j → j ≤ A → Scale z (j*N) := by
  obtain ⟨l₀,h₀⟩ := exists_nat_ge (16 * (weight ((Icc 1 (2^4096)).filter Nat.Prime) + 1))
  let l := l₀ + A + B + 16
  let z := 2^l
  let N := 2^(z^63)
  have hz : l < z := Nat.lt_two_pow_self
  have hn : z ≤ N := (Nat.le_self_pow (show (63:ℕ) ≠ 0 by decide) _).trans Nat.lt_two_pow_self.le
  refine ⟨N,z,by dsimp [l] at hz; omega,by dsimp [l] at hz; omega,?_⟩
  intro j hj hj'
  have hl : 16 ≤ l := by dsimp [l]; omega
  refine scale_of_power hl (h₀.trans (Nat.cast_le.mpr (by dsimp [l]; omega)))
    (Nat.le_mul_of_pos_left N hj) ?_
  have hjN : j ≤ N := by dsimp [l] at hz; omega
  calc
    j*N ≤ N * N := Nat.mul_le_mul_right _ hjN
    _ = 2^(z^63+z^63) := (pow_add 2 _ _).symm
    _ ≤ 2^(z^65) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [← mul_two,show (65:ℕ)=63+2 by rfl,pow_add]
      exact Nat.mul_le_mul_left _ ((show 2 ≤ z by omega).trans (Nat.le_self_pow (by decide) _))
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def cost (b : ℕ) := Real.exp (2 * weight b.primeFactors)

lemma cost_pos (b : ℕ) : 0 < cost b := Real.exp_pos _

lemma cost_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : cost (a*b) ≤ cost a * cost b := by
  have hw : weight (a*b).primeFactors ≤ weight a.primeFactors + weight b.primeFactors := by
    apply weight_cover
    intro p h
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp h
    rcases hp.dvd_mul.mp hp' with h|h
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp,h,ha.ne'⟩)
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp,h,hb.ne'⟩)
  unfold cost
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hw]

lemma density_floor {F : Finset ℕ} (hF : PrimeSet F) :
    1 / Real.exp (2 * weight F) ≤ density F := by
  rw [one_div,← Real.exp_neg,weight,mul_sum,← sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hF p hp).two_le
  set x := 1 / (p:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x))
    (show 0 ≤ 1-x by linarith),mul_le_mul_of_nonneg_left hx' hx]

def siftWidth (z : ℕ) : ℕ := 2^(z^4)

lemma Scale.z_le {z N : ℕ} (h : Scale z N) : z ≤ N :=
  (Nat.le_self_pow (show (63:ℕ) ≠ 0 by decide) z).trans (Nat.lt_two_pow_self.le.trans h.lower)

lemma Scale.width_le {z N : ℕ} (h : Scale z N) : siftWidth z ≤ N :=
  (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by have := h.large; omega)
    (show 4 ≤ 63 by decide))).trans h.lower

lemma Scale.pos {z N : ℕ} (h : Scale z N) : 0 < z := by have := h.large; omega

lemma Scale.npos {z N : ℕ} (h : Scale z N) : 0 < N := h.pos.trans_le h.z_le

lemma Scale.square_small {z N : ℕ} (h : Scale z N) : (siftWidth z)^2 * z^20 < N := by
  have hz := h.large
  have hz' : z ≤ 2^z := Nat.lt_two_pow_self.le
  have h4 : z ≤ z^4 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (2^(z^4))^2 * (2^z)^20 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz' 20)
    _ = 2^(z^4*2+z*20) := by rw [← pow_mul,← pow_mul,← pow_add]
    _ < 2^(z^63) := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      have hh : z^4*23 ≤ z^63 := by
        rw [show (63:ℕ)=4+59 by rfl,pow_add]
        exact Nat.mul_le_mul_left _ ((show 23 ≤ z by omega).trans (Nat.le_self_pow (by decide) _))
      omega
    _ ≤ N := h.lower

lemma Scale.truncation {z N B : ℕ} (h : Scale z N) (hb : 0 < B) (hB : B ≤ N^8) :
    (mass B.primeFactors + 1)^(z+z) * z ≤ (siftWidth z:ℝ) := by
  have hz := h.large
  have hc : B.primeFactors.card ≤ z^65 * 8 := by
    apply pf_card hb
    rw [pow_mul]
    exact hB.trans (Nat.pow_le_pow_left h.upper 8)
  have hum : B.primeFactors.card + 1 ≤ (2^z)^66 := by
    apply le_trans (b:=z^66) _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 66)
    rw [pow_succ]
    have h1 : 0 < z^65 := pow_pos h.pos _
    nlinarith only [hc,h1,Nat.mul_le_mul_left (z^65) hz]
  have core : (B.primeFactors.card+1)^(z+z) * z ≤ 2^(z^4) := by
    calc
      _ ≤ ((2^z)^66)^(z+z) * 2^z := Nat.mul_le_mul (Nat.pow_le_pow_left hum _) Nat.lt_two_pow_self.le
      _ = 2^(z*66*(z+z)+z) := by rw [← pow_mul,← pow_mul,← pow_add, mul_assoc]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h2 : z ≤ z^2 := Nat.le_self_pow (by decide) _
        have hh : z^2*133 ≤ z^4 := by
          rw [show (4:ℕ)=2+2 by rfl,pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h2,hh]
  unfold mass siftWidth
  exact_mod_cast core

lemma Scale.factorial {z N B : ℕ} (h : Scale z N) (hb : 0 < B) (hB : B ≤ N^8) :
    weight B.primeFactors^(z+z) / ((z+z).factorial:ℝ) ≤ 1 / z := by
  have hz := h.pos
  have hn : (z:ℝ) ≤ 4^z := by exact_mod_cast
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) z))
  have hi : (z:ℝ)^z ≤ ((z+z).factorial:ℝ) := by
    suffices z^z ≤ (z+z).factorial by exact_mod_cast this
    exact (Nat.pow_le_pow_left (Nat.le_succ z) z).trans
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos z)).trans Nat.factorial_mul_pow_le_factorial)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ weight B.primeFactors^(z+z) * 4^z :=
      mul_le_mul_of_nonneg_left hn (pow_nonneg (weight_nn _) _)
    _ = (weight B.primeFactors^2 * 4)^z := by rw [mul_pow,← pow_mul,two_mul]
    _ ≤ (z:ℝ)^z := pow_le_pow_left₀ (by positivity) (h.harmonic B hb hB).1 _
    _ ≤ _ := hi

def candidates (X r B : ℕ) := sift 1 X r 0 (fun _ => 0) B.primeFactors

lemma mem_candidates {X r B m : ℕ} (hb : 0 < B) (hm : m ∈ candidates X r B) :
    1 ≤ m ∧ m ≤ X ∧ r ∣ m ∧ Nat.Coprime m B := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  obtain ⟨h3,h4⟩ := mem_prog.mp h1
  rw [mem_seg] at h3
  refine ⟨by omega,by omega,Nat.modEq_zero_iff_dvd.mp h4,Nat.coprime_of_dvd ?_⟩
  intro p hp hd hd'
  exact h2 p (Nat.mem_primeFactors.mpr ⟨hp,hd',hb.ne'⟩) (Nat.modEq_zero_iff_dvd.mpr hd)

lemma Scale.sieve {z N B X r : ℕ} (h : Scale z N) (hb : 0 < B) (hB : B ≤ N^8)
    (hr : 0 < r) (hc : Nat.Coprime r B) (hX : siftWidth z * r ≤ X) :
    (X:ℝ) / r / (2 * cost B) ≤ mass (candidates X r B) := by
  have hi : independent r B.primeFactors := fun p hp =>
    hc.of_dvd_right (Nat.mem_primeFactors.mp hp).2.1
  have he := (abs_le.mp (sift_est 1 X (fun _ => 0) (pf_primes B) r 0 (z+z) hr hi)).1
  have hz := h.pos
  have he1 : (mass B.primeFactors + 1)^(z+z) ≤ (X:ℝ) / r / z := by
    rw [le_div_iff₀ (by positivity)]
    apply (h.truncation hb hB).trans
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hX
  have he2 := mul_le_mul_of_nonneg_left (h.factorial hb hB) (show 0 ≤ (X:ℝ)/r by positivity)
  have hl : (X:ℝ)/r / (2 * cost B) ≤ (X:ℝ)/r * density B.primeFactors / 2 := by
    have hf : 1 / cost B ≤ density B.primeFactors := density_floor (pf_primes B)
    have hle := mul_le_mul_of_nonneg_left hf (show 0 ≤ (X:ℝ)/r by positivity)
    rw [mul_one_div] at hle
    rw [mul_comm 2,← div_div _ (cost B) 2]; linarith only [hle]
  have h4 : 4 / (z:ℝ) ≤ density B.primeFactors := by
    refine le_trans ?_ (density_floor (pf_primes B))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(h.harmonic B hb hB).2]
  have hx := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (X:ℝ)/r by positivity)
  unfold candidates
  apply hl.trans
  rw [div_eq_mul_one_div ((X:ℝ)/r) z] at he1
  rw [show 4 / (z:ℝ) = 4*(1/z) by ring] at hx
  linarith only [he,he1,he2,hx]
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def mult (V : Finset ℕ) (r : ℕ) := V.filter fun m => r ∣ m
@[simp] lemma mem_mult {V : Finset ℕ} {m r : ℕ} : m ∈ mult V r ↔ m ∈ V ∧ r ∣ m := mem_filter

lemma mass_mult (X r : ℕ) : mass (mult (Icc 1 X) r) = (↑(X/r:ℕ):ℝ) := by
  have he : mult (Icc 1 X) r = (range X.succ).filter fun m => m ≠ 0 ∧ r ∣ m := by
    ext m
    simp only [mem_mult,mem_Icc,mem_filter,mem_range]
    omega
  rw [he,mass,Nat.card_multiples']

lemma mult_hi (X r : ℕ) : mass (mult (Icc 1 X) r) ≤ (X:ℝ)/r := by
  rw [mass_mult]
  by_cases hr : r = 0
  · simp [hr]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self X r

lemma mult_lo (X : ℕ) {r : ℕ} (hr : 0 < r) : (X:ℝ)/r - 1 ≤ mass (mult (Icc 1 X) r) := by
  rw [mass_mult,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have h : X ≤ (X/r+1)*r := by
    have := Nat.mod_add_div X r
    have := Nat.mod_lt X hr
    rw [add_mul,one_mul,mul_comm (X/r)]
    omega
  exact_mod_cast h

def score (F : Finset ℕ) (m : ℕ) : ℝ := ∑ p ∈ F, if p ∣ m then 1 else 0

lemma sum_score (V F : Finset ℕ) :
    ∑ m ∈ V, score F m = ∑ p ∈ F, mass (mult V p) := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [mass,mult]

lemma sum_score_hi (X : ℕ) (F : Finset ℕ) :
    ∑ m ∈ Icc 1 X, score F m ≤ (X:ℝ)*weight F := by
  rw [sum_score,weight,mul_sum]
  exact sum_le_sum fun p _ => by simpa [div_eq_mul_inv] using mult_hi X p

lemma sum_score_lo (X : ℕ) {F : Finset ℕ} (hp : PrimeSet F) :
    (X:ℝ)*weight F - mass F ≤ ∑ m ∈ Icc 1 X, score F m := by
  rw [sum_score,weight,mul_sum]
  have : mass F = ∑ _p ∈ F, (1:ℝ) := by simp [mass]
  rw [this,← sum_sub_distrib]
  exact sum_le_sum fun p h => by simpa [div_eq_mul_inv] using mult_lo X (hp p h).pos

lemma score_mul (X : ℕ) {F : Finset ℕ} (hp : PrimeSet F) (p : ℕ) (h : p ∈ F) :
    ∑ m ∈ mult (Icc 1 X) p, score F m ≤ (X:ℝ)/p * (1 + weight F) := by
  let M := mult (Icc 1 X) p
  rw [sum_score]
  have hb : mass (mult M p) ≤ (X:ℝ)/p :=
    (mass_mono (show mult M p ⊆ M from filter_subset _ _)).trans (mult_hi _ _)
  rw [← add_sum_erase F (fun q => mass (mult M q)) h]
  calc
    _ ≤ (X:ℝ)/p + (X:ℝ)/p * weight (F.erase p) := by
      apply add_le_add hb
      rw [weight,mul_sum]
      apply sum_le_sum
      intro q hq
      obtain ⟨hn,hq⟩ := mem_erase.mp hq
      have hc := (Nat.coprime_primes (hp p h) (hp q hq)).mpr (Ne.symm hn)
      have hs : mult M q ⊆ mult (Icc 1 X) (p*q) := by
        intro m hm
        obtain ⟨hm1,hq⟩ := mem_mult.mp hm
        obtain ⟨hm,hp⟩ := mem_mult.mp hm1
        exact mem_mult.mpr ⟨hm,hc.mul_dvd_of_dvd_of_dvd hp hq⟩
      apply ((mass_mono hs).trans (mult_hi _ _)).trans
      push_cast
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (weight_mono (erase_subset _ _)) (by positivity))

lemma square_score (X : ℕ) {F : Finset ℕ} (hp : PrimeSet F) :
    ∑ m ∈ Icc 1 X, score F m ^ 2 ≤ (X:ℝ) * weight F * (1 + weight F) := by
  calc
    _ = ∑ p ∈ F, ∑ m ∈ mult (Icc 1 X) p, score F m := by
      simp only [mult,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      rw [sq]
      conv_lhs => lhs; unfold score
      rw [sum_mul]
      simp
    _ ≤ ∑ p ∈ F, (X:ℝ)/p * (1 + weight F) := sum_le_sum (score_mul X hp)
    _ = _ := by
      rw [← sum_mul]
      congr 1
      rw [weight,mul_sum]
      simp only [mul_one_div]

lemma variance (X : ℕ) {F : Finset ℕ} (hp : PrimeSet F) (hf : mass F ≤ X) :
    ∑ m ∈ Icc 1 X, (score F m - weight F)^2 ≤ 3 * (X:ℝ) * weight F := by
  have hs : ∑ m ∈ Icc 1 X, (score F m - weight F)^2 =
      (∑ m ∈ Icc 1 X, score F m ^ 2) - 2 * weight F * (∑ m ∈ Icc 1 X, score F m)
        + (X:ℝ) * weight F^2 := by
    rw [mul_sum,← sum_sub_distrib]
    have he : (X:ℝ) * weight F^2 = ∑ _m ∈ Icc 1 X, weight F^2 := by simp
    rw [he,← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    ring
  rw [hs]
  have h := (sub_le_sub_left hf ((X:ℝ)*weight F)).trans (sum_score_lo X hp)
  nlinarith only [square_score X hp,mul_le_mul_of_nonneg_left h (weight_nn F)]

lemma local_CS {X : ℕ} {V : Finset ℕ} (hV : V ⊆ Icc 1 X) (f : ℕ → ℝ) :
    (∑ m ∈ V, f m)^2 ≤ mass V * ∑ m ∈ Icc 1 X, f m ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hV
    fun _ _ _ => sq_nonneg _) (mass_nn _))

/-- A short list can contain a positive fraction of the multiples
of each prime in F only when F has small reciprocal sum. -/
lemma loaded {N T : ℕ} {V F : Finset ℕ} {d : ℝ}
    (hn : 0 < N) (hd : 0 < d) (ht : 2*d^2 ≤ T)
    (hp : PrimeSet F) (hV : V ⊆ Icc 1 (T*N)) (hv : mass V ≤ N)
    (hF : ∀ p ∈ F, ((T*N:ℕ):ℝ) / p / d ≤ mass (mult V p)) :
    weight F ≤ 2*d^2/T := by
  have hn' : (0:ℝ) < N := by positivity
  have ht' : (0:ℝ) < T := lt_of_lt_of_le (by positivity) ht
  have h0 := weight_nn F
  have hs : ((T*N:ℕ):ℝ) * weight F / d ≤ ∑ m ∈ V, score F m := by
    rw [sum_score,weight,mul_sum,sum_div]
    apply sum_le_sum
    intro p h
    rw [mul_one_div]
    exact hF p h
  have hh := ((pow_le_pow_left₀ (by positivity) hs 2).trans
    (local_CS hV (score F))).trans (mul_le_mul hv (square_score (T*N) hp)
      (by positivity) hn'.le)
  push_cast at hh
  rcases h0.eq_or_lt with he|hw
  · rw [← he]; positivity
  rw [div_pow,div_le_iff₀ (by positivity)] at hh
  have hh' : (T:ℝ)*weight F ≤ (1+weight F)*d^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ)*N^2*weight F by positivity)
    linarith only [hh]
  rw [le_div_iff₀ ht']
  nlinarith only [hh',mul_le_mul_of_nonneg_right ht hw.le]
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def eta := 64 * Real.exp 64
def moment := Real.exp (eta * ∑' n : ℕ, 1 / (n:ℝ)^2)
lemma eta_pos : 0 < eta := by unfold eta; positivity
lemma moment_pos : 0 < moment := Real.exp_pos _

lemma cost_power (b : ℕ) :
    cost b ^ 32 ≤ ∏ p ∈ b.primeFactors, (1 + eta / (p:ℝ)) := by
  unfold cost
  rw [← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [weight,mul_sum,mul_sum,Real.exp_sum]
  refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
  intro p hp
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (pf_primes b p hp).pos
  have ht : 0 < (p:ℝ) := by linarith
  set x := 32 * (2 * (1 / (p:ℝ)))
  have hx : 0 ≤ x := by unfold x; positivity
  have h64 : x ≤ 64 := by
    unfold x
    linarith only [one_div_le_one_div_of_le (by norm_num) h1]
  have ht1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ht1
  have ht2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h64) hx
  have he : eta / (p:ℝ) = x * Real.exp 64 := by unfold eta x; ring
  rw [he]
  linarith only [ht1,ht2]

lemma moment_product (F : Finset ℕ) :
    ∏ p ∈ F, (1 + eta / (p:ℝ)^2) ≤ moment := by
  have he := eta_pos
  calc
    _ ≤ ∏ p ∈ F, Real.exp (eta / (p:ℝ)^2) :=
      prod_le_prod (fun _ _ => by positivity)
        (fun p _ => by linarith only [Real.add_one_le_exp (eta / (p:ℝ)^2)])
    _ ≤ _ := by
      rw [← Real.exp_sum,moment,Real.exp_le_exp]
      have hh := (Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)
      have h : ∑ p ∈ F, 1/(p:ℝ)^2 ≤ ∑' p : ℕ, 1/(p:ℝ)^2 :=
        Summable.sum_le_tsum F (fun _ _ => by positivity) hh
      simpa only [mul_sum,mul_one_div] using mul_le_mul_of_nonneg_left h he.le

def primeBox (X : ℕ) := (Icc 1 X).filter Nat.Prime
lemma primeBox_prime (X : ℕ) : PrimeSet (primeBox X) := fun _ h => (mem_filter.mp h).2
lemma support_box {m X : ℕ} (h : m ∈ Icc 1 X) : m.primeFactors ⊆ primeBox X := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hc)
    hb).trans (mem_Icc.mp h).2⟩,ha⟩

lemma cost_moment (X : ℕ) :
    ∑ b ∈ Icc 1 X, cost b^32 ≤ (X:ℝ) * moment := by
  let F := primeBox X
  let D (S : Finset ℕ) := ∏ p ∈ S, p
  let f (S : Finset ℕ) := ∏ p ∈ S, eta / (p:ℝ)
  have he := eta_pos
  have hf (S : Finset ℕ) : 0 ≤ f S := by unfold f; positivity
  calc
    _ ≤ ∑ b ∈ Icc 1 X, ∑ S ∈ F.powerset, if D S ∣ b then f S else 0 := by
      apply sum_le_sum
      intro b hb
      apply (cost_power b).trans
      rw [prod_one_add,← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => hf S)
      intro S hS
      have hs := mem_powerset.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (support_box hb)),
        dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs) (Nat.prod_primeFactors_dvd b)⟩
    _ = ∑ S ∈ F.powerset, mass (mult (Icc 1 X) (D S)) * f S := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      rw [← sum_filter]
      simp [mult,mass]
    _ ≤ ∑ S ∈ F.powerset, (X:ℝ) * (∏ p ∈ S, eta / (p:ℝ)^2) := by
      apply sum_le_sum
      intro S _
      apply (mul_le_mul_of_nonneg_right (mult_hi X (D S)) (hf S)).trans
      unfold f D
      rw [Nat.cast_prod,div_eq_mul_inv,mul_assoc,← prod_inv_distrib,← prod_mul_distrib]
      apply le_of_eq
      congr 1
      apply prod_congr rfl
      intro p _
      simp [div_eq_mul_inv,pow_two,mul_left_comm]
    _ ≤ _ := by
      rw [← mul_sum,← prod_one_add]
      exact mul_le_mul_of_nonneg_left (moment_product F) (by positivity)

lemma heavy_cost {X t : ℕ} (ht : 0 < t) :
    mass ((Icc 1 X).filter fun b => (t:ℝ) < cost b) ≤ (X:ℝ) * moment / t^32 := by
  rw [le_div_iff₀ (by positivity)]
  let S := (Icc 1 X).filter fun b => (t:ℝ) < cost b
  calc
    _ = ∑ _b ∈ S, (t:ℝ)^32 := by simp [mass,S]
    _ ≤ ∑ b ∈ S, cost b^32 := sum_le_sum fun b h => pow_le_pow_left₀
      (by positivity) (mem_filter.mp h).2.le _
    _ ≤ ∑ b ∈ Icc 1 X, cost b^32 := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun b _ _ => pow_nonneg (cost_pos b).le _
    _ ≤ _ := cost_moment _
end
end LagThree

/-! ## Prefix invariants

The elementary facts through injectivity are adapted from
@perturbedmuffin's reduction oeis-a247225.R2.
-/

namespace LagThree
open OMA.S_oeis_a247225
open Finset
open scoped Classical
noncomputable section

lemma prefix_length (k : ℕ) : (terms k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

lemma read_stable {i j t : ℕ} (hij : i ≤ j) (ht : t < i + 4) :
    (terms j).reverse.getD t 0 = (terms i).reverse.getD t 0 := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases h : i ≤ j
    · rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by
        rw [List.length_reverse, prefix_length]; omega)]
      exact ih h
    · have : i = j + 1 := by omega
      subst i
      rfl

lemma read_a (k n : ℕ) (hn : 1 ≤ n) (hk : n ≤ k + 4) :
    (terms k).reverse.getD (n - 1) 0 = a n := by
  unfold a
  by_cases h : n ≤ k
  · exact read_stable h (by omega)
  · exact (read_stable (i := k) (j := n) (by omega) (by omega)).symm

lemma recent_eq (k j : ℕ) (hj : j < 3) :
    (terms k).getD j 0 = a (k + 4 - j) := by
  rw [← read_a k (k + 4 - j) (by omega) (by omega),
    List.getD_eq_getElem _ _ (by rw [prefix_length]; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, prefix_length]; omega),
    List.getElem_reverse]
  congr 1
  rw [prefix_length]
  omega

lemma next_eq (k : ℕ) : next (terms k) = a (k + 5) := by
  rw [← read_a (k + 1) (k + 5) (by omega) (by omega), terms,
    List.reverse_cons, List.getD_append_right _ _ _ _ (by
      rw [List.length_reverse, prefix_length]; omega), List.length_reverse, prefix_length]
  simp

lemma prefix_contains_value {m k : ℕ} (hm : m ∈ terms k) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
  have hj' : j < k + 4 := by simpa [prefix_length] using hj
  refine ⟨j + 1, by omega, ?_⟩
  rw [← read_a k (j + 1) (by omega) (by omega), Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hj]
  exact he

lemma legal_exists (l : List ℕ) (hl : 3 ≤ l.length)
    (h0 : 1 < l.getD 0 0) (h1 : 1 < l.getD 1 0) (h2 : 1 < l.getD 2 0)
    (hc : Nat.Coprime (l.getD 2 0) (l.getD 0 0 * l.getD 1 0)) :
    {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
      Nat.Coprime m (l.getD 0 0 * l.getD 1 0)}.Nonempty := by
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (l.sum + 1)
  have cop (j : ℕ) (hj : j < 3) (hjPos : 0 < l.getD j 0) :
      Nat.Coprime p (l.getD j 0) := by
    have hmem : l.getD j 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hpPrime.coprime_iff_not_dvd.2 fun h =>
      (not_le_of_gt (show l.sum < p by omega))
        ((Nat.le_of_dvd hjPos h).trans (List.le_sum_of_mem hmem))
  have hq : 0 < l.getD 2 0 := by omega
  have hmpos : 0 < p * l.getD 2 0 := Nat.mul_pos hpPrime.pos hq
  refine ⟨p * l.getD 2 0, hmpos, ?_, ?_, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    have := Nat.le_mul_of_pos_right p hq
    omega
  · have hd : l.getD 2 0 ∣ Nat.gcd (p * l.getD 2 0) (l.getD 2 0) :=
      Nat.dvd_gcd (dvd_mul_left _ _) (dvd_refl _)
    exact h2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) hd)
  · exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨cop 0 (by decide) (by omega), cop 1 (by decide) (by omega)⟩, hc⟩

lemma prefix_invariant (k : ℕ) :
    (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup ∧
    1 < (terms k).getD 0 0 ∧ 1 < (terms k).getD 1 0 ∧ 1 < (terms k).getD 2 0 ∧
    Nat.Coprime ((terms k).getD 2 0) ((terms k).getD 0 0 * (terms k).getD 1 0) ∧
    Nat.Coprime ((terms k).getD 0 0) ((terms k).getD 1 0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hpos, hnd, h0, h1, h2, hc, h01⟩ := ih
    have hlegal := Nat.sInf_mem (legal_exists (terms k) (by rw [prefix_length]; omega) h0 h1 h2 hc)
    change 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
      Nat.Coprime (next (terms k)) ((terms k).getD 0 0 * (terms k).getD 1 0) at hlegal
    obtain ⟨hnpos, hnfresh, hshare, hnc⟩ := hlegal
    obtain ⟨hn0, hn1⟩ := Nat.coprime_mul_iff_right.1 hnc
    refine ⟨?_, List.nodup_cons.2 ⟨hnfresh, hnd⟩,
      hshare.trans_le (Nat.gcd_le_left _ hnpos), h0, h1,
      Nat.coprime_mul_iff_right.2 ⟨hn1.symm, h01.symm⟩, hn0⟩
    intro x hx
    change x ∈ next (terms k) :: terms k at hx
    rcases List.mem_cons.mp hx with he | ht
    · simpa [he] using hnpos
    · exact hpos x ht

lemma next_spec (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
    Nat.Coprime (next (terms k)) ((terms k).getD 0 0 * (terms k).getD 1 0) := by
  obtain ⟨_, _, h0, h1, h2, hc, _⟩ := prefix_invariant k
  exact Nat.sInf_mem (legal_exists (terms k) (by rw [prefix_length]; omega) h0 h1 h2 hc)

lemma injective_positive : Set.InjOn a {n | 1 ≤ n} := by
  intro m hm n hn hmn
  let k := max m n
  have hleM : m ≤ k := le_max_left m n
  have hleN : n ≤ k := le_max_right m n
  have hbM : m - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, prefix_length]
    omega
  have hbN : n - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, prefix_length]
    omega
  have hend : (terms k).reverse[m - 1] = (terms k).reverse[n - 1] := by
    rw [← List.getD_eq_getElem _ 0 hbM, ← List.getD_eq_getElem _ 0 hbN,
      read_a k m hm (by omega), read_a k n hn (by omega)]
    exact hmn
  have h := (List.nodup_reverse.mpr (prefix_invariant k).2.1).getElem_inj_iff.mp hend
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  omega


lemma first4 (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ 4) : 1 ≤ a i ∧ a i ≤ 5 := by
  rw [← read_a 0 i hi ht]
  interval_cases i <;> decide

lemma front (i : ℕ) (hi : 2 ≤ i) :
    1 < a i ∧ Nat.Coprime (a i) (a (i+1) * a (i+2)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he := prefix_invariant k
  rw [recent_eq _ 0 (by decide),recent_eq _ 1 (by decide),recent_eq _ 2 (by decide)] at he
  rw [mul_comm]
  convert And.intro he.2.2.2.2.1 he.2.2.2.2.2.1 using 1 <;>
    simp only [show 2+k=k+4-2 by omega,show k+4-2+2=k+4-0 by omega,show k+4-2+1=k+4-1 by omega]

lemma pos {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : i ≤ 4
  · exact (first4 i hi h).1
  exact lt_trans (by decide) (front i (by omega)).1

lemma near {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ i + 2) :
    Nat.Coprime (a i) (a j) := by
  have h := Nat.coprime_mul_iff_right.mp (front i hi).2
  rcases show j = i+1 ∨ j = i+2 by omega with rfl|rfl
  · exact h.1
  · exact h.2

def blockers (i : ℕ) := a (i+1) * a (i+2)
lemma blocks_pos (i : ℕ) : 0 < blockers i := Nat.mul_pos (pos (by omega)) (pos (by omega))

lemma share (i : ℕ) (hi : 2 ≤ i) : 1 < Nat.gcd (a (i+3)) (a i) := by
  have h := (next_spec (i-2)).2.2.1
  rwa [next_eq,recent_eq _ 2 (by decide),show i-2+5=i+3 by omega,show i-2+4-2=i by omega] at h

def used (N : ℕ) := (Icc 1 N).image a
@[simp] lemma mem_used {N m : ℕ} : m ∈ used N ↔ ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = m := by
  simp [used,and_assoc]

lemma used_mono {X Y : ℕ} (h : X ≤ Y) : used X ⊆ used Y :=
  image_mono a (Icc_subset_Icc le_rfl h)

lemma taken {i m : ℕ} (hi : 2 ≤ i) (hm : 0 < m) (hlt : m < a (i+3))
    (hc : Nat.Coprime m (blockers i)) (hs : 1 < Nat.gcd m (a i)) :
    m ∈ used (i+2) := by
  let k := i-2
  have hmem : m ∈ terms k := by
    by_contra h
    have hle : next (terms k) ≤ m := by
      apply Nat.sInf_le
      rw [Set.mem_ofPred_eq,recent_eq _ 0 (by decide),recent_eq _ 1 (by decide),
        recent_eq _ 2 (by decide),show k+4-0=i+2 by omega,show k+4-1=i+1 by omega,
        show k+4-2=i by omega,mul_comm]
      exact ⟨hm,h,hs,hc⟩
    rw [next_eq,show k+5=i+3 by omega] at hle
    omega
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hmem)
  have hj' : j < k+4 := by simpa [prefix_length] using hj
  refine mem_used.mpr ⟨j+1,by omega,by omega,?_⟩
  rw [← read_a k _ (by omega) (by omega),Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj]
  exact he

lemma taken_factor {i m r : ℕ} (hi : 2 ≤ i) (hm : 0 < m) (hlt : m < a (i+3))
    (hc : Nat.Coprime m (blockers i)) (hr : r.Prime) (hd : r ∣ a i) (hd' : r ∣ m) :
    m ∈ used (i+2) :=
  taken hi hm hlt hc (hr.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd' hd)))

end
end LagThree

namespace LagThree
open Finset
open OMA.S_oeis_a247225 (a)
open scoped Classical
noncomputable section

lemma mass_used (N : ℕ) : mass (used N) ≤ N :=
  (mass_image_le a (Icc 1 N)).trans (mass_Icc_one _).le

lemma Scale.force {z N i X r : ℕ} (s : Scale z N) (hi : 2 ≤ i) (hin : i+3 ≤ N)
    (hB : blockers i ≤ N^8) (hr : Nat.Prime r) (hd : r ∣ a i)
    (hx : X < a (i+3)) (hw : siftWidth z * r ≤ X) :
    (X:ℝ) / r / (2 * cost (blockers i)) ≤ mass (mult (used N ∩ Icc 1 X) r) := by
  have hc : Nat.Coprime r (blockers i) := (front i hi).2.of_dvd_left hd
  refine (s.sieve (blocks_pos i) hB hr.pos hc hw).trans (mass_mono ?_)
  intro m hm
  obtain ⟨h1,h2,h3,h4⟩ := mem_candidates (blocks_pos i) hm
  exact mem_mult.mpr ⟨mem_inter.mpr ⟨used_mono (by omega : i+2 ≤ N)
    (taken_factor hi h1 (h2.trans_lt hx) h4 hr hd h3),mem_Icc.mpr ⟨h1,h2⟩⟩,h3⟩

lemma Scale.bound_step {z N i r : ℕ} (s : Scale z N) (hi : 2 ≤ i) (hin : i+3 ≤ N)
    (hB : blockers i ≤ N^8) (hr : Nat.Prime r) (hd : r ∣ a i) :
    a (i+3) ≤ r * (z*N) := by
  by_contra! h
  have hw : siftWidth z * r ≤ r * (z*N) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left r (s.width_le.trans (Nat.le_mul_of_pos_left N s.pos))
  have hsub : mult (used N ∩ Icc 1 (r*(z*N))) r ⊆ used N :=
    (filter_subset _ _).trans inter_subset_left
  have hh := (s.force hi hin hB hr hd h hw).trans ((mass_mono hsub).trans (mass_used N))
  have h1 := cost_pos (blockers i)
  have hn := s.npos
  have hz := s.pos
  have hr' := hr.pos
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hh
  push_cast at hh
  have hc : cost (blockers i) ≤ (z:ℝ)/4 := (s.harmonic _ (blocks_pos _) hB).2
  nlinarith only [hh,mul_le_mul_of_nonneg_left hc (show 0 ≤ (N:ℝ)*r by positivity),
    show (0:ℝ) < r*(z:ℝ)*N by positivity]

lemma Scale.growth {z N : ℕ} (s : Scale z N) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ N) :
    a i ≤ N^4 ∧ ∀ r : ℕ, r.Prime → r ∣ a i → r ≤ z*N := by
  have hz := s.large
  have hn := s.z_le
  have hn' := s.npos
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi4 : i ≤ 4
    · obtain ⟨ha,hb⟩ := first4 i hi hi4
      exact ⟨(show a i ≤ N by omega).trans (Nat.le_self_pow (by decide) _),
        fun r _ hd => (Nat.le_of_dvd ha hd).trans ((show a i ≤ z by omega).trans
          (Nat.le_mul_of_pos_right _ hn'))⟩
    obtain ⟨i,rfl⟩ := show ∃ i', i = i'+3 from ⟨i-3,by omega⟩
    have hi' : 2 ≤ i := by omega
    have hb : blockers i ≤ N^8 := by
      rw [show (8:ℕ)=4+4 by rfl,pow_add]
      exact Nat.mul_le_mul (ih (i+1) (by omega) (by omega) (by omega)).1
        (ih (i+2) (by omega) (by omega) (by omega)).1
    obtain ⟨r,hr,hg⟩ := Nat.exists_prime_and_dvd (share i hi').ne'
    have hri := dvd_trans hg (Nat.gcd_dvd_right _ _)
    have hrx := dvd_trans hg (Nat.gcd_dvd_left _ _)
    have hrl := (ih i (by omega) (by omega) (by omega)).2 r hr hri
    have hx := s.bound_step hi' hin hb hr hri
    constructor
    · calc
        a (i+3) ≤ r * (z*N) := hx
        _ ≤ (N*N) * (N*N) := Nat.mul_le_mul (hrl.trans (Nat.mul_le_mul_right N hn))
          (Nat.mul_le_mul_right N hn)
        _ = _ := by ring
    intro p hp hd
    by_cases he : r = p
    · rwa [← he]
    have hc := (Nat.coprime_primes hr hp).mpr he
    have hl := Nat.le_of_dvd (LagThree.pos hi) (hc.mul_dvd_of_dvd_of_dvd hrx hd)
    exact Nat.le_of_mul_le_mul_left (hl.trans hx) hr.pos

lemma Scale.block_bound {z N : ℕ} (s : Scale z N) {i : ℕ} (hi : i+2 ≤ N) :
    LagThree.blockers i ≤ N^8 := by
  rw [show (8:ℕ)=4+4 by rfl,pow_add]
  exact Nat.mul_le_mul (s.growth (i:=i+1) (by omega) (by omega)).1
    (s.growth (i:=i+2) (by omega) (by omega)).1
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def fringe (z N T : ℕ) := (primeBox (z*N)).filter fun p => T*N < siftWidth z * p

lemma Scale.log_low {z N : ℕ} (s : Scale z N) : z^63 ≤ Nat.log 2 N :=
  Nat.le_log_of_pow_le (by decide) s.lower

lemma Scale.prime_count {z N : ℕ} (s : Scale z N) :
    mass (primeBox (z*N)) ≤ 20 * (N:ℝ)/z^62 := by
  have hz := s.pos
  have hl : z^63 ≤ Nat.log 2 (z*N) + 1 := Nat.le_succ_of_le
    (Nat.le_log_of_pow_le (by decide) (s.lower.trans (Nat.le_mul_of_pos_left N hz)))
  have hq := (Nat.mul_le_mul_right (primeBox (z*N)).card hl).trans (chebyshev_upper (z*N))
  rw [le_div_iff₀ (by positivity)]
  unfold mass
  apply (mul_le_mul_iff_right₀ (show 0 < (z:ℝ) by positivity)).mp
  exact_mod_cast (show z * ((primeBox (z*N)).card * z^62) ≤ z*(20*N) by
    rw [pow_succ] at hq
    linarith only [hq])

lemma Scale.fringe_weight {z N : ℕ} (s : Scale z N) {T : ℕ} (ht : 1 ≤ T) :
    weight (fringe z N T) ≤ 6 / (z:ℝ)^58 := by
  have hz := s.large
  have hz' := s.pos
  have h4 : z ≤ z^4 := Nat.le_self_pow (by decide) _
  have h6 : z^4 ≤ z^62 := Nat.pow_le_pow_right hz' (by decide)
  have h63 : z^62 * 3 ≤ Nat.log 2 N := by
    apply le_trans _ s.log_low
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  let j := Nat.log 2 N - z^4
  have hj : z^62 ≤ j := by unfold j; omega
  have hj1 : 1 ≤ j := by omega
  have hsub : fringe z N T ⊆ (Ioc (2^j) (2^(j+3*z^4))).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hpr⟩
    · by_contra! he
      have hc := calc
        siftWidth z * p ≤ 2^(z^4) * 2^j := Nat.mul_le_mul_left _ he
        _ = 2^(Nat.log 2 N) := by rw [← pow_add,show z^4+j=Nat.log 2 N by unfold j; omega]
        _ ≤ N := Nat.pow_log_le_self 2 s.npos.ne'
        _ ≤ T*N := Nat.le_mul_of_pos_left _ ht
      exact hk.not_ge hc
    · calc
        _ ≤ z*N := (mem_Icc.mp hp).2
        _ ≤ 2^z * 2^(Nat.log 2 N+1) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.lt_pow_succ_log_self (by decide) N).le
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  apply ((weight_mono hsub).trans (weight_slab j _ hj1)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have he : (z:ℝ)^62 ≤ j := by exact_mod_cast hj
  calc
    _ = 6 * (z:ℝ)^62 := by ring
    _ ≤ _ := by linarith only [he]

lemma fringe_empty {z N T : ℕ} (h : siftWidth z * z ≤ T) : fringe z N T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  have h1 := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hh := Nat.mul_le_mul_left (siftWidth z) h1
  rw [← mul_assoc] at hh
  exact hx.not_ge (hh.trans (Nat.mul_le_mul_right N h))

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

def busy (z N T : ℕ) (d : ℝ) :=
  (primeBox (z*N)).filter fun p =>
    ((T*N:ℕ):ℝ) / p / d ≤ mass (mult (used N ∩ Icc 1 (T*N)) p)

lemma Scale.busy_light {z N T : ℕ} {d : ℝ} (s : Scale z N) (hd : 0 < d)
    (ht : 2*d^2 ≤ T) : weight (busy z N T d) ≤ 2*d^2/T :=
  loaded (V:=used N ∩ Icc 1 (T*N)) s.npos hd ht
    (fun p h => primeBox_prime _ p (mem_filter.mp h).1)
    inter_subset_right ((mass_mono inter_subset_left).trans (mass_used N))
    (fun _ h => (mem_filter.mp h).2)

def trouble (z N T Y : ℕ) (d : ℝ) := (Icc 2 Y).filter fun y =>
    ∀ p : ℕ, p.Prime → p ∣ y → p ∈ busy z N T d ∪ fringe z N T

lemma Scale.trouble_mem {z N T Y i : ℕ} {d : ℝ} (s : Scale z N)
    (hi : 2 ≤ i) (hn : i+3 ≤ N) (hx : T*N < a (i+3)) (hy : a i ≤ Y)
    (hc : 2 * cost (blockers i) ≤ d) : a i ∈ trouble z N T Y d := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨(front i hi).1,hy⟩,?_⟩
  intro p hp hd
  have h1 := (s.growth (i:=i) (by omega) (by omega)).2 p hp hd
  have hb : p ∈ primeBox (z*N) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h1⟩,hp⟩
  rw [mem_union]
  rcases lt_or_ge (T*N) (siftWidth z * p) with ht|ht
  · exact Or.inr (mem_filter.mpr ⟨hb,ht⟩)
  have h2 := cost_pos (blockers i)
  exact Or.inl (mem_filter.mpr ⟨hb,(div_le_div_of_nonneg_left (by positivity)
    (by positivity) hc).trans (s.force hi hn (s.block_bound (by omega)) hp hd hx ht)⟩)

def pairs (X : ℕ) (A B : Finset ℕ) :=
  A.biUnion fun p => B.biUnion fun q => mult (Icc 1 X) (p*q)

lemma pair_mem {X y p q : ℕ} {A B : Finset ℕ} (h : y ∈ Icc 1 X)
    (hp : p ∈ A) (hq : q ∈ B) (hd : p*q ∣ y) : y ∈ pairs X A B :=
  mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨q,hq,mem_mult.mpr ⟨h,hd⟩⟩⟩

lemma pairs_bound (X : ℕ) (A B : Finset ℕ) :
    mass (pairs X A B) ≤ (X:ℝ) * weight A * weight B := by
  have hh : (X:ℝ) * weight A * weight B =
      ∑ p ∈ A, ∑ q ∈ B, (X:ℝ)/((p*q:ℕ):ℝ) := by
    rw [weight,weight,mul_sum A,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    push_cast
    ring
  rw [hh]
  refine mass_cover (f:=fun p => B.biUnion fun q => mult (Icc 1 X) (p*q))
    (fun _ h => mem_biUnion.mp h) ?_
  intro p _
  exact mass_cover (f:=fun q => mult (Icc 1 X) (p*q))
    (fun _ h => mem_biUnion.mp h) (fun q _ => mult_hi _ _)

lemma Scale.no_pair {z N T K p q : ℕ} (s : Scale z N) (ht : 1 ≤ T) (hk : K ≤ 65536)
    (hp : p ∈ fringe z N T) (hq : q ∈ fringe z N T) :
    K * (T*N) < p*q := by
  have hi := (mem_filter.mp hp).2
  have hj := (mem_filter.mp hq).2
  have h0 := s.npos
  have hx : 0 < T*N := Nat.mul_pos ht h0
  have hz := s.large
  have hK : K ≤ z^20 := hk.trans ((show 65536 ≤ 2^20 by decide).trans
    (Nat.pow_le_pow_left (by omega) 20))
  have h1 := (Nat.mul_le_mul_left ((siftWidth z)^2) hK).trans_lt
    (s.square_small.trans_le (Nat.le_mul_of_pos_left _ ht))
  have hw : 0 < siftWidth z := by unfold siftWidth; positivity
  apply Nat.lt_of_mul_lt_mul_left (a:=(siftWidth z)^2)
  calc
    _ = ((siftWidth z)^2 * K) * (T*N) := (mul_assoc _ _ _).symm
    _ < (T*N) * (T*N) := Nat.mul_lt_mul_of_pos_right h1 hx
    _ < siftWidth z * p * (siftWidth z * q) :=
      Nat.mul_lt_mul_of_lt_of_lt hi hj
    _ = _ := by ring

lemma Scale.trouble_cover {z N T K : ℕ} (s : Scale z N) (ht : 1 ≤ T) (hk : K ≤ 65536)
    (d : ℝ) :
    let F := busy z N T d
    let E := fringe z N T
    let Y := K * (T*N)
    trouble z N T Y d ⊆ (F ∪ E) ∪ (pairs Y F F ∪ pairs Y F E) := by
  intro F E Y y hy
  obtain ⟨hy,hs⟩ := mem_filter.mp hy
  obtain ⟨ha,hb⟩ := mem_Icc.mp hy
  have hm : y ∈ Icc 1 Y := mem_Icc.mpr ⟨by omega,hb⟩
  rw [mem_union]
  by_cases hpr : y.Prime
  · exact Or.inl (hs y hpr dvd_rfl)
  right
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hpm := hs p hp hpd
  obtain ⟨k,hk'⟩ := hpd
  have hk1 : k ≠ 1 := by
    intro h
    rw [h,mul_one] at hk'
    exact hpr (hk' ▸ hp)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hk1
  have hd : p*q ∣ y := hk' ▸ Nat.mul_dvd_mul_left _ hqd
  have hqm := hs q hq (dvd_trans (dvd_mul_left _ _) hd)
  rw [mem_union]
  rcases mem_union.mp hpm with h1 | h1 <;> rcases mem_union.mp hqm with h2 | h2
  · exact Or.inl (pair_mem hm h1 h2 hd)
  · exact Or.inr (pair_mem hm h1 h2 hd)
  · exact Or.inr (pair_mem hm h2 h1 (mul_comm p q ▸ hd))
  · exact False.elim ((s.no_pair ht hk h1 h2).not_ge ((Nat.le_of_dvd (by omega) hd).trans hb))

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

lemma bounded_primes {F : Finset ℕ} {X : ℕ} (h : F ⊆ primeBox X) :
    mass F ≤ (X:ℝ)*weight F := by
  rw [weight,mul_sum]
  have he : mass F = ∑ _p ∈ F, (1:ℝ) := by simp [mass]
  rw [he]
  apply sum_le_sum
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp (h hp)).1
  rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h2

lemma Scale.trouble_est {z N T K : ℕ} (s : Scale z N) (ht : 1 ≤ T) (hk : K ≤ 65536)
    {d w P : ℝ} (hd : 0 < d) (ht' : 2*d^2 ≤ T) (hw : weight (fringe z N T) ≤ w)
    (hP : mass (busy z N T d ∪ fringe z N T) ≤ P) :
    mass (trouble z N T (K*(T*N)) d) ≤
      P + (4 * K * N * d^4 / T + 2 * K * N * d^2 * w) := by
  let F := busy z N T d
  let E := fringe z N T
  let Y := K * (T*N)
  have hF : weight F ≤ 2*d^2/T := s.busy_light hd ht'
  have hw' := (weight_nn _).trans hw
  refine ((mass_mono (s.trouble_cover ht hk d)).trans (mass_union_le _ _)).trans
    (add_le_add hP ?_)
  apply (mass_union_le _ _).trans
  apply (add_le_add (pairs_bound Y F F) (pairs_bound Y F E)).trans
  have hv := mul_le_mul_of_nonneg_left hF (show 0 ≤ (Y:ℝ) by positivity)
  apply (add_le_add (mul_le_mul hv hF (weight_nn F) (by positivity))
    (mul_le_mul hv hw (weight_nn E) (by positivity))).trans
  unfold Y
  push_cast
  have h1 : (0:ℝ) < T := by positivity
  exact le_of_eq (by field_simp; ring)

lemma Scale.trouble_small {z N T K : ℕ} (s : Scale z N) (ht : 1 ≤ T) (hk : K ≤ 65536)
    {d : ℝ} (hd : 0 < d) (ht' : 2*d^2 ≤ T) :
    mass (trouble z N T (K*(T*N)) d) ≤
      20 * N / (z:ℝ)^62 + (4 * K * N * d^4 / T + 12 * K * N * d^2 / z^58) := by
  have hs : busy z N T d ∪ fringe z N T ⊆ primeBox (z*N) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  apply (s.trouble_est ht hk hd ht' (s.fringe_weight ht) ((mass_mono hs).trans s.prime_count)).trans
  exact le_of_eq (by ring)

lemma Scale.trouble_large {z N T : ℕ} (s : Scale z N) (ht : 1 ≤ T)
    (ht' : 2*(z:ℝ)^2 ≤ T) (hT : siftWidth z * z ≤ T) :
    mass (trouble z N T (2*(T*N)) z) ≤ 10 * N * (z:ℝ)^4 / T := by
  have hz := s.pos
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have he : weight (fringe z N T) ≤ 0 := by rw [fringe_empty hT]; simp [weight]
  have hf : mass (busy z N T z ∪ fringe z N T) ≤ ((z*N:ℕ):ℝ)*(2*(z:ℝ)^2/T) := by
    rw [fringe_empty hT,union_empty]
    apply (bounded_primes (filter_subset _ _)).trans
    exact mul_le_mul_of_nonneg_left (s.busy_light (by positivity) ht') (by positivity)
  apply (s.trouble_est ht (by decide) (by positivity) ht' he hf).trans
  push_cast
  have h1 : (0:ℝ) < T := by positivity
  have hh := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ (N:ℝ)*z by positivity)
  field_simp
  linarith only [hh]

lemma Scale.trouble_coarse {z N T : ℕ} (s : Scale z N) (ht : z^16 ≤ T) :
    mass (trouble z N T (2*(T*N)) z) ≤ 10 * N * (z:ℝ)^4 / T +
      (if siftWidth z * z ≤ T then 0 else 50 * N / (z:ℝ)^56) := by
  have hz := s.pos
  have hz' := s.large
  have ht1 : 1 ≤ T := le_trans (pow_pos hz _) ht
  have ht2 : 2*(z:ℝ)^2 ≤ T := by
    have h : 2*z^2 ≤ z^16 := by
      rw [show (16:ℕ)=14+2 by rfl,pow_add]
      exact Nat.mul_le_mul_right _ ((show 2 ≤ z by omega).trans (Nat.le_self_pow (by decide) _))
    exact_mod_cast (h.trans ht)
  split
  · next h => simpa using s.trouble_large ht1 ht2 h
  · apply (s.trouble_small ht1 (K:=2) (by decide) (by positivity) ht2).trans
    push_cast
    have hh : 20 * N / (z:ℝ)^62 ≤ 20 * N / (z:ℝ)^56 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast hz) (by decide))
    have he : 12 * 2 * N * (z:ℝ)^2 / z^58 = 24 * N / (z:ℝ)^56 := by field_simp; ring
    have hx : 0 ≤ (N:ℝ)*z^4/T := by positivity
    have hy : 0 ≤ (N:ℝ)/z^56 := by positivity
    simp only [div_eq_mul_inv] at hx hy hh he ⊢
    linarith only [hx,hy,hh,he]

lemma Scale.trouble_fine {z N t : ℕ} (s : Scale z N) (ht : 4 ≤ t) (htz : t ≤ z) :
    mass (trouble z N (t^16) (65536*(t^16*N)) (2*(t:ℝ)^2)) ≤ 10000000 * N / (t:ℝ)^8 := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht2 : 2*(2*(t:ℝ)^2)^2 ≤ ↑(t^16:ℕ) := by
    have h : 8*t^4 ≤ t^16 := by
      rw [show (16:ℕ)=12+4 by rfl,pow_add]
      exact Nat.mul_le_mul_right _ ((show 8 ≤ 4^12 by decide).trans (Nat.pow_le_pow_left ht _))
    have hh : (8:ℝ)*t^4 ≤ t^16 := by exact_mod_cast h
    push_cast
    linarith only [hh]
  have hp : 0 < t := by omega
  have hq : (t:ℝ) ≤ z := by exact_mod_cast htz
  have ht3 : 1 ≤ t^16 := pow_pos hp _
  apply (s.trouble_small ht3 (K:=65536) (by decide) (by positivity) ht2).trans
  push_cast
  have h1 : 20 * N / (z:ℝ)^62 ≤ 20 * N / (t:ℝ)^8 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((pow_le_pow_right₀ ht1 (by decide : 8 ≤ 62)).trans (pow_le_pow_left₀ (by positivity) hq _))
  have h2 : 12 * 65536 * N * (2*(t:ℝ)^2)^2 / (z:ℝ)^58 ≤ 3145728 * N / (t:ℝ)^8 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (t:ℝ)^12)
      ((pow_le_pow_right₀ ht1 (by decide : 12 ≤ 58)).trans (pow_le_pow_left₀ (by positivity) hq _))).trans
    exact le_of_eq (by field_simp; ring)
  have h3 : 4 * 65536 * N * (2*(t:ℝ)^2)^4 / t^16 = 4194304 * N / (t:ℝ)^8 :=
    by field_simp; ring
  have hx : 0 ≤ (N:ℝ)/t^8 := by positivity
  simp only [div_eq_mul_inv] at h1 h2 h3 hx ⊢
  linarith only [h1,h2,h3,hx]
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

def late (N X : ℕ) := (Icc 1 N).filter (fun i => X < a i)
def count (N T : ℕ) := mass (late N (T*N))
def pre (N : ℕ) (V : Finset ℕ) := (Icc 1 N).filter fun i => a i ∈ V
def shift (d : ℕ) (S : Finset ℕ) := S.image fun i => i+d

@[simp] lemma mem_late {N X i : ℕ} :
    i ∈ late N X ↔ (1 ≤ i ∧ i ≤ N) ∧ X < a i := by simp only [late,mem_filter,mem_Icc]
@[simp] lemma mem_pre {N i : ℕ} {V : Finset ℕ} :
    i ∈ pre N V ↔ (1 ≤ i ∧ i ≤ N) ∧ a i ∈ V := by simp only [pre,mem_filter,mem_Icc]

lemma shift_mem {d i : ℕ} {S : Finset ℕ} (h : i ∈ S) : i+d ∈ shift d S :=
  mem_image.mpr ⟨i,h,rfl⟩
lemma mass_shift_le (d : ℕ) (S : Finset ℕ) : mass (shift d S) ≤ mass S := mass_image_le _ _

lemma mass_pre (N : ℕ) (V : Finset ℕ) : mass (pre N V) ≤ mass V := by
  refine mass_inj (f:=a) (fun _ h => (mem_pre.mp h).2) ?_
  exact injective_positive.mono fun _ h => (mem_pre.mp h).1.1

lemma count_nn (N T : ℕ) : 0 ≤ count N T := mass_nn _
lemma count_le (N T : ℕ) : count N T ≤ N :=
  (mass_mono (filter_subset _ _)).trans (mass_Icc_one N).le

lemma count_anti (N : ℕ) {T U : ℕ} (h : T ≤ U) : count N U ≤ count N T := by
  apply mass_mono
  intro i hi
  obtain ⟨hi,ht⟩ := mem_late.mp hi
  exact mem_late.mpr ⟨hi,(Nat.mul_le_mul_right _ h).trans_lt ht⟩

lemma Scale.late_step {z N T : ℕ} (s : Scale z N) (ht : 0 < T)
    {i : ℕ} (hi : i ∈ late N (T*N)) : 5 ≤ i := by
  obtain ⟨⟨ha,hb⟩,h⟩ := mem_late.mp hi
  by_contra! hl
  have := (first4 i ha (by omega)).2
  have := s.large
  have := s.z_le
  have := Nat.le_mul_of_pos_left N ht
  omega

lemma Scale.coarse_step {z N T : ℕ} (s : Scale z N) (ht : z^16 ≤ T) :
    count N T ≤ count N (2*T) + (10*N*(z:ℝ)^4 / T +
      if siftWidth z * z ≤ T then 0 else 50 * N / (z:ℝ)^56) := by
  have ht' : 0 < T := (pow_pos s.pos _).trans_le ht
  let Y := 2*(T*N)
  let F := trouble z N T Y z
  have hs : late N (T*N) ⊆ shift 3 (late N Y ∪ pre N F) := by
    intro j hj
    have he := s.late_step ht' hj
    obtain ⟨i,rfl⟩ := show ∃ i, j=i+3 from ⟨j-3,by omega⟩
    obtain ⟨⟨ha,hb⟩,hx⟩ := mem_late.mp hj
    apply shift_mem
    rw [mem_union]
    rcases lt_or_ge Y (a i) with hy|hy
    · exact Or.inl (mem_late.mpr ⟨⟨by omega,by omega⟩,hy⟩)
    have hc : 2 * cost (blockers i) ≤ z := by
      unfold cost
      linarith only [(s.harmonic _ (blocks_pos i) (s.block_bound (by omega))).2,
        Nat.cast_nonneg (α:=ℝ) z]
    exact Or.inr (mem_pre.mpr ⟨⟨by omega,by omega⟩,s.trouble_mem (by omega) hb hx hy hc⟩)
  unfold count
  rw [mul_assoc 2]
  exact ((mass_mono hs).trans (mass_shift_le _ _)).trans
    ((mass_union_le _ _).trans (add_le_add le_rfl ((mass_pre N F).trans (s.trouble_coarse ht))))

def bad (N Y t : ℕ) := late N Y ∪ pre N ((Icc 1 Y).filter fun b => (t:ℝ) < cost b)
lemma good_cost {i N Y t : ℕ} (hi : 1 ≤ i) (hn : i ≤ N) (h : i ∉ bad N Y t) :
    cost (a i) ≤ t := by
  by_contra! he
  apply h
  rw [bad,mem_union]
  rcases lt_or_ge Y (a i) with hy|hy
  · exact Or.inl (mem_late.mpr ⟨⟨hi,hn⟩,hy⟩)
  exact Or.inr (mem_pre.mpr ⟨⟨hi,hn⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos hi,hy⟩,he⟩⟩)

lemma bad_mass (N Y : ℕ) {t : ℕ} (ht : 0 < t) :
    mass (bad N Y t) ≤ mass (late N Y) + (Y:ℝ) * moment / t^32 :=
  (mass_union_le _ _).trans (add_le_add le_rfl ((mass_pre _ _).trans (heavy_cost ht)))

def C₀ := 10000000 + 131072 * moment
lemma C₀_pos : 0 < C₀ := by unfold C₀; have := moment_pos; positivity

lemma Scale.fine_step {z N t : ℕ} (s : Scale z N) (ht : 4 ≤ t) (htz : t ≤ z) :
    count N (t^16) ≤ 3 * count N ((2*t)^16) + C₀ * N / (t:ℝ)^8 := by
  have ht0 : 0 < t := by omega
  let Y := 65536*(t^16*N)
  let F := trouble z N (t^16) Y (2*(t:ℝ)^2)
  let B := bad N Y t
  have hs : late N (t^16*N) ⊆ shift 3 (late N Y ∪ pre N F) ∪ (shift 2 B ∪ shift 1 B) := by
    intro j hj
    have he := s.late_step (pow_pos ht0 16) hj
    obtain ⟨i,rfl⟩ := show ∃ i, j=i+3 from ⟨j-3,by omega⟩
    obtain ⟨⟨ha,hb⟩,hx⟩ := mem_late.mp hj
    rw [mem_union,mem_union]
    by_cases h1 : i+1 ∈ B
    · exact Or.inr (Or.inl (shift_mem h1))
    by_cases h2 : i+2 ∈ B
    · exact Or.inr (Or.inr (shift_mem h2))
    left
    apply shift_mem
    rw [mem_union]
    rcases lt_or_ge Y (a i) with hy|hy
    · exact Or.inl (mem_late.mpr ⟨⟨by omega,by omega⟩,hy⟩)
    have hc : 2 * cost (blockers i) ≤ 2 * (t:ℝ)^2 := by
      rw [sq]
      gcongr
      exact (cost_mul (LagThree.pos (i:=i+1) (by omega)) (LagThree.pos (i:=i+2) (by omega))).trans
        (mul_le_mul (good_cost (by omega) (by omega) h1) (good_cost (by omega) (by omega) h2)
          (cost_pos _).le (by positivity))
    exact Or.inr (mem_pre.mpr ⟨⟨by omega,by omega⟩,s.trouble_mem (by omega) hb hx hy hc⟩)
  have hB : mass B ≤ mass (late N Y) + 65536 * N * moment / (t:ℝ)^8 := by
    apply (bad_mass _ _ ht0).trans
    refine add_le_add le_rfl ?_
    unfold Y
    push_cast
    have hm := moment_pos
    calc
      _ = 65536*N*moment / (t:ℝ)^16 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) (by decide))
  have h1 := (mass_shift_le 3 (late N Y ∪ pre N F)).trans
    ((mass_union_le _ _).trans (add_le_add le_rfl ((mass_pre _ _).trans (s.trouble_fine ht htz))))
  have h2 := (mass_union_le (shift 2 B) (shift 1 B)).trans
    (add_le_add ((mass_shift_le _ _).trans hB) ((mass_shift_le _ _).trans hB))
  apply ((mass_mono hs).trans (mass_union_le _ _)).trans
  apply (add_le_add h1 h2).trans
  rw [count,show (2*t)^16*N=Y by unfold Y; rw [mul_pow,mul_assoc]; rfl,C₀]
  exact le_of_eq (by ring)
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

lemma Scale.coarse_top {z N : ℕ} (s : Scale z N) (m : ℕ) {T : ℕ} (ht : z^16 ≤ T)
    (hT : siftWidth z * z ≤ T) (hbig : N^4 ≤ 2^m*T) :
    count N T ≤ 20 * N * (z:ℝ)^4 / T := by
  have hn := s.npos
  induction m generalizing T with
  | zero =>
    simp only [pow_zero,one_mul] at hbig
    have he : late N (T*N) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨⟨ha,hb⟩,hx⟩ := mem_late.mp hi
      exact hx.not_ge ((s.growth ha hb).1.trans (hbig.trans (Nat.le_mul_of_pos_right _ hn)))
    rw [count,he,mass_empty]
    positivity
  | succ m ih =>
    have h2 : T ≤ 2*T := by omega
    rw [pow_succ 2 m,mul_assoc] at hbig
    have h := ih (ht.trans h2) (hT.trans h2) hbig
    apply (s.coarse_step ht).trans
    rw [if_pos hT]
    apply (add_le_add h le_rfl).trans
    push_cast
    exact le_of_eq (by ring)

lemma Scale.coarse_mid {z N : ℕ} (s : Scale z N) (m : ℕ) {T : ℕ} (ht : z^16 ≤ T)
    (hT : siftWidth z * z ≤ 2^m*T) :
    count N T ≤ 20 * N * (z:ℝ)^4 / T + m * (50*N/(z:ℝ)^56) := by
  have hz := s.pos
  induction m generalizing T with
  | zero =>
    simp only [pow_zero,one_mul] at hT
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact s.coarse_top (N^4) ht hT (Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_right _ ((pow_pos hz _).trans_le ht)))
  | succ m ih =>
    have h2 : T ≤ 2*T := by omega
    rw [pow_succ 2 m,mul_assoc] at hT
    have h := ih (ht.trans h2) hT
    have he : (if siftWidth z*z ≤ T then (0:ℝ) else 50*N/z^56) ≤ 50*N/(z:ℝ)^56 := by
      split <;> first | exact le_rfl | positivity
    apply (s.coarse_step ht).trans
    apply (add_le_add h (add_le_add le_rfl he)).trans
    push_cast
    exact le_of_eq (by ring)

lemma Scale.coarse {z N : ℕ} (s : Scale z N) : count N (z^16) ≤ 70 * N / (z:ℝ)^4 := by
  have hz := s.pos
  have hz' := s.large
  have hw : siftWidth z * z ≤ 2^(z^5)*z^16 := by
    have h1 : z^4 ≤ z^5 := Nat.pow_le_pow_right hz (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1) (Nat.le_self_pow (by decide) _)
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  apply (s.coarse_mid (z^5) le_rfl hw).trans
  push_cast
  calc
    _ = 20 * N / (z:ℝ)^12 + 50 * N / (z:ℝ)^51 := by field_simp
    _ ≤ 20 * N / (z:ℝ)^4 + 50 * N / (z:ℝ)^4 := by
      exact add_le_add
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hz1 (by decide)))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hz1 (by decide)))
    _ = _ := by ring

def tailConst := 2000 + 2 * C₀
lemma tailConst_pos : 0 < tailConst := by unfold tailConst; have := C₀_pos; positivity

lemma Scale.fine {z N t : ℕ} (s : Scale z N) (ht : 4 ≤ t) (htz : t ≤ 2*z)
    (m : ℕ) (hm : z ≤ 2^m*t) : count N (t^16) ≤ tailConst * N / (t:ℝ)^4 := by
  have hz := s.pos
  have hh := C₀_pos
  induction m generalizing t
  all_goals
    have ht0 : 0 < t := by omega
    by_cases h : z ≤ t
    · apply ((count_anti N (Nat.pow_le_pow_left h 16)).trans s.coarse).trans
      have h4 : (t:ℝ)^4 ≤ (2*(z:ℝ))^4 := by exact_mod_cast Nat.pow_le_pow_left htz 4
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      apply (mul_le_mul_of_nonneg_left h4 (show 0 ≤ (70:ℝ)*N by positivity)).trans
      unfold tailConst
      linarith only [show 0 ≤ C₀*N*(z:ℝ)^4 by positivity,show 0 ≤ (N:ℝ)*z^4 by positivity]
  ·
    simp only [pow_zero,one_mul] at hm
    omega
  · rename_i m ih
    rw [pow_succ 2 m,mul_assoc] at hm
    have h1 := ih (t:=2*t) (by omega) (by omega) hm
    have h2 : C₀ * N / (t:ℝ)^8 ≤ C₀ * N / (t:ℝ)^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) (by decide))
    apply (s.fine_step ht (by omega)).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2).trans
    push_cast
    unfold tailConst
    field_simp
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) N,mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) N)]

lemma Scale.tail {z N t : ℕ} (s : Scale z N) (ht : 4 ≤ t) (htz : t ≤ z) :
    count N (t^16) ≤ tailConst * N / (t:ℝ)^4 :=
  s.fine ht (by omega) z (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega)))

/-- A uniform bound for the part of the first N terms outside [1,L*N]. -/
theorem tightness {ε : ℝ} (he : 0 < ε) :
    ∃ L Z : ℕ, 1 ≤ L ∧ ∀ z N : ℕ, Scale z N → Z ≤ z → count N L ≤ ε * N := by
  obtain ⟨t₀,h₀⟩ := exists_nat_ge (tailConst / ε)
  let t := t₀+4
  have ht : 4 ≤ t := by unfold t; omega
  have ht0 : 0 < t := by omega
  have hm : tailConst ≤ (t:ℝ)^4 * ε :=
    (div_le_iff₀ he).mp (h₀.trans (by exact_mod_cast (show t₀ ≤ t^4 from
      (show t₀ ≤ t by unfold t; omega).trans (Nat.le_self_pow (by decide) _))))
  refine ⟨t^16,t,pow_pos ht0 _,?_⟩
  intro z N s hz
  apply (s.tail ht hz).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) N)]
end
end LagThree

/-! ## Holes and large prime factors

A dense set U of omitted candidates cannot be sparse simultaneously
on multiples of many primes. The exceptional primes have bounded
reciprocal sum by the second moment. A second application to their
complement shows that almost every anchor has a useful prime factor.
-/

namespace LagThree
open Finset
open scoped Classical
noncomputable section

lemma light_weight {X : ℕ} {U F : Finset ℕ} (hU : U ⊆ Icc 1 X)
    (hp : PrimeSet F) (hf : mass F ≤ X)
    (h : ∀ p ∈ F, mass (mult U p) ≤ mass U / (2 * p)) :
    mass U * weight F ≤ 12 * (X:ℝ) := by
  have h1 : ∑ m ∈ U, score F m ≤ mass U * weight F / 2 := by
    rw [sum_score,weight,mul_sum,sum_div]
    exact sum_le_sum fun p h' => (h p h').trans (le_of_eq (by ring))
  have h2 : mass U * weight F / 2 ≤ ∑ m ∈ U, -(score F m - weight F) := by
    rw [sum_neg_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold mass at *
    linarith only [h1]
  have hu := mass_nn U
  have hw := weight_nn F
  have hs := (pow_le_pow_left₀ (by positivity) h2 2).trans
    (local_CS hU fun m => -(score F m - weight F))
  simp only [neg_sq] at hs
  have hm := hs.trans (mul_le_mul_of_nonneg_left (variance X hp hf) hu)
  rcases (mul_nonneg hu hw).eq_or_lt with he|hl
  · rw [← he]; positivity
  apply le_of_mul_le_mul_left _ hl
  linarith only [hm]

lemma rich_primes (K : ℕ) (W : ℝ) :
    ∃ R : Finset ℕ, PrimeSet R ∧ (∀ p ∈ R, K < p) ∧ W ≤ weight R := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=weight (Icc 1 K) + W) (by intro p; positivity)
  intro u
  let F := u.image (fun p : Nat.Primes => p.val)
  let R := F.filter fun p => K < p
  have hp : PrimeSet F := by
    intro p h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact q.prop
  have hr : PrimeSet R := fun p h => hp p (mem_filter.mp h).1
  have he : weight F = ∑ p ∈ u, 1 / (p.val:ℝ) := by
    unfold weight F
    rw [sum_image]
    exact Nat.Primes.coe_nat_injective.injOn
  rw [← he]
  have hs : weight F ≤ weight (Icc 1 K) + weight R := by
    apply weight_cover
    intro p h
    rcases le_or_gt p K with hl|hl
    · exact Or.inl (mem_Icc.mpr ⟨(hp p h).pos,hl⟩)
    · exact Or.inr (mem_filter.mpr ⟨h,hl⟩)
  exact hs.trans (add_le_add le_rfl (h R hr (fun _ hp => (mem_filter.mp hp).2)).le)

def useful (U R : Finset ℕ) := R.filter fun p => mass U / (2*p) < mass (mult U p)
def isolated (X : ℕ) (U R : Finset ℕ) :=
  (Icc 1 X).filter fun y => ∀ p ∈ useful U R, ¬p ∣ y

lemma unisolated {X y : ℕ} {U R : Finset ℕ} (hy : y ∈ Icc 1 X)
    (h : y ∉ isolated X U R) : ∃ r ∈ R, r ∣ y ∧ mass U / (2*r) < mass (mult U r) := by
  by_contra! hh
  apply h
  refine mem_filter.mpr ⟨hy,?_⟩
  intro p hp hd
  exact (mem_filter.mp hp).2.not_ge (hh p (mem_filter.mp hp).1 hd)

lemma isolated_le {X : ℕ} {U R : Finset ℕ} {δ : ℝ}
    (hU : U ⊆ Icc 1 X) (hx : 0 < X) (hd : 0 < δ) (hu : δ * X ≤ mass U)
    (hp : PrimeSet R) (hr : mass R ≤ X) (hw : 24/δ ≤ weight R) :
    mass (isolated X U R) ≤ δ * X := by
  let G := useful U R
  let B := R \ G
  have hg : G ⊆ R := filter_subset _ _
  have hb : B ⊆ R := sdiff_subset
  have h1 := light_weight (F:=B) hU (fun p h => hp _ (hb h)) ((mass_mono hb).trans hr)
    (fun p h => le_of_not_gt (fun hh => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hb h,hh⟩)))
  have hL : weight B ≤ 12/δ := by
    rw [le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < X by positivity)
    linarith only [h1,mul_le_mul_of_nonneg_right hu (weight_nn B)]
  have hG : 12/δ ≤ weight G := by
    have he : weight B + weight G = weight R := sum_sdiff hg
    rw [show (24:ℝ)/δ = 12/δ+12/δ by ring] at hw
    linarith only [hw,he,hL]
  have h0 (p : ℕ) (h : p ∈ G) : mult (isolated X U R) p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨hm,hd⟩ := mem_mult.mp hm
    exact (mem_filter.mp hm).2 p h hd
  have hi := light_weight (U:=isolated X U R) (F:=G) (X:=X) (filter_subset _ _)
    (fun p h => hp _ (hg h)) ((mass_mono hg).trans hr) (by
      intro p h
      rw [h0 p h,mass_empty]
      exact div_nonneg (mass_nn _) (by positivity))
  have hh := (mul_le_mul_of_nonneg_left hG (mass_nn (isolated X U R))).trans hi
  rw [← mul_div_assoc,div_le_iff₀ hd] at hh
  linarith only [hh]

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def largePart (D b : ℕ) := b.primeFactors.filter fun p => D < p
def tailWeight (D b : ℕ) := weight (largePart D b)
def thick (X D : ℕ) (δ : ℝ) :=
  (Icc 1 X).filter fun b => δ/16 < tailWeight D b

lemma inverse_sq_tail {D : ℕ} (hd : 0 < D) (X : ℕ) :
    ∑ p ∈ Ioc D X, 1 / (p:ℝ)^2 ≤ 1 / (D:ℝ) := by
  by_cases h : X ≤ D
  · rw [Ioc_eq_empty_of_le h,sum_empty]; positivity
  have he (k : ℕ) (hk : D ≤ k) :
      ∑ p ∈ Ioc D k, 1 / (p:ℝ)^2 ≤ 1 / (D:ℝ) - 1 / k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [show Ioc D (k+1) = insert (k+1) (Ioc D k) by
            ext p; simp only [mem_insert,mem_Ioc]; omega,
        sum_insert (by simp)]
      have hk' : (0:ℝ) < k := by exact_mod_cast (hd.trans_le hk)
      push_cast
      have h1 : 1 / ((k:ℝ)+1)^2 ≤ 1 / (k:ℝ) - 1/(k+1:ℝ) := by
        field_simp
        linarith
      linarith only [ih,h1]
  exact (he X (by omega)).trans (sub_le_self _ (by positivity))

lemma sum_tail (X : ℕ) {D : ℕ} (hd : 0 < D) :
    ∑ b ∈ Icc 1 X, tailWeight D b ≤ (X:ℝ)/D := by
  calc
    _ ≤ ∑ b ∈ Icc 1 X, ∑ p ∈ Ioc D X, if p ∣ b then 1 / (p:ℝ) else 0 := by
      apply sum_le_sum
      intro b hb
      rw [← sum_filter]
      apply weight_mono
      intro p h
      obtain ⟨h,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,(mem_Icc.mp
        (mem_filter.mp (support_box hb h)).1).2⟩,Nat.dvd_of_mem_primeFactors h⟩
    _ = ∑ p ∈ Ioc D X, mass (mult (Icc 1 X) p) * (1 / (p:ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter]
      simp [mass,mult]
    _ ≤ ∑ p ∈ Ioc D X, (X:ℝ) * (1 / (p:ℝ)^2) := by
      apply sum_le_sum
      intro p _
      exact (mul_le_mul_of_nonneg_right (mult_hi X p) (by positivity)).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (inverse_sq_tail hd X)
        (Nat.cast_nonneg (α:=ℝ) X)

lemma thick_bound {D : ℕ} {δ : ℝ} (hd : 0 < D) (hδ : 0 < δ) (hh : 16/δ^2 ≤ D) (X : ℕ) :
    mass (thick X D δ) ≤ δ * X := by
  apply le_of_mul_le_mul_right _ (show 0 < δ/16 by positivity)
  calc
    _ = ∑ _b ∈ thick X D δ, δ/16 := by simp [mass]
    _ ≤ ∑ b ∈ thick X D δ, tailWeight D b :=
      sum_le_sum fun b h => (mem_filter.mp h).2.le
    _ ≤ ∑ b ∈ Icc 1 X, tailWeight D b := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun _ _ _ => weight_nn _
    _ ≤ (X:ℝ)/D := sum_tail X hd
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)] at hh ⊢
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) X)]

/-- The modulus represents divisibility by small primes other than p and q. -/
structure Frame (p q D M : ℕ) : Prop where
  mp : 0 < M
  pd : p ≤ D
  qd : q ≤ D
  support : ∀ r : ℕ, r.Prime → (r ∣ M ↔ r ≤ D ∧ r ≠ p ∧ r ≠ q)

lemma frame_exists {p q D : ℕ} (hp : p ≤ D) (hq : q ≤ D) : ∃ M : ℕ, Frame p q D M := by
  let F := (primeBox D).filter fun r => r ≠ p ∧ r ≠ q
  have hF : PrimeSet F := fun r h => primeBox_prime D r (mem_filter.mp h).1
  let M := ∏ r ∈ F, r
  have hM : 0 < M := prod_pos fun r h => (hF r h).pos
  refine ⟨M,hM,hp,hq,?_⟩
  intro r hr
  have he : r ∣ M ↔ r ∈ F := by
    rw [← show M.primeFactors = F from Nat.primeFactors_prod hF,Nat.mem_primeFactors]
    simp [hr,hM.ne']
  rw [he]
  simp [F,primeBox,hr,show 1 ≤ r from hr.pos]

lemma Frame.away {p q D M r : ℕ} (hf : Frame p q D M) (hr : r.Prime)
    (h : r = p ∨ r = q ∨ D < r) : Nat.Coprime M r := by
  apply Nat.Coprime.symm
  rw [hr.coprime_iff_not_dvd,hf.support r hr]
  omega

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

lemma tail_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (D : ℕ) :
    tailWeight D (a*b) ≤ tailWeight D a + tailWeight D b := by
  apply weight_cover
  intro p hp
  obtain ⟨h,ht⟩ := mem_filter.mp hp
  obtain ⟨hp,hm,_⟩ := Nat.mem_primeFactors.mp h
  rcases hp.dvd_mul.mp hm with h|h
  · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,ha.ne'⟩,ht⟩)
  · exact Or.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hb.ne'⟩,ht⟩)

lemma prog_box {X M h : ℕ} {U : Finset ℕ} (hu : U ⊆ prog 1 X M h) : U ⊆ Icc 1 X := by
  intro m hm
  have hn := mem_seg.mp (mem_prog.mp (hu hm)).1
  exact mem_Icc.mpr ⟨hn.1,by omega⟩

lemma mult_prog {X M h t : ℕ} {U : Finset ℕ} (hu : U ⊆ prog 1 X M h)
    (hm : 0 < M) (ht : 0 < t) (hc : M.Coprime t) (hX : M*t ≤ X) :
    mass (mult U t) ≤ 2 * X / ((M:ℝ)*t) := by
  have hs : mult U t ⊆ prog 1 X (M*t) (Nat.chineseRemainder hc h 0) := by
    intro m h
    obtain ⟨h,ht⟩ := mem_mult.mp h
    obtain ⟨h,h'⟩ := mem_prog.mp (hu h)
    exact mem_prog.mpr ⟨h,(crt_iff hc).mpr ⟨h',Nat.modEq_zero_iff_dvd.mpr ht⟩⟩
  apply ((mass_mono hs).trans (prog_hi _ _ _ (Nat.mul_pos hm ht))).trans
  push_cast
  have h1 : 1 ≤ (X:ℝ)/((M:ℝ)*t) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hX
  rw [mul_div_assoc]
  linarith only [h1]

def hit (U S : Finset ℕ) (r : ℕ) := S.biUnion fun s => mult U (r*s)

lemma hit_le {U S : Finset ℕ} {r : ℕ} {C : ℝ}
    (h : ∀ s ∈ S, mass (mult U (r*s)) ≤ C / s) : mass (hit U S r) ≤ C * weight S := by
  rw [weight,mul_sum]
  exact mass_cover (f:=fun s => mult U (r*s)) (fun _ hm => mem_biUnion.mp hm)
    fun s hs => by rw [mul_one_div]; exact h s hs

/-- Small-prime compatibility, plus actual failure of eligibility, forces
a large-prime explanation of every missing multiple. -/
lemma blocked {U : Finset ℕ} {X p q D M K r B h : ℕ} (hf : Frame p q D M)
    (hk : D ≤ K) (hr : r.Prime) (hr' : K < r) (hX : M*(r*K) ≤ X)
    (hb : 0 < B) (hbr : Nat.Coprime r B)
    (hu : U ⊆ prog 1 X M h)
    (hc : ∀ m ∈ U, ∀ s : ℕ, s.Prime → s ≤ D → s ∣ B → ¬s ∣ m)
    (hfail : ∀ m ∈ mult U r, ¬ Nat.Coprime m B) :
    mass (mult U r) ≤ (2*X/((M:ℝ)*r)) * tailWeight D B + ((X:ℝ)/r) * tailWeight K B := by
  let S := (largePart D B).filter fun s => s ≤ K
  have hn : ¬r ∣ B := hr.coprime_iff_not_dvd.mp hbr
  have hs : mult U r ⊆ hit U S r ∪ hit U (largePart K B) r := by
    intro m hm
    obtain ⟨hu,hd⟩ := mem_mult.mp hm
    have hex : ∃ s : ℕ, s.Prime ∧ s ∣ m ∧ s ∣ B := by
      by_contra! he
      exact hfail m hm (Nat.coprime_of_dvd he)
    obtain ⟨s,hp,h1,h2⟩ := hex
    have hd' : D < s := lt_of_not_ge fun h => hc m hu s hp h h2 h1
    have hp' : s ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h2,hb.ne'⟩
    have hc' := (Nat.coprime_primes hr hp).mpr (show r ≠ s by rintro rfl; contradiction)
    have h3 := mem_mult.mpr (show m ∈ U ∧ r*s ∣ m from ⟨hu,hc'.mul_dvd_of_dvd_of_dvd hd h1⟩)
    rw [mem_union]
    rcases le_or_gt s K with h4|h4
    · exact Or.inl (mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_filter.mpr ⟨hp',hd'⟩,h4⟩,h3⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hp',h4⟩,h3⟩)
  apply ((mass_mono hs).trans (mass_union_le _ _)).trans
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left (weight_mono (show S ⊆ largePart D B
      from filter_subset _ _)) (by positivity))
    apply hit_le
    intro s h
    obtain ⟨h,hk'⟩ := mem_filter.mp h
    obtain ⟨hs,hl⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primeFactors hs
    have hc' : Nat.Coprime M (r*s) := Nat.coprime_mul_iff_right.mpr
      ⟨hf.away hr (Or.inr (Or.inr (hk.trans_lt hr'))),hf.away hp (Or.inr (Or.inr hl))⟩
    apply (mult_prog hu hf.mp (Nat.mul_pos hr.pos hp.pos) hc'
      ((Nat.mul_le_mul_left M (Nat.mul_le_mul_left r hk')).trans hX)).trans
    push_cast
    exact le_of_eq (by ring)
  · apply hit_le
    intro s _
    have hsub : mult U (r*s) ⊆ mult (Icc 1 X) (r*s) :=
      filter_subset_filter _ (prog_box hu)
    apply ((mass_mono hsub).trans (mult_hi _ _)).trans
    push_cast
    exact le_of_eq (by ring)
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

def pool (A : ℕ → Prop) (M h X : ℕ) := (prog 1 X M h).filter A
def cap (A : ℕ → Prop) (M : ℕ) (f : ℕ → ℕ) :=
  (range M).biUnion fun h => pool A M h (f h)
def holes (A : ℕ → Prop) (M N h X : ℕ) := pool A M h X \ used N
def occurs (A : ℕ → Prop) (N : ℕ) := (Icc 1 N).filter fun i => A (a i)

lemma small_mod {M h n : ℕ} (hh : h < M) : n ≡ h [MOD M] ↔ n%M = h := by
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hh]

@[simp] lemma mem_pool {A : ℕ → Prop} {M h X n : ℕ} :
    n ∈ pool A M h X ↔ (1 ≤ n ∧ n ≤ X) ∧ n ≡ h [MOD M] ∧ A n := by
  simp only [pool,mem_filter,mem_prog,mem_seg]
  rw [show n < 1+X ↔ n ≤ X by omega, and_assoc]

@[simp] lemma mem_occurs {A : ℕ → Prop} {N i : ℕ} :
    i ∈ occurs A N ↔ (1 ≤ i ∧ i ≤ N) ∧ A (a i) := by
  simp only [occurs,mem_filter,mem_Icc]

lemma cap_mem {A : ℕ → Prop} {M n : ℕ} {f : ℕ → ℕ} (hm : 0 < M)
    (hn : 1 ≤ n) (ha : A n) (hf : n ≤ f (n%M)) : n ∈ cap A M f :=
  mem_biUnion.mpr ⟨n%M, mem_range.mpr (Nat.mod_lt _ hm),mem_pool.mpr
    ⟨⟨hn,hf⟩,(small_mod (Nat.mod_lt _ hm)).mpr rfl,ha⟩⟩

lemma mass_cap (A : ℕ → Prop) (M : ℕ) (f : ℕ → ℕ) :
    mass (cap A M f) = ∑ h ∈ range M, mass (pool A M h (f h)) := by
  have hd : Set.PairwiseDisjoint (↑(range M) : Set ℕ) (fun h => pool A M h (f h)) := by
    intro h hh k hk hne
    apply disjoint_left.mpr
    intro m h1 h2
    have eh := (small_mod (mem_range.mp hh)).mp (mem_pool.mp h1).2.1
    have ek := (small_mod (mem_range.mp hk)).mp (mem_pool.mp h2).2.1
    exact hne (eh.symm.trans ek)
  simp only [cap,mass,card_biUnion hd,Nat.cast_sum]

lemma choose_height (A : ℕ → Prop) (M N h X : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ x : ℕ, x ≤ X ∧ mass (holes A M N h x) ≤ t+1 ∧
      (x < X → t ≤ mass (holes A M N h x)) := by
  let P (x : ℕ) := t ≤ mass (holes A M N h x) ∨ x = X
  have hep : ∃ x, P x := ⟨X,Or.inr rfl⟩
  let x := Nat.find hep
  have hx : P x := Nat.find_spec hep
  have hh : x ≤ X := Nat.find_min' hep (Or.inr rfl)
  refine ⟨x,hh,?_,fun h => hx.resolve_right h.ne⟩
  by_cases hx0 : x=0
  · have he : holes A M N h x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      have := (mem_pool.mp (mem_sdiff.mp hn).1).1
      omega
    rw [he,mass_empty]
    positivity
  have hl : mass (holes A M N h (x-1)) < t :=
    lt_of_not_ge fun hl => Nat.find_min hep (show x-1 < x by omega) (Or.inl hl)
  have hs : holes A M N h x ⊆ holes A M N h (x-1) ∪ {x} := by
    intro n h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨⟨ha,hb⟩,hc,hd⟩ := mem_pool.mp h1
    rcases hb.eq_or_lt with he|he
    · exact mem_union.mpr (Or.inr (mem_singleton.mpr he))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨mem_pool.mpr ⟨⟨ha,by omega⟩,hc,hd⟩,h2⟩))
  exact ((mass_mono hs).trans (mass_union_le _ _)).trans (add_le_add hl.le (by simp [mass]))

lemma cap_bound {A : ℕ → Prop} {M N : ℕ} {f : ℕ → ℕ} {t : ℝ} (ht : 1 ≤ t)
    (hf : ∀ h < M, mass (holes A M N h (f h)) ≤ t+1) :
    mass (cap A M f) ≤ mass (occurs A N) + 2*M*t := by
  have hs : cap A M f ⊆ (occurs A N).image a ∪
      (range M).biUnion (fun h => holes A M N h (f h)) := by
    intro m hm
    obtain ⟨h,hh,ha⟩ := mem_biUnion.mp hm
    rw [mem_union]
    by_cases he : m ∈ used N
    · obtain ⟨i,h1,h2,rfl⟩ := mem_used.mp he
      exact Or.inl (mem_image.mpr ⟨i,mem_occurs.mpr ⟨⟨h1,h2⟩,(mem_pool.mp ha).2.2⟩,rfl⟩)
    exact Or.inr (mem_biUnion.mpr ⟨h,hh,mem_sdiff.mpr ⟨ha,he⟩⟩)
  apply ((mass_mono hs).trans (mass_union_le _ _)).trans
  apply add_le_add (mass_image_le _ _)
  apply (mass_cover_const (f:=fun h => holes A M N h (f h)) (s:=range M) (C:=2*t)
    (fun _ hx => mem_biUnion.mp hx) (fun h hh => (hf h (mem_range.mp hh)).trans
      (by linarith only [ht]))).trans
  simp only [mass,card_range]
  exact le_of_eq (by ring)
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

def fits (A : ℕ → Prop) (D M h i : ℕ) :=
  ∀ m : ℕ, A m → m ≡ h [MOD M] → ∀ s : ℕ, s.Prime → s ≤ D → s ∣ blockers i → ¬s ∣ m

/-- A height for each class outside p and q. Apart from a common
exceptional set, a choice for which the class is available cannot
exceed its height. Below the heights almost everything has been used. -/
structure Level (A : ℕ → Prop) (D M N : ℕ) (ε : ℝ) where
  f : ℕ → ℕ
  E : Finset ℕ
  small : mass E ≤ ε * N
  filled : mass (cap A M f) ≤ mass (occurs A N) + ε * N
  ceiling : ∀ i : ℕ, 2 ≤ i → i+3 ≤ N → i+3 ∉ E →
    ∀ h < M, fits A D M h i → a (i+3) ≤ f h

structure Kit (p q D M K N X : ℕ) (R : Finset ℕ) (α : ℝ) : Prop where
  frame : Frame p q D M
  xpos : 0 < X
  dpos : 0 < D
  dk : D ≤ K
  rp : PrimeSet R
  high : ∀ r ∈ R, K < r
  size : ∀ r ∈ R, M*(r*K) ≤ X
  card : mass R ≤ X
  rich : 24/(α/M) ≤ weight R
  small : 0 < α
  base : 1 ≤ (α/M) * X
  lowW : 16/α^2 ≤ D
  highW : 16/(α/M)^2 ≤ K
  tight : mass (late N X) ≤ α * X

def spoil (N X D K M : ℕ) (α : ℝ) := late N X ∪
  (pre N (thick X D α) ∪ pre N (thick X K (α/M)))

variable {p q D M K N X : ℕ} {R : Finset ℕ} {α : ℝ}

lemma Kit.spoil_le (u : Kit p q D M K N X R α) :
    mass (spoil N X D K M α) ≤ 3 * α * X := by
  have ha := u.small
  have hm := u.frame.mp
  have hk := u.dpos.trans_le u.dk
  have h1 := (mass_pre N _).trans (thick_bound u.dpos ha u.lowW X)
  have h2 := (mass_pre N _).trans (thick_bound hk (by positivity) u.highW X)
  have h3 : α / M ≤ α := div_le_self ha.le (by exact_mod_cast hm)
  apply (mass_union_le _ _).trans
  apply (add_le_add u.tight ((mass_union_le _ _).trans (add_le_add h1 h2))).trans
  linarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) X)]

lemma clean {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ N) (hg : i ∉ spoil N X D K M α) :
    a i ∈ Icc 1 X ∧ tailWeight D (a i) ≤ α/16 ∧ tailWeight K (a i) ≤ (α/M)/16 := by
  rw [spoil,mem_union,mem_union] at hg
  have hx : a i ≤ X := le_of_not_gt fun h => hg (Or.inl (mem_late.mpr ⟨⟨hi,hn⟩,h⟩))
  have hy := mem_Icc.mpr ⟨pos hi,hx⟩
  refine ⟨hy,le_of_not_gt ?_,le_of_not_gt ?_⟩
  · intro h
    exact hg (Or.inr (Or.inl (mem_pre.mpr ⟨⟨hi,hn⟩,mem_filter.mpr ⟨hy,h⟩⟩)))
  · intro h
    exact hg (Or.inr (Or.inr (mem_pre.mpr ⟨⟨hi,hn⟩,mem_filter.mpr ⟨hy,h⟩⟩)))

lemma Kit.select {A : ℕ → Prop} {i h x : ℕ} (u : Kit p q D M K N X R α)
    (hi : 2 ≤ i) (hn : i+3 ≤ N)
    (g0 : i ∉ spoil N X D K M α) (g1 : i+1 ∉ spoil N X D K M α)
    (g2 : i+2 ∉ spoil N X D K M α) (g3 : i+3 ∉ spoil N X D K M α)
    (hc : fits A D M h i) (hx : x ≤ X) (hu : x < X → (α/M)*X ≤ mass (holes A M N h x))
    (hg : a i ∉ isolated X (holes A M N h x) R) :
    a (i+3) ≤ x := by
  by_contra! hlarge
  have y0 := clean (by omega) (by omega) g0
  have y1 := clean (by omega) (by omega) g1
  have y2 := clean (by omega) (by omega) g2
  have y3 := clean (by omega) hn g3
  have hb1 : tailWeight D (blockers i) ≤ α/8 := by
    apply (tail_mul (pos (i:=i+1) (by omega)) (pos (i:=i+2) (by omega)) D).trans
    linarith only [y1.2.1,y2.2.1]
  have hb2 : tailWeight K (blockers i) ≤ (α/M)/8 := by
    apply (tail_mul (pos (i:=i+1) (by omega)) (pos (i:=i+2) (by omega)) K).trans
    linarith only [y1.2.2,y2.2.2]
  let U := holes A M N h x
  have hv : (α/M)*X ≤ mass U := hu (hlarge.trans_le (mem_Icc.mp y3.1).2)
  obtain ⟨r,hr,hd,hbig⟩ := unisolated y0.1 hg
  have hpr := u.rp r hr
  have hpos := hpr.pos
  have hcop : Nat.Coprime r (blockers i) := (front i hi).2.of_dvd_left hd
  have hsub : U ⊆ prog 1 X M h := by
    intro m hm
    obtain ⟨⟨h1,h2⟩,he,_⟩ := mem_pool.mp (mem_sdiff.mp hm).1
    exact mem_prog.mpr ⟨mem_seg.mpr ⟨h1,by omega⟩,he⟩
  have hfail : ∀ m ∈ mult U r, ¬Nat.Coprime m (blockers i) := by
    intro m hm hg
    obtain ⟨hm,hd'⟩ := mem_mult.mp hm
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hm
    obtain ⟨⟨h1,h2⟩,_⟩ := mem_pool.mp hm
    exact hx (used_mono (by omega : i+2 ≤ N)
      (taken_factor hi h1 (h2.trans_lt hlarge) hg hpr hd hd'))
  have hclear : ∀ m ∈ U, ∀ s : ℕ, s.Prime → s ≤ D → s ∣ blockers i → ¬s ∣ m := by
    intro m hm
    obtain ⟨_,he,ha⟩ := mem_pool.mp (mem_sdiff.mp hm).1
    exact hc m ha he
  have hlim := blocked u.frame u.dk hpr (u.high r hr) (u.size r hr) (blocks_pos i)
    hcop hsub hclear hfail
  have hlim' := hlim.trans (add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
    (mul_le_mul_of_nonneg_left hb2 (by positivity)))
  have hh := (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ 2*(r:ℝ))).trans_lt
    (hbig.trans_le hlim')
  have hm := u.frame.mp
  have ha := u.small
  have hX := u.xpos
  field_simp at hh
  linarith

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

def shadows (B : Finset ℕ) := B ∪ (shift 1 B ∪ (shift 2 B ∪ shift 3 B))

lemma shadows_bound (B : Finset ℕ) : mass (shadows B) ≤ 4 * mass B := by
  apply (mass_union_le _ _).trans
  apply (add_le_add le_rfl ((mass_union_le _ _).trans (add_le_add (mass_shift_le 1 B)
    ((mass_union_le _ _).trans (add_le_add (mass_shift_le 2 B) (mass_shift_le 3 B)))))).trans
  exact le_of_eq (by ring)

lemma unshadowed {i : ℕ} {B : Finset ℕ} (h : i+3 ∉ shadows B) :
    i ∉ B ∧ i+1 ∉ B ∧ i+2 ∉ B ∧ i+3 ∉ B := by
  simp only [shadows,mem_union,not_or] at h
  exact ⟨fun hx => h.2.2.2 (shift_mem hx),fun hx => h.2.2.1 (shift_mem hx),
    fun hx => h.2.1 (shift_mem hx),h.1⟩

lemma Kit.level {p q D M K N X : ℕ} {R : Finset ℕ} {α ε : ℝ}
    (u : Kit p q D M K N X R α) (hε : 16*α*X ≤ ε*N)
    (A : ℕ → Prop) : Nonempty (Level A D M N ε) := by
  let δ : ℝ := α/M
  have hm := u.frame.mp
  have ha := u.small
  have hd : 0 < δ := by unfold δ; positivity
  have hx := u.xpos
  choose f h1 h2 h3 using fun h => choose_height A M N h X (mul_pos hd
    (show 0 < (X:ℝ) by positivity))
  let V (h : ℕ) := if f h < X then isolated X (holes A M N h (f h)) R else ∅
  have hv (h : ℕ) : mass (V h) ≤ δ*X := by
    unfold V
    split
    · next he =>
      refine isolated_le ?_ hx hd (h3 h he) u.rp u.card u.rich
      intro m hm
      obtain ⟨⟨ha,hb⟩,_⟩ := mem_pool.mp (mem_sdiff.mp hm).1
      exact mem_Icc.mpr ⟨ha,hb.trans (h1 h)⟩
    · rw [mass_empty]; positivity
  let T := (range M).biUnion V
  have ht : mass T ≤ α * X := by
    apply (mass_cover_const (s:=range M) (f:=V) (fun _ h => mem_biUnion.mp h)
      (fun h _ => hv h)).trans
    simp only [mass,card_range,δ]
    exact le_of_eq (by field_simp)
  let B := spoil N X D K M α
  let E := shadows B ∪ shift 3 (pre N T)
  have hE : mass E ≤ ε*N := by
    apply (mass_union_le _ _).trans
    apply (add_le_add (shadows_bound B)
      ((mass_shift_le _ _).trans ((mass_pre _ _).trans ht))).trans
    have hb : mass B ≤ 3*α*X := u.spoil_le
    linarith only [hε,hb,show 0 ≤ α*X by positivity]
  refine ⟨⟨f,E,hE,?_,?_⟩⟩
  · apply (cap_bound u.base (fun h _ => h2 h)).trans
    apply add_le_add le_rfl
    rw [show 2*(M:ℝ)*(α/M*X) = 2*α*X by field_simp]
    linarith only [hε,show 0 ≤ α*X by positivity]
  intro i hi hn hg h hh hc
  obtain ⟨hs,ht⟩ := not_or.mp (mt mem_union.mpr hg)
  obtain ⟨g0,g1,g2,g3⟩ := unshadowed hs
  rcases (h1 h).eq_or_lt with he|he
  · rw [he]
    exact (mem_Icc.mp (clean (by omega) hn g3).1).2
  refine u.select hi hn g0 g1 g2 g3 hc (h1 h) (h3 h) ?_
  intro his
  apply ht
  apply shift_mem
  apply mem_pre.mpr
  refine ⟨⟨by omega,by omega⟩,mem_biUnion.mpr ⟨h,mem_range.mpr hh,?_⟩⟩
  simpa [V,he] using his

/-- Fix the required accuracy first. The modulus and all lower
bounds on the scale are then fixed, independently of the prefix. -/
theorem saturation (p q : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D M Z : ℕ, Frame p q D M ∧ ∀ z N : ℕ, Scale z N → Z ≤ z →
      ∀ A : ℕ → Prop, Nonempty (Level A D M N ε) := by
  obtain ⟨L,Z,hL,hT⟩ := tightness (show 0 < ε/16 by positivity)
  let α := ε/(16*L)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨D₀,hd⟩ := exists_nat_ge (16/α^2)
  let D := D₀ + p + q + 1
  have hD : 0 < D := by unfold D; omega
  obtain ⟨M,hf⟩ := frame_exists (p:=p) (q:=q) (D:=D) (by unfold D; omega) (by unfold D; omega)
  have hm := hf.mp
  obtain ⟨K₀,hk⟩ := exists_nat_ge (16/(α/M)^2)
  let K := K₀+D
  obtain ⟨R,hr,hr',hw⟩ := rich_primes K (24/(α/M))
  obtain ⟨Y,hY⟩ := exists_nat_ge (1/(α/M))
  let B := M*((∑ r ∈ R, r)*K)
  refine ⟨D,M,Z+R.card+B+Y,hf,?_⟩
  intro z N s hz A
  have hn := s.npos
  have hs := s.z_le
  have hl : N ≤ L*N := Nat.le_mul_of_pos_left N hL
  have hε : α * ↑(L*N:ℕ) = ε/16 * N := by
    unfold α
    push_cast
    field_simp
  have h0 : Kit p q D M K N (L*N) R α := by
    refine ⟨hf,Nat.mul_pos hL hn,hD,by unfold K; omega,hr,hr',?_,?_,hw,ha,?_,?_,?_,?_⟩
    · intro r h
      have hlr : r ≤ ∑ t ∈ R, t := single_le_sum (fun t _ => Nat.zero_le t) h
      exact (Nat.mul_le_mul_left M (Nat.mul_le_mul_right K hlr)).trans
        (show B ≤ L*N by omega)
    · unfold mass; exact_mod_cast (show R.card ≤ L*N by omega)
    · rw [mul_comm,← div_le_iff₀ (by positivity)]
      exact hY.trans (Nat.cast_le.mpr (by omega))
    · exact hd.trans (Nat.cast_le.mpr (by unfold D; omega))
    · exact hk.trans (Nat.cast_le.mpr (by unfold K; omega))
    · rw [hε]
      exact hT z N s (by omega)
  exact h0.level (by linarith only [hε]) A
end
end LagThree

namespace LagThree
open Finset
open scoped Classical
noncomputable section

def clear (p q n : ℕ) := ¬p ∣ n ∧ ¬q ∣ n
def onlyP (p q n : ℕ) := p ∣ n ∧ ¬q ∣ n

lemma mass_partition {U V W : Finset ℕ} (h : ∀ m, m ∈ U ↔ m ∈ V ∨ m ∈ W)
    (hd : ∀ m ∈ V, m ∉ W) : mass U = mass V + mass W := by
  rw [show U = V ∪ W from Finset.ext (fun m => (h m).trans mem_union.symm)]
  exact mass_union (disjoint_left.mpr hd)

lemma congr_est {M t : ℕ} (hm : 0 < M) (ht : 0 < t) (hc : M.Coprime t)
    (h X : ℕ) :
    |mass (mult (prog 1 X M h) t) - (X:ℝ)/M/t| ≤ 1 := by
  have he : mult (prog 1 X M h) t = prog 1 X (M*t) (Nat.chineseRemainder hc h 0) := by
    ext m
    rw [mem_mult,mem_prog,mem_prog,crt_iff hc,Nat.modEq_zero_iff_dvd,and_assoc]
  rw [he,div_div,← Nat.cast_mul]
  exact prog_est _ _ _ (Nat.mul_pos hm ht)

lemma occupation (M h X p q : ℕ) (hc : Nat.Coprime p q) :
    let V := prog 1 X M h
    mass (pool (clear p q) M h X) + mass (pool (onlyP p q) M h X) =
      mass V - mass (mult V q) ∧
    mass (pool (onlyP p q) M h X) = mass (mult V p) - mass (mult V (p*q)) := by
  intro V
  have he : mass V = mass (V.filter fun n => ¬q ∣ n) + mass (mult V q) := by
    apply mass_partition
    · intro m
      simp only [mem_filter,mem_mult]
      tauto
    · intro m hm he
      exact (mem_filter.mp hm).2 (mem_mult.mp he).2
  have hh : mass (V.filter fun n => ¬q ∣ n) =
      mass (pool (clear p q) M h X) + mass (pool (onlyP p q) M h X) := by
    apply mass_partition
    · intro m
      simp only [pool,mem_filter,clear,onlyP,V]
      tauto
    · intro m hm he
      exact (mem_pool.mp hm).2.2.1 (mem_pool.mp he).2.2.1
  have hk : mass (mult V p) = mass (pool (onlyP p q) M h X) + mass (mult V (p*q)) := by
    apply mass_partition
    · intro m
      simp only [mult,mem_filter,pool,V,onlyP]
      constructor
      · rintro ⟨hm,hp⟩
        rcases em (q ∣ m) with hq|hq
        · exact Or.inr ⟨hm,hc.mul_dvd_of_dvd_of_dvd hp hq⟩
        · exact Or.inl ⟨hm,hp,hq⟩
      · rintro (⟨hm,hp,_⟩|⟨hm,hpq⟩)
        · exact ⟨hm,hp⟩
        · exact ⟨hm,dvd_trans (dvd_mul_right _ _) hpq⟩
    · intro m hm he
      exact (mem_pool.mp hm).2.2.2 (dvd_trans (dvd_mul_left _ _) (mem_mult.mp he).2)
  exact ⟨by linarith only [he,hh],by linarith only [hk]⟩

/-- All counts are local to a single ordinary residue class. -/
lemma pool_balance {M p q : ℕ} (hm : 0 < M) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hc : p.Coprime q) (hmp : M.Coprime p) (hmq : M.Coprime q) (h X : ℕ) :
    |mass (pool (clear p q) M h X) - ((p:ℝ)-1)*mass (pool (onlyP p q) M h X)| ≤
      2*p + 2 := by
  let V := prog 1 X M h
  obtain ⟨h1,h2⟩ := occupation M h X p q hc
  have ht := (prog_est 1 X h hm)
  have hu := congr_est hm hp.pos hmp h X
  have hv := congr_est hm hq.pos hmq h X
  have hw := congr_est hm (Nat.mul_pos hp.pos hq.pos) (Nat.coprime_mul_iff_right.mpr ⟨hmp,hmq⟩) h X
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hh := mul_le_mul_of_nonneg_left hu hp'.le
  have hi := mul_le_mul_of_nonneg_left hw hp'.le
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',mul_sub,mul_div_cancel₀ _ hp'.ne'] at hh
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',mul_sub,Nat.cast_mul,
    ← div_div,← mul_div_assoc,mul_div_cancel₀ _ hp'.ne'] at hi
  rw [abs_le] at ht hv hh hi ⊢
  constructor <;> linarith only [ht.1,ht.2,hv.1,hv.2,hh.1,hh.2,hi.1,hi.2,h1,
    congrArg (fun x => (p:ℝ)*x) h2]

lemma cap_balance {M p q : ℕ} (hm : 0 < M) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hc : p.Coprime q) (hmp : M.Coprime p) (hmq : M.Coprime q) (f : ℕ → ℕ) :
    |mass (cap (clear p q) M f) - ((p:ℝ)-1)*mass (cap (onlyP p q) M f)| ≤
      M*(2*p + 2) := by
  rw [mass_cap,mass_cap,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : (M:ℝ)*(2*p + 2) = ∑ _h ∈ range M, (2*(p:ℝ)+2) := by simp [mul_add]
  rw [he]
  exact sum_le_sum fun h _ => pool_balance hm hp hq hc hmp hmq h (f h)

lemma clear_comm (p q : ℕ) : clear p q = clear q p := by
  funext n
  exact propext and_comm

lemma Frame.compareQ {p q D M : ℕ} (hf : Frame p q D M) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (f : ℕ → ℕ) :
    ((q:ℝ)-1) * mass (cap (onlyP q p) M f) ≤ mass (cap (clear p q) M f) + M*(2*q+2) := by
  have h := (abs_le.mp (cap_balance hf.mp hq hp ((Nat.coprime_primes hq hp).mpr hpq.ne')
    (hf.away hq (by tauto)) (hf.away hp (by tauto)) f)).1
  rw [clear_comm p q]
  linarith only [h]

lemma Frame.compareP {p q D M : ℕ} (hf : Frame p q D M) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hp2 : p = 2) (f : ℕ → ℕ) :
    mass (cap (clear p q) M f) ≤ mass (cap (onlyP p q) M f) + M*(2*p+2) := by
  have h := (abs_le.mp (cap_balance hf.mp hp hq ((Nat.coprime_primes hp hq).mpr hpq.ne)
    (hf.away hp (by tauto)) (hf.away hq (by tauto)) f)).2
  subst p
  push_cast at *
  linarith only [h]
end
end LagThree

/-! ## Consequences of an eventual cover by two primes -/

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

structure Cover (p q e : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  lt : p < q
  start : 8 ≤ e
  rule : ∀ j : ℕ, e ≤ j+2 → clear p q (a j) → ¬clear p q (a (j+1))

variable {p q e N : ℕ}

lemma separated {p i j : ℕ} (hp : p.Prime) (hi : 2 ≤ i) (hij : i < j)
    (hj : j ≤ i + 2) (hd : p ∣ a i) : ¬p ∣ a j :=
  hp.coprime_iff_not_dvd.mp ((near hi hij hj).of_dvd_left hd)

lemma Cover.q_only (u : Cover p q e) {i : ℕ} (hi : e ≤ i) (hq : q ∣ a i) :
    onlyP q p (a i) := by
  have he := u.start
  refine ⟨hq,?_⟩
  intro hp
  have h (j : ℕ) (h1 : i-2 ≤ j) (h2 : j < i) : clear p q (a j) :=
    ⟨fun hd => separated u.hp (i:=j) (j:=i) (by omega) h2 (by omega) hd hp,
     fun hd => separated u.hq (i:=j) (j:=i) (by omega) h2 (by omega) hd hq⟩
  exact u.rule (i-2) (by omega) (h _ le_rfl (by omega)) (h _ (by omega) (by omega))

lemma Cover.four (u : Cover p q e) {i : ℕ} (hi : e ≤ i) :
    onlyP q p (a i) ∨ onlyP q p (a (i+1)) ∨
      onlyP q p (a (i+2)) ∨ onlyP q p (a (i+3)) := by
  have he := u.start
  by_contra! h
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hn0 : ¬q ∣ a i := fun hd => h0 (u.q_only hi hd)
  have hn1 : ¬q ∣ a (i+1) := fun hd => h1 (u.q_only (by omega) hd)
  have hn2 : ¬q ∣ a (i+2) := fun hd => h2 (u.q_only (by omega) hd)
  have hn3 : ¬q ∣ a (i+3) := fun hd => h3 (u.q_only (by omega) hd)
  by_cases hp : p ∣ a (i+1)
  · exact u.rule (i+2) (by omega)
      ⟨separated u.hp (by omega) (by omega) (by omega) hp,hn2⟩
      ⟨separated u.hp (by omega) (by omega) (by omega) hp,hn3⟩
  have hp0 : p ∣ a i := by
    by_contra h
    exact u.rule i (by omega) ⟨h,hn0⟩ ⟨hp,hn1⟩
  exact u.rule (i+1) (by omega) ⟨hp,hn1⟩
    ⟨separated u.hp (by omega) (by omega) (by omega) hp0,hn2⟩

lemma Cover.q_many (u : Cover p q e) (N : ℕ) :
    (N:ℝ) ≤ e + 3 + 4 * mass (occurs (onlyP q p) N) := by
  let Q := occurs (onlyP q p) N
  have hs : Icc 1 N ⊆ Icc 1 (e+3) ∪ (Q ∪ (shift 1 Q ∪ (shift 2 Q ∪ shift 3 Q))) := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    by_cases h : j ≤ e+3
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨h1,h⟩))
    obtain ⟨i,rfl⟩ := show ∃ i, j = i+3 from ⟨j-3,by omega⟩
    simp only [mem_union]
    right
    rcases u.four (i:=i) (by omega) with hx|hx|hx|hx
    · exact Or.inr (Or.inr (Or.inr (shift_mem (mem_occurs.mpr ⟨⟨by omega,by omega⟩,hx⟩))))
    · exact Or.inr (Or.inr (Or.inl (shift_mem (mem_occurs.mpr ⟨⟨by omega,by omega⟩,hx⟩))))
    · exact Or.inr (Or.inl (shift_mem (mem_occurs.mpr ⟨⟨by omega,by omega⟩,hx⟩)))
    · exact Or.inl (mem_occurs.mpr ⟨⟨by omega,by omega⟩,hx⟩)
  have hh := ((mass_mono hs).trans (mass_union_le _ _)).trans
    (add_le_add le_rfl (shadows_bound Q))
  rw [mass_Icc_one,mass_Icc_one] at hh
  push_cast at hh
  exact hh

def doubles (p q N : ℕ) := (Icc 1 N).filter fun j =>
    ¬clear p q (a j) ∧ ¬clear p q (a (j-1))

lemma mass_shift (d : ℕ) (S : Finset ℕ) : mass (shift d S) = mass S := by
  unfold mass shift
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]

lemma Cover.c_upper (u : Cover p q e) (N : ℕ) :
    2 * mass (occurs (clear p q) N) + mass (doubles p q N) ≤ N + (e:ℝ) + 1 := by
  let C := occurs (clear p q) N
  let J := C.filter fun i => e ≤ i ∧ i < N
  let B := doubles p q N
  have h0 : C ⊆ Icc 1 e ∪ ({N} ∪ J) := by
    intro i hi
    have := (mem_occurs.mp hi).1
    simp only [mem_union,mem_Icc,mem_singleton,J,mem_filter,hi,true_and]
    omega
  have h1 := ((mass_mono h0).trans (mass_union_le _ _)).trans
    (add_le_add le_rfl (mass_union_le _ _))
  rw [mass_Icc_one,show mass ({N} : Finset ℕ) = 1 by simp [mass]] at h1
  have h2 : Disjoint C B := by
    apply disjoint_left.mpr
    intro i hi hb
    exact (mem_filter.mp hb).2.1 (mem_occurs.mp hi).2
  have h3 : Disjoint (shift 1 J) (C ∪ B) := by
    apply disjoint_left.mpr
    intro i hi hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
    rcases mem_union.mp hb with hc|hd
    · exact u.rule j (by omega) (mem_occurs.mp hj).2 (mem_occurs.mp hc).2
    · exact (mem_filter.mp hd).2.2 (by simpa using (mem_occurs.mp hj).2)
  have hs : shift 1 J ∪ (C ∪ B) ⊆ Icc 1 N := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := (mem_filter.mp hj).2.2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
  have hh := mass_mono hs
  rw [mass_union h3,mass_union h2,mass_shift,mass_Icc_one] at hh
  change 2 * mass C + mass B ≤ _
  linarith only [hh,h1]

lemma lanes_sum (p q N : ℕ) :
    mass (occurs (clear p q) N) + mass (occurs (onlyP p q) N) +
      mass (occurs (onlyP q p) N) ≤ N := by
  let C := occurs (clear p q) N
  let P := occurs (onlyP p q) N
  let Q := occurs (onlyP q p) N
  have hc : Disjoint C P := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_occurs.mp hi).2.1 (mem_occurs.mp hj).2.1
  have hq : Disjoint (C ∪ P) Q := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with h|h <;> exact (mem_occurs.mp h).2.2 (mem_occurs.mp hj).2.1
  have hs : C ∪ P ∪ Q ⊆ Icc 1 N :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hh := mass_mono hs
  rw [mass_union hq,mass_union hc,mass_Icc_one] at hh
  exact hh

lemma output_coprime {i : ℕ} (hi : 2 ≤ i) : Nat.Coprime (a (i+3)) (blockers i) :=
  Nat.coprime_mul_iff_right.mpr
    ⟨(near (i:=i+1) (by omega) (by omega) (by omega)).symm,
      (near (i:=i+2) (by omega) (by omega) (by omega)).symm⟩

lemma Frame.fits_class {D M i b : ℕ} {A : ℕ → Prop} (hf : Frame p q D M)
    (hb : Nat.Coprime b (blockers i)) (hp : ∀ m, A m → p ∣ blockers i → ¬p ∣ m)
    (hq : ∀ m, A m → q ∣ blockers i → ¬q ∣ m) : fits A D M (b%M) i := by
  intro m ha he s hs hsd hsb hsm
  by_cases hsp : s=p
  · subst s; exact hp m ha hsb hsm
  by_cases hsq : s=q
  · subst s; exact hq m ha hsb hsm
  have hd := (hf.support s hs).mpr ⟨hsd,hsp,hsq⟩
  have he' : m ≡ b [MOD M] := (small_mod (Nat.mod_lt b hf.mp)).mp he
  exact hs.coprime_iff_not_dvd.mp (hb.of_dvd_left ((he'.dvd_iff hd).mp hsm)) hsb

lemma Frame.fits_C {D M i : ℕ} (hf : Frame p q D M) (hi : 2 ≤ i) :
    fits (clear p q) D M (a (i+3)%M) i :=
  hf.fits_class (output_coprime hi) (fun _ ha _ => ha.1) (fun _ ha _ => ha.2)

lemma Frame.fits_P {D M i b : ℕ} (hf : Frame p q D M) (hb : Nat.Coprime b (blockers i))
    (h1 : ¬p ∣ a (i+1)) (h2 : ¬p ∣ a (i+2)) (hp : p.Prime) :
    fits (onlyP p q) D M (b%M) i :=
  hf.fits_class hb (fun _ _ hd => False.elim ((hp.dvd_mul.mp hd).elim h1 h2)) (fun _ ha _ => ha.2)

lemma mass_split_bad {S B V : Finset ℕ} {f : ℕ → ℕ}
    (hinj : Set.InjOn f ↑S) (h : ∀ i ∈ S, i ∉ B → f i ∈ V) :
    mass S ≤ mass V + mass B := by
  have hs : S ⊆ S \ B ∪ B := by
    intro n hn
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun hb => mem_sdiff.mpr ⟨hn,hb⟩)
  apply ((mass_mono hs).trans (mass_union_le _ _)).trans
  exact add_le_add (mass_inj (f:=f) (fun i hi => h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    (hinj.mono fun i hi => (mem_sdiff.mp hi).1)) le_rfl

lemma Cover.q_bound {D M : ℕ} {ε : ℝ} (u : Cover p q e) (hf : Frame p q D M)
    (v : Level (clear p q) D M N ε) :
    mass (occurs (onlyP q p) N) ≤ mass (cap (onlyP q p) M v.f) + (e + ε*N) := by
  let B := Icc 1 e ∪ v.E
  have he : mass B ≤ e + ε*N := (mass_union_le _ _).trans (add_le_add (mass_Icc_one _).le v.small)
  apply le_trans _ (add_le_add le_rfl he)
  refine mass_split_bad (f:=a) (injective_positive.mono (fun i hi => (mem_occurs.mp hi).1.1)) ?_
  intro j hj hb
  obtain ⟨⟨h1,h2⟩,ha⟩ := mem_occurs.mp hj
  obtain ⟨h3,h4⟩ := not_or.mp (mt mem_union.mpr hb)
  have h5 := u.start
  rw [mem_Icc] at h3
  obtain ⟨i,rfl⟩ := show ∃ i, j = i+3 from ⟨j-3,by omega⟩
  exact cap_mem hf.mp (pos h1) ha (v.ceiling i (by omega) h2 h4 _ (Nat.mod_lt _ hf.mp)
    (hf.fits_C (by omega)))

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

structure Window (p q e D M N : ℕ) (ε : ℝ) where
  u : Cover p q e
  hf : Frame p q D M
  v : Level (clear p q) D M N ε
  w : Level (onlyP p q) D M N ε
  endpts : (e:ℝ) + 3 ≤ ε*N
  rounding : M*(2*(q:ℝ)+2) ≤ ε*N
  tiny : 1000 * (ε*N) < N

variable {p q e D M N : ℕ} {ε : ℝ}

lemma Window.inequality (b : Window p q e D M N ε) {k : ℕ} (hk : k < q) :
    k * mass (occurs (onlyP q p) N) ≤ mass (occurs (clear p q) N) + 2*(k+1:ℝ)*(ε*N) := by
  have h1 := b.u.q_bound b.hf b.v
  have h2 := b.hf.compareQ b.u.hp b.u.hq b.u.lt b.v.f
  have h3 : (k:ℝ) ≤ (q:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hk
  have h4 := mul_le_mul_of_nonneg_right h3 (mass_nn (cap (onlyP q p) M b.v.f))
  have hk' := Nat.cast_nonneg (α:=ℝ) k
  linarith only [b.v.filled,b.rounding,h2,h4,mul_le_mul_of_nonneg_left h1 hk',
    mul_le_mul_of_nonneg_left b.endpts hk',hk']

lemma Window.upper (b : Window p q e D M N ε) :
    2*mass (occurs (clear p q) N) + mass (doubles p q N) ≤ N + ε*N := by
  linarith only [b.u.c_upper N,b.endpts]

lemma Window.lower (b : Window p q e D M N ε) :
    (N:ℝ) ≤ ε*N + 4 * mass (occurs (onlyP q p) N) := by
  linarith only [b.u.q_many N,b.endpts]

lemma Window.small_pair (b : Window p q e D M N ε) : p=2 ∧ q=3 := by
  have hp := b.u.hp.two_le
  have hq := b.u.lt
  by_cases h : 3 < q
  · have hh := b.inequality h
    push_cast at hh
    exfalso
    linarith only [hh,b.lower,b.upper,b.tiny,mass_nn (doubles p q N),
      b.endpts,Nat.cast_nonneg (α:=ℝ) e]
  omega

lemma Window.two (b : Window p q e D M N ε) :
    2 * mass (occurs (onlyP q p) N) ≤ mass (occurs (clear p q) N) + 6*(ε*N) := by
  have h := b.inequality (k:=2) (by have := b.small_pair; omega)
  push_cast at h
  linarith only [h]

lemma Window.few_doubles (b : Window p q e D M N ε) :
    mass (doubles p q N) ≤ 14 * (ε*N) := by
  linarith only [b.lower,b.upper,b.two]

lemma Window.p_bound (b : Window p q e D M N ε) :
    mass (occurs (onlyP p q) N) ≤ mass (occurs (onlyP q p) N) + 7 * (ε*N) := by
  linarith only [b.lower,b.two,lanes_sum p q N]

def back (k : ℕ) (S : Finset ℕ) := S.image fun i => i-k
lemma back_mem {i k : ℕ} {S : Finset ℕ} (h : i+k ∈ S) : i ∈ back k S :=
  mem_image.mpr ⟨i+k,h,Nat.add_sub_cancel _ _⟩
lemma mass_back (S : Finset ℕ) (k : ℕ) : mass (back k S) ≤ mass S := mass_image_le _ _

def Window.discard (b : Window p q e D M N ε) :=
  (Icc 1 e ∪ ({N} ∪ {N-1})) ∪
    ((doubles p q N ∪ back 1 (doubles p q N)) ∪ (back 1 b.w.E ∪ back 2 b.w.E))

lemma Window.discard_bound (b : Window p q e D M N ε) :
    mass b.discard ≤ 31 * (ε*N) := by
  have h1 : mass (Icc 1 e ∪ ({N} ∪ {N-1})) ≤ ε*N := by
    apply (mass_union_le _ _).trans
    apply (add_le_add le_rfl (mass_union_le _ _)).trans
    rw [mass_Icc_one,show mass ({N} : Finset ℕ)=1 by simp [mass],
      show mass ({N-1} : Finset ℕ)=1 by simp [mass]]
    linarith only [b.endpts]
  have h2 := (mass_union_le (doubles p q N) (back 1 (doubles p q N))).trans
    (add_le_add b.few_doubles ((mass_back _ _).trans b.few_doubles))
  have h3 := (mass_union_le (back 1 b.w.E) (back 2 b.w.E)).trans
    (add_le_add ((mass_back _ _).trans b.w.small) ((mass_back _ _).trans b.w.small))
  apply (mass_union_le _ _).trans
  apply (add_le_add h1 ((mass_union_le _ _).trans (add_le_add h2 h3))).trans
  linarith

def Window.centers (b : Window p q e D M N ε) := occurs (onlyP q p) N \ b.discard

lemma Window.center {b : Window p q e D M N ε} {j : ℕ} (h : j ∈ b.centers) :
    8 ≤ j ∧ j+2 ≤ N ∧ onlyP q p (a j) ∧ clear p q (a (j-1)) ∧ clear p q (a (j+1)) ∧
    j+1 ∉ b.w.E ∧ j+2 ∉ b.w.E := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp h
  obtain ⟨⟨h1,h2⟩,hq⟩ := mem_occurs.mp h
  simp only [discard,mem_union,mem_singleton,mem_Icc,not_or] at hn
  obtain ⟨⟨he,ht,ht'⟩,⟨hd,hd'⟩,hE,hE'⟩ := hn
  have he' := b.u.start
  have hj : ¬clear p q (a j) := fun hc => hc.2 hq.1
  refine ⟨by omega,by omega,hq,?_,?_,fun h => hE (back_mem h),fun h => hE' (back_mem h)⟩
  · by_contra h
    exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hj,h⟩)
  · by_contra h
    exact hd' (back_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h,by simpa using hj⟩))

lemma Window.after {b : Window p q e D M N ε} {j : ℕ} (h : j ∈ b.centers) :
    a (j+1) ∈ cap (clear p q) M b.w.f := by
  obtain ⟨hj,hn,hq,h1,h2,h3,_⟩ := center h
  obtain ⟨i,rfl⟩ := show ∃ i, j = i+2 from ⟨j-2,by omega⟩
  have hc := b.hf.fits_P (output_coprime (i:=i) (by omega)) h1.1 hq.2 b.u.hp
  exact cap_mem b.hf.mp (pos (by omega)) h2
    (b.w.ceiling i (by omega) (by omega) h3 _ (Nat.mod_lt _ b.hf.mp) hc)

lemma Window.before {b : Window p q e D M N ε} {j : ℕ} (h : j ∈ b.centers) :
    a (j+2) ≤ b.w.f (a (j-1)%M) := by
  obtain ⟨hj,hn,hq,h1,h2,_,h4⟩ := center h
  obtain ⟨i,rfl⟩ := show ∃ i, j = i+1 from ⟨j-1,by omega⟩
  have hc := b.hf.fits_P (i:=i) (b:=a i) (front i (by omega)).2 hq.2 h2.1 b.u.hp
  exact b.w.ceiling i (by omega) hn h4 _ (Nat.mod_lt _ b.hf.mp) hc

def Window.inside (b : Window p q e D M N ε) :=
  b.centers.filter fun j => a (j-1) ≤ b.w.f (a (j-1)%M)

lemma Window.both_sides (b : Window p q e D M N ε) :
    mass b.centers + mass b.inside ≤ mass (cap (clear p q) M b.w.f) := by
  have hd : Disjoint (shift 1 b.centers) (back 1 b.inside) := by
    apply disjoint_left.mpr
    intro i h1 h2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h1
    obtain ⟨k,hk,he⟩ := mem_image.mp h2
    obtain ⟨h0,_,h1,_⟩ := center hj
    have h2 := (center (mem_filter.mp hk).1).2.2.1
    exact separated b.u.hq (i:=j) (j:=k) (by omega) (by omega) (by omega) h1.1 h2.1
  have he : mass (back 1 b.inside) = mass b.inside := by
    unfold mass back
    rw [card_image_of_injOn]
    intro i hi j hj h
    have := (center (mem_filter.mp hi).1).1
    have := (center (mem_filter.mp hj).1).1
    change i - 1 = j - 1 at h
    omega
  rw [← he,← mass_shift 1 b.centers,← mass_union hd]
  apply mass_inj (f:=a)
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact after hj
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hj,hl⟩ := mem_filter.mp hj
    obtain ⟨h0,_,_,h1,_⟩ := center hj
    exact cap_mem b.hf.mp (pos (by omega)) h1 hl
  · apply injective_positive.mono
    intro i hi
    change 1 ≤ i
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := (center (mem_filter.mp hj).1).1
    omega

lemma Window.inside_bound (b : Window p q e D M N ε) :
    mass b.inside ≤ 40 * (ε*N) := by
  have h1 := b.hf.compareP b.u.hp b.u.hq b.u.lt b.small_pair.1 b.w.f
  have he : (M:ℝ)*(2*p+2) ≤ ε*N := by
    apply le_trans _ b.rounding
    gcongr
    exact b.u.lt.le
  have hs : occurs (onlyP q p) N ⊆ b.centers ∪ b.discard := by
    intro j hj
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hj,h⟩)
  linarith only [b.both_sides,h1,he,b.w.filled,b.p_bound,b.discard_bound,mass_sub hs]

def Window.strong (b : Window p q e D M N ε) := b.centers \ b.inside

lemma Window.strong_spec {b : Window p q e D M N ε} {j : ℕ} (h : j ∈ b.strong) :
    8 ≤ j ∧ a (j+2) ≤ b.w.f (a (j-1)%M) ∧ b.w.f (a (j-1)%M) < a (j-1) := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  exact ⟨(center h).1,before h,lt_of_not_ge fun hx => h' (mem_filter.mpr ⟨h,hx⟩)⟩

lemma Window.strong_many (b : Window p q e D M N ε) {m : ℕ} (hm : m ≤ N) :
    (m:ℝ) ≤ 4 * mass (b.strong ∩ Icc 1 m) + 300 * (ε*N) := by
  have hs : occurs (onlyP q p) m ⊆ (b.strong ∩ Icc 1 m) ∪ (b.discard ∪ b.inside) := by
    intro j hj
    obtain ⟨⟨ha,hb⟩,hq⟩ := mem_occurs.mp hj
    rw [mem_union]
    apply or_iff_not_imp_right.mpr
    intro h
    obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr h)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_occurs.mpr ⟨⟨ha,hb.trans hm⟩,hq⟩,h1⟩,h2⟩,mem_Icc.mpr ⟨ha,hb⟩⟩
  linarith only [b.u.q_many m,b.endpts,b.discard_bound,b.inside_bound,mass_sub hs,
    mass_union_le b.discard b.inside,Nat.cast_nonneg (α:=ℝ) e]

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

def band (M L m : ℕ) (f : ℕ → ℕ) :=
  (range M).filter fun h => m < 32*f h ∧ f h ≤ L*m

def region (M L m : ℕ) (f : ℕ → ℕ) :=
  (band M L m f).biUnion fun h => prog 1 (L*m) M h

lemma region_upper {M L m : ℕ} (hm : 0 < M) (hL : 1 ≤ L) (h : M ≤ m) (f : ℕ → ℕ) :
    mass (region M L m f) ≤ mass (band M L m f) * (2*L*m/(M:ℝ)) := by
  apply mass_cover_const (s:=band M L m f) (f:=fun h => prog 1 (L*m) M h)
    (fun _ h => mem_biUnion.mp h)
  intro t _
  apply (prog_hi _ _ _ hm).trans
  have h1 : 1 ≤ ((L*m:ℕ):ℝ)/M := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h.trans (Nat.le_mul_of_pos_left m hL)
  calc
    _ ≤ 2*(((L*m:ℕ):ℝ)/M) := by linarith only [h1]
    _ = _ := by push_cast; ring

variable {p q e D M N m L : ℕ} {ε : ℝ}

lemma Window.region_cover (b : Window p q e D M N ε) (m L : ℕ) :
    b.strong ∩ Icc 1 m ⊆ shift 1 (pre m (region M L m b.w.f)) ∪
      (shift 1 (late m (L*m)) ∪ back 2 (pre (m+2) (Icc 1 (m/32)))) := by
  intro j hj
  obtain ⟨hj,hm⟩ := mem_inter.mp hj
  obtain ⟨_,hm⟩ := mem_Icc.mp hm
  obtain ⟨h1,h2,h3⟩ := strong_spec hj
  have hh : j-1+1=j := by omega
  have hy : 1 ≤ a (j-1) := pos (by omega)
  simp only [mem_union]
  by_cases hl : L*m < a (j-1)
  · right; left
    exact mem_image.mpr ⟨j-1,mem_late.mpr ⟨⟨by omega,by omega⟩,hl⟩,hh⟩
  by_cases hs : a (j+2) ≤ m/32
  · exact Or.inr (Or.inr (back_mem (mem_pre.mpr
      ⟨⟨by omega,by omega⟩,mem_Icc.mpr ⟨pos (by omega),hs⟩⟩)))
  left
  refine mem_image.mpr ⟨j-1,mem_pre.mpr ⟨⟨by omega,by omega⟩,?_⟩,hh⟩
  have hmod := Nat.mod_lt (a (j-1)) b.hf.mp
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr hmod,by omega,by omega⟩,
    mem_prog.mpr ⟨mem_seg.mpr ⟨hy,by omega⟩,(small_mod hmod).mpr rfl⟩⟩

lemma Window.one_band (b : Window p q e D M N ε) (hL : 1 ≤ L) (hm : M ≤ m)
    (hn : m ≤ N) (he : 1200 * (ε*N) ≤ m)
    (ht : count m L ≤ (1:ℝ)/100*m) :
    (M:ℝ) ≤ 16 * L * mass (band M L m b.w.f) := by
  have h0 : 0 < m := b.hf.mp.trans_le hm
  have h1 := (mass_shift_le 1 (pre m (region M L m b.w.f))).trans (mass_pre _ _)
  have h2 := (mass_shift_le 1 (late m (L*m))).trans ht
  have h3 : mass (back 2 (pre (m+2) (Icc 1 (m/32)))) ≤ (m:ℝ)/32 := by
    apply ((mass_back _ _).trans (mass_pre _ _)).trans
    rw [mass_Icc_one]
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self m 32
  have h4 := ((mass_mono (b.region_cover m L)).trans (mass_union_le _ _)).trans
    (add_le_add h1 ((mass_union_le _ _).trans (add_le_add h2 h3)))
  have hh : (m:ℝ)/8 ≤ mass (region M L m b.w.f) := by
    linarith only [h4,b.strong_many hn,he,Nat.cast_nonneg (α:=ℝ) m]
  have h5 := hh.trans (region_upper b.hf.mp hL hm _)
  have h6 := b.hf.mp
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h5
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  linarith only [h5]

lemma separate_bands {M L n : ℕ} (hl : 1 ≤ L) (f : ℕ → ℕ) {i j : ℕ}
    (h : i < j) : Disjoint (band M L ((32*L)^i*n) f) (band M L ((32*L)^j*n) f) := by
  have hr : 1 ≤ 32*L := by omega
  have ht : 32*(L*((32*L)^i*n)) ≤ (32*L)^j*n := by
    calc
      _ = (32*L)^(i+1)*n := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr h)
  apply disjoint_left.mpr
  intro t hi hj
  have h1 := (mem_filter.mp hi).2.2
  have h2 := (mem_filter.mp hj).2.1
  omega

lemma pigeon (M L n : ℕ) (hm : 0 < M) (hl : 1 ≤ L) (f : ℕ → ℕ)
    (hb : ∀ j < 32*L, (M:ℝ) ≤ 16 * L * mass (band M L ((32*L)^j*n) f)) : False := by
  let F (j : ℕ) := band M L ((32*L)^j*n) f
  let J := range (32*L)
  have hd : Set.PairwiseDisjoint (↑J : Set ℕ) F := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact separate_bands hl f h
    · exact (separate_bands hl f h).symm
  have hs : J.biUnion F ⊆ range M := by
    intro x hx
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h1 := mass_mono hs
  simp only [mass,card_biUnion hd,Nat.cast_sum,card_range] at h1
  have h2 : ∑ _j ∈ J, (M:ℝ) ≤ ∑ j ∈ J, 16 * L * mass (F j) :=
    sum_le_sum fun j hj => hb j (mem_range.mp hj)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h2
  have hJ : J.card = 32 * L := card_range _
  rw [hJ] at h2
  push_cast at h2
  change ∑ j ∈ J, mass (F j) ≤ (M:ℝ) at h1
  have hh := h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  linarith only [hh,show (0:ℝ) < L*M by positivity]

end
end LagThree

namespace LagThree
open Finset
open scoped Classical
open OMA.S_oeis_a247225 (a)
noncomputable section

/-- An earlier epoch and a later one cannot use the same class for
the plentiful centers with a high successor and a low predecessor.
All constants in the saturation argument are chosen *after* fixing
the finite set of epochs. -/
theorem no_cover {p q e : ℕ} (u : Cover p q e) : False := by
  obtain ⟨L,Z,hL,hT⟩ := tightness (show (0:ℝ) < 1/100 by norm_num)
  let A := (32*L)^(32*L)
  have hA : 0 < A := by unfold A; positivity
  let ε : ℝ := 1/(2400*A)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨D,M,B,hf,hs⟩ := saturation p q he
  obtain ⟨H,hh⟩ := exists_nat_ge (((e:ℝ)+3 + M*(2*q+2:ℝ))/ε)
  obtain ⟨n,z,hz,hn,hboth⟩ := common_scale A (Z+B+M+H+1)
  have hn0 : 0 < n := by omega
  let N := A*n
  have hnN : n ≤ N := Nat.le_mul_of_pos_left _ hA
  have hN : Scale z N := hboth A hA le_rfl
  have hb : (e:ℝ)+3 + M*(2*q+2:ℝ) ≤ ε*N := by
    rw [mul_comm ε,← div_le_iff₀ he]
    exact hh.trans (Nat.cast_le.mpr (by omega))
  have heN : 2400*(ε*N) = n := by
    unfold N ε
    push_cast
    field_simp
  obtain ⟨v⟩ := hs z N hN (by omega) (clear p q)
  obtain ⟨w⟩ := hs z N hN (by omega) (onlyP p q)
  have hnn : (n:ℝ) ≤ N := by exact_mod_cast hnN
  have hnp : (0:ℝ) < n := by positivity
  let b : Window p q e D M N ε :=
    ⟨u,hf,v,w,by linarith only [hb,show (0:ℝ) ≤ M*(2*q+2:ℝ) by positivity],
      by linarith only [hb,Nat.cast_nonneg (α:=ℝ) e],by linarith only [hnn,hnp,heN]⟩
  apply pigeon M L n hf.mp hL b.w.f
  intro j hj
  have hra : 1 ≤ 32*L := by omega
  have hr : 1 ≤ (32*L)^j := one_le_pow₀ hra
  have hrA : (32*L)^j ≤ A := Nat.pow_le_pow_right hra hj.le
  have hn' : n ≤ (32*L)^j*n := Nat.le_mul_of_pos_left _ hr
  have hrN : (32*L)^j*n ≤ N := Nat.mul_le_mul_right _ hrA
  have ht := hT z _ (hboth _ hr hrA) (by omega)
  apply b.one_band hL (by omega) hrN _ ht
  have hc : (n:ℝ) ≤ ↑((32*L)^j*n:ℕ) := by exact_mod_cast hn'
  linarith only [hc,heN,hnp]

/-- No missing-value hypothesis is needed. -/
theorem escape (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (N : ℕ) :
    ∃ i ≥ N, Nat.Coprime (p*q) (a i) ∧ Nat.Coprime (p*q) (a (i+1)) := by
  by_contra! h
  apply no_cover (p:=p) (q:=q) (e:=N+8)
  refine ⟨hp,hq,hpq,by omega,?_⟩
  have good (m : ℕ) (hc : clear p q m) : Nat.Coprime (p*q) m :=
    Nat.coprime_mul_iff_left.mpr
      ⟨hp.coprime_iff_not_dvd.mpr hc.1,hq.coprime_iff_not_dvd.mpr hc.2⟩
  intro j hj h1 h2
  exact h j (by omega) (good _ h1) (good _ h2)
end
end LagThree

theorem OMA.solution : OMA.R_oeis_a247225_R1_H1_R1.H1 := by
  intro p q _ _ hp hq hpq _ _ _
  exact LagThree.escape p q hp hq hpq
