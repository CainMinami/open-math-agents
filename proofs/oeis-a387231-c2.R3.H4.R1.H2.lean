import OMAReductions.R_oeis_a387231_c2_R3_H4_R1

/-!
# A387231, descent with a moving cutoff

We use the paired-interval argument developed in our companion proof
of the fixed-distance estimate, H3. We reprove the needed parts here.
The prime-counting bound is adapted from @ordinarybob's proof of R3.H3.
The classification and greedy-sequence lemmas build on @Tina-Sprant's R3.
The corresponding sources are identified where those arguments occur.

There are two changes specific to H2. First, the smallest external prime
of any product with two external prime factors is at most 4T. Thus the
new cutoff can be capped at 4T for the rows we count. Any two-prime
product missed during the change of cutoff belongs to the same pool
as the exceptional predecessors and successors. The pool vanishes when
the reduced cutoff reaches 4T. Below that point Chebyshev's bound gives
an acceptable power of the reciprocal distance.

Second, choose the lower prime cutoff as a fixed positive power of T.
This gives uniform savings on the products with just one external prime.
The estimate for very short distances follows from the cap on all values.
-/


/-! ## 1. Reciprocals in a prime interval -/

/-! A quantitative elementary form of divergence of the sum over primes.
The exponent in the upper limit is intentionally coarse. -/
namespace Rise
open Finset Nat

lemma first_prod (n : ℕ) : ∏ i ∈ Icc 1 n, i = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [e, prod_insert (by simp), ih, factorial_succ]

lemma low_val {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    k ≤ 4 * ((p-1) * k.factorial.factorization p) := by
  have h := (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).2
    (factorial_dvd_factorial (mul_div_le k p)) p
  rw [factorization_factorial_mul hp] at h
  have hl : k/p ≤ k.factorial.factorization p := (Nat.le_add_left _ _).trans h
  have hb : p ≤ p * (k/p) := Nat.le_mul_of_pos_right _ (Nat.div_pos hpk hp.pos)
  have hc := mod_lt k hp.pos
  have hd := div_add_mod k p
  have hi := hp.two_le
  calc
    k ≤ 2*p * (k/p) := by rw [mul_assoc]; omega
    _ ≤ 4*(p-1) * k.factorial.factorization p :=
      Nat.mul_le_mul (by omega) hl
    _ = _ := by ring

lemma smooth_prod_dvd {k X : ℕ} {F : Finset ℕ} (hF : F ⊆ smoothNumbersUpTo X k) :
    (∏ i ∈ F, i)^k ∣ k.factorial^(4*X) := by
  have hmem : ∀ n ∈ F, n ≤ X ∧ n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, p < k := by
    intro n hn
    simpa only [mem_smoothNumbersUpTo, mem_smoothNumbers] using hF hn
  have h0 : ∏ i ∈ F, i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hmem i hi).2.1
  have hd : (∏ i ∈ F, i) ∣ X.factorial := by
    rw [← first_prod]
    refine prod_dvd_prod_of_subset _ _ _ ?_
    intro n hn
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hmem n hn).2.1, (hmem n hn).1⟩
  rw [← factorization_le_iff_dvd (pow_ne_zero _ h0) (pow_ne_zero _ (factorial_ne_zero _)),
    factorization_pow, factorization_pow, Finsupp.le_def]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hdv : p ∣ ∏ i ∈ F, i
  · by_cases hp : p.Prime
    · obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdv
      have hpk := (hmem i hi).2.2 p ((mem_primeFactorsList (hmem i hi).2.1).mpr ⟨hp,hpi⟩)
      have hfac := (factorization_le_iff_dvd h0 (factorial_ne_zero _)).mpr hd p
      have h2 := hp.two_le
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
      calc
        _ ≤ (p-1) * (k * X.factorial.factorization p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
        _ = k * ((p-1) * X.factorial.factorization p) := by ring
        _ ≤ k * X := by rw [sub_one_mul_factorization_factorial hp]; gcongr; omega
        _ ≤ 4 * ((p-1) * k.factorial.factorization p) * X :=
          Nat.mul_le_mul_right _ (low_val hp hpk.le)
        _ = _ := by ring
    · simp [factorization_eq_zero_of_not_prime _ hp]
  · simp [factorization_eq_zero_of_not_dvd hdv]

lemma smooth_half (k : ℕ) (hk : 2 ≤ k) :
    2 * (smoothNumbersUpTo (k^40) k).card ≤ k^40 := by
  let X := k^40
  let F := smoothNumbersUpTo X k
  let U := F.filter (k^20 ≤ ·)
  have hu : (k^(20*U.card))^k ≤ (k^k)^(4*X) := by
    calc
      _ = (∏ _i ∈ U, k^20)^k := by rw [prod_const, pow_mul]
      _ ≤ (∏ i ∈ U, i)^k := by
        gcongr
        exact (mem_filter.mp ‹_ ∈ U›).2
      _ ≤ k.factorial^(4*X) := le_of_dvd (by positivity) (smooth_prod_dvd (filter_subset _ F))
      _ ≤ _ := Nat.pow_le_pow_left (factorial_le_pow _) _
  rw [← pow_mul, ← pow_mul, mul_comm k (4*X)] at hu
  have hcard := Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right hk).mp hu) (by omega : 0 < k)
  have hl : (F.filter (¬ k^20 ≤ ·)).card ≤ k^20 := by
    apply le_trans (b := (range (k^20)).card) _ (card_range _).le
    apply card_le_card
    exact fun i hi => mem_range.mpr (not_le.mp (mem_filter.mp hi).2)
  have hf := Finset.card_filter_add_card_filter_not (s := F) (fun i => k^20 ≤ i)
  have hx : 4*k^20 ≤ X := by
    have he : 4 ≤ k^20 := calc
      _ = 2^2 := by decide
      _ ≤ k^2 := Nat.pow_le_pow_left hk _
      _ ≤ k^20 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ ≤ k^20*k^20 := Nat.mul_le_mul_right _ he
      _ = _ := (pow_add k 20 20).symm
  change 2 * F.card ≤ X
  change U.card + _ = _ at hf
  omega

noncomputable def weight (F : Finset ℕ) : ℝ := ∑ p ∈ F, 1 / (p:ℝ)

lemma weight_nn (F : Finset ℕ) : 0 ≤ weight F := by unfold weight; positivity

lemma weight_mono {F G : Finset ℕ} (h : F ⊆ G) : weight F ≤ weight G :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma prime_weight (k : ℕ) (hk : 2 ≤ k) :
    1/2 ≤ weight (primesBelow (k^40+1) \ primesBelow k) := by
  have h := smooth_half k hk
  have hr : k^40 ≤ 2*(roughNumbersUpTo (k^40) k).card := by
    have := smoothNumbersUpTo_card_add_roughNumbersUpTo_card (k^40) k
    omega
  have hr' : (k:ℝ)^40 ≤ 2*((roughNumbersUpTo (k^40) k).card : ℝ) := by exact_mod_cast hr
  have hub := roughNumbersUpTo_card_le' (k^40) k
  rw [Nat.cast_pow] at hub
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^40 by positivity)
  unfold weight
  linarith

def window (k R : ℕ) := primesBelow (R+1) \ primesBelow (k+1)

lemma mem_window {k R p : ℕ} : p ∈ window k R ↔ k < p ∧ p ≤ R ∧ p.Prime := by
  simp only [window, mem_sdiff, mem_primesBelow]
  grind

lemma many_primes (h : ℕ) : ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 2 ≤ k → (h:ℝ)/2 ≤ weight (window k (k^d)) := by
  induction h with
  | zero => exact ⟨1, by decide, fun k _ => by simpa using weight_nn (window k k)⟩
  | succ n ih =>
    obtain ⟨d,hd,H⟩ := ih
    refine ⟨d*80, by positivity, ?_⟩
    intro k hk
    let r := k^d
    have hr : 2 ≤ r := hk.trans (Nat.le_self_pow hd.ne' _)
    have hv : (r+1)^40 ≤ k^(d*80) := by
      calc
        _ ≤ (r^2)^40 := Nat.pow_le_pow_left (by nlinarith) _
        _ = _ := by rw [← pow_mul, pow_mul k d 80]
    let F := primesBelow ((r+1)^40+1) \ primesBelow (r+1)
    have hdj : Disjoint (window k r) F := by
      rw [disjoint_left]
      exact fun p hp he => (mem_sdiff.mp he).2 (mem_sdiff.mp hp).1
    have hs : window k r ∪ F ⊆ window k (k^(d*80)) := by
      intro p hp
      rw [mem_window]
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨a,b,c⟩ := mem_window.mp hp
        exact ⟨a,b.trans (Nat.pow_le_pow_right (by omega) (by omega : d ≤ d*80)),c⟩
      · obtain ⟨a,b,c⟩ := (mem_window (k:=r) (R:=(r+1)^40)).mp hp
        have hkr : k ≤ r := Nat.le_self_pow hd.ne' _
        exact ⟨by omega,by omega,c⟩
    have hl := weight_mono hs
    have he : weight (window k r ∪ F) = weight (window k r) + weight F := sum_union hdj
    rw [he] at hl
    have hf : 1/2 ≤ weight F := prime_weight (r+1) (by omega)
    push_cast
    linarith [show (n:ℝ)/2 ≤ weight (window k r) from H k hk]
end Rise

/-! ## 2. Finite counts and progressions -/

namespace Rise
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
end Rise

/-! ## 3. A finite sieve for arbitrary residue classes -/

namespace Rise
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
end Rise

/-! ## 4. Uniform bounds for thin subsets -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

lemma reciprocal_le {p : ℕ} (hp : p.Prime) : 1/(p:ℝ) ≤ 1 := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  exact (one_div_le_one_div_of_le (by norm_num) a).trans (by norm_num)

lemma crop {F : Finset ℕ} (hF : PrimeSet F) {u : ℝ} (hu : 0 < u) (hw : u ≤ weight F) :
    ∃ E ⊆ F, u ≤ weight E ∧ weight E ≤ u + 1 := by
  let Q := F.powerset.filter fun E => u ≤ weight E
  have hQ : Q.Nonempty := ⟨F, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl F),hw⟩⟩
  obtain ⟨E,hE,hmin⟩ := exists_min_image Q Finset.card hQ
  obtain ⟨es, he⟩ := mem_filter.mp hE
  have hs := mem_powerset.mp es
  refine ⟨E,hs,he,?_⟩
  have hen : E.Nonempty := by
    by_contra! h
    rw [h] at he
    simp [weight] at he
    linarith
  obtain ⟨p,hp⟩ := hen
  have hsmall : weight (E.erase p) < u := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (hmin (E.erase p)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p E).trans hs),h⟩))
  have heq : weight (E.erase p) + 1/(p:ℝ) = weight E :=
    sum_erase_add E (fun q => 1/(q:ℝ)) hp
  linarith [reciprocal_le (hF p (hs hp))]

lemma density_exp {F : Finset ℕ} (hF : PrimeSet F) :
    density F ≤ (Real.exp (weight F))⁻¹ := by
  rw [← Real.exp_neg,weight,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod (fun p hp => sub_nonneg.mpr (reciprocal_le (hF p hp))) ?_
  intro p _
  linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]

lemma density_inv {F : Finset ℕ} (hF : PrimeSet F) :
    density F ≤ 1/(weight F + 1) := by
  rw [one_div]
  exact (density_exp hF).trans (one_div_le_one_div_of_le
    (show 0 < weight F + 1 by linarith [weight_nn F]) (Real.add_one_le_exp _) |>.trans
      (by simp [one_div]) |>.trans' (by simp [one_div]))

lemma density_small {F : Finset ℕ} (hF : PrimeSet F) (hw : 5 ≤ weight F) :
    density F ≤ 1/100 := by
  have e : 100 ≤ Real.exp (weight F) := by
    calc
      100 ≤ (2.7 : ℝ)^5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp ((5:ℕ)*1) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by simpa using hw)
  exact (density_exp hF).trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) e)

lemma density_gain {F : Finset ℕ} (hF : PrimeSet F) (hw : weight F ≤ 6) :
    weight F ≤ 7*(1-density F) := by
  have h := density_inv hF
  have h0 := weight_nn F
  have ht : density F * (weight F+1) ≤ 1 := (le_div_iff₀ (by linarith : 0 < weight F+1)).mp h
  nlinarith [(density_bounds hF).2]

lemma window_primes (S R : ℕ) : PrimeSet (window S R) :=
  fun _p hp => (mem_window.mp hp).2.2

lemma bound_mass {F : Finset ℕ} {R : ℕ} (hF : PrimeSet F) (h : ∀ p ∈ F, p ≤ R) :
    mass F ≤ R := by
  rw [← mass_Icc_one]
  apply mass_mono
  exact fun p hp => mem_Icc.mpr ⟨(hF p hp).pos,h p hp⟩

def blind (a L d v S R r j : ℕ) :=
    (prog a L d v).filter fun n => ∀ p ∈ window S R, p ≠ r → ¬ r*n ≡ j [MOD p]

lemma shift_residue {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : p ≠ r) (j : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD p] → r*n ≡ j [MOD p] := by
  have hc := (Nat.coprime_primes hr hp).mpr (Ne.symm hne)
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  have h1 : r*k ≡ 1 [MOD p] := hk.trans (Nat.mod_eq_of_lt hp.one_lt).symm
  refine ⟨k*j,fun n hn => (hn.mul_left r).trans ?_⟩
  simpa [Nat.mul_assoc] using h1.mul_right j

lemma blind_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ H k : ℕ, 0 < k ∧ ∀ a L d v S R r j : ℕ, 0 < d → d ∣ r → r.Prime →
      (H:ℝ) ≤ weight (window S R) →
      mass (blind a L d v S R r j) ≤ δ*((L:ℝ)/d) + ((R:ℝ)+1)^k := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2/δ)
  have hh0 : 0 < (h:ℝ) := lt_trans (by positivity : (0:ℝ) < 2/δ) hh
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    ((FloorSemiring.tendsto_pow_div_factorial_atTop ((h:ℝ)+1)).eventually_lt_const
      (show 0 < δ/2 by positivity))).exists
  change ((h:ℝ)+1)^k/k.factorial < δ/2 at hk'
  refine ⟨h+1,k,hk,?_⟩
  intro a L d v S R r j hd hdr hr hw
  let Q := window S R
  have hQ : PrimeSet Q := window_primes _ _
  have hE : PrimeSet (Q.erase r) := fun p hp => hQ p (mem_of_mem_erase hp)
  have hwe : (h:ℝ) ≤ weight (Q.erase r) := by
    push_cast at hw
    by_cases hrQ : r ∈ Q
    · have he : weight (Q.erase r) + 1/(r:ℝ) = weight Q :=
        sum_erase_add Q (fun p => 1/(p:ℝ)) hrQ
      change _ ≤ weight Q at hw
      linarith [reciprocal_le hr]
    · rw [erase_eq_of_notMem hrQ]
      change _ ≤ weight Q at hw
      linarith
  obtain ⟨F,hs,hl,hu⟩ := crop hE hh0 hwe
  have hF : PrimeSet F := fun p hp => hE p (hs hp)
  have hc : independent d F := fun p hp => Nat.Coprime.of_dvd_left hdr
    ((Nat.coprime_primes hr (hF p hp)).mpr (mem_erase.mp (hs hp)).1.symm)
  have hf : ∀ p ∈ F, ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD p] → r*n ≡ j [MOD p] :=
    fun p hp => shift_residue hr (hF p hp) (mem_erase.mp (hs hp)).1 j
  choose! b hb using hf
  have hsub : blind a L d v S R r j ⊆ sift a L d v b F := by
    intro n hn
    obtain ⟨hnv,hsn⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnv, ?_⟩
    intro p hp he
    obtain ⟨h1,h2⟩ := mem_erase.mp (hs hp)
    exact hsn p h2 h1 (hb p hp n he)
  have ds : density F ≤ δ/2 := by
    have ht : 2 < (h:ℝ) * δ := (div_lt_iff₀ hδ).mp hh
    refine (density_inv hF).trans ?_
    apply (div_le_iff₀ (show 0 < weight F+1 by linarith)).mpr
    nlinarith
  have ts : weight F^k/k.factorial ≤ δ/2 := by
    apply le_trans _ hk'.le
    have := weight_nn F
    gcongr
  have hm : mass F ≤ R := bound_mass hF fun p hp =>
    (mem_window.mp (mem_of_mem_erase (hs hp))).2.1
  have hsieve := (abs_le.mp (sift_est a L b hF d v k hd hc)).2
  have em : (mass F+1)^k ≤ ((R:ℝ)+1)^k := by have := mass_nn F; gcongr
  have hl0 : 0 ≤ (L:ℝ)/d := by positivity
  apply (mass_mono hsub).trans
  linarith [mul_le_mul_of_nonneg_left ds hl0,mul_le_mul_of_nonneg_left ts hl0]

lemma blind_fixed (δ : ℝ) (hδ : 0 < δ) (S : ℕ) (hs : 2 ≤ S) :
    ∃ R C : ℕ, S ≤ R ∧ ∀ a L d v r j : ℕ, 0 < d → d ∣ r → r.Prime →
      mass (blind a L d v S R r j) ≤ δ*((L:ℝ)/d) + C := by
  obtain ⟨H,k,_,hb⟩ := blind_bound δ hδ
  obtain ⟨w,hw,hwt⟩ := many_primes (2*H)
  have hz : (H:ℝ) ≤ weight (window S (S^w)) := by
    have := hwt S hs
    push_cast at this
    linarith
  refine ⟨S^w, (S^w+1)^k, Nat.le_self_pow hw.ne' _,?_⟩
  intro a L d v r j hd hdr hr
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hb a L d v S (S^w) r j hd hdr hr hz
end
end Rise

/-! ## 5. The fraction of a block covered -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

def hit (F : Finset ℕ) (n : ℕ) := ∃ p ∈ F, p ∣ n
def covered (a L d v : ℕ) (F : Finset ℕ) := (prog a L d v).filter (hit F)

lemma hit_mono {E F : Finset ℕ} (h : E ⊆ F) {n : ℕ} (hn : hit E n) : hit F n := by
  obtain ⟨p,hp,hd⟩ := hn
  exact ⟨p,h hp,hd⟩

lemma split_covered (a L d v : ℕ) (F : Finset ℕ) :
    mass (covered a L d v F) + mass (sift a L d v (fun _ => 0) F) =
      mass (prog a L d v) := by
  have e : sift a L d v (fun _ => 0) F = (prog a L d v).filter fun n => ¬ hit F n := by
    ext n
    simp only [sift,mem_filter,pass,hit, Nat.modEq_zero_iff_dvd,not_exists,not_and]
  rw [e]
  exact mass_filter_add _ _

lemma order_small {F : Finset ℕ} {R : ℕ} (hF : PrimeSet F) (h : ∀ p ∈ F, p ≤ R)
    (hne : F.Nonempty) : 1 ≤ ((R:ℝ)+1) * weight F := by
  obtain ⟨p,hp⟩ := hne
  have he : weight {p} ≤ weight F := weight_mono (singleton_subset_iff.mpr hp)
  simp only [weight,sum_singleton] at he
  have h1 : 0 < (p:ℝ) := by exact_mod_cast (hF p hp).pos
  have hr : (p:ℝ) ≤ R := by exact_mod_cast h p hp
  calc
    _ = (p:ℝ) * (1/p) := by field_simp
    _ ≤ _ := by gcongr
                · linarith
                · exact he

lemma order_fact {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 6) :
    w^60 / (60 : ℕ).factorial ≤ w / 10000 := by
  have hs : (6:ℝ)^59 / (60:ℕ).factorial ≤ 1/10000 := by
    have he : 10000 * 6^59 ≤ (60:ℕ).factorial := by decide
    have he' : (10000:ℝ)*6^59 ≤ ((60:ℕ).factorial:ℝ) := by exact_mod_cast he
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    _ = w * (w^59 / (60:ℕ).factorial) := by ring
    _ ≤ w * (6^59 / (60:ℕ).factorial) := by gcongr
    _ ≤ w * (1/10000) := mul_le_mul_of_nonneg_left hs hw
    _ = _ := by ring

lemma cover_est {F : Finset ℕ} {R L d : ℕ} (a v : ℕ) (hF : PrimeSet F)
    (h : ∀ p ∈ F, p ≤ R) (hd : 0 < d) (hc : independent d F)
    (hw : weight F ≤ 6) (hs : 10000*((R:ℝ)+1)^61 ≤ (L:ℝ)/d) :
    |mass (covered a L d v F) - (L:ℝ)/d * (1-density F)| ≤
       (L:ℝ)/d * weight F / 1000 := by
  by_cases hne : F.Nonempty
  · let U := (L:ℝ)/d
    have h0 : 0 ≤ U := by unfold U; positivity
    have hb : (mass F+1)^60 ≤ U*weight F/10000 := by
      have hmm := bound_mass hF h
      have hw0 := weight_nn F
      calc
        _ ≤ ((R:ℝ)+1)^60 := by have := mass_nn F; gcongr
        _ = ((R:ℝ)+1)^60*1 := (mul_one _).symm
        _ ≤ ((R:ℝ)+1)^60 * (((R:ℝ)+1) * weight F) := by
          exact mul_le_mul_of_nonneg_left (order_small hF h hne) (by positivity)
        _ = ((R:ℝ)+1)^61 * weight F := by rw [← mul_assoc,← pow_succ]
        _ ≤ U*weight F/10000 := by
          change 10000*_ ≤ U at hs
          linarith [mul_le_mul_of_nonneg_right hs hw0]
    have ho : 1 ≤ (mass F+1)^60 := one_le_pow₀ (by linarith [mass_nn F])
    have ht := mul_le_mul_of_nonneg_left (order_fact (weight_nn F) hw) h0
    have ha := sift_est a L (fun _ => 0) hF d v 60 hd hc
    have hp := prog_est a L v hd
    have he := split_covered a L d v F
    rw [abs_le] at ha hp ⊢
    dsimp [U] at *
    constructor <;> linarith only [ht,hb,ho,ha.1,ha.2,hp.1,hp.2,he]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    have e : covered a L d v ∅ = ∅ := by ext; simp [covered,hit]
    simp [e,weight,density]

lemma select_cover {F : Finset ℕ} {R L d : ℕ} (a : ℕ) (hF : PrimeSet F)
    (h : ∀ p ∈ F, p ≤ R) (hd : 0 < d) (hc : independent d F)
    (hs : 10000*((R:ℝ)+1)^61 ≤ (L:ℝ)/d) :
    ∃ G ⊆ F, weight G ≤ 6 ∧
      mass (covered a L d 0 F) ≤ 1.02 * ((L:ℝ)/d * (1-density G)) := by
  have h0 : 0 ≤ (L:ℝ)/d := by positivity
  by_cases hw : weight F ≤ 6
  · refine ⟨F, Subset.refl _,hw,?_⟩
    have hh := (abs_le.mp (cover_est a 0 hF h hd hc hw hs)).2
    have ht := mul_le_mul_of_nonneg_left (density_gain hF hw) h0
    linarith [mul_nonneg h0 (weight_nn F)]
  · obtain ⟨G,hG,hl,hu⟩ := crop hF (by norm_num : (0:ℝ)<5) (by linarith)
    have hg : PrimeSet G := fun p hp => hF p (hG hp)
    have hsm := density_small hg hl
    have hlarge : 1 ≤ ((R:ℝ)+1)^61 := one_le_pow₀ (by simp)
    refine ⟨G,hG,by linarith,?_⟩
    have hsub : mass (covered a L d 0 F) ≤ mass (prog a L d 0) :=
      mass_mono (filter_subset _ _)
    linarith [prog_hi a L 0 hd, mul_le_mul_of_nonneg_left hsm h0]

lemma gain_cover {F : Finset ℕ} {R L d : ℕ} (a v : ℕ) (hF : PrimeSet F)
    (h : ∀ p ∈ F, p ≤ R) (hd : 0 < d) (hc : independent d F)
    (hw : weight F ≤ 6) (hs : 10000*((R:ℝ)+1)^61 ≤ (L:ℝ)/d) :
    0.99 * ((L:ℝ)/d * (1-density F)) ≤ mass (covered a L d v F) := by
  have h0 : 0 ≤ (L:ℝ)/d := by positivity
  have hh := (abs_le.mp (cover_est a v hF h hd hc hw hs)).1
  have ht := mul_le_mul_of_nonneg_left (density_gain hF hw) h0
  linarith [mul_nonneg h0 (weight_nn F)]
end
end Rise

/-! ## 6. Small prime divisors -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

def Full (m n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n
def Two (m n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ¬ p ∣ m ∧ ¬ q ∣ m ∧ p*q ∣ n
def extPrime (m : ℕ) (Z : ℝ) (p : ℕ) := p.Prime ∧ ¬ p ∣ m ∧ (p:ℝ) ≤ Z
def small (m : ℕ) (Z : ℝ) (n : ℕ) := ∃ r, extPrime m Z r ∧ r ∣ n
def shared (m : ℕ) (Z : ℝ) (n y : ℕ) := ∃ r, extPrime m Z r ∧ r ∣ n ∧ r ∣ y
def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p
def cap (m L : ℕ) : ℝ := (L:ℝ)/rad m
def active (m : ℕ) (Z : ℝ) (Y : Finset ℕ) := (Icc 1 ⌊Z⌋₊).filter fun p =>
  extPrime m Z p ∧ ∃ y ∈ Y, p ∣ y
def tests (m b L : ℕ) (Z : ℝ) (Y : Finset ℕ) (g : ℕ → Prop) :=
  (seg b L).filter fun t => m.Coprime t ∧ g t ∧ ∃ y ∈ Y, shared m Z t y
def reject (b L r : ℕ) (g : ℕ → Prop) := (prog b L r 0).filter fun n => ¬ g n
def row (b L r : ℕ) := prog b L r 0

lemma mem_row {b L r n : ℕ} : n ∈ row b L r ↔ n ∈ seg b L ∧ r ∣ n := by
  rw [row,mem_prog,Nat.modEq_zero_iff_dvd]

lemma rad_le {m : ℕ} (hm : 1 < m) : rad m ≤ m :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)

lemma rad_dvd_of_full {m n : ℕ} (h : Full m n) : rad m ∣ n :=
  Finset.prod_primes_dvd _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1.prime)
    fun p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

lemma prime_rad {m p : ℕ} (hm : 1 < m) (hp : p.Prime) (hpm : p ∣ m) : p ∣ rad m :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩)

lemma rad_large {m : ℕ} (hm : 1 < m) (ho : m.Coprime 2) : 2 < rad m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp ho.symm) hpm
  have h0 : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)
  exact (show 2 < p by have := hp.two_le; omega).trans_le
    (Nat.le_of_dvd h0 (prime_rad hm hp hpm))

lemma cop_rad {m n v : ℕ} (hm : 1 < m) (hv : m.Coprime v)
    (he : n ≡ v [MOD rad m]) : m.Coprime n := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m.gcd n ≠ 1 from hn)
  have hpm := hd.trans (Nat.gcd_dvd_left _ _)
  have hpn := hd.trans (Nat.gcd_dvd_right _ _)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpm hv))
    ((he.dvd_iff (prime_rad hm hp hpm)).mp hpn)

lemma cap_nn (m L : ℕ) : 0 ≤ cap m L := by unfold cap; positivity

lemma mem_active {m p : ℕ} {Z : ℝ} {Y : Finset ℕ} :
    p ∈ active m Z Y ↔ extPrime m Z p ∧ ∃ y ∈ Y, p ∣ y := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_Icc.mpr ⟨h.1.1.pos, Nat.le_floor h.1.2.2⟩

lemma act_prime {m : ℕ} {Z : ℝ} {Y : Finset ℕ} {F : Finset ℕ} (hs : F ⊆ active m Z Y) :
    PrimeSet F := fun _ hp => (mem_active.mp (hs hp)).1.1

lemma act_coprime {m : ℕ} {Z : ℝ} {Y : Finset ℕ} {F : Finset ℕ} (hs : F ⊆ active m Z Y) :
    independent (rad m) F := by
  intro p hp
  have h := (mem_active.mp (hs hp)).1
  exact Nat.Coprime.of_dvd_left (Nat.prod_primeFactors_dvd m)
    (h.1.coprime_iff_not_dvd.mpr h.2.1).symm

structure Block (m a b L R : ℕ) (Z : ℝ) (Y : Finset ℕ) (g : ℕ → Prop) : Prop where
  hm : 1 < m
  odd : m.Coprime 2
  inside : Y ⊆ seg a L
  full : ∀ y ∈ Y, Full m y
  source : ∀ y ∈ Y, small m Z y
  long : 10000*((R:ℝ)+1)^61 ≤ cap m L
  wide : 10*Z ≤ cap m L
  charge : ∀ p, extPrime m Z p → mass (reject b L p g) ≤
      cap m L/1000 * (1/(p:ℝ))

namespace Block
variable {m a b L R : ℕ} {Z : ℝ} {Y : Finset ℕ} {g : ℕ → Prop}
    (h : Block m a b L R Z Y g)
include h
lemma dr : 0 < rad m := Nat.zero_lt_of_lt (rad_large h.hm h.odd)
lemma greater : 2 < rad m := rad_large h.hm h.odd

lemma filter_tests {F : Finset ℕ} (hs : F ⊆ active m Z Y) {n : ℕ} {v : ℕ}
    (hv : m.Coprime v) (hn : n ∈ covered b L (rad m) v F) (hg : g n) :
    n ∈ tests m b L Z Y g := by
  obtain ⟨hn',p,hp,hpn⟩ := mem_filter.mp hn
  obtain ⟨hseg,he⟩ := mem_prog.mp hn'
  obtain ⟨hext,y,hy,hpy⟩ := mem_active.mp (hs hp)
  exact mem_filter.mpr ⟨hseg,cop_rad h.hm hv he,hg,y,hy,p,hext,hpn,hpy⟩

lemma filter_loss {F : Finset ℕ} (hs : F ⊆ active m Z Y) {U : Finset ℕ}
    (hu : ∀ n ∈ U, n ∈ seg b L ∧ hit F n) :
    mass (U.filter fun n => ¬g n) ≤ cap m L/1000 * weight F := by
  rw [weight,mul_sum]
  refine mass_cover (f:=fun p => reject b L p g) ?_ ?_
  · intro n hn
    obtain ⟨hu',hg⟩ := mem_filter.mp hn
    obtain ⟨hsn,p,hp,hd⟩ := hu n hu'
    exact ⟨p,hp,mem_filter.mpr ⟨mem_row.mpr ⟨hsn,hd⟩,hg⟩⟩
  · exact fun p hp => h.charge p (mem_active.mp (hs hp)).1

lemma small_rows {F : Finset ℕ} (hs : F ⊆ active m Z Y) (hr : ∀ p ∈ F, p ≤ R) :
    1.9 * mass (Y.filter (hit F)) ≤ mass (tests m b L Z Y g) := by
  have hsub : Y.filter (hit F) ⊆ covered a L (rad m) 0 F := by
    intro y hy
    obtain ⟨hy,hit⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_row.mpr ⟨h.inside hy,rad_dvd_of_full (h.full y hy)⟩,hit⟩
  obtain ⟨G,hG,hg,hub⟩ := select_cover a (act_prime hs) hr h.dr (act_coprime hs) h.long
  have ha := hG.trans hs
  let U := fun v => covered b L (rad m) v G
  have hl : ∀ v, 0.99 * (cap m L * (1-density G)) ≤ mass (U v) :=
    fun v => gain_cover b v (act_prime ha) (fun p hp => hr p (hG hp)) h.dr
      (act_coprime ha) hg h.long
  have hdj : Disjoint (U 1) (U 2) := by
    rw [disjoint_left]
    intro n h1 h2
    have e1 := (mem_prog.mp (mem_filter.mp h1).1).2
    have e2 := (mem_prog.mp (mem_filter.mp h2).1).2
    exact (by decide : (1:ℕ) ≠ 2) ((e1.symm.trans e2).eq_of_lt_of_lt
      (lt_trans (by decide) h.greater) h.greater)
  have hpos : (U 1 ∪ U 2).filter g ⊆ tests m b L Z Y g := by
    intro n hn
    obtain ⟨hn,hg'⟩ := mem_filter.mp hn
    rcases mem_union.mp hn with hn|hn
    · exact h.filter_tests ha (Nat.coprime_one_right _) hn hg'
    · exact h.filter_tests ha h.odd hn hg'
  have hm := h.filter_loss ha (U:=U 1 ∪ U 2) (by
    intro n hn
    rcases mem_union.mp hn with hn|hn <;>
      exact ⟨(mem_prog.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  have ht := mass_filter_add (U 1 ∪ U 2) g
  rw [mass_union hdj] at ht
  have hv := mul_le_mul_of_nonneg_left (density_gain (act_prime ha) hg) (cap_nn m L)
  change _ ≤ 1.02 * (cap m L * (1-density G)) at hub
  have hn := mul_nonneg (cap_nn m L) (weight_nn G)
  linarith only [hl 1,hl 2,mass_mono hsub,hub,mass_mono hpos,hm,ht,hv,hn]
end Block
end
end Rise

/-! ## 7. Large primes and overlap -/

namespace Rise
open Finset
open scoped Classical
noncomputable section

/-- A transposed incidence count, with a real-valued uniform bound. -/
lemma incidence {α β : Type} (X : Finset α) (F : Finset β)
    (p : β → α → Prop) [∀ y, DecidablePred (p y)]
    [∀ x, DecidablePred fun y => p y x] :
    ∑ y ∈ F, mass (X.filter (p y)) =
      ∑ x ∈ X, mass (F.filter fun y => p y x) := by
  simp only [mass,card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact sum_comm

lemma few_large {n R K : ℕ} {F : Finset ℕ} (hF : PrimeSet F) (hR : ∀ p ∈ F, R < p)
    (hn : 0 < n) (h : n < (R+1)^K) :
    mass (F.filter fun p => p ∣ n) ≤ K := by
  let G := F.filter fun p => p ∣ n
  have hd : ∏ p ∈ G, p ∣ n := Finset.prod_primes_dvd _
    (fun p hp => (hF p (mem_filter.mp hp).1).prime) fun p hp => (mem_filter.mp hp).2
  have he : (R+1)^G.card ≤ n := by
    calc
      _ = ∏ _p ∈ G, (R+1) := (prod_const _).symm
      _ ≤ ∏ p ∈ G, p := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro p hp
        exact hR p (mem_filter.mp hp).1
      _ ≤ _ := Nat.le_of_dvd hn hd
  apply Nat.cast_le.mpr
  by_contra! hg
  exact h.not_ge ((Nat.pow_le_pow_right (by omega : 0 < R+1) hg.le).trans he)

def rough (m a L R p : ℕ) := (row a L p).filter fun n =>
  ∀ q : ℕ, q.Prime → ¬ q ∣ m → q ≤ R → ¬ q ∣ n

def thinRows (m K L R : ℕ) (Z : ℝ) := ∀ a p, extPrime m Z p → R < p →
    100 * (K:ℝ) * mass (rough m a L R p) ≤ cap m L/(p:ℝ)

lemma rough_blind {m a L R p D : ℕ} (hm : 1 < m) (hd : D ≤ R) :
    rough m a L R p ⊆ blind a L p 0 m D p 0 := by
  intro n hn
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,?_⟩
  intro q hq hne h
  obtain ⟨hl,hu,hq⟩ := mem_window.mp hq
  have hqm : ¬q ∣ m := fun h => hl.not_ge (Nat.le_of_dvd (by omega) h)
  have hqpn := Nat.modEq_zero_iff_dvd.mp h
  by_cases hqp : q ∣ p
  · exact (he q hq hqm (hu.trans hd)) (hqp.trans (mem_row.mp hn).2)
  · exact (he q hq hqm (hu.trans hd)) ((hq.dvd_mul.mp hqpn).resolve_left hqp)

lemma thin_eventual {m K : ℕ} (hm : 1 < m) (hK : 0 < K) :
    ∃ D : ℕ, 10 ≤ D ∧ ∀ L R : ℕ, ∀ Z : ℝ, D ≤ R → (D:ℝ)*Z ≤ cap m L →
      thinRows m K L R Z := by
  have hm0 : 0 < m := by omega
  let δ : ℝ := 1/(200*K*m)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R₀,C,_,hc⟩ := blind_fixed δ hδ m hm
  let D := 10 + R₀ + 200*K*C
  refine ⟨D,by unfold D; omega,?_⟩
  intro L R Z hr hz a p hp hpR
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  have hl := (mass_mono (rough_blind (a:=a) (L:=L) (p:=p) hm
     (show R₀ ≤ R by unfold D at hr; omega))).trans (hc a L p 0 p 0 hp.1.pos (dvd_refl _) hp.1)
  have hc' : 200 * (K:ℝ) * C ≤ cap m L / p := by
    rw [le_div_iff₀ hp0]
    apply le_trans _ hz
    have hd : 200 * (K:ℝ) * C ≤ D := by exact_mod_cast (show 200*K*C ≤ D by unfold D; omega)
    exact mul_le_mul hd hp.2.2 hp0.le (by positivity)
  have hrad : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm0
  have ha : 200 * (K:ℝ) * (δ*((L:ℝ)/p)) ≤ cap m L / p := by
    calc
      _ = (L:ℝ)/m/p := by unfold δ; field_simp
      _ ≤ _ := by
        unfold cap
        have : (rad m:ℝ) ≤ m := by exact_mod_cast rad_le hm
        gcongr
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) K)]

namespace Block
variable {m a b L R : ℕ} {Z : ℝ} {Y : Finset ℕ} {g : ℕ → Prop} (h : Block m a b L R Z Y g)
include h
lemma test_row {p : ℕ} (hp : p ∈ active m Z Y) :
    cap m L / p ≤ 2 * mass ((tests m b L Z Y g).filter fun n => p ∣ n) := by
  obtain ⟨he,y,hy,hpy⟩ := mem_active.mp hp
  have hc := act_coprime (Subset.refl (active m Z Y)) p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast he.1.pos
  let v : ℕ := Nat.chineseRemainder hc 1 0
  let U := prog b L (rad m*p) v
  have hsub : U ⊆ ((tests m b L Z Y g).filter fun n => p ∣ n) ∪ reject b L p g := by
    intro n hn
    obtain ⟨hs,heq⟩ := mem_prog.mp hn
    obtain ⟨hm,hp'⟩ := (crt_iff hc).mp heq
    have hn' := Nat.modEq_zero_iff_dvd.mp hp'
    by_cases hg : g n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,cop_rad h.hm
        (Nat.coprime_one_right _) hm,hg,y,hy,p,he,hn',hpy⟩,hn'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_row.mpr ⟨hs,hn'⟩,hg⟩)
  have hhi := mass_sub hsub
  have hl : cap m L / p - 1 ≤ mass U := by
    simpa only [cap,div_div_eq_mul_div,Nat.cast_mul,div_div] using
      prog_lo b L v (Nat.mul_pos h.dr he.1.pos)
  have hwide : 10 ≤ cap m L / p :=
    (le_div_iff₀ hp0).mpr (by linarith [he.2.2,h.wide])
  have heq : cap m L/1000 * (1/(p:ℝ)) = (cap m L / p) / 1000 := by ring
  linarith only [hhi,hl,hwide,h.charge p he,heq]

lemma large_rows {K : ℕ} (hK : 0 < K) (ht : thinRows m K L R Z)
    (hb : ∀ n ∈ tests m b L Z Y g, 0 < n ∧ n < (R+1)^K)
    (hR : (R:ℝ) ≤ Z) :
    50 * mass (Y.filter fun n => ¬hit ((active m Z Y).filter (· ≤ R)) n) ≤
      mass (tests m b L Z Y g) := by
  let F := (active m Z Y).filter (R < ·)
  let G := (active m Z Y).filter (· ≤ R)
  let X := tests m b L Z Y g
  have hsum : mass (Y.filter fun n => ¬hit G n) ≤ ∑ p ∈ F, mass (rough m a L R p) := by
    refine mass_biUnion_le ?_
    intro n hn
    obtain ⟨hy,hn⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hd⟩ := h.source n hy
    have ha : p ∈ active m Z Y := mem_active.mpr ⟨hp,n,hy,hd⟩
    have hl : R < p := lt_of_not_ge fun e => hn ⟨p,mem_filter.mpr ⟨ha,e⟩,hd⟩
    refine ⟨p,mem_filter.mpr ⟨ha,hl⟩,mem_filter.mpr ⟨mem_row.mpr ⟨h.inside hy,hd⟩,?_⟩⟩
    intro q hq hqm hu hdq
    have hz : (q:ℝ) ≤ Z := (Nat.cast_le.mpr hu).trans hR
    exact hn ⟨q,mem_filter.mpr ⟨mem_active.mpr ⟨⟨hq,hqm,hz⟩,n,hy,hdq⟩,hu⟩,hdq⟩
  have hrow : 100*(K:ℝ) * mass (Y.filter fun n => ¬hit G n) ≤
      2 * ∑ p ∈ F, mass (X.filter fun n => p ∣ n) := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 100*K)).trans ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hp
    exact (ht a p (mem_active.mp ha).1 hp).trans (h.test_row ha)
  have hmulti : ∑ p ∈ F, mass (X.filter fun n => p ∣ n) ≤ (K:ℝ)*mass X := by
    rw [incidence X F (fun p n => p ∣ n)]
    calc
      _ ≤ ∑ _n ∈ X, (K:ℝ) := by
        refine sum_le_sum fun n hn => ?_
        exact few_large (act_prime (filter_subset _ _)) (fun p hp => (mem_filter.mp hp).2)
          (hb n hn).1 (hb n hn).2
      _ = _ := by simp [mass,mul_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ) by positivity)
  change _ * (50 * mass (Y.filter fun n => ¬hit G n)) ≤ _ * mass X
  linarith only [hrow,hmulti]

lemma comparison {K : ℕ} (hK : 0 < K) (ht : thinRows m K L R Z)
    (hb : ∀ n ∈ tests m b L Z Y g, 0 < n ∧ n < (R+1)^K)
    (hR : (R:ℝ) ≤ Z) :
    1.8 * mass Y ≤ mass (tests m b L Z Y g) := by
  let F := (active m Z Y).filter (· ≤ R)
  have h1 := h.small_rows (F:=F) (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)
  have h2 := h.large_rows hK ht hb hR
  have h3 := mass_filter_add Y (hit F)
  linarith only [h1,h2,h3,mass_nn (tests m b L Z Y g)]
end Block
end
end Rise

/-! ## 8. Block lengths and spacing -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section
def size (T : ℕ) := 16*T^2
def ell (T : ℕ) := Nat.log 2 T + 1

def scale (T : ℕ) : ℝ := ((Nat.log 2 T : ℝ)+1)^2/(T:ℝ)^2

lemma size_cast (T : ℕ) : (size T:ℝ) = 16*(T:ℝ)^2 := by simp [size]
lemma ell_cast (T : ℕ) : (ell T:ℝ) = (Nat.log 2 T:ℝ) + 1 := by simp [ell]
lemma scale_eq (T : ℕ) : scale T = (ell T:ℝ)^2/(T:ℝ)^2 := by rw [ell_cast,scale]
lemma scale_nn (T : ℕ) : 0 ≤ scale T := by unfold scale; positivity
lemma ell_pos (T : ℕ) : 0 < ell T := Nat.succ_pos _

lemma ell_tendsto : Tendsto ell atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n)] with T hT
  exact le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hT) (Nat.le_succ _)

lemma ell_real : Tendsto (fun T => (ell T : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ell_tendsto

lemma polylog (k : ℕ) : ∀ᶠ T : ℕ in atTop, ell T ^ k ≤ T := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).comp ell_tendsto
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const
      (show (0:ℝ)<1/2 by norm_num)] with T ht he
  change (ell T:ℝ)^k/2^ell T < 1/2 at he
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at he
  have hi : ell T^k * 2 < 1 * 2^ell T := by exact_mod_cast he
  rw [ell,pow_succ 2,one_mul] at hi
  exact (Nat.lt_of_mul_lt_mul_right hi).le.trans (Nat.pow_log_le_self 2 ht.ne')

def order (k : ℕ) := 2*(k+64)+1
def overlap (k : ℕ) := 2*order k+4

lemma order_pos (k : ℕ) : 0 < order k := by unfold order; omega
lemma overlap_pos (k : ℕ) : 0 < overlap k := by unfold overlap; omega

lemma root_bound {k R T : ℕ} (h : T < (R+1)^order k) (hr : 2 ≤ R) :
    size T < (R+1)^overlap k := by
  have h0 : 16 ≤ (R+1)^4 :=
    le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ < 16*((R+1)^order k)^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left h (by decide)) (by decide)
    _ ≤ (R+1)^4 * ((R+1)^order k)^2 := Nat.mul_le_mul_right _ h0
    _ = _ := by rw [←pow_mul,←pow_add,overlap]; congr 1; omega

lemma root_small {k R T n : ℕ} {c : ℝ} (hc : 0 < c) (hr : 2 ≤ R)
    (hd : 10000 ≤ c * (R:ℝ)) (ht : R^order k ≤ T) (hn : n ≤ k+64) :
    10000*((R:ℝ)+1)^n ≤ c*T := by
  have he : R*(R+1)^n ≤ T := by
    calc
      _ ≤ R*(R^2)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = R^(2*n+1) := by rw [← pow_mul, pow_succ,mul_comm]
      _ ≤ R^order k := Nat.pow_le_pow_right (by omega) (by unfold order; omega)
      _ ≤ T := ht
  calc
    _ ≤ c * R * ((R:ℝ)+1)^n := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = c * ((R:ℝ)*((R:ℝ)+1)^n) := mul_assoc _ _ _
    _ ≤ c*T := mul_le_mul_of_nonneg_left (by exact_mod_cast he) hc.le

def testCost (m : ℕ) : ℝ := 1/(10000*m)
def budget (m H k : ℕ) := ∀ a L d v S R r j : ℕ, 0 < d → d ∣ r → r.Prime →
      (H:ℝ) ≤ weight (window S R) →
      mass (blind a L d v S R r j) ≤ testCost m*((L:ℝ)/d) + ((R:ℝ)+1)^k

lemma testCost_bound {m : ℕ} (hm : 1 < m) (p L : ℕ) :
    testCost m * ((L:ℝ)/p) ≤ cap m L / 10000 * (1/(p:ℝ)) := by
  have hr : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)
  have hle : (rad m:ℝ) ≤ m := by exact_mod_cast rad_le hm
  calc
    _ = (L:ℝ)/m/10000 * (1/(p:ℝ)) := by unfold testCost; ring
    _ ≤ _ := by unfold cap; gcongr

def gap (X : ℝ) (y n : ℕ) :=
   (y:ℝ) + 0.9996*X ≤ n ∧ (n:ℝ) ≤ y + 0.9998*X
def length (X : ℝ) := ⌊X/100000⌋₊
def origin (i L : ℕ) := (i+99970)*L
def part (Y : Finset ℕ) (i L : ℕ) := Y.filter fun y => y ∈ seg (i*L) L

lemma seg_iff {L i y : ℕ} (h : 0 < L) : y ∈ seg (i*L) L ↔ y/L = i := by
  rw [mem_seg,← Nat.succ_mul]
  refine ⟨fun a => Nat.div_eq_of_lt_le a.1 a.2,fun a => ?_⟩
  exact ⟨(Nat.le_div_iff_mul_le h).mp a.ge,(Nat.div_lt_iff_lt_mul h).mp (by omega)⟩

lemma between {X : ℝ} {i y t : ℕ} (hX : 10^10 ≤ X)
    (hy : y ∈ seg (i*length X) (length X))
    (ht : t ∈ seg (origin i (length X)) (length X)) : gap X y t := by
  obtain ⟨hl,hu⟩ := mem_seg.mp hy
  obtain ⟨htl,htu⟩ := mem_seg.mp ht
  unfold origin at htl htu
  rw [Nat.add_mul] at htl htu
  have hh : y+99969*length X ≤ t := by omega
  have hd : t ≤ y+99971*length X := by omega
  have h1 : (y:ℝ)+99969*length X ≤ t := by exact_mod_cast hh
  have h2 : (t:ℝ) ≤ y+99971*length X := by exact_mod_cast hd
  have h3 : (length X:ℝ) ≤ X/100000 := Nat.floor_le (by linarith)
  have h4 : X/100000 < (length X:ℝ)+1 := Nat.lt_floor_add_one _
  constructor <;> linarith

lemma mass_recombine {s : Finset ℕ} {X : Finset ℕ} {f : ℕ → Finset ℕ}
    (h : ∀ i ∈ s, f i ⊆ X) (hd : (↑s : Set ℕ).PairwiseDisjoint f) :
    ∑ i ∈ s, mass (f i) ≤ mass X := by
  have he := mass_mono (biUnion_subset.mpr h)
  simpa only [mass,card_biUnion hd,Nat.cast_sum] using he

lemma tend_mul {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℕ => x*T) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hx

lemma large_mul {x : ℝ} (hx : 0 < x) (B : ℝ) :
    ∀ᶠ T : ℕ in atTop, B ≤ x * T := (tend_mul hx).eventually (eventually_ge_atTop B)

lemma cap_lower {m T : ℕ} {x : ℝ} (hm : 1 < m) (hx : 10^10 ≤ x*T) :
    x/(200000*m)*T ≤ cap m (length (x*T)) := by
  have hm0 : 0 < m := by omega
  have hr : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm0
  have hrad : (rad m:ℝ) ≤ m := by exact_mod_cast rad_le hm
  have hl : x*T/100000 < (length (x*T):ℝ)+1 := Nat.lt_floor_add_one _
  calc
    _ = (x*T/200000)/(m:ℝ) := by ring
    _ ≤ (length (x*T):ℝ)/m := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by unfold cap; gcongr

end
end Rise

/-! ## 9. Counting the exceptional products -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0bf3dce4f1bc6c9fbb17597edcb6bcc5bad6967b/proofs/oeis-a387231-c2.R3.H3.lean (via LTS Wiki)
-- @ordinarybob. The elementary prime-counting estimate is reused here.
namespace OMA.P_oeis_a387231_c2_R3_H3

open Finset

-- ### Part 1: Elementary Chebyshev Upper Bound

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

private lemma dyadic_primes_bound (j : ℕ) :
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

end OMA.P_oeis_a387231_c2_R3_H3
namespace Rise
open Finset Filter
open scoped Classical
noncomputable section
def primes (T A : ℕ) := (Icc 1 (A*T)).filter Nat.Prime
def pool (T A : ℕ) : Finset ℕ := ((Icc 1 A) ×ˢ (primes T A ×ˢ primes T A)).image
    fun e => e.1 * e.2.1 * e.2.2
def poolBound (A : ℕ) : ℝ := A * (20*(A:ℝ))^2

lemma in_pool {T A k p q : ℕ} (hk : 0 < k) (hk' : k ≤ A) (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ A*T) (hq' : q ≤ A*T) : k*p*q ∈ pool T A := by
  have h1 : p ∈ primes T A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hp'⟩,hp⟩
  have h2 : q ∈ primes T A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hq'⟩,hq⟩
  exact mem_image.mpr ⟨(k,p,q),mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hk'⟩,
    mem_product.mpr ⟨h1,h2⟩⟩,rfl⟩

lemma mass_pool {T A : ℕ} (hT : 0 < T) (hA : 0 < A) :
    scale T * mass (pool T A) ≤ poolBound A := by
  have h1 : ell T * (primes T A).card ≤ 20*(A*T) := by
    have ht := Nat.log_mono_right (Nat.le_mul_of_pos_left T hA) (b:=2)
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)).trans
      (OMA.P_oeis_a387231_c2_R3_H3.chebyshev_upper _)
  have h2 : (ell T:ℝ)*mass (primes T A) ≤ 20*((A:ℝ)*T) := by unfold mass; exact_mod_cast h1
  have hp : mass (pool T A) ≤ (A:ℝ) * (mass (primes T A) * mass (primes T A)) := by
    unfold pool
    apply (mass_image_le _ _).trans
    rw [mass_prod,mass_prod,mass_Icc_one]
  apply (mul_le_mul_of_nonneg_left hp (scale_nn T)).trans
  rw [scale_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (A:ℝ)*((ell T:ℝ)*mass (primes T A))^2 := by ring
    _ ≤ (A:ℝ)*(20*((A:ℝ)*T))^2 := by have := mass_nn (primes T A); gcongr
    _ = _ := by unfold poolBound; ring

end
end Rise

/-! ## 10. Uniform sieve parameters -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def W (e T : ℕ) := Nat.nthRoot e T
def S (e T : ℕ) := W e T ^ 4
def Medium (e T : ℕ) (Z : ℝ) (n : ℕ) :=
  ∃ p : ℕ, p.Prime ∧ S e T < p ∧ (p:ℝ) ≤ Z ∧ p ∣ n

lemma root_ge {e T n : ℕ} (he : 0 < e) (h : n^e ≤ T) : n ≤ W e T := by
  by_contra! hn
  exact (Nat.lt_pow_nthRoot_add_one he.ne' T).not_ge ((Nat.pow_le_pow_left hn _).trans h)

lemma root_le {e : ℕ} (he : 0 < e) (T : ℕ) : W e T ^ e ≤ T :=
  Nat.pow_nthRoot_le_iff.mpr (Or.inl he.ne')

lemma root_tendsto {e : ℕ} (he : 0 < e) : Tendsto (W e) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n^e)).mono (fun _ h => root_ge he h)

lemma log_root {e : ℕ} (he : 0 < e) (k : ℕ) : ∀ᶠ T in atTop, ell T^k ≤ W e T := by
  filter_upwards [polylog (k*e)] with T h
  exact root_ge he (by rwa [← pow_mul])

lemma coeff_log {e : ℕ} (he : 0 < e) (c : ℝ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, c*ell T ≤ a * W e T := by
  filter_upwards [ell_real.eventually (eventually_ge_atTop (c/a)),log_root he 2] with T h hl
  have hh : (ell T:ℝ)^2 ≤ W e T := by exact_mod_cast hl
  have hc := (div_le_iff₀ ha).mp h
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (ell T)),
    mul_le_mul_of_nonneg_left hh ha.le]

lemma log_le_self : ∀ᶠ T in atTop, ell T ≤ T := by simpa only [pow_one] using polylog 1

lemma coeff_log_T (c a : ℝ) (ha : 0 < a) : ∀ᶠ T : ℕ in atTop, c*ell T ≤ a*T := by
  simpa only [W,Nat.nthRoot_one_left,id_eq] using coeff_log (by decide : 0 < 1) c a ha

lemma grow_ratio (c : ℝ) (hc : 0 < c) (B : ℝ) :
    ∀ᶠ T : ℕ in atTop, B ≤ c*T/ell T := by
  filter_upwards [coeff_log_T B c hc] with T h
  exact (le_div_iff₀ (by exact_mod_cast ell_pos T : (0:ℝ) < ell T)).mpr h

lemma lost_blind {e T R b L p : ℕ} {Z : ℝ} (hp : p.Prime) (hr : (R:ℝ) ≤ Z) :
    reject b L p (Medium e T Z) ⊆ blind b L p 0 (S e T) R p 0 := by
  intro n hn
  obtain ⟨hs,hno⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hs,?_⟩
  intro q hq he h
  obtain ⟨hl,hu,hq⟩ := mem_window.mp hq
  have hnd := hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr he)
  exact hno ⟨q,hq,hl,(Nat.cast_le.mpr hu).trans hr,
    (hq.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp h)).resolve_left hnd⟩

lemma guard_cost {m e T L R H k b p : ℕ} {Z : ℝ}
    (hm : 1 < m) (hb : budget m H k) (hr : (R:ℝ) ≤ Z) (hmed : S e T ≤ R)
    (hw : (H:ℝ) ≤ weight (window (S e T) R))
    (hl : 10000*((R:ℝ)+1)^(k+1) ≤ cap m L) (hp : extPrime m Z p) :
    mass (reject b L p (Medium e T Z)) ≤ cap m L/1000 * (1/(p:ℝ)) := by
  have hpf : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  by_cases hpr : p ≤ R
  · have hu := (mass_mono (lost_blind (b:=b) (L:=L) (e:=e) (T:=T) hp.1 hr)).trans
      (hb b L p 0 (S e T) R p 0 hp.1.pos (dvd_refl _) hp.1 hw)
    have ht : ((R:ℝ)+1)^k ≤ cap m L / 10000 * (1/(p:ℝ)) := by
      rw [← div_eq_mul_one_div,le_div_iff₀ hpf,le_div_iff₀ (by norm_num : (0:ℝ)<10000)]
      have hpr' : (p:ℝ) ≤ (R:ℝ)+1 := (Nat.cast_le.mpr hpr).trans (by simp)
      calc
        _ ≤ ((R:ℝ)+1)^k * ((R:ℝ)+1) * 10000 := by gcongr
        _ = 10000 * ((R:ℝ)+1)^(k+1) := by rw [pow_succ,mul_comm]
        _ ≤ _ := hl
    linarith only [hu,ht,testCost_bound hm p L,show 0 ≤ ((R:ℝ)+1)^k by positivity]
  · have et : reject b L p (Medium e T Z) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hs,hn⟩ := mem_filter.mp hn
      exact hn ⟨p,hp.1,lt_of_le_of_lt hmed (lt_of_not_ge hpr),hp.2.2,(mem_row.mp hs).2⟩
    rw [et,mass_empty]
    have := cap_nn m L
    positivity

def comparisonAt (m e T L : ℕ) (Z : ℝ) :=
    ∀ a b : ℕ, ∀ Y : Finset ℕ, Y ⊆ seg a L → (∀ y ∈ Y, Full m y) →
    (∀ y ∈ Y, small m Z y) →
    (∀ n ∈ tests m b L Z Y (Medium e T Z), 0 < n ∧ n ≤ size T) →
    1.8 * mass Y ≤ mass (tests m b L Z Y (Medium e T Z))

lemma moving_blocks (m : ℕ) (hm : 1 < m) (ho : m.Coprime 2) :
    ∃ D e : ℕ, 10 ≤ D ∧ 8 ≤ e ∧ ∀ c : ℝ, 0 < c → ∀ᶠ T : ℕ in atTop,
    ∀ L : ℕ, ∀ Z : ℝ, c*T/ell T ≤ cap m L → c*T/ell T ≤ Z → (D:ℝ)*Z ≤ cap m L →
      comparisonAt m e T L Z := by
  obtain ⟨H,k,_,hb⟩ := blind_bound (testCost m) (by unfold testCost; positivity)
  obtain ⟨D,hD,hd⟩ := thin_eventual hm (overlap_pos k)
  obtain ⟨d,hpos,hd'⟩ := many_primes (2*H)
  let e := 4*d*order k
  have he : 8 ≤ e := by
    have := Nat.le_mul_of_pos_right (order k) (show 0 < 4*d by positivity)
    rw [mul_comm] at this
    have h8 : 8 ≤ order k := by unfold order; omega
    exact h8.trans this
  refine ⟨D,e,hD,he,?_⟩
  intro c hc
  filter_upwards [coeff_log (order_pos k) 10000 c hc,
    (root_tendsto (order_pos k)).eventually (eventually_ge_atTop D),
    (root_tendsto (show 0 < e by omega)).eventually (eventually_ge_atTop 2)]
    with T hcf hr hw
  intro L Z hcap hz hdz a b Y hseg hf hext htest
  let R := W (order k) T
  have h0 : 0 < (ell T:ℝ) := by exact_mod_cast ell_pos T
  have h2 : 2 ≤ R := (show 2 ≤ D by omega).trans hr
  have hS : 2 ≤ S e T := hw.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hsr : S e T ^ d ≤ R := by
    apply root_ge (order_pos k)
    unfold S
    rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
    exact root_le (e:=e) (by omega) _
  have hwR : (H:ℝ) ≤ weight (window (S e T) R) := by
    have hh := hd' _ hS
    push_cast at hh
    apply le_trans _ (weight_mono (F:=window (S e T) (S e T ^ d)) (G:=window (S e T) R) ?_)
    · linarith
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := mem_window.mp hp
      exact mem_window.mpr ⟨h1,h2.trans hsr,h3⟩
  have hcf' : 10000 ≤ c/ell T * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; exact hcf
  have hs : ∀ n : ℕ, n ≤ k+64 → 10000*((R:ℝ)+1)^n ≤ c*T/ell T := by
    intro n hn
    rw [← div_mul_eq_mul_div]
    exact root_small (by positivity) h2 hcf' (root_le (order_pos k) T) hn
  have hbound : (R:ℝ) ≤ Z := by
    have hh := (hs 1 (by omega)).trans hz
    rw [pow_one] at hh
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hl : 10*Z ≤ cap m L :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hD : (10:ℝ) ≤ D)
      (le_trans (by positivity) hz)).trans hdz
  have bl : Block m a b L R Z Y (Medium e T Z) :=
    ⟨hm,ho,hseg,hf,hext,(hs 61 (by omega)).trans hcap,hl,
      fun _ hp => guard_cost hm hb hbound ((Nat.le_self_pow hpos.ne' _).trans hsr)
        hwR ((hs (k+1) (by omega)).trans hcap) hp⟩
  have hhi := root_bound (k:=k) (R:=R) (Nat.lt_pow_nthRoot_add_one (order_pos k).ne' T) h2
  exact bl.comparison (overlap_pos k) (hd L R Z hr hdz)
    (fun n hn => ⟨(htest n hn).1,(htest n hn).2.trans_lt hhi⟩) hbound
end
end Rise

/-! ## 11. Summing across disjoint blocks -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section
def candidates (m e T : ℕ) (X Z : ℝ) (Y : Finset ℕ) :=
   (Icc 1 (size T)).filter fun t => m.Coprime t ∧ Medium e T Z t ∧
       ∃ y ∈ Y, shared m Z t y ∧ gap X y t

def prepared (m T : ℕ) (X Z : ℝ) (Y : Finset ℕ) :=
    ∀ y ∈ Y, 0 < y ∧ (y:ℝ)+X ≤ size T ∧ Full m y ∧ small m Z y

def windowTests (m e T i : ℕ) (X Z : ℝ) (Y : Finset ℕ) :=
   tests m (origin i (length X)) (length X) Z (part Y i (length X))
     (Medium e T Z)

lemma test_window {m e T i t : ℕ} {X Z : ℝ} {Y : Finset ℕ} (hx : 10^10 ≤ X)
    (hy : prepared m T X Z Y) (ht : t ∈ windowTests m e T i X Z Y) :
    (0 < t ∧ t ≤ size T) ∧ t ∈ candidates m e T X Z Y := by
  obtain ⟨htb,hc,hm,y,hyp,hsh⟩ := mem_filter.mp ht
  obtain ⟨hyY,hys⟩ := mem_filter.mp hyp
  have hg := between hx hys htb
  obtain ⟨hy0,hy1,_⟩ := hy y hyY
  have h1 : 0 < t := Nat.cast_pos.mp (show (0:ℝ)<t by linarith [hg.1,Nat.cast_nonneg (α:=ℝ) y])
  have h2 : t ≤ size T := Nat.cast_le.mp (show (t:ℝ) ≤ size T by linarith [hg.2])
  refine ⟨⟨h1,h2⟩,?_⟩

  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hc,hm,y,hyY,hsh,hg⟩

lemma block_sum {m e T : ℕ} {X Z : ℝ} {Y : Finset ℕ} (hx : 10^10 ≤ X)
    (hy : prepared m T X Z Y)
    (h : ∀ i, 1.8 * mass (part Y i (length X)) ≤ mass (windowTests m e T i X Z Y)) :
    1.8 * mass Y ≤ mass (candidates m e T X Z Y) := by
  have hL : 0 < length X := Nat.floor_pos.mpr (by linarith)
  let I := Y.image fun y => y/length X
  let U := fun i => windowTests m e T i X Z Y
  have hd : (↑I : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro t hi hj
    have hi' : t/length X = i+99970 := (seg_iff hL).mp (mem_filter.mp hi).1
    have hj' : t/length X = j+99970 := (seg_iff hL).mp (mem_filter.mp hj).1
    omega
  have hc : mass Y ≤ ∑ i ∈ I, mass (part Y i (length X)) := by
    apply mass_biUnion_le
    intro y hy
    exact ⟨_,mem_image_of_mem (fun y => y/length X) hy,mem_filter.mpr ⟨hy,(seg_iff hL).mpr rfl⟩⟩
  apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1.8)).trans
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => h i)).trans
    (mass_recombine (f:=U) (fun _ _ _ ht => (test_window hx hy ht).2) hd)

lemma candidate_count {m e T : ℕ} {X Z : ℝ} {Y : Finset ℕ}
    (h : comparisonAt m e T (length X) Z)
    (hx : 10^10 ≤ X) (hy : prepared m T X Z Y) :
    1.8 * mass Y ≤ mass (candidates m e T X Z Y) := by
  refine block_sum hx hy ?_
  intro i
  apply h (i*length X)
  · exact fun _ hy => (mem_filter.mp hy).2
  · exact fun y h => (hy y (mem_filter.mp h).1).2.2.1
  · exact fun y h => (hy y (mem_filter.mp h).1).2.2.2
  · exact fun t ht => (test_window (e:=e) (i:=i) hx hy ht).1

end
end Rise

/-! ## 12. The one-prime exception -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section
def simple (m e T : ℕ) := (Icc 1 (size T)).filter fun n =>
  ¬ Two m n ∧ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ m ∧ p ∣ n ∧ p*S e T ≤ size T
def smoothList (m e T : ℕ) := Nat.smoothNumbersUpTo (m*W e T^2) (m+1)
def smoothConst (m : ℕ) := 2^((m+1).primesBelow.card) * m

lemma smooth_piece {k m A : ℕ} (hA : 0 < A) (hk : A < k)
    (hf : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ m) :
    ∃ d ∈ Nat.smoothNumbersUpTo (m*A) (m+1), A < d ∧ d ∣ k := by
  have hx : ∃ d : ℕ, A < d ∧ d ∣ k := ⟨k,hk,dvd_refl _⟩
  let d := Nat.find hx
  obtain ⟨had,hd⟩ := (show A < d ∧ d ∣ k from Nat.find_spec hx)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hq : d/p ≤ A := by
    by_contra! h
    exact Nat.find_min hx (Nat.div_lt_self (show 0 < d by omega) hp.one_lt)
      ⟨h,(Nat.div_dvd_of_dvd hpd).trans hd⟩
  have ht : d ≤ m*A := by
    calc
      _ = p*(d/p) := (Nat.mul_div_cancel' hpd).symm
      _ ≤ _ := Nat.mul_le_mul (hf p hp (hpd.trans hd)) hq
  refine ⟨d,Nat.mem_smoothNumbersUpTo.mpr ⟨ht,Nat.mem_smoothNumbers.mpr ⟨by omega,?_⟩⟩,had,hd⟩
  intro q hq
  obtain ⟨hp',hd'⟩ := (Nat.mem_primeFactorsList (show d ≠ 0 by omega)).mp hq
  exact Nat.lt_succ_of_le (hf q hp' (hd'.trans hd))

lemma smooth_count {m e T : ℕ} (_hm : 1 < m) :
    (smoothList m e T).card ≤ smoothConst m * W e T := by
  have hs : (m*W e T^2).sqrt ≤ m * W e T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply (Nat.sqrt_le' _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  refine (Nat.smoothNumbersUpTo_card_le _ _).trans ?_
  rw [smoothConst,mul_assoc]
  exact Nat.mul_le_mul_left _ hs

lemma smooth_repr {m e T n : ℕ} (hw0 : 0 < W e T) (hm : 1 < m) (hn : n ∈ simple m e T) :
    ∃ d ∈ smoothList m e T, n ∈ (Icc 1 (size T / W e T^2)).image (d * ·) := by
  obtain ⟨hs,hno,p,hp,hpm,hpn,hps⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  obtain ⟨k,hk⟩ := hpn
  have hf : ∀ q : ℕ, q.Prime → q ∣ k → q ≤ m := by
    intro q hq hd
    have hqm : q ∣ m := by
      by_contra h
      exact hno ⟨p,q,hp,hq,hpm,h,by rw [hk]; exact Nat.mul_dvd_mul_left _ hd⟩
    exact Nat.le_of_dvd (by omega) hqm
  have hw : 0 < W e T ^ 2 := pow_pos hw0 _
  by_cases hsmall : k ≤ W e T^2
  · have hn' : n*W e T^2 ≤ size T := by
      calc
        _ = p*k*W e T^2 := by rw [hk]
        _ ≤ p*W e T^2*W e T^2 := by gcongr
        _ = p*S e T := by unfold S; ring
        _ ≤ _ := hps
    have hd : 1 ∈ smoothList m e T := by
      apply Nat.mem_smoothNumbersUpTo.mpr
      exact ⟨Nat.mul_pos (by omega) hw, Nat.mem_smoothNumbers.mpr ⟨by decide,by simp⟩⟩
    exact ⟨1,hd,mem_image.mpr ⟨n,mem_Icc.mpr ⟨hl,(Nat.le_div_iff_mul_le hw).mpr hn'⟩,one_mul _⟩⟩
  · obtain ⟨d,hd,hg,hdv⟩ := smooth_piece hw (lt_of_not_ge hsmall) hf
    have hdn : d ∣ n := by rw [hk]; exact dvd_mul_of_dvd_right hdv _
    obtain ⟨u,he⟩ := hdn
    have he0 : 0 < u := Nat.pos_of_mul_pos_left (show 0 < d*u by omega)
    have he' : u*W e T^2 ≤ size T := by
      calc
        _ ≤ u*d := Nat.mul_le_mul_left _ hg.le
        _ = n := (Nat.mul_comm _ _).trans he.symm
        _ ≤ _ := hu
    exact ⟨d,hd,mem_image.mpr ⟨u,mem_Icc.mpr ⟨he0,(Nat.le_div_iff_mul_le hw).mpr he'⟩,he.symm⟩⟩

lemma mass_simple {m e T : ℕ} (hw0 : 0 < W e T) (hm : 1 < m) :
    (W e T:ℝ) * mass (simple m e T) ≤ smoothConst m * (size T:ℝ) := by
  have hc : mass (simple m e T) ≤ mass (smoothList m e T) * ((size T / W e T^2:ℕ):ℝ) := by
    refine mass_cover_const (f:=fun d => (Icc 1 (size T / W e T^2)).image (d * ·))
      (fun _ hn => smooth_repr hw0 hm hn) (fun d _ => ?_)
    exact (mass_image_le (d * ·) _).trans (mass_Icc_one _).le
  have hc' : (simple m e T).card ≤ smoothConst m * W e T * (size T / W e T^2) := by
    unfold mass at hc
    exact (show (simple m e T).card ≤ (smoothList m e T).card * (size T / W e T^2)
      by exact_mod_cast hc).trans (Nat.mul_le_mul_right _ (smooth_count hm))
  have ht : W e T * (simple m e T).card ≤ smoothConst m * size T := by
    calc
      _ ≤ W e T * (smoothConst m * W e T * (size T / W e T^2)) := Nat.mul_le_mul_left _ hc'
      _ = smoothConst m * (W e T^2 * (size T / W e T^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  unfold mass
  exact_mod_cast ht

end
end Rise

/-! ## 13. Sequence lemmas -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def Cut (m B : ℕ) := ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))
def Top (i : ℕ) := 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i
def Fresh (i y : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y
def Late (T : ℕ) (X : ℝ) (y : ℕ) :=
    (y:ℝ) + X ≤ 16*(T:ℝ)^2 ∧
    ∃ i : ℕ, 3 ≤ i ∧ a (i-1) < a (i-2) ∧ a (i-1) < a i ∧
          (y:ℝ) + X ≤ a i ∧ Fresh i y
def P (m T : ℕ) (X : ℝ) :=
    (Icc 1 (16*T^2)).filter fun y => Late T X y ∧
      (¬ Full m y ∨ (¬ Two m y ∧ ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ r ≤ 2*T))
def D (m T : ℕ) (X Z : ℝ) :=
    (Icc 1 (16*T^2)).filter fun y => Late T X y ∧ Full m y ∧ Two m y ∧
      ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m ∧ r ∣ y ∧ (r:ℝ) ≤ Z
def U (X : ℝ) := 1/10000 * X
def V (X : ℝ) := 1999/2000 * X
def Near (i : ℕ) (X : ℝ) := ∃ k, k ≤ i ∧ Top k ∧ (a i:ℝ) ≤ a k + 0.00005*X
def succVal (n : ℕ) := a (Function.invFun a n + 1)
def prevVal (n : ℕ) := a (Function.invFun a n - 1)

@[simp] lemma succ_a (i : ℕ) : succVal (a i) = a (i+1) := by
  rw [succVal, Function.leftInverse_invFun a_injective i]
@[simp] lemma prev_a (i : ℕ) : prevVal (a i) = a (i-1) := by
  rw [prevVal, Function.leftInverse_invFun a_injective i]

lemma fresh_prev {i j : ℕ} (h : j < i) : Fresh j (a i) := by
  intro k _ hkj he
  have := a_injective he
  omega
lemma Fresh.early {i j y : ℕ} (h : Fresh i y) (hj : j ≤ i) : Fresh j y :=
  fun k hk hkj => h k hk (hkj.trans hj)
lemma seen {y i : ℕ} (h : ¬ Fresh i y) : ∃ j, 1 ≤ j ∧ j ≤ i ∧ a j = y := by
  unfold Fresh at h
  push Not at h
  exact h

lemma d_ready (m T : ℕ) (X Z : ℝ) : prepared m T X Z (D m T X Z) := by
  intro y hy
  obtain ⟨hi,hl,hf,_,r,hr,hm,hd,hz⟩ := mem_filter.mp hy
  exact ⟨(mem_Icc.mp hi).1,(size_cast T).symm ▸ hl.1,hf,r,⟨hr,hm,hz⟩,hd⟩

lemma make_late {T i y : ℕ} {X : ℝ} (h : (y:ℝ)+X ≤ size T) (hi : Top i)
    (ha : (y:ℝ)+X ≤ a i) (hf : Fresh i y) : Late T X y :=
  ⟨by rwa [size_cast] at h,i,hi.1,hi.2.1,hi.2.2,ha,hf⟩

lemma cop_not_full {m n : ℕ} (hm : 1 < m) (hn : m.Coprime n) : ¬Full m n := by
  intro h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hn)) (h _ hp hd)

lemma p_cop {m T n : ℕ} {X : ℝ} (hm : 1 < m) (h : m.Coprime n)
    (hi : 0 < n) (hl : Late T X n) (hX : 0 ≤ X) : n ∈ P m T X := by
  have hu : (n:ℝ) ≤ 16*(T:ℝ)^2 := by linarith [hl.1]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by exact_mod_cast hu⟩,hl,Or.inl (cop_not_full hm h)⟩

lemma late_succ {T i : ℕ} {X : ℝ} (hX : 0 < X) (hn : Near i X)
    (hb : a i ≤ size T) (hg : (a (i+1):ℝ) + 0.9996*X ≤ a i) :
    Late T (V X) (a (i+1)) := by
  obtain ⟨k,hk,ht,hl⟩ := hn
  have h' : (a i:ℝ) ≤ size T := by exact_mod_cast hb
  exact make_late (by unfold V; linarith) ht (by unfold V; linarith) (fresh_prev (by omega))

lemma p_mono {m T : ℕ} {x y : ℝ} (h : x ≤ y) : P m T y ⊆ P m T x := by
  intro n hn
  obtain ⟨hi,⟨hu,i,h1,h2,h3,ha,hf⟩,he⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,⟨by linarith,i,h1,h2,h3,by linarith,hf⟩,he⟩

def prior (X : Finset ℕ) := X.image succVal
def earlier (X : Finset ℕ) := X.image prevVal

lemma into_prior {i : ℕ} {X : Finset ℕ} (hi : 1 ≤ i) (h : a (i-1) ∈ X) :
    a i ∈ prior X := by
  exact mem_image.mpr ⟨a (i-1),h,by rw [succ_a,Nat.sub_add_cancel hi]⟩

lemma into_earlier {i : ℕ} {X : Finset ℕ} (h : a (i+1) ∈ X) : a i ∈ earlier X :=
  mem_image.mpr ⟨a (i+1),h,by rw [prev_a,Nat.add_sub_cancel]⟩

lemma prior_mass (X : Finset ℕ) : mass (prior X) ≤ mass X := mass_image_le _ _
lemma earlier_mass (X : Finset ℕ) : mass (earlier X) ≤ mass X := mass_image_le _ _

-- The full-multiple argument here is adapted from the parent reduction, R3.recent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0bf3dce4f1bc6c9fbb17597edcb6bcc5bad6967b/reductions/oeis-a387231-c2.R3.lean#L796-L830
lemma lift_rise {m B i p : ℕ} (hm : 1 < m) (cut : Cut m B)
    (hi : 3 ≤ i) (hl : B+m*p < a i)
    (up : a (i-1-1)<a (i-1)) (hp : p.Prime) (pd : p ∣ a (i-1)) :
    ∃ k, k < i ∧ Top k ∧ a i ≤ a k + m*p := by
  let f := m*p*((a i-1)/(m*p))
  have mp : 0< m*p := Nat.mul_pos (by omega) hp.pos
  have lo : a i≤f+m*p := by
    have d := Nat.div_add_mod (a i-1) (m*p)
    have e := Nat.mod_lt (a i-1) mp
    unfold f
    omega
  have lt : f<a i := by
    have d : f≤a i-1 := Nat.mul_div_le _ _
    omega
  have prev : ∃ j, 1≤j ∧ j< i ∧ a j=f := by
    by_contra! no
    have h := greedy (show 2≤ i-1 by omega) (show 0<f by omega)
      (fun j hj hji => no j hj (by omega))
      (Or.inl ⟨up,sharing_dvd hp.one_lt
        (show p∣f from dvd_mul_of_dvd_left (dvd_mul_left _ _) _) pd (a_pos (by omega))⟩)
    rw [show i-1+1=i by omega] at h
    omega
  obtain ⟨j,_,ji,ej⟩ := prev
  have hb : B<a j := by omega
  have md : m∣a j := by rw [ej]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨l,v⟩ := turn hm cut hb md
  have jj := (cut j hb).1
  have jne : j ≠ i-1 := by rintro rfl; omega
  refine ⟨j+1,by omega,⟨by omega,?_,?_⟩,by omega⟩
  · simpa only [Nat.add_sub_cancel,show j+1-2=j-1 by omega] using l
  · simpa only [Nat.add_sub_cancel] using v
end
end Rise

/-! ## 14. Small prime predecessors -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section
lemma Late.bound {T n : ℕ} {X : ℝ} (h : Late T X n) (hx : 0 ≤ X) : n ≤ size T := by
  have h' : (n:ℝ) ≤ size T := by rw [size_cast]; linarith [h.1]
  exact_mod_cast h'

lemma rise_prime {i : ℕ} (hi : 2 ≤ i) (hu : a (i-1) < a i) :
    ∃ p, Nat.Prime p ∧ p ∣ a (i+1) ∧ p ∣ a i := by
  rcases leave hi with h|h
  · exact common_prime h.2
  · exact (hu.not_ge h.1.le).elim

lemma entering_prime {i : ℕ} (hi : 3 ≤ i) (hu : a (i-1-1)<a (i-1)) :
    ∃ p, Nat.Prime p ∧ p ∣ a i ∧ p ∣ a (i-1) := by
  simpa only [show i-1+1=i by omega] using rise_prime (show 2 ≤ i-1 by omega) hu

lemma rise_greedy {i p y : ℕ} (hi : 2 ≤ i) (hu : a (i-1) < a i)
    (hp : p.Prime) (hd : p ∣ a i) (hpy : p ∣ y) (hy : 0 < y)
    (hf : Fresh (i+1) y) : a (i+1) < y := by
  have h := greedy hi hy (hf.early (Nat.le_succ _))
    (Or.inl ⟨hu, sharing_dvd hp.one_lt hpy hd (a_pos (by omega))⟩)
  exact lt_of_le_of_ne h (hf _ (by omega) le_rfl)

lemma cop_external {p m t : ℕ} (h : m.Coprime t) (hp : p.Prime) (hd : p ∣ t) :
    ¬ p ∣ m := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd h.symm)

structure Regime (m B e T C : ℕ) (X Z : ℝ) : Prop where
  hm : 1 < m
  cut : Cut m B
  tpos : 0 < T
  cpos : 2 ≤ C
  s2 : 2 ≤ S e T
  xp : 0 < X
  zp : 0 < Z
  bz : (B:ℝ) < Z
  mz : 2*(m:ℝ) < Z
  narrow : (m:ℝ)*Z ≤ 0.00005*X
  sizeZ : (size T:ℝ) ≤ (C:ℝ)*T*Z
  sizeZZ : (size T:ℝ) ≤ (C:ℝ)*Z^2
  short : Z * S e T ≤ size T

namespace Regime
variable {m B e T C : ℕ} {X Z : ℝ} (h : Regime m B e T C X Z)
include h

lemma z_small : Z ≤ 0.00005*X := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.hm.le
  exact (le_mul_of_one_le_left h.zp.le hm).trans h.narrow

lemma cap_prime {p q : ℕ} (hq : Z < q) (hb : p*q ≤ size T) : p ≤ C*T := by
  have hu : (p:ℝ)*q ≤ size T := by exact_mod_cast hb
  have h1 : (p:ℝ)*Z ≤ (C:ℝ)*T*Z :=
    (mul_le_mul_of_nonneg_left hq.le (by positivity)).trans (hu.trans h.sizeZ)
  exact_mod_cast le_of_mul_le_mul_right h1 h.zp

lemma cap_coef {p q k : ℕ} (hp : Z < p) (hq : Z < q) (hb : k*p*q ≤ size T) : k ≤ C := by
  have hu : (k:ℝ)*p*q ≤ size T := by exact_mod_cast hb
  have hh : (k:ℝ)*Z^2 ≤ (C:ℝ)*Z^2 := by
    refine le_trans ?_ (hu.trans h.sizeZZ)
    rw [sq,←mul_assoc]
    have := h.zp
    gcongr
  exact_mod_cast le_of_mul_le_mul_right hh (sq_pos_of_pos h.zp)

lemma abv {t : ℕ} (ht : 0.9996*X ≤ t) : B < t := by
  exact Nat.cast_lt.mp (show (B:ℝ)<t by linarith [h.bz,h.z_small,h.xp])

lemma near_small {i p : ℕ} (hi : 3 ≤ i) (ht : 0.9996*X ≤ a i) (up : a (i-1-1) < a (i-1))
    (hp : p.Prime) (hd : p ∣ a (i-1)) (hs : (p:ℝ) ≤ Z) : Near i X := by
  have hmp := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)).trans h.narrow
  have hl : B+m*p < a i := by
    have he : (B:ℝ)+m*p < a i := by linarith [h.bz,h.z_small,h.xp]
    exact_mod_cast he
  obtain ⟨k,hk,hk',he⟩ := lift_rise h.hm h.cut hi hl up hp hd
  have hu : (a i:ℝ) ≤ a k + m*p := by exact_mod_cast he
  exact ⟨k,hk.le,hk',by linarith⟩

lemma near_self {i : ℕ} (hi : 3 ≤ i) (up : a (i-1) < a i) (hd : a (i-1) < a (i-1-1)) :
    Near i X :=
  ⟨i,le_rfl,⟨hi,by rwa [show i-2=i-1-1 by omega],up⟩,by linarith [h.xp]⟩

lemma prime_medium {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hb : n ≤ size T)
    (he : Medium e T Z n) (hn : 0 < n) : p*S e T ≤ size T := by
  obtain ⟨q,hq,hqs,hqZ,hqd⟩ := he
  by_cases eq : p=q
  · subst p
    have hq' := (mul_le_mul_of_nonneg_right hqZ (Nat.cast_nonneg (α:=ℝ) (S e T))).trans h.short
    exact_mod_cast hq'
  · have hmul := ((Nat.coprime_primes hp hq).mpr eq).mul_dvd_of_dvd_of_dvd hd hqd
    exact (Nat.mul_le_mul_left p hqs.le).trans ((Nat.le_of_dvd hn hmul).trans hb)

lemma no_prime_before {i : ℕ} (hi : 3 ≤ i) (hup : a (i-1-1) < a (i-1))
    (hmed : Medium e T Z (a i)) (hlarge : ∀ p : ℕ, p.Prime → p ∣ a (i-1) → Z < p) :
    ¬ (a (i-1)).Prime := by
  intro hp
  have hz := hlarge _ hp (dvd_refl _)
  have hb : B < a (i-1) := Nat.cast_lt.mp (h.bz.trans hz)
  have hh : 2*m < a (i-1) := by exact_mod_cast h.mz.trans hz
  have he := prime_spike h.hm h.cut (show 2 ≤ i-1 by omega) hb hh hp hup
  rw [show i-1+1=i by omega] at he
  obtain ⟨q,hq,hl,hu,hd⟩ := hmed
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h2|hv
  · have := Nat.le_of_dvd (by decide : (0:ℕ)<2) h2
    have := h.s2
    omega
  · have heq := (Nat.dvd_prime hp).mp hv |>.resolve_left hq.ne_one
    exact hz.not_ge (heq ▸ hu)

end Regime
end
end Rise

/-! ## 15. Assigning the delays -/

namespace Rise
open Finset Filter OMA.S_oeis_a387231_c2 OMA.R_oeis_a387231_c2_R3
open scoped Classical
noncomputable section

def extra (T C : ℕ) (Z : ℝ) : Finset ℕ :=
  if Z < 4*T then pool T C else ∅
def light (m e T C : ℕ) (X Z : ℝ) :=
  P m T (V X) ∪ D m T (V X) Z ∪ simple m e T ∪ extra T C Z
def account (m e T C : ℕ) (X Z : ℝ) :=
  P m T (U X) ∪ prior (extra T C Z) ∪ earlier (light m e T C X Z)

lemma two_primes {n : ℕ} (h2 : 2 ≤ n) (hn : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨r,hr⟩ := hd
  have hr1 : r ≠ 1 := by rintro rfl; rw [mul_one] at hr; exact hn (hr.symm ▸ hp)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hr1
  exact ⟨p,q,hp,hq,by rw [hr]; exact Nat.mul_dvd_mul_left _ hqd⟩

lemma d_increase {m T : ℕ} {X Z Z' : ℝ} (h : Z ≤ Z') : D m T X Z ⊆ D m T X Z' := by
  intro n hn
  obtain ⟨hi,hl,hf,ht,p,hp,hm,hd,hz⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,hl,hf,ht,p,hp,hm,hd,hz.trans h⟩

lemma account_cost (m e T C : ℕ) (X Z : ℝ) :
    mass (account m e T C X Z) ≤ mass (P m T (U X)) + mass (P m T (V X)) +
       mass (D m T (V X) Z) + mass (simple m e T) + 2*mass (extra T C Z) := by
  let Q := extra T C Z
  let L := P m T (V X) ∪ D m T (V X) Z
  let M := L ∪ simple m e T
  have h1 := mass_union_le (P m T (V X)) (D m T (V X) Z)
  have h2 := mass_union_le L (simple m e T)
  have h3 := mass_union_le M Q
  have h4 := mass_union_le (P m T (U X)) (prior Q)
  have h5 := mass_union_le (P m T (U X) ∪ prior Q) (earlier (M ∪ Q))
  unfold account light
  dsimp [M,L,Q] at *
  linarith only [h1,h2,h3,h4,h5,prior_mass Q,earlier_mass (M ∪ Q)]

namespace Regime
variable {m B e T C : ℕ} {X Z : ℝ} (h : Regime m B e T C X Z)
include h

lemma extra_of_pair {n p q : ℕ} (hn : 0 < n) (hb : n ≤ size T) (hp : p.Prime)
    (hq : q.Prime) (hd : p*q ∣ n) (hpz : Z < p) (hqz : Z < q) :
    n ∈ extra T C Z := by
  have hpq := (Nat.le_of_dvd hn hd).trans hb
  have hz : Z < 4*T := by
    by_contra! hle
    have hh : 4*T < p := by exact_mod_cast hle.trans_lt hpz
    have hh' : 4*T < q := by exact_mod_cast hle.trans_lt hqz
    have hs := Nat.mul_lt_mul_of_lt_of_lt hh hh'
    unfold size at hpq
    nlinarith
  obtain ⟨k,hk⟩ := hd
  have he : n = k*p*q := hk.trans (by ring)
  have hk0 := Nat.pos_of_mul_pos_left (by rw [← hk]; exact hn : 0 < p*q*k)
  have hc := h.cap_coef hpz hqz (he.symm.le.trans hb)
  rw [extra,if_pos hz,he]
  exact in_pool hk0 hc hp hq (h.cap_prime hqz hpq) (h.cap_prime hpz (by rwa [mul_comm]))

lemma extra_or_small {n : ℕ} (hn : 0 < n) (hb : n ≤ size T) (ht : Two m n) :
    n ∈ extra T C Z ∨ small m Z n := by
  by_cases hs : small m Z n
  · exact Or.inr hs
  obtain ⟨p,q,hp,hq,hm,hm',hd⟩ := ht
  have h1 : Z < p := lt_of_not_ge fun h =>
    hs ⟨p,⟨hp,hm,h⟩,(dvd_mul_right _ _).trans hd⟩
  have h2 : Z < q := lt_of_not_ge fun h =>
    hs ⟨q,⟨hq,hm',h⟩,(dvd_mul_left _ _).trans hd⟩
  exact Or.inl (h.extra_of_pair hn hb hp hq hd h1 h2)

lemma d_drop (z : ℝ) : D m T X z ⊆ D m T X Z ∪ extra T C Z := by
  intro y hy
  obtain ⟨hi,hl,hf,ht,_⟩ := mem_filter.mp hy
  obtain ⟨hy0,hyb⟩ := mem_Icc.mp hi
  rcases h.extra_or_small hy0 hyb ht with he|⟨p,⟨hp,hpm,hpz⟩,hd⟩
  · exact mem_union_right _ he
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,hl,hf,ht,p,hp,hpm,hd,hpz⟩)

lemma classify {w p : ℕ} (hw : 0 < w) (hl : Late T (V X) w)
    (hp : p.Prime) (hpm : ¬p ∣ m) (hd : p ∣ w) (hs : p*S e T ≤ size T) :
    w ∈ light m e T C X Z := by
  have hu := hl.bound (by unfold V; linarith [h.xp])
  have hi := mem_Icc.mpr ⟨hw,hu⟩
  by_cases hf : Full m w
  · by_cases ht : Two m w
    · rcases h.extra_or_small hw hu ht with he|⟨r,⟨hr,hm,hz⟩,hrw⟩
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hi,hl,hf,ht,r,hr,hm,hrw,hz⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,ht,p,hp,hpm,hd,hs⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hl,Or.inl hf⟩)))

lemma before {i : ℕ} (ht : 0.9996*X ≤ a i) (hb : a i ≤ size T)
    (hc : m.Coprime (a i)) (hm : Medium e T Z (a i)) :
    a (i-1) ∈ extra T C Z ∨ Near i X := by
  obtain ⟨hi,hu,_,_⟩ := h.cut i (h.abv ht)
  have up := hu.mpr hc
  rcases arrive (show 2 ≤ i-1 by omega) with hpr|hpr
  · by_cases hs : ∃ p : ℕ, p.Prime ∧ p ∣ a (i-1) ∧ (p:ℝ) ≤ Z
    · obtain ⟨p,hp,hd,hz⟩ := hs
      exact Or.inr (h.near_small hi ht hpr hp hd hz)
    · push Not at hs
      obtain ⟨p,q,hp,hq,hd⟩ := two_primes (a_large (show 2 ≤ i-1 by omega))
        (h.no_prime_before hi hpr hm hs)
      exact Or.inl (h.extra_of_pair (a_pos (by omega)) (up.le.trans hb) hp hq hd
        (hs _ hp ((dvd_mul_right _ _).trans hd)) (hs _ hq ((dvd_mul_left _ _).trans hd)))
  · exact Or.inr (h.near_self hi up hpr)

lemma after {i : ℕ} (hi : 3 ≤ i) (hu : a (i-1) < a i)
    (hb : a i ≤ size T) (hc : m.Coprime (a i)) (hm : Medium e T Z (a i))
    (he : Near i X) (hg : (a (i+1):ℝ) + 0.9996*X ≤ a i) :
    a (i+1) ∈ light m e T C X Z := by
  obtain ⟨p,hp,hd,hpt⟩ := rise_prime (show 2 ≤ i by omega) hu
  exact h.classify (a_pos (by omega)) (late_succ h.xp he hb hg) hp (cop_external hc hp hpt) hd
    (h.prime_medium hp hpt hb hm (a_pos (by omega)))

lemma account_seen {j y : ℕ} (hy : 0 < y) (hf : Fresh (j+1) y)
    (hb : a j ≤ size T) (hc : m.Coprime (a j)) (hm : Medium e T Z (a j))
    (hs : shared m Z (a j) y)
    (hg : (y:ℝ)+0.9996*X ≤ a j) :
    a j ∈ account m e T C X Z := by
  have ht : 0.9996*X ≤ a j := by linarith [Nat.cast_nonneg (α:=ℝ) y]
  obtain ⟨hi,hu,_⟩ := h.cut j (h.abv ht)
  rcases h.before ht hb hc hm with hp|he
  · exact mem_union_left _ (mem_union_right _ (into_prior (by omega) hp))
  · obtain ⟨p,hp,hpt,hpy⟩ := hs
    have hl := rise_greedy (show 2 ≤ j by omega) (hu.mpr hc) hp.1 hpt hpy hy hf
    have hg' : (a (j+1):ℝ)+0.9996*X ≤ a j :=
      (add_le_add_left (Nat.cast_le.mpr hl.le) _).trans hg
    exact mem_union_right _ (into_earlier (h.after hi (hu.mpr hc) hb hc hm he hg'))

lemma charge_candidate :
    candidates m e T X Z (D m T X Z) ⊆ account m e T C X Z := by
  intro t ht
  obtain ⟨hi,hc,hm,y,hy,hs,hg⟩ := mem_filter.mp ht
  obtain ⟨ht0,hb⟩ := mem_Icc.mp hi
  obtain ⟨hy',⟨hcap,i,h1,h2,h3,h4,hf⟩,_⟩ := mem_filter.mp hy
  have hy0 := (mem_Icc.mp hy').1
  have ht' : (t:ℝ)+U X ≤ (y:ℝ)+X := by unfold U; linarith [hg.2,h.xp]
  by_cases hfr : Fresh i t
  · have hl : Late T (U X) t := ⟨ht'.trans hcap,i,h1,h2,h3,ht'.trans h4,hfr⟩
    exact mem_union_left _ (mem_union_left _ (p_cop h.hm hc ht0 hl (by unfold U; linarith [h.xp])))
  · obtain ⟨j,_,hji,rfl⟩ := seen hfr
    have hj : j < i := lt_of_le_of_ne hji (by
      intro e
      subst j
      linarith [hg.2,h.xp])
    exact h.account_seen hy0 (hf.early hj) hb hc hm hs hg.1

end Regime
end
end Rise

/-! ## 16. Uniform error estimates -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

def cost (x g : ℝ) := (x^100)⁻¹ + (x^g)⁻¹
def slope (x A : ℝ) := min 4 (V x / A)
def cutoff (z : ℝ) : ℕ := ⌈64/z^2⌉₊
def major (A : ℝ) := 400 * 80^3 * (2*A)^6

lemma cost_nonneg {x : ℝ} (hx : 0 < x) (g : ℝ) : 0 ≤ cost x g := by unfold cost; positivity

lemma cost_le {x g : ℝ} (hx : 0 < x) (hg : g ≤ 1) :
    (x^6)⁻¹ ≤ cost x g := by
  unfold cost
  rcases le_total x 1 with h|h
  · have h' : x^100 ≤ x^6 := pow_le_pow_of_le_one hx.le h (by decide)
    exact (one_div_le_one_div_of_le (by positivity) h' |>.trans'
      (by rw [one_div] : (x^6)⁻¹ ≤ 1/x^6)).trans (by rw [one_div];exact le_add_of_nonneg_right (by positivity))
  · have h' : x^g ≤ x^6 := by
      have h6 : g ≤ ((6:ℕ):ℝ) := by norm_num; linarith
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le h h6
    rw [← one_div, ← one_div (x^g)]
    exact (one_div_le_one_div_of_le (by positivity) h').trans (le_add_of_nonneg_left (by positivity))

lemma slope_pos {x A : ℝ} (hx : 0 < x) (ha : 0 < A) : 0 < slope x A := by
  unfold slope V
  positivity
lemma slope_four (x A : ℝ) : slope x A ≤ 4 := min_le_left _ _
lemma slope_le {x A : ℝ} (hx : 0 < x) (ha : 0 < A) : A * slope x A ≤ x := by
  have hl : slope x A ≤ V x/A := min_le_right _ _
  have hu := (le_div_iff₀ ha).mp hl
  unfold V at hu
  linarith
lemma cutoff_bounds {z : ℝ} (hz : 0 < z) (hf : z ≤ 4) :
    2 ≤ cutoff z ∧ 16 ≤ (cutoff z:ℝ)*z ∧ 16 ≤ (cutoff z:ℝ)*z^2 ∧
      (cutoff z:ℝ) * z^2 ≤ 80 := by
  have ha : 64/z^2 ≤ (cutoff z:ℝ) := Nat.le_ceil _
  have hb := (div_le_iff₀ (by positivity : 0 < z^2)).mp ha
  have hc : (cutoff z:ℝ) < 64/z^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hd : ((cutoff z:ℝ)-1)*z^2 < 64 :=
    (lt_div_iff₀ (by positivity)).mp (by linarith)
  have he := mul_le_mul_of_nonneg_left hf (show 0 ≤ (cutoff z:ℝ)*z by positivity)
  have h2 : 16 ≤ (cutoff z:ℝ)*z := by linarith
  have h3 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (cutoff z))
  have h4 : (2:ℝ) ≤ cutoff z := by linarith
  exact ⟨by exact_mod_cast h4,h2,by linarith,by nlinarith⟩

lemma extra_cost {x g A : ℝ} {T : ℕ} (ht : 0 < T) (hx : 0 < x) (ha : 0 < A) (hg : g ≤ 1) :
    scale T * mass (extra T (cutoff (slope x A)) (slope x A*T)) ≤ major A * cost x g := by
  let z := slope x A
  have hz := slope_pos hx ha
  have hh := cutoff_bounds hz (slope_four _ _)
  change scale T * mass (extra T (cutoff z) (z*T)) ≤ _
  unfold extra
  split_ifs with h
  · have h0 : (0:ℝ) < T := by positivity
    have hz4 : z < 4 := lt_of_mul_lt_mul_right h h0.le
    have hz' : z = V x/A := min_eq_right (le_of_not_ge (fun hu => hz4.not_ge (le_min le_rfl hu)))
    have hxz : x ≤ 2*A*z := by
      have h' : z*A = V x := (eq_div_iff ha.ne').mp hz'
      unfold V at h'
      linarith
    have he : (cutoff z:ℝ)*x^2 ≤ 80 * (2*A)^2 := by
      calc
        _ ≤ (cutoff z:ℝ)*(2*A*z)^2 := by gcongr
        _ = ((cutoff z:ℝ)*z^2)*(2*A)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh.2.2.2 (sq_nonneg _)
    have hmass := mass_pool ht (show 0 < cutoff z by have := hh.1; exact lt_of_lt_of_le (by decide) this)
    apply hmass.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (cost_le hx hg)
      (show 0 ≤ major A by unfold major; positivity))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ = 400*((cutoff z:ℝ)*x^2)^3 := by unfold poolBound; ring
      _ ≤ 400*(80*(2*A)^2)^3 := by gcongr
      _ = major A := by unfold major; ring
  · rw [mass_empty,mul_zero]
    exact mul_nonneg (by unfold major; positivity) (cost_nonneg hx _)

lemma root_power {e k T : ℕ} {x : ℝ} (he : 8 ≤ e) (hk : 6*e ≤ k)
    (h : 2 ≤ W (2*e) T) (hx : 0 < x) (hu : x ≤ 16*T) :
    x^((k:ℝ)⁻¹) ≤ W (2*e) T := by
  let H := W (2*e) T
  have h0 : 0 < H := by unfold H; omega
  have hhi : T < (H+1)^(2*e) := Nat.lt_pow_nthRoot_add_one (by omega) _
  have hl : 16*T ≤ H^k := by
    calc
      _ ≤ 2^4 * (H+1)^(2*e) := Nat.mul_le_mul (by decide) hhi.le
      _ ≤ H^4 * (H^2)^(2*e) := Nat.mul_le_mul (Nat.pow_le_pow_left h _)
        (Nat.pow_le_pow_left (by change 2 ≤ H at h; nlinarith) _)
      _ = H^(4+2*(2*e)) := by rw [← pow_mul,← pow_add]
      _ ≤ H^k := Nat.pow_le_pow_right h0 (by omega)
  rw [Real.rpow_inv_le_iff_of_pos hx.le (by positivity) (by exact_mod_cast (show 0 < k by omega)),
    Real.rpow_natCast]
  exact hu.trans (by exact_mod_cast hl)

lemma simple_cost {m e k : ℕ} (hm : 1 < m) (he : 8 ≤ e) (hk : 6*e ≤ k) :
    ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 16*T →
      scale T * mass (simple m e T) ≤ (16*smoothConst m : ℝ) * cost x (k:ℝ)⁻¹ := by
  have he' : 0 < 2*e := by omega
  filter_upwards [(root_tendsto he').eventually (eventually_ge_atTop 2),
    log_root he' 2, eventually_gt_atTop 0] with T hw hell ht
  intro x hx hu
  have hw2 : W (2*e) T^2 ≤ W e T :=
    root_ge (by omega) (by rw [←pow_mul];exact root_le he' _)
  have hw0 : 0 < W e T := lt_of_lt_of_le (pow_pos (by omega) _) hw2
  have hx' := root_power he hk hw hx hu
  have hh : (ell T:ℝ)^2 * x^((k:ℝ)⁻¹) ≤ W e T := by
    calc
      _ ≤ (W (2*e) T:ℝ) * W (2*e) T :=
        mul_le_mul (by exact_mod_cast hell) hx' (by positivity) (by positivity)
      _ ≤ _ := by rw [← sq]; exact_mod_cast hw2
  have hb := mass_simple hw0 hm
  rw [size_cast] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (show 0 ≤ ((x:ℝ)^100)⁻¹ by positivity))
    (by positivity : (0:ℝ) ≤ 16*smoothConst m))
  rw [scale_eq,div_mul_eq_mul_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hb,mul_le_mul_of_nonneg_right hh (mass_nn (simple m e T))]

lemma trivial_cost {m T : ℕ} {x g z : ℝ} (ht : 0 < T) (hx : 0 < x) (hl : x*ell T ≤ 1) :
    scale T * mass (D m T (x*T) z) ≤ 16 * cost x g := by
  have hs : mass (D m T (x*T) z) ≤ size T :=
    (mass_mono (filter_subset _ _)).trans (mass_Icc_one _).le
  have hx1 : x ≤ 1 := (le_mul_of_one_le_right hx.le (by exact_mod_cast ell_pos T :
    (1:ℝ) ≤ ell T)).trans hl
  have he : x^100 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1 (by decide)
  have hh : (ell T:ℝ)^2 * x^100 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left he (sq_nonneg (ell T:ℝ))
    nlinarith [show (x*ell T)^2 ≤ 1^2 by gcongr]
  have hh' : (ell T:ℝ)^2 ≤ (x^100)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact hh
  apply (mul_le_mul_of_nonneg_left hs (scale_nn T)).trans
  rw [size_cast,scale_eq]
  calc
    _ = 16*(ell T:ℝ)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh'.trans (le_add_of_nonneg_right (by positivity))) (by norm_num)
end
end Rise

/-! ## 17. Uniformity in the distance -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

lemma slope_lower {A x : ℝ} {T : ℕ} (ha : 1 ≤ A) (_hx : 0 < x) (hl : 1 ≤ x*ell T) :
    1/(2*A)*T/ell T ≤ slope x A*T := by
  have ha0 : 0 < A := by linarith
  have ht : (1:ℝ) ≤ ell T := by exact_mod_cast ell_pos T
  have ht' : (0:ℝ) < ell T := by linarith
  have hs : 1/(2*A)/ell T ≤ slope x A := by
    unfold slope
    apply le_min
    · rw [div_div,div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      unfold V
      linarith [mul_le_mul_of_nonneg_left hl ha0.le]
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

lemma sizes {x A : ℝ} (hx : 0 < x) (ha : 0 < A) (T : ℕ) :
    (size T:ℝ) ≤ (cutoff (slope x A):ℝ)*T*(slope x A*T) ∧
    (size T:ℝ) ≤ (cutoff (slope x A):ℝ)*(slope x A*T)^2 := by
  obtain ⟨_,h1,h2,_⟩ := cutoff_bounds (slope_pos hx ha) (slope_four _ _)
  rw [size_cast]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (T:ℝ))]
  · linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (T:ℝ))]

lemma medium_short {e T : ℕ} {x A : ℝ} (he : 8 ≤ e) (hw : 2 ≤ W e T) :
    slope x A * T * S e T ≤ size T := by
  have hst : S e T ≤ T :=
    (Nat.pow_le_pow_right (by omega : 0 < W e T) (by omega : 4 ≤ e)).trans (root_le (by omega) T)
  have h1 : (S e T:ℝ) ≤ T := by exact_mod_cast hst
  have hz := mul_le_mul_of_nonneg_right (slope_four x A) (Nat.cast_nonneg (α:=ℝ) T)
  rw [size_cast]
  linarith only [mul_le_mul hz h1 (by positivity) (by positivity),sq_nonneg (T:ℝ)]

lemma eventual_setup {m B e d : ℕ} {A : ℝ} (hm : 1 < m) (cut : Cut m B)
    (hd : 10 ≤ d) (he : 8 ≤ e) (ha : 1 ≤ A) (hA : 200000*(m:ℝ)*d ≤ A) :
    ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x → 1 ≤ x*ell T →
    10^10 ≤ x*T ∧ (d:ℝ)*(slope x A*T) ≤ cap m (length (x*T)) ∧
    Regime m B e T (cutoff (slope x A)) (x*T) (slope x A*T) := by
  have ha0 : 0 < A := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hB := grow_ratio (1/(2*A)) (by positivity) ((B:ℝ)+2*m+10^10)
  filter_upwards [hB,eventually_gt_atTop 0,(root_tendsto (show 0 < e by omega)).eventually
    (eventually_ge_atTop 2)] with T ht ht0 hw
  intro x hx hl
  have hz := ht.trans (slope_lower ha hx hl)
  have hz0 := mul_pos (slope_pos hx ha0) (show (0:ℝ)<T by positivity)
  have h1 : A * (slope x A*T) ≤ x*T := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slope_le hx ha0) (by positivity)
  have h2 : 200000*(m:ℝ)*d*(slope x A*T) ≤ x*T :=
    (mul_le_mul_of_nonneg_right hA hz0.le).trans h1
  have h3 := mul_le_mul_of_nonneg_right hd' (show 0 ≤ m*(slope x A*T) by positivity)
  have hX : 10^10 ≤ x*T := by
    have hb : 10^10 ≤ slope x A*T :=
      le_trans (le_add_of_nonneg_left (by positivity)) hz
    exact hb.trans ((le_mul_of_one_le_left hz0.le ha).trans h1)
  have hc : (d:ℝ)*(slope x A*T) ≤ cap m (length (x*T)) := by
    apply le_trans _ (cap_lower hm hX)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h2]
  have hsz := sizes hx ha0 T
  have cs := (cutoff_bounds (slope_pos hx ha0) (slope_four _ _)).1
  have hb : (B:ℝ)<slope x A*T := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmz : 2*(m:ℝ)<slope x A*T := by linarith [Nat.cast_nonneg (α:=ℝ) B]
  exact ⟨hX,hc,hm,cut,ht0,cs,hw.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _),
    by positivity,hz0,hb,hmz,by linarith only [h2,h3,hX],hsz.1,hsz.2,medium_short he hw⟩

lemma eventual_both {m B : ℕ} (hm : 1 < m) (ho : m.Coprime 2) (cut : Cut m B) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A → ∃ e : ℕ, 8 ≤ e ∧
    ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x → 1 ≤ x*ell T →
       10^10 ≤ x*T ∧ comparisonAt m e T (length (x*T)) (slope x A*T) ∧
       Regime m B e T (cutoff (slope x A)) (x*T) (slope x A*T) := by
  obtain ⟨d,e,hd,he,h⟩ := moving_blocks m hm ho
  refine ⟨200000*(m:ℝ)*d,?_⟩
  intro A hA ha
  have ha0 : 0 < A := by linarith
  refine ⟨e,he,?_⟩
  filter_upwards [eventual_setup hm cut hd he ha hA,h (1/(2*A)) (by positivity)] with T h1 h2
  intro x hx hl
  obtain ⟨hX,hc,hreg⟩ := h1 x hx hl
  have hz := slope_lower ha hx hl
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  exact ⟨hX,h2 _ _ (hz.trans ((le_mul_of_one_le_left hreg.zp.le hd').trans hc)) hz hc,hreg⟩
end
end Rise

/-! ## 18. The moving-cutoff estimate -/

namespace Rise
open Finset Filter
open scoped Classical
noncomputable section

lemma comparison_sum {m B e T C : ℕ} {X Z Z' : ℝ} (h : Regime m B e T C X Z)
    (hX : 10^10 ≤ X) (hc : comparisonAt m e T (length X) Z)
    (hz : Z ≤ Z') (Z₀ : ℝ) :
    1.8 * mass (D m T X Z₀) ≤ mass (P m T (U X)) + mass (P m T (V X))
        + mass (D m T (V X) Z') + mass (simple m e T) + 3.8*mass (extra T C Z) := by
  have h1 := candidate_count hc hX (d_ready m T X Z)
  have h2 := (mass_mono h.charge_candidate).trans (account_cost m e T C X Z)
  have h3 := mass_sub (h.d_drop Z₀)
  have h4 := mass_mono (d_increase (m:=m) (T:=T) (X:=V X) hz)
  linarith only [h1,h2,h3,h4]

def coefficient (m : ℕ) (A : ℝ) : ℝ := 16 + 16*smoothConst m + 4*major A

lemma coefficient_ge (m : ℕ) (A : ℝ) : 16 ≤ coefficient m A := by
  have ht : 0 ≤ major A := by unfold major; positivity
  unfold coefficient
  linarith [Nat.cast_nonneg (α:=ℝ) (smoothConst m)]

lemma empty_far {m T : ℕ} {x z : ℝ} (ht : 0 < T) (hx : 16*T < x) :
    D m T (x*T) z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  have hu := (d_ready m T (x*T) z _ hn).2.1
  rw [size_cast] at hu
  linarith [mul_lt_mul_of_pos_right hx (show (0:ℝ)<T by positivity),Nat.cast_nonneg (α:=ℝ) n]

lemma moving_estimate {m B : ℕ} (hm : 1 < m) (ho : m.Coprime 2) (cut : Cut m B) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ x : ℝ, 0 < x →
        scale T * mass (D m T (x*T) (x/A*T)) ≤
        3/5 * (scale T * mass (D m T (V (x*T)) (V x/A*T))) +
        2 * (scale T * mass (P m T (U (x*T)))) +
        scale T * mass (P m T (V (x*T))) + C * cost x (k:ℝ)⁻¹ := by
  obtain ⟨A₀,ha⟩ := eventual_both hm ho cut
  refine ⟨A₀,?_⟩
  intro A hA ha'
  obtain ⟨e,he,h⟩ := ha A hA ha'
  refine ⟨6*e,?_⟩
  intro k hk
  have hc := coefficient_ge m A
  refine ⟨coefficient m A,by linarith,?_⟩
  filter_upwards [h, simple_cost hm he hk.le,eventually_gt_atTop 0] with T hr hs ht
  intro x hx
  let g := (k:ℝ)⁻¹
  have hc0 := cost_nonneg hx g
  have hn0 := mul_nonneg (scale_nn T) (mass_nn (D m T (V (x*T)) (V x/A*T)))
  have hn1 := mul_nonneg (scale_nn T) (mass_nn (P m T (U (x*T))))
  have hn2 := mul_nonneg (scale_nn T) (mass_nn (P m T (V (x*T))))
  by_cases hfar : 16*T < x
  · rw [empty_far ht hfar,mass_empty,mul_zero]
    linarith only [hn0,hn1,hn2,mul_nonneg (show 0 ≤ coefficient m A by linarith) hc0]
  by_cases hl : 1 ≤ x*ell T
  · obtain ⟨hX,hb,hreg⟩ := hr x hx hl
    have hz : slope x A*T ≤ V x/A*T := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have hsum := mul_le_mul_of_nonneg_left (comparison_sum hreg hX hb hz (x/A*T)) (scale_nn T)
    have hh := hs x hx (le_of_not_gt hfar)
    have hg : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))
    have hbound := extra_cost ht hx (by linarith : 0 < A) hg
    have hc' : 0 ≤ major A := by unfold major; positivity
    unfold coefficient
    linarith only [hn0,hn1,hn2,hsum,hh,hbound,hc0,mul_nonneg hc' hc0,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (smoothConst m)) hc0]
  · have hh := trivial_cost (m:=m) (z:=x/A*T) (g:=g) ht hx (le_of_not_ge hl)
    linarith only [hn0,hn1,hn2,hh,mul_le_mul_of_nonneg_right hc hc0]
end
end Rise

open Filter Rise in
theorem OMA.solution : OMA.R_oeis_a387231_c2_R3_H4_R1.H2 := by
  intro m B hm ho cut
  obtain ⟨A₀,h⟩ := moving_estimate (B:=B) hm ho cut
  refine ⟨A₀,?_⟩
  intro A hA ha
  obtain ⟨k₀,hk⟩ := h A hA ha
  refine ⟨k₀,?_⟩
  intro k hl
  obtain ⟨C,hC,h⟩ := hk k hl
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T ht
  intro x hx
  have he := ht x hx
  unfold U V at he
  rw [← mul_assoc (1999/2000:ℝ) x (T:ℝ), ← mul_assoc (1/10000:ℝ) x (T:ℝ)] at he
  unfold scale mass D P Late Full Two Fresh cost at he
  convert! he using 1 <;> congr!
