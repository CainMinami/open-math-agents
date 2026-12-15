import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3_H1_R1
import Mathlib

/-
Adapted from @ysanatomic's merged Tunnell_even development for CongruentNumber.Tunnell_even_converse.R1.H2.R3.H1.R1.H3.

# Rankin integral and toric trace for the signed winding square

The first step pairs the level-32 eta product with the quadratic ideal theta
series, with one common nonzero period. The second identifies the odd Fourier
contribution of the traced theta products. The third evaluates the winding
calibrations at 1 and 17 and exhibits a class of discriminant −136.
-/
namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3_H1_R1_H3_R1

section HelperLemmas

open CongruentNumber

open MatrixGroups UpperHalfPlane Finset

lemma trace_eq_neg_sum (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x) := by
  let f (x : ZMod p.val) := x^3 - (n : ZMod p.val)^2*x
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hf (x : ZMod p.val) : ((univ.filter fun y : ZMod p.val => y^2=f x).card : ℤ) =
      quadraticChar (ZMod p.val) (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc (f x)
  change (p.val : ℤ) - ((univ.filter fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = f xy.1).card : ℤ) = - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (f x)
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, Nat.cast_sum, hf, Finset.sum_add_distrib]
  simp [ZMod.card]

theorem traceOfFrobenius_twist (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p.val ≠ 2) (hn : ¬ p.val ∣ n) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) = quadraticChar (ZMod p.val) (n : ZMod p.val) * ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - ((1 : ℕ) : ZMod p.val)^2 * xy.1)).card) := by
  have hn0 : (n : ZMod p.val) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  rw [trace_eq_neg_sum n p hp, trace_eq_neg_sum 1 p hp, mul_neg, neg_inj, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p.val) hn0)
    (fun x : ZMod p.val => quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x))]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar (ZMod p.val) (((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x)) = _
  rw [show ((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x) =
    (n : ZMod p.val)^2 * ((n : ZMod p.val)*(x^3-x)) by ring, map_mul, quadraticChar_sq_one' hn0]
  simp [map_mul]


lemma weight_prime_power (p : Nat.Primes) (s : ℝ) (k : ℕ) (a : ℂ) :
    a / ((p.val ^ k : ℕ) : ℂ) ^ (s : ℂ) = a * ((p.val : ℂ) ^ (-(s : ℂ))) ^ k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
      Complex.cpow_neg, inv_pow, div_eq_mul_inv]

theorem tsum_of_euler_recurrence (c : ℕ → ℂ) (A B : ℂ) (hs : Summable c)
    (h0 : c 0 = 1) (h1 : c 1 = A)
    (hr : ∀ r, c (r + 2) = A * c (r + 1) - B * c r) :
    HasSum c ((1 - A + B)⁻¹) := by
  let S := ∑' k, c k
  let S1 := ∑' k : ℕ, c (k + 1)
  let S2 := ∑' k : ℕ, c (k + 2)
  have hs1 : Summable (fun k : ℕ => c (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have hS0 : S = 1 + S1 := by simpa only [S, S1, h0] using hs.tsum_eq_zero_add
  have hS1 : S1 = A + S2 := by simpa only [S1, S2, h1] using hs1.tsum_eq_zero_add
  have hS2 : S2 = A * S1 - B * S := by
    dsimp only [S2, S1, S]
    simp_rw [hr]
    rw [Summable.tsum_sub (hs1.mul_left A) (hs.mul_left B), tsum_mul_left, tsum_mul_left]
  have heq : (1 - A + B) * S = 1 := by
    linear_combination (1 - A) * hS0 + hS1 + hS2
  have hne : 1 - A + B ≠ 0 := by
    intro hz
    simp [hz] at heq
  have hS : S = (1 - A + B)⁻¹ := by
    field_simp [hne]
    simpa [mul_comm] using heq
  exact hS ▸ hs.hasSum


lemma finite_D (n : ℕ) : (D n).Finite := by
  let box := Set.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  have hbox : box.Finite := Set.finite_Icc _ _
  apply (hbox.prod (hbox.prod hbox)).subset
  rintro ⟨x, y, z⟩ h
  change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at h
  have hbound (v : ℤ) (hv : v ^ 2 ≤ (n : ℤ)) : v ∈ box := by
    constructor <;> nlinarith [sq_nonneg (v - 1), sq_nonneg (v + 1), sq_nonneg v]
  apply And.intro (hbound x ?_) (And.intro (hbound y ?_) (hbound z ?_)) <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]


lemma y_residues {n : ℕ} (hn : n % 8 = 2) {x y z : ℤ} (h : (x, y, z) ∈ D n) :
    y % 4 = 1 ∨ y % 4 = 3 := by
  change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at h
  have hn' : (n : ℤ) % 8 = 2 := by exact_mod_cast hn
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd y
  · ring_nf at h
    omega
  · omega

lemma sign_pairing {n : ℕ} (hn : n % 8 = 2) (hfin : (D n).Finite) (P : ℤ → Prop) :
    {u ∈ D n | P u.2.2}.ncard =
      2 * {u ∈ D n | P u.2.2 ∧ u.2.1 % 4 = 1}.ncard := by
  let S (r : ℤ) := {u ∈ D n | P u.2.2 ∧ u.2.1 % 4 = r}
  have hunion : {u ∈ D n | P u.2.2} = S 1 ∪ S 3 := by
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨hd, hp⟩
      rcases y_residues hn hd with h | h
      · exact Or.inl ⟨hd, hp, h⟩
      · exact Or.inr ⟨hd, hp, h⟩
    · rintro (⟨hd, hp, -⟩ | ⟨hd, hp, -⟩) <;> exact ⟨hd, hp⟩
  have hdisj : Disjoint (S 1) (S 3) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨-, -, h⟩ ⟨-, -, h'⟩
    omega
  have hcard : (S 3).ncard = (S 1).ncard := by
    refine Set.ncard_congr (fun u _ ↦ (u.1, -u.2.1, u.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hd, hp, hr⟩
      exact ⟨by simpa [D] using hd, hp, by dsimp at hr ⊢; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ heq
      simpa using heq
    · rintro ⟨x, y, z⟩ ⟨hd, hp, hr⟩
      refine ⟨(x, -y, z), ⟨by simpa [D] using hd, hp, ?_⟩, by simp⟩
      dsimp at hr ⊢
      omega
  change _ = 2 * (S 1).ncard
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset (Set.sep_subset _ _))
    (hfin.subset (Set.sep_subset _ _)), hcard, two_mul]

-- Pair the residue-zero terms via the norm-preserving rational reflection.
lemma reflect_zero {a z : ℤ} (ha : a % 2 = 1) (hr : (a + 2*z) % 3 = 0) :
    let b := (-a - 8*z) / 3
    let w := (z - a) / 3
    b^2 + 8*w^2 = a^2 + 8*z^2 ∧
    (b + 2*w) % 3 = 0 ∧ w % 2 = 1 - z % 2 ∧
    (-b - 8*w) / 3 = a ∧ (w - b) / 3 = z := by
  dsimp only
  have h₁ : 3 * ((-a-8*z)/3) = -a-8*z := by omega
  have h₂ : 3 * ((z-a)/3) = z-a := by omega
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  generalize (-a-8*z)/3 = b at h₁ ⊢
  generalize (z-a)/3 = w at h₂ ⊢
  nlinarith only [congrArg (fun a : ℤ => a^2) h₁, congrArg (fun a : ℤ => a^2) h₂]

lemma reflection_card {n : ℕ} (hn : n % 8 = 2) :
    {u ∈ D n | Even u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard = {u ∈ D n | Odd u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard := by
  let f (u : ℤ × ℤ × ℤ) := (u.1, (-u.2.1 - 8*u.2.2) / 3, (u.2.2 - u.2.1) / 3)
  have works {x y z : ℤ} (hD : (x,y,z) ∈ D n) (hr : (y+2*z)%3=0) :
      f (x,y,z) ∈ D n ∧ ((f (x,y,z)).2.1 + 2*(f (x,y,z)).2.2) % 3 = 0 ∧
      (f (x,y,z)).2.2 % 2 = 1 - z%2 ∧ f (f (x,y,z)) = (x,y,z) := by
    have hyo := y_residues hn hD
    obtain ⟨hq,hres,hpar,hi,hj⟩ := reflect_zero (a := y) (z := z) (by omega) hr
    refine ⟨?_,hres,hpar,?_⟩
    · change (n:ℤ) = 8*x^2 + 2*y^2 + 16*z^2 at hD
      change (n:ℤ) = 8*x^2 + 2*((-y-8*z)/3)^2 + 16*((z-y)/3)^2
      linarith
    · simp [f, hi, hj]
  refine Set.ncard_congr (fun u _ => f u) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ ⟨hd, hp, hr⟩
    obtain ⟨hd', hr', hp', -⟩ := works hd hr
    refine ⟨hd', ?_, hr'⟩
    rw [Int.odd_iff]
    change Even z at hp
    rw [Int.even_iff] at hp
    omega
  · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ ⟨hd,-,hr⟩ ⟨hd',-,hr'⟩ h
    simpa only [(works hd hr).2.2.2,(works hd' hr').2.2.2] using congrArg f h
  · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
    obtain ⟨hd',hr',hp',hi⟩ := works hd hr
    refine ⟨f (x,y,z), ⟨hd',?_,hr'⟩,hi⟩
    rw [Int.even_iff]
    change Odd z at hp
    rw [Int.odd_iff] at hp
    omega

lemma residue_partition (n : ℕ) (P : ℤ → Prop) (hP : ∀ z, P (-z) ↔ P z) :
    {u ∈ D n | P u.2.2}.ncard =
      {u ∈ D n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard + 2 * {u ∈ D n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard := by
  let S (r : ℤ) := {u ∈ D n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = r}
  have hun : {u ∈ D n | P u.2.2} = S 0 ∪ S 1 ∪ S 2 := by
    ext u
    constructor
    · rintro ⟨hD,hp⟩
      have hr : (u.2.1+2*u.2.2)%3 = 0 ∨ (u.2.1+2*u.2.2)%3 = 1 ∨
          (u.2.1+2*u.2.2)%3 = 2 := by omega
      rcases hr with h | h | h
      · exact Or.inl (Or.inl ⟨hD,hp,h⟩)
      · exact Or.inl (Or.inr ⟨hD,hp,h⟩)
      · exact Or.inr ⟨hD,hp,h⟩
    · rintro ((⟨hD,hp,-⟩ | ⟨hD,hp,-⟩) | ⟨hD,hp,-⟩) <;> exact ⟨hD,hp⟩
  have hdis {i j : ℤ} (h : i ≠ j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨-,-,hi⟩ ⟨-,-,hj⟩
    exact h (hi.symm.trans hj)
  have hcard : (S 1).ncard = (S 2).ncard := by
    refine Set.ncard_congr (fun u _ => (u.1,-u.2.1,-u.2.2)) ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
      exact ⟨by simpa [D] using hd, (hP _).mpr hp, by dsimp at hr ⊢; omega⟩
    · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ _ _ h
      simpa using h
    · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
      exact ⟨(x,-y,-z), ⟨by simpa [D] using hd, (hP _).mpr hp, by dsimp at hr ⊢; omega⟩, by simp⟩
  have hf (r : ℤ) : (S r).Finite := (finite_D n).subset (Set.sep_subset _ _)
  change _ = (S 0).ncard + 2*(S 2).ncard
  have hu2 : Disjoint (S 0 ∪ S 1) (S 2) :=
    (hdis (by decide : (0:ℤ) ≠ 2)).sup_left (hdis (by decide : (1:ℤ) ≠ 2))
  rw [hun, Set.ncard_union_eq hu2 ((hf 0).union (hf 1)) (hf 2),
      Set.ncard_union_eq (hdis (by decide : (0:ℤ) ≠ 1)) (hf 0) (hf 1), hcard]
  omega

theorem signed_mod_four_eq_mod_three {n : ℕ} (hn : n % 8 = 2) :
    ({u ∈ D n | Even u.2.2 ∧ u.2.1 % 4 = 1}.ncard : ℤ) -
      {u ∈ D n | Odd u.2.2 ∧ u.2.1 % 4 = 1}.ncard =
    ({u ∈ D n | Even u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard : ℤ) - {u ∈ D n | Odd u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard := by
  have h4e := sign_pairing hn (finite_D n) Even
  have h4o := sign_pairing hn (finite_D n) Odd
  have h3e := residue_partition n Even (by simp)
  have h3o := residue_partition n Odd (by simp)
  have h0 := reflection_card hn
  omega


open scoped PowerSeries.WithPiTopology

namespace FourierSeries


open PowerSeries PowerSeries.WithPiTopology Filter Finset
open scoped Topology

lemma order_tendsto (f : ℕ → ℕ) (hf : ∀ k, k < f k) :
    Tendsto (fun k => ((X : ℤ⟦X⟧) ^ f k).order) atTop (𝓝 ⊤) := by
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [order_X_pow]
  exact_mod_cast lt_of_le_of_lt hk (hf k)

lemma coeff_tprod_high (f : ℕ → ℕ) (hf : ∀ k, k < f k) {m d : ℕ} (hm : m ≤ d) :
    coeff m (∏ k ∈ range d, (1 - (X : ℤ⟦X⟧) ^ f k)) =
      coeff m (∏' k, (1 - (X : ℤ⟦X⟧) ^ f k)) := by
  have hmul : Multipliable (fun k => 1 - (X : ℤ⟦X⟧) ^ f k) := by
    simp only [sub_eq_add_neg]
    apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
    simpa only [order_neg] using order_tendsto f hf
  have ht := (continuous_coeff ℤ m).continuousAt.tendsto.comp hmul.hasProd
  rw [nhds_discrete] at ht
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tendsto_pure.mp ht)
  specialize hs (range d ∪ s) subset_union_right
  refine Eq.trans ?_ hs
  clear hs
  change _ = coeff m (∏ k ∈ range d ∪ s, (1 - (X : ℤ⟦X⟧) ^ f k))
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [union_insert]
    by_cases h : k ∈ range d ∪ s
    · rw [insert_eq_of_mem h]
      apply ih
    · have hkd : d ≤ k := Nat.le_of_not_gt (fun h' => h (mem_union_left _ (mem_range.mpr h')))
      have hkm : ¬ f k ≤ m := by have := hf k; omega
      rw [prod_insert h, mul_comm, mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg hkm,
        sub_zero]
      apply ih

lemma coeff_tsum_high (f : ℕ → ℕ) (hf : ∀ k, k < f k) {m d : ℕ} (hm : m ≤ d) :
    coeff m (∑ k ∈ range d, (X : ℤ⟦X⟧) ^ f k) =
      coeff m (∑' k, (X : ℤ⟦X⟧) ^ f k) := by
  have hsum := summable_of_tendsto_order_atTop_nhds_top ℤ (order_tendsto f hf)
  have ht := (continuous_coeff ℤ m).continuousAt.tendsto.comp hsum.hasSum
  rw [nhds_discrete] at ht
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tendsto_pure.mp ht)
  specialize hs (range d ∪ s) subset_union_right
  refine Eq.trans ?_ hs
  clear hs
  change _ = coeff m (∑ k ∈ range d ∪ s, (X : ℤ⟦X⟧) ^ f k)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [union_insert]
    by_cases h : k ∈ range d ∪ s
    · rw [insert_eq_of_mem h]
      apply ih
    · have hkd : d ≤ k := Nat.le_of_not_gt (fun h' => h (mem_union_left _ (mem_range.mpr h')))
      have hkm : m ≠ f k := by have := hf k; omega
      rw [sum_insert h, map_add, coeff_X_pow, if_neg hkm, zero_add]
      apply ih

lemma mul_coeff_congr {p q p' q' : ℤ⟦X⟧} {d : ℕ}
    (hp : ∀ m ≤ d, coeff m p = coeff m p') (hq : ∀ m ≤ d, coeff m q = coeff m q') :
    ∀ m ≤ d, coeff m (p * q) = coeff m (p' * q') := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1 + t.2 = m := mem_antidiagonal.mp ht
  rw [hp t.1 (by omega), hq t.2 (by omega)]

theorem finite_eq_infinite (d : ℕ) :
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Icc 1 d, X ^ (4 * k ^ 2)
    (eta * theta).coeff d =
      coeff d ((PowerSeries.X : ℤ⟦X⟧) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (8 * (k + 1)))) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (16 * (k + 1)))) *
        (1 + 2 * ∑' k : ℕ, PowerSeries.X ^ (4 * (k + 1) ^ 2))) := by
  dsimp only
  have hI : Icc 1 d = Ico 1 (d + 1) := by ext k; simp
  rw [hI, Finset.prod_mul_distrib, Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
    Finset.sum_Ico_eq_sum_range, ← mul_assoc, ← Polynomial.coeff_coe]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_add, map_sum, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Nat.add_one_sub_one, add_comm 1]
  apply mul_coeff_congr _ _ d le_rfl
  · apply mul_coeff_congr
    · apply mul_coeff_congr
      · exact fun _ _ => rfl
      · exact fun m hm => coeff_tprod_high (fun k => 8 * (k+1)) (by intro k; omega) hm
    · exact fun m hm => coeff_tprod_high (fun k => 16 * (k+1)) (by intro k; omega) hm
  · intro m hm
    rw [map_add, map_add]
    congr 1
    apply mul_coeff_congr (fun _ _ => rfl) _ m hm
    exact fun k hk => coeff_tsum_high (fun j => 4 * (j+1)^2)
      (by intro j; nlinarith [Nat.zero_le (j*j)]) hk

end FourierSeries

-- Expand each finite Euler product through the coefficient under consideration.
open Finset Polynomial

lemma coeff_union_range {m d : ℕ} (hmd : m ≤ d) (s : Finset ℕ) :
    (∏ k ∈ range d ∪ s, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m =
      (∏ k ∈ range d, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.union_insert]
    by_cases h : k ∈ range d ∪ s
    · simpa [Finset.insert_eq_of_mem h] using ih
    · have hkm : ¬ k + 1 ≤ m := by
        have hkd : k ∉ range d := fun h' => h (Finset.mem_union_left _ h')
        simp only [mem_range, not_lt] at hkd
        omega
      rw [Finset.prod_insert h, mul_comm, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_pow', if_neg hkm, sub_zero, ih]

lemma euler_coeff {m d : ℕ} (hmd : m ≤ d) :
    (∏ k ∈ range d, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m =
      (PowerSeries.pentagonalSeries ℤ).coeff m := by
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  specialize ht (range d ∪ t) (Finset.subset_union_right)
  rw [← coeff_union_range hmd t, ← Polynomial.coeff_coe]
  convert ht using 2
  change Polynomial.coeToPowerSeries.ringHom (∏ k ∈ range d ∪ t, (1 - (X : ℤ[X]) ^ (k + 1))) = _
  rw [map_prod]
  simp

lemma mem_box_of_pentagonal_le {i : ℤ} {d : ℕ} (hi : pentagonal i ≤ d) :
    i ∈ Icc (-(d : ℤ)) (d : ℤ) := by
  have hp := two_mul_natCast_pentagonal i
  have h : (pentagonal i : ℤ) ≤ d := by exact_mod_cast hi
  rw [mem_Icc]
  rcases le_or_gt 1 i with hpos | hneg
  · have hmul : 0 ≤ i * (i - 1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith
  · have hmul : 0 ≤ i * (i + 1) := by
      by_cases hi : i = 0
      · simp [hi]
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith [sq_nonneg i]

lemma base_coeff {d m : ℕ} (hm : m ≤ d) :
    (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ k)).coeff m =
    (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ), monomial (pentagonal i) (Int.negOnePow i : ℤ)).coeff m := by
  have hI : Icc 1 d = Ico 1 (d + 1) := by ext k; simp
  rw [hI, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_one_sub_one, add_comm 1]
  rw [euler_coeff hm, Polynomial.finsetSum_coeff]
  by_cases h : ∃ i, pentagonal i = m
  · obtain ⟨i, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single i]
    · simp only [coeff_monomial, if_true, Int.cast_id]
    · intro j hj hji
      simp [coeff_monomial, hji]
    · exact fun hi => False.elim (hi (mem_box_of_pentagonal_le hm))
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have he : pentagonal i ≠ m := fun he => h ⟨i, he⟩
    simp [coeff_monomial, he]

theorem dilated_coeff {a d m : ℕ} (ha : 0 < a) (hm : m ≤ d) :
    (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ (a * k))).coeff m =
    (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ), monomial (a * pentagonal i) (Int.negOnePow i : ℤ)).coeff m := by
  have h := base_coeff (le_trans (Nat.div_le_self m a) hm)
  have eqn : (expand ℤ a (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ k))).coeff m =
      (expand ℤ a (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ),
        monomial (pentagonal i) (Int.negOnePow i : ℤ))).coeff m := by
    simp only [coeff_expand ha, h]
  simpa only [map_prod, map_sub, map_one, map_pow, expand_X, ← pow_mul, map_sum,
    expand_monomial, Nat.mul_comm] using eqn

lemma theta_as_sum (d : ℕ) :
    (1 + 2 * ∑ k ∈ Icc 1 d, (X : ℤ[X]) ^ (4 * k ^ 2)) =
      ∑ x ∈ Icc (-(d : ℤ)) d, monomial (4 * x.natAbs ^ 2) (1 : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1), Nat.cast_succ,
      sum_Icc_succ_eq_add_endpoints, mul_add, ← add_assoc, ih]
    have hpos : ((d : ℤ) + 1).natAbs = d + 1 := rfl
    have hneg : (-((d : ℤ) + 1)).natAbs = d + 1 := by rw [Int.natAbs_neg, hpos]
    rw [hpos, hneg]
    simp only [X_pow_eq_monomial, two_mul]
    abel

lemma coeff_mul_agree {d : ℕ} {p q r s : ℤ[X]}
    (hp : ∀ m ≤ d, p.coeff m = r.coeff m)
    (hq : ∀ m ≤ d, q.coeff m = s.coeff m) (m : ℕ) (hm : m ≤ d) :
    (p*q).coeff m = (r*s).coeff m := by
  simp only [coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have h : i + j = m := mem_antidiagonal.mp hij
  rw [hp i (by omega), hq j (by omega)]

lemma sum_sign_eq_ncard {α : Type*} (B : Finset α) (P : α → Prop) [DecidablePred P]
    (e : α → ℤ) (hB : ∀ a, P a → a ∈ B) :
    (∑ a ∈ B, if P a then ((e a).negOnePow : ℤ) else 0) =
      ({a | P a ∧ Even (e a)}.ncard : ℤ) - {a | P a ∧ Odd (e a)}.ncard := by
  classical
  have heq (a : α) :
      (if P a then ((e a).negOnePow : ℤ) else 0) =
      (if P a ∧ Even (e a) then 1 else 0) - (if P a ∧ Odd (e a) then 1 else 0) := by
    by_cases h : P a
    · rcases Int.even_or_odd (e a) with hp | hp
      · simp [h, hp, Int.not_odd_iff_even.mpr hp, Int.negOnePow_even _ hp]
      · simp [h, hp, Int.not_even_iff_odd.mpr hp, Int.negOnePow_odd _ hp]
    · simp [h]
  have hc (Q : ℤ → Prop) [DecidablePred Q] :
      {a | P a ∧ Q (e a)} = (↑(B.filter (fun a => P a ∧ Q (e a))) : Set α) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨hB a h.1, h⟩, And.right⟩
  simp_rw [heq]
  rw [sum_sub_distrib, hc Even, hc Odd]
  simp only [sum_boole, Set.ncard_coe_finset]

theorem coefficient_count (d : ℕ) :
    (((X : ℤ[X]) * ∏ k ∈ Icc 1 d, ((1 - X ^ (8*k)) * (1 - X ^ (16*k)))) *
      (1 + 2 * ∑ k ∈ Icc 1 d, X ^ (4*k^2))).coeff d =
      ({t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
        4 * t.2.2.natAbs ^ 2 = d ∧ Even (t.1 + t.2.1)}.ncard : ℤ) -
      {t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
        4 * t.2.2.natAbs ^ 2 = d ∧ Odd (t.1 + t.2.1)}.ncard := by
  classical
  let I := Icc (-(d : ℤ)) (d : ℤ)
  let S (a : ℕ) := ∑ i ∈ I, monomial (a * pentagonal i) (i.negOnePow : ℤ)
  let B := I ×ˢ (I ×ˢ I)
  let P (t : ℤ × ℤ × ℤ) := 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
      4 * t.2.2.natAbs ^ 2 = d
  have hB (t : ℤ × ℤ × ℤ) (ht : P t) : t ∈ B := by
    obtain ⟨i,j,x⟩ := t
    change 1 + 8 * pentagonal i + 16 * pentagonal j + 4 * x.natAbs ^ 2 = d at ht
    have hx : x.natAbs ≤ d := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs]
    have hx' : x ∈ I := by
      change x ∈ Icc (-(d : ℤ)) (d : ℤ)
      exact mem_Icc.mpr (by rw [← abs_le, ← Int.natCast_natAbs]; exact_mod_cast hx)
    exact mem_product.mpr ⟨mem_box_of_pentagonal_le (by dsimp; omega),
      mem_product.mpr ⟨mem_box_of_pentagonal_le (by dsimp; omega), hx'⟩⟩
  rw [prod_mul_distrib, ← mul_assoc, theta_as_sum]
  have hreplace := coeff_mul_agree
    (coeff_mul_agree (coeff_mul_agree (fun m _ => Eq.refl ((X : ℤ[X]).coeff m))
      (fun m hm => dilated_coeff (a := 8) (by decide) hm))
      (fun m hm => dilated_coeff (a := 16) (by decide) hm))
    (r := ((X : ℤ[X]) * S 8 * S 16))
    (fun m _ => Eq.refl ((∑ x ∈ I, monomial (4 * x.natAbs ^ 2) (1 : ℤ)).coeff m))
    d (le_refl d)
  rw [hreplace, ← sum_sign_eq_ncard B P (fun t => t.1+t.2.1) hB]
  simp only [S, B, P, sum_product, mul_sum, sum_mul, ← monomial_one_one_eq_X,
    monomial_mul_monomial, finsetSum_coeff, coeff_monomial, Int.negOnePow_add, Units.val_mul,
    one_mul, mul_one]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact sum_comm

-- Convert pentagonal indices to ternary representations in one residue class.
lemma quadratic_exponent (i j x : ℤ) :
    ((1 + 8 * pentagonal i + 16 * pentagonal j + 4 * x.natAbs ^ 2 : ℕ) : ℤ) =
      4 * x ^ 2 + (2 * i + 4 * j - 1) ^ 2 + 8 * (j - i) ^ 2 := by
  push_cast
  rw [sq_abs]
  linear_combination 4 * two_mul_natCast_pentagonal i + 8 * two_mul_natCast_pentagonal j

lemma reindex (d : ℕ) (P : ℤ → Prop)
    (hP : ∀ a b : ℤ, a % 2 = b % 2 → (P a ↔ P b)) :
    {u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 4 * u.2.2.natAbs ^ 2 = d ∧
      P (u.1 + u.2.1)}.ncard =
    {v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2 * v.2.2) % 3 = 2 ∧ P v.2.2}.ncard := by
  refine Set.ncard_congr (fun ⟨i, j, x⟩ _ ↦ (x, 2*i + 4*j - 1, j-i)) ?_ ?_ ?_
  · rintro ⟨i, j, x⟩ ⟨heq, hp⟩
    refine ⟨?_, by dsimp; omega, by dsimp; omega, ?_⟩
    · rw [← quadratic_exponent]
      exact_mod_cast heq
    · exact (hP (i+j) (j-i) (by omega)).mp hp
  · rintro ⟨i, j, x⟩ ⟨i', j', x'⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨by omega, by omega, heq.1⟩
  · rintro ⟨x, a, z⟩ ⟨heq, hodd, h3, hp⟩
    dsimp at heq hodd h3 hp
    let j := (a + 2*z + 1) / 6
    let i := j - z
    have hA : 2*i + 4*j - 1 = a := by dsimp [i,j]; omega
    have hZ : j-i = z := by dsimp [i]; omega
    refine ⟨(i, j, x), ⟨?_, (hP (i+j) z (by dsimp [i]; omega)).mpr hp⟩, ?_⟩
    · change 1 + 8 * pentagonal i + 16 * pentagonal j + 4 * x.natAbs ^ 2 = d
      apply Int.ofNat_inj.mp
      rw [quadratic_exponent, hA, hZ]
      exact heq
    · exact congrArg (Prod.mk x) (Prod.ext hA hZ)

lemma signed_reindex (d : ℕ) :
    ({u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 4 * u.2.2.natAbs ^ 2 = d ∧
      Even (u.1 + u.2.1)}.ncard : ℤ) -
    {u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 4 * u.2.2.natAbs ^ 2 = d ∧
      Odd (u.1 + u.2.1)}.ncard =
    ({v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ Even v.2.2}.ncard : ℤ) -
    {v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ Odd v.2.2}.ncard := by
  rw [reindex d Even (by simp only [Int.even_iff]; omega),
    reindex d Odd (by simp only [Int.odd_iff]; omega)]

lemma lattice_set_eq {n : ℕ} (hn : n % 8 = 2) (P : ℤ → Prop) :
    {v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((n / 2 : ℕ) : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ P v.2.2} =
    {v ∈ CongruentNumber.D n | P v.2.2 ∧ (v.2.1 + 2*v.2.2) % 3 = 2} := by
  have htwo : 2 * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
  ext ⟨x, a, z⟩
  constructor
  · rintro ⟨heq, -, hr, hp⟩
    refine ⟨?_, hp, hr⟩
    change (n : ℤ) = 8*x^2 + 2*a^2 + 16*z^2
    change 4*x^2 + a^2 + 8*z^2 = ((n / 2 : ℕ) : ℤ) at heq
    linarith
  · rintro ⟨hd, hp, hr⟩
    change (n : ℤ) = 8*x^2 + 2*a^2 + 16*z^2 at hd
    refine ⟨?_, ?_, hr, hp⟩
    · change 4*x^2 + a^2 + 8*z^2 = ((n / 2 : ℕ) : ℤ)
      linarith
    · change a % 2 = 1
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd a
      · ring_nf at hd
        omega
      · omega

-- Reindex Euler's two pentagonal sums and cancel the residue-zero terms in pairs.
theorem signed_theta_expansion (n : ℕ) (hn : n % 8 = 2) :
    let d := n / 2
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Finset.Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Finset.Icc 1 d, X ^ (4 * k ^ 2)
    (eta * theta).coeff d =
      ({u ∈ D n | Even u.2.2 ∧ u.2.1 % 4 = 1}.ncard : ℤ) -
       {u ∈ D n | Odd u.2.2 ∧ u.2.1 % 4 = 1}.ncard := by
  dsimp only
  rw [coefficient_count, signed_reindex, lattice_set_eq hn Even, lattice_set_eq hn Odd]
  exact (signed_mod_four_eq_mod_three hn).symm


end HelperLemmas

open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate

def H1 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let w (d j : ℕ) : ℤ := if Odd j then jacobiSym (2*d:ℕ) j else 0
  let W (d : ℕ) (hd : 0<d) : ℤ :=
    haveI : NeZero (4*(2*d)) := ⟨by omega⟩
    let c (j : ℕ) : ℤ[X] := (X^(16*d-j)-X^j)*X^(4*d)
    let R := c (2*d)*∏ k∈range (4*d-1),c (k+1)
    let G := ∑ j : ZMod (4*(2*d)), C (w d j.val)*X^(2*j.val)
    (if (G-R) %ₘ cyclotomic (16*d) ℤ = 0 then 1 else -1)*
      ∑ j : ZMod (4*(2*d)), w d j.val*(S (2*d) j.val (2*d)).re
  let h (d : ℕ) : ℕ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    (s.filter (fun v => Odd v.1 ∧ Odd v.2.1 ∧ Even v.2.2 ∧ 0<v.1 ∧ 0<v.2.1)).card
  let θ (d : ℕ) (z : ℂ) := (h d:ℂ) + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-((2*d:ℕ):ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
  let A (d : ℕ) (z : ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*
    conj (θ d z*θ d (4*(z:ℂ)))
  let J (d : ℕ) := ∑' q : SL(2,ℤ) ⧸ Gamma0 (32*d), ∫ z in fdo, A d (q.out⁻¹ • z)
  ∃ C : ℂ, C≠0 ∧ ∀ d : ℕ, Squarefree d → (hd : d%4=1) → J d=(W d (by omega):ℂ)*C

def H2 : Prop :=
  let P (d : ℕ) : ℤ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    ((s.filter (fun v => v.1%4=v.2.1%4 ∧ v.2.2%8=0)).card:ℤ)-
      (s.filter (fun v => v.1%4=v.2.1%4 ∧ v.2.2%4=0 ∧
        (v.1+v.2.1+2*(v.2.2/4))%4=0)).card
  let h (d : ℕ) : ℕ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    (s.filter (fun v => Odd v.1 ∧ Odd v.2.1 ∧ Even v.2.2 ∧ 0<v.1 ∧ 0<v.2.1)).card
  let θ (d : ℕ) (z : ℂ) := (h d:ℂ) + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-((2*d:ℕ):ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
  let A (d : ℕ) (z : ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*
    conj (θ d z*θ d (4*(z:ℂ)))
  let J (d : ℕ) := ∑' q : SL(2,ℤ) ⧸ Gamma0 (32*d), ∫ z in fdo, A d (q.out⁻¹ • z)
  ∀ d : ℕ, Squarefree d → d%4=1 →
    (h 17:ℂ)^2*(4*J d-(P d:ℂ)^2*J 1)=(4*(h d:ℂ)^2-(P d:ℂ)^2*(h 1:ℂ)^2)*J 17

def H3 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let w (d j : ℕ) : ℤ := if Odd j then jacobiSym (2*d:ℕ) j else 0
  let W (d : ℕ) (hd : 0<d) : ℤ :=
    haveI : NeZero (4*(2*d)) := ⟨by omega⟩
    let c (j : ℕ) : ℤ[X] := (X^(16*d-j)-X^j)*X^(4*d)
    let R := c (2*d)*∏ k∈range (4*d-1),c (k+1)
    let G := ∑ j : ZMod (4*(2*d)), C (w d j.val)*X^(2*j.val)
    (if (G-R) %ₘ cyclotomic (16*d) ℤ = 0 then 1 else -1)*
      ∑ j : ZMod (4*(2*d)), w d j.val*(S (2*d) j.val (2*d)).re
  let h (d : ℕ) : ℕ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    (s.filter (fun v => Odd v.1 ∧ Odd v.2.1 ∧ Even v.2.2 ∧ 0<v.1 ∧ 0<v.2.1)).card
  ∀ k : ℕ, (hk : k%4=1) → (k=1 → W k (by omega)=4) ∧
    (k=17 → W k (by omega)=0 ∧ 0<h k)

lemma combine (W : (d : ℕ) → 0<d → ℤ) (P : ℕ→ℤ) (h : ℕ→ℕ) (J : ℕ→ℂ)
    (hW : ∃ C : ℂ, C≠0 ∧ ∀ d : ℕ, Squarefree d → (hd : d%4=1) → J d=(W d (by omega):ℂ)*C)
    (hJ : ∀ d : ℕ, Squarefree d → d%4=1 →
      (h 17:ℂ)^2*(4*J d-(P d:ℂ)^2*J 1)=(4*(h d:ℂ)^2-(P d:ℂ)^2*(h 1:ℂ)^2)*J 17)
    (hS : ∀ k : ℕ, (hk : k%4=1) → (k=1 → W k (by omega)=4) ∧ (k=17 → W k (by omega)=0 ∧ 0<h k)) :
    ∀ d : ℕ, Squarefree d → (hd : d%4=1) → W d (by omega)=P d^2 := by
  rintro d hs hd
  obtain ⟨C,hC,H⟩ := hW
  have e₁ := (hS 1 (by decide)).1 rfl
  have e₁₇ := (hS 17 (by decide)).2 rfl
  have E := hJ d hs hd
  rw [H d hs hd,H 1 squarefree_one (by decide),H 17 (by decide : Nat.Prime 17).squarefree (by decide),e₁,e₁₇.1] at E
  push_cast at E
  have e : (4*(h 17:ℂ)^2*C)*((W d (by omega):ℂ)-(P d:ℂ)^2)=0 := by linear_combination E
  have hp : (h 17:ℂ)≠0 := by exact_mod_cast e₁₇.2.ne'
  have q := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)) hC))
  exact_mod_cast q

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3_H1_R1.H3 := by
  intro a b c
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let w (d j : ℕ) : ℤ := if Odd j then jacobiSym (2*d:ℕ) j else 0
  let W (d : ℕ) (hd : 0<d) : ℤ :=
    haveI : NeZero (4*(2*d)) := ⟨by omega⟩
    let c (j : ℕ) : ℤ[X] := (X^(16*d-j)-X^j)*X^(4*d)
    let R := c (2*d)*∏ k∈range (4*d-1),c (k+1)
    let G := ∑ j : ZMod (4*(2*d)), C (w d j.val)*X^(2*j.val)
    (if (G-R) %ₘ cyclotomic (16*d) ℤ = 0 then 1 else -1)*
      ∑ j : ZMod (4*(2*d)), w d j.val*(S (2*d) j.val (2*d)).re
  let P (d : ℕ) : ℤ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    ((s.filter (fun v => v.1%4=v.2.1%4 ∧ v.2.2%8=0)).card:ℤ)-
      (s.filter (fun v => v.1%4=v.2.1%4 ∧ v.2.2%4=0 ∧
        (v.1+v.2.1+2*(v.2.2/4))%4=0)).card
  let h (d : ℕ) : ℕ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    (s.filter (fun v => Odd v.1 ∧ Odd v.2.1 ∧ Even v.2.2 ∧ 0<v.1 ∧ 0<v.2.1)).card
  let θ (d : ℕ) (z : ℂ) := (h d:ℂ) + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-((2*d:ℕ):ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
  let A (d : ℕ) (z : ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*
    conj (θ d z*θ d (4*(z:ℂ)))
  let J (d : ℕ) := ∑' q : SL(2,ℤ) ⧸ Gamma0 (32*d), ∫ z in fdo, A d (q.out⁻¹ • z)
  exact combine W P h J a b c

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3_H1_R1_H3_R1
