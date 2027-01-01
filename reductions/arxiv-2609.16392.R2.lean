import OMAStatements.S_arxiv_2609_16392
import Mathlib

-- Reduction arxiv-2609.16392.R2 of Twisted Rational Zeros and Local-Global Principles for Linear Recurrence Sequences
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduction via polynomial tests on ratios

For the two conjectures on page 21 of arXiv 2609.16392. The prime case implies the
prime-power case. If all ratios are torsion, the local assumption forces an actual
integer zero by prime avoidance applied to one period, up to a unit factor.

For the other cases, sample degree-one primes of norm q at most X for which m divides
q - 1 and all bases are m-th powers. The period then divides (q - 1) / m. The two
inputs below concern this same sample. Their quantifiers take X large at fixed m first.
Neither estimate is assumed to follow from the heuristic in the paper.

* H1 concerns only univariate polynomial tests on a finite set of units. On a positive
  proportion of the sample, each exponent n admits a single pair (a,b) from a fixed
  finite list for the ratios triggered at n. A test on v triggers a ratio when v^n
  is a root modulo the prime and the ratio is an integral power of v up to torsion.
  The intended approach is to exclude independent algebraic roots by auxiliary
  power-residue conditions and synchronize the remaining finitely many rational
  exponents by a common large order divisor.
* H2 is a conjectural counting estimate on a single primitive subsum and one marked
  ratio of infinite order. A zero is primitive if no proper nonempty subsum vanishes.
  The support has rank at least two modulo torsion after common scaling. For some
  fixed polynomial, the relative frequency of primes admitting a primitive zero
  where the marked power escapes its roots tends to zero in the indicated order.

For each rank-one support, splitting the exponent into residue classes gives a
polynomial in the power of a generator. If the polynomial is identically zero,
grouping by degree contradicts primitivity. Torsion ratios use the test at 1.
Take the product of all test polynomials and apply a finite union bound. This
selects a prime avoiding any prescribed nonzero element, on which all primitive
subsum relations have one common rational exponent for a given zero.

Partition each local zero into primitive blocks and divide by one base power per
block. A finite choice argument fixes the exponent and block anchors, retaining
avoidance of any nonzero element. The product of the residue rings now contains
the coefficient ring faithfully. Pass to a prime quotient disjoint from its
nonzero elements and embed the integral closure of the coefficient ring into an
algebraic closure of the number field. Restoring the anchor roots gives the TRZ.
-/

namespace OMA.R_arxiv_2609_16392_R2

open OMA.S_arxiv_2609_16392 IsDedekindDomain
open scoped NumberField nonZeroDivisors
universe u v

open Polynomial Filter

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K),
    (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (d : ℕ) (u : Fin d → Rˣ), Function.Injective u →
    (¬ ∃ (M : ℕ) (w : Rˣ), 0 < M ∧ ∀ i, u i ^ M = w) →
    ∀ (V : Finset Rˣ) (P : R[X]), P ≠ 0 →
    ∃ T : Finset (ℤ × ℕ), ∀ x : R, x ≠ 0 → ∃ k : ℕ,
    ∃ᶠ m : ℕ in atTop, m.Prime ∧ ∃ᶠ X : ℕ in atTop,
      let A : Set (Ideal R) := {p | p.IsPrime ∧ p ≠ ⊥ ∧
        ∃ q h : ℕ, q.Prime ∧ q ≤ X ∧ Nat.card (R ⧸ p) = q ∧ q = m * h + 1 ∧
          ∀ i, (u i ^ h : Rˣ).val - 1 ∈ p}
      let G : Set (Ideal R) := {p ∈ A | x ∉ p ∧
        ∀ n : ℤ, ∃ t ∈ T, 0 < t.2 ∧ ∀ i j : Fin d,
          (∃ v ∈ V, P.eval (v ^ n : Rˣ).val ∈ p ∧
            ∃ M a b : ℕ, 0 < M ∧ (u i / u j) ^ M = (v ^ a / v ^ b) ^ M) →
          ((u i / u j) ^ n : Rˣ).val ^ t.2 - ((u i / u j) ^ t.1 : Rˣ).val ∈ p}
      A.Finite ∧ A.ncard < k * G.ncard

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K),
    (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (d : ℕ) (c : Fin d → R) (u : Fin d → Rˣ), (∀ l, c l ≠ 0) → Function.Injective u →
    ∀ (s : Finset (Fin d)) (i j : Fin d), i ∈ s → j ∈ s →
      (¬ ∃ M : ℕ, 0 < M ∧ (u i / u j) ^ M = 1) →
      (¬ ∃ (v w : Rˣ) (M : ℕ) (e : Fin d → ℕ), 0 < M ∧
        ∀ l ∈ s, (u l * w) ^ M = (v ^ e l) ^ M) →
    ∃ P : R[X], P ≠ 0 ∧ ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, m.Prime → ∀ᶠ X : ℕ in atTop,
      let A : Set (Ideal R) := {p | p.IsPrime ∧ p ≠ ⊥ ∧
        ∃ q h : ℕ, q.Prime ∧ q ≤ X ∧ Nat.card (R ⧸ p) = q ∧ q = m * h + 1 ∧
          ∀ i, (u i ^ h : Rˣ).val - 1 ∈ p}
      let B : Set (Ideal R) := {p ∈ A | ∃ n : ℤ,
        (∑ l ∈ s, c l * (u l ^ n : Rˣ).val) ∈ p ∧
        (∀ t, t ⊂ s → t.Nonempty → ∑ l ∈ t, c l * (u l ^ n : Rˣ).val ∉ p) ∧
        P.eval ((u i / u j) ^ n : Rˣ).val ∉ p}
      k * B.ncard ≤ A.ncard

/-- A common multiple of the twist orders absorbs the roots of unity into the denominator. -/
theorem absorb_twists {K : Type u} [Field K] {d : ℕ} (c u : Fin d → K) :
    HasTwistedRationalZero c u ↔
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧ ∃ r : Fin d → AlgebraicClosure K,
      (∀ i, r i ^ b = algebraMap K (AlgebraicClosure K) (u i ^ a)) ∧
      ∑ i, algebraMap K (AlgebraicClosure K) (c i) * r i = 0 := by
  classical
  constructor
  · rintro ⟨a,b,hb,r,t,hr,ht,hs⟩
    choose m hm he using ht
    let M := ∏ i, m i
    have hM : 0 < M := Finset.prod_pos (fun i _ => hm i)
    have hkill (i : Fin d) : t i ^ M = 1 := by
      obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
      change t i ^ (∏ j, m j) = 1
      rw [hk, pow_mul, he i, one_pow]
    refine ⟨a * M, b * M, Nat.mul_pos hb hM, fun i => t i * r i, fun i => ?_, ?_⟩
    · rw [mul_pow, Nat.mul_comm, pow_mul, hkill, one_pow, one_mul, Nat.mul_comm, pow_mul,
        hr, ← map_pow, zpow_mul, zpow_natCast]
    · exact (Finset.sum_congr rfl fun i _ => by
        show algebraMap K (AlgebraicClosure K) (c i) * (t i * r i) =
          t i * algebraMap K (AlgebraicClosure K) (c i) * r i
        ac_rfl).trans hs
  · rintro ⟨a,b,hb,r,hr,hs⟩
    exact ⟨a,b,hb,r,fun _ => 1,hr,fun _ => ⟨1,by decide,one_pow _⟩, by simpa using hs⟩

/-- If one common power of the bases is constant, all terms are unit multiples of terms in a finite window. -/
theorem zero_of_periodic_ratio {R : Type u} [CommRing R] [IsDomain R]
    (avoid : ∀ x : R, x ≠ 0 → ∃ p : Ideal R, p.IsPrime ∧ p ≠ ⊥ ∧ x ∉ p)
    {d : ℕ} (c : Fin d → R) (u : Fin d → Rˣ) (M : ℕ) (hM : 0 < M)
    (w : Rˣ) (hw : ∀ i, u i ^ M = w)
    (h : HasZeroAtEveryPrime (recurrence c u)) : ∃ n : ℤ, recurrence c u n = 0 := by
  classical
  by_contra! hn
  obtain ⟨p,hp,hp0,hout⟩ := avoid (∏ j ∈ Finset.range M, recurrence c u j)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)
  obtain ⟨n,hen⟩ := h p hp hp0
  let j := (n % (M : ℤ)).toNat
  have hj : (j : ℤ) = n % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hj' : j ∈ Finset.range M := by
    have := Int.emod_lt_of_pos n (show 0 < (M : ℤ) by omega)
    rw [Finset.mem_range]
    omega
  have e : recurrence c u n = recurrence c u j * (w ^ (n / (M : ℤ)) : Rˣ).val := by
    unfold recurrence
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : u i ^ n = u i ^ (j : ℤ) * w ^ (n / (M : ℤ)) := by
      rw [← hw i, ← zpow_natCast, ← zpow_mul, ← zpow_add, hj, Int.emod_add_mul_ediv]
    rw [he, Units.val_mul, mul_assoc]
  rw [e] at hen
  exact hout (p.mem_of_dvd (Finset.dvd_prod_of_mem (fun j : ℕ => recurrence c u j) hj')
    ((Ideal.mul_unit_mem_iff_mem (I := p) (Units.isUnit _)).mp hen))

section Transfer

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Preserve an embedded domain when passing to a prime quotient of a product ring. -/
theorem diagonal_prime {A : Type v} [CommRing A] (f : R →+* A) (hf : Function.Injective f) :
    ∃ P : Ideal A, P.IsPrime ∧ Function.Injective ((Ideal.Quotient.mk P).comp f) := by
  have hd : Disjoint (↑(⊥ : Ideal A) : Set A) (↑(R⁰.map (f : R →* A)) : Set A) := by
    rw [Set.disjoint_left]
    intro x hx hs
    obtain ⟨r,hr,rfl⟩ := Submonoid.mem_map.mp hs
    have h0 : f r = 0 := Ideal.mem_bot.mp hx
    exact nonZeroDivisors.ne_zero hr (hf (h0.trans (map_zero f).symm))
  obtain ⟨P,hP,_,hd'⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  refine ⟨P,hP, (injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  by_contra hne
  have hmem : f x ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
  exact Set.disjoint_left.mp hd' hmem
    (Submonoid.mem_map.mpr ⟨x,mem_nonZeroDivisors_of_ne_zero hne,rfl⟩)

/-- The unknowns are integral by their monic power relations. Transfer them and all block sums together. -/
theorem lift_integral_system {A : Type v} [CommRing A] [IsDomain A] {L : Type u} [Field L]
    [IsAlgClosed L] (f : R →+* A) (hf : Function.Injective f) (g : R →+* L)
    (hg : Function.Injective g)
    {d : ℕ} (c v : Fin d → R) (j : Fin d → Fin d) (b : ℕ) (hb : 0 < b)
    (y : Fin d → A) (hy : ∀ i, y i ^ b = f (v i))
    (hs : ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), f (c i) * y i = 0) :
    ∃ z : Fin d → L, (∀ i, z i ^ b = g (v i)) ∧
      ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), g (c i) * z i = 0 := by
  let : Algebra R A := f.toAlgebra
  let : Algebra R L := g.toAlgebra
  have : Module.IsTorsionFree R A := (Module.isTorsionFree_iff_algebraMap_injective).mpr hf
  have : Module.IsTorsionFree R L := (Module.isTorsionFree_iff_algebraMap_injective).mpr hg
  let B := integralClosure R A
  let φ : B →ₐ[R] L := IsAlgClosed.lift
  let y' : Fin d → B := fun i => ⟨y i, IsIntegral.of_pow hb ((hy i).symm ▸ isIntegral_algebraMap)⟩
  have hpow (i) : y' i ^ b = algebraMap R B (v i) := Subtype.ext (hy i)
  have hsum (t) : ∑ i ∈ Finset.univ.filter (fun i => j i = t),
      algebraMap R B (c i) * y' i = 0 := by
    apply (show Function.Injective B.val from fun _ _ he => Subtype.ext he)
    rw [map_sum,map_zero]
    simp only [map_mul]
    exact hs t
  refine ⟨fun i => φ (y' i), fun i => ?_, fun t => ?_⟩
  · rw [← map_pow,hpow,φ.commutes]
    rfl
  · have h := congrArg φ (hsum t)
    rw [map_sum,map_zero] at h
    simp only [map_mul,AlgHom.commutes] at h
    exact h
end Transfer

section Spread
variable {R : Type u} [CommRing R] [IsDomain R]

/-- Independent residue witnesses suffice, provided their ideals jointly avoid every nonzero element. -/
theorem lift_residue_system {L : Type u} [Field L] [IsAlgClosed L] (g : R →+* L)
    (hg : Function.Injective g) {d : ℕ} (c v : Fin d → R) (j : Fin d → Fin d) (b : ℕ) (hb : 0 < b)
    (h : ∀ x : R, x ≠ 0 → ∃ (p : Ideal R), x ∉ p ∧ ∃ y : Fin d → R,
      (∀ i, y i ^ b - v i ∈ p) ∧
      ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), c i * y i ∈ p) :
    ∃ z : Fin d → L, (∀ i, z i ^ b = g (v i)) ∧
      ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), g (c i) * z i = 0 := by
  classical
  let X := {x : R // x ≠ 0}
  choose p hp y hy hs using fun x : X => h x.val x.property
  let A := ∀ x : X, R ⧸ p x
  let f : R →+* A := RingHom.pi fun x => Ideal.Quotient.mk (p x)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro r hr
    by_contra hne
    exact hp ⟨r,hne⟩ (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hr ⟨r,hne⟩))
  let Y (i : Fin d) : A := fun x => Ideal.Quotient.mk (p x) (y x i)
  have hpow (i) : Y i ^ b = f (v i) := by
    funext x
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hy x i)
    rw [map_sub,map_pow,sub_eq_zero] at he
    exact he
  have hsum (t) : ∑ i ∈ Finset.univ.filter (fun i => j i = t), f (c i) * Y i = 0 := by
    funext x
    rw [Finset.sum_apply]
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hs x t)
    rw [map_sum] at he
    simp only [map_mul] at he
    exact he
  obtain ⟨P,hP,hfP⟩ := diagonal_prime f hf
  let π := Ideal.Quotient.mk P
  refine lift_integral_system (π.comp f) hfP g hg c v j b hb (fun i => π (Y i)) ?_ ?_
  · intro i
    rw [← map_pow,hpow]
    rfl
  · intro t
    simpa only [map_sum,map_mul,map_zero,RingHom.comp_apply] using congrArg π (hsum t)

end Spread

section Blocks
variable {R : Type u} [CommRing R] {d : ℕ}

/-- Split off proper vanishing subsums until the relation E holds inside each block. -/
theorem group_zero (p : Ideal R) (f : Fin d → R) (E : Fin d → Fin d → Prop)
    (h : ∀ t : Finset (Fin d), t.Nonempty → ∑ i ∈ t, f i ∈ p →
      (∀ r, r ⊂ t → r.Nonempty → ∑ i ∈ r, f i ∉ p) →
      ∀ i ∈ t, ∀ k ∈ t, E i k)
    (s : Finset (Fin d)) (hs : ∑ i ∈ s, f i ∈ p) :
    ∃ j : Fin d → Fin d, (∀ i ∈ s, E i (j i)) ∧
      ∀ t, ∑ i ∈ s.filter (fun i => j i = t), f i ∈ p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp⟩
    by_cases hmin : ∀ r, r ⊂ s → r.Nonempty → ∑ i ∈ r, f i ∉ p
    · obtain ⟨k,hk⟩ := hne
      refine ⟨fun _ => k,fun i hi => h s ⟨k,hk⟩ hs hmin i hi k hk,fun t => ?_⟩
      by_cases he : k = t
      · simpa [he] using hs
      · simp [he]
    push Not at hmin
    obtain ⟨r,hr,hne',hz⟩ := hmin
    have hd : s \ r ⊂ s := by
      refine ⟨Finset.sdiff_subset,fun hsub => ?_⟩
      obtain ⟨i,hi⟩ := hne'
      exact (Finset.mem_sdiff.mp (hsub (hr.1 hi))).2 hi
    have hz' : ∑ i ∈ s \ r, f i ∈ p := by
      rw [← Finset.sum_sdiff hr.1] at hs
      exact (p.add_mem_iff_left hz).mp hs
    obtain ⟨j,hj,hj'⟩ := ih r hr hz
    obtain ⟨k,hk,hk'⟩ := ih (s \ r) hd hz'
    let l (i : Fin d) := if i ∈ r then j i else k i
    refine ⟨l,fun i hi => ?_,fun t => ?_⟩
    · by_cases hm : i ∈ r
      · simpa [l,hm] using hj i hm
      · simpa [l,hm] using hk i (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
    · have he : s.filter (fun i => l i = t) =
          ((s \ r).filter (fun i => k i = t)) ∪ r.filter (fun i => j i = t) := by
        ext i
        by_cases hm : i ∈ r
        · simp [hm, hr.1 hm, l]
        · simp [hm,l]
      have hdis : Disjoint ((s \ r).filter (fun i => k i = t)) (r.filter (fun i => j i = t)) := by
        rw [Finset.disjoint_left]
        exact fun _ hi hi' => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
          (Finset.mem_filter.mp hi').1
      rw [he, Finset.sum_union hdis]
      exact p.add_mem (hk' t) (hj' t)

/-- Divide each summand by its anchor raised to n. This preserves the vanishing of each block. -/
theorem normalize_blocks (p : Ideal R) (c : Fin d → R) (u : Fin d → Rˣ)
    (j : Fin d → Fin d) (n a : ℤ) (b : ℕ)
    (hr : ∀ i, (((u i / u (j i)) ^ n : Rˣ).val) ^ b - ((u i / u (j i)) ^ a : Rˣ).val ∈ p)
    (hs : ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), c i * (u i ^ n : Rˣ).val ∈ p) :
    ∃ y : Fin d → R, (∀ i, y i ^ b - ((u i / u (j i)) ^ a : Rˣ).val ∈ p) ∧
      ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), c i * y i ∈ p := by
  refine ⟨fun i => ((u i / u (j i)) ^ n : Rˣ).val,hr,fun t => ?_⟩
  have h := p.mul_mem_right ((u t ^ n)⁻¹ : Rˣ).val (hs t)
  rw [Finset.sum_mul] at h
  convert h using 1
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [(Finset.mem_filter.mp hi).2,div_zpow,div_eq_mul_inv,Units.val_mul,mul_assoc]
end Blocks

section Count
open Filter

/-- A finite union of sparse exceptional sets cannot cover the good part of the sample. -/
theorem find_outside {α ι : Type*} [Fintype ι] (A G : Set α) (B : ι → Set α) (k : ℕ)
    (hA : A.Finite) (hG : A.ncard < k * G.ncard)
    (hB : ∀ i, B i ⊆ A)
    (hs : ∀ i, (k * Fintype.card ι + 1) * (B i).ncard ≤ A.ncard) :
    ∃ p ∈ G, ∀ i, p ∉ B i := by
  classical
  by_contra! h
  have hsub : G ⊆ ⋃ i, B i := fun p hp => Set.mem_iUnion.mpr (h p hp)
  have hfin : (⋃ i, B i).Finite := hA.subset (Set.iUnion_subset hB)
  have hle := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_iUnion_le_of_fintype B)
  have hc := calc
    (k * Fintype.card ι + 1) * G.ncard ≤
        (k * Fintype.card ι + 1) * ∑ i, (B i).ncard := Nat.mul_le_mul_left _ hle
    _ = ∑ i, (k * Fintype.card ι + 1) * (B i).ncard := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : ι, A.ncard := Finset.sum_le_sum (fun i _ => hs i)
    _ = Fintype.card ι * A.ncard := by simp
  have he := Nat.mul_le_mul_left (Fintype.card ι) hG.le
  have hn : 0 < G.ncard := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hG)
  nlinarith only [he,hc,hn]

/-- If each choice were obstructed by a nonzero element, their product would obstruct every choice. -/
theorem fix_witness {R : Type u} [CommRing R] [IsDomain R] {ι : Type*} [Finite ι]
    (Q : ι → Ideal R → Prop)
    (h : ∀ x : R, x ≠ 0 → ∃ i p, x ∉ p ∧ Q i p) :
    ∃ i, ∀ x : R, x ≠ 0 → ∃ p, x ∉ p ∧ Q i p := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra! hn
  choose x hx hf using hn
  obtain ⟨i,p,hp,hq⟩ := h (∏ i, x i) (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
  exact hf i p (fun hm => hp (p.mem_of_dvd (Finset.dvd_prod_of_mem x (Finset.mem_univ i)) hm)) hq

end Count

section OneVariable
variable {R : Type u} [CommRing R] [IsDomain R] {d : ℕ}

/-- For a support of rank one modulo torsion, test powers of v using one polynomial per residue class. -/
theorem capture_cyclic (c : Fin d → R) (u : Fin d → Rˣ) (s : Finset (Fin d))
    {i j : Fin d} (hi : i ∈ s) (hj : j ∈ s)
    (v w : Rˣ) (M : ℕ) (hm : 0 < M) (e : Fin d → ℕ)
    (he : ∀ l ∈ s, (u l * w) ^ M = (v ^ e l) ^ M) (hij : e i ≠ e j) :
    ∃ P : R[X], P ≠ 0 ∧ ∀ (p : Ideal R) (n : ℤ),
      (∑ l ∈ s, c l * (u l ^ n : Rˣ).val) ∈ p →
      (∀ t, t ⊂ s → t.Nonempty → ∑ l ∈ t, c l * (u l ^ n : Rˣ).val ∉ p) →
      P.eval (v ^ n : Rˣ).val ∈ p := by
  classical
  let z (l : Fin d) := u l * w / v ^ e l
  have hz (l) (hl : l ∈ s) : z l ^ M = 1 := by
    unfold z
    rw [div_pow,he l hl,div_self']
  let C₀ (r : Fin M) (l : Fin d) := c l * (z l ^ (r : ℕ) : Rˣ).val
  let F (r : Fin M) : R[X] := ∑ l ∈ s, monomial (e l) (C₀ r l)
  let Q (r : Fin M) : R[X] := if F r = 0 then 1 else F r
  have hQ (r : Fin M) : Q r ≠ 0 := by
    unfold Q
    split
    · exact one_ne_zero
    · assumption
  refine ⟨∏ r, Q r, Finset.prod_ne_zero_iff.mpr (fun r _ => hQ r), ?_⟩
  intro p n hs hmin
  let r : Fin M := ⟨(n % (M : ℤ)).toNat, by
    have := Int.emod_lt_of_pos n (show 0 < (M : ℤ) by omega)
    omega⟩
  have hr : ((r.val : ℕ) : ℤ) = n % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let x : R := (v ^ n : Rˣ).val
  have terms (l : Fin d) (hl : l ∈ s) :
      c l * (u l ^ n : Rˣ).val * (w ^ n : Rˣ).val = C₀ r l * x ^ e l := by
    have hzn : z l ^ n = z l ^ r.val := by
      calc
        z l ^ n = z l ^ ((r.val : ℤ) + (M : ℤ) * (n / (M : ℤ))) := by
          rw [hr, Int.emod_add_mul_ediv]
        _ = _ := by rw [zpow_add,zpow_mul,zpow_natCast,zpow_natCast,hz l hl,one_zpow,mul_one]
    have heq : u l ^ n * w ^ n = z l ^ r.val * (v ^ n) ^ (e l) := by
      rw [← hzn, ← mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
        zpow_natCast, ← mul_zpow]
      simp [z]
    unfold C₀ x
    rw [mul_assoc,mul_assoc,← Units.val_mul,← Units.val_pow_eq_pow_val,← Units.val_mul,heq]
  have hF : F r ≠ 0 := by
    intro hzero
    let t := s.filter (fun l => e l = e i)
    have ht : t ⊂ s := by
      refine ⟨Finset.filter_subset _ _, fun hs' => ?_⟩
      exact hij (Finset.mem_filter.mp (hs' hj)).2.symm
    have ht0 : ∑ l ∈ t, C₀ r l = 0 := by
      have hco := congrArg (fun g : R[X] => g.coeff (e i)) hzero
      simpa only [F,t,finsetSum_coeff,coeff_monomial,coeff_zero,Finset.sum_filter] using hco
    apply hmin t ht ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    apply (Ideal.mul_unit_mem_iff_mem (I := p) (w ^ n : Rˣ).isUnit).mp
    rw [Finset.sum_mul]
    have et : ∑ l ∈ t, c l * (u l ^ n : Rˣ).val * (w ^ n : Rˣ).val =
        (∑ l ∈ t, C₀ r l) * x ^ e i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [terms l (ht.1 hl), (Finset.mem_filter.mp hl).2]
    rw [et,ht0,zero_mul]
    exact p.zero_mem
  rw [eval_prod]
  apply p.mem_of_dvd (Finset.dvd_prod_of_mem (fun k => (Q k).eval x) (Finset.mem_univ r))
  have h := p.mul_mem_right (w ^ n : Rˣ).val hs
  rw [Finset.sum_mul,Finset.sum_congr rfl terms] at h
  simpa only [Q,if_neg hF,F,eval_finsetSum,eval_monomial] using h

end OneVariable

/-- A polynomial test for each marked pair. Only the last case on a higher-rank support needs H2. -/
theorem ratio_control (h₂ : H2)
    (K : Type) [Field K] [NumberField K] (R : Subring K)
    (hint : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    (hN : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    {d : ℕ} (c : Fin d → R) (u : Fin d → Rˣ)
    (hc : ∀ l, c l ≠ 0) (hu : Function.Injective u)
    (s : Finset (Fin d)) (i j : Fin d) :
    ∃ (v : Rˣ) (P : R[X]), P ≠ 0 ∧
      (∃ M a b : ℕ, 0 < M ∧ (u i / u j) ^ M = (v ^ a / v ^ b) ^ M) ∧
      ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, m.Prime → ∀ᶠ X : ℕ in atTop,
      let A : Set (Ideal R) := {p | p.IsPrime ∧ p ≠ ⊥ ∧
        ∃ q h : ℕ, q.Prime ∧ q ≤ X ∧ Nat.card (R ⧸ p) = q ∧ q = m * h + 1 ∧
          ∀ i, (u i ^ h : Rˣ).val - 1 ∈ p}
      let B : Set (Ideal R) := {p ∈ A | i ∈ s ∧ j ∈ s ∧ ∃ n : ℤ,
        (∑ l ∈ s, c l * (u l ^ n : Rˣ).val) ∈ p ∧
        (∀ t, t ⊂ s → t.Nonempty → ∑ l ∈ t, c l * (u l ^ n : Rˣ).val ∉ p) ∧
        P.eval (v ^ n : Rˣ).val ∉ p}
      k * B.ncard ≤ A.ncard := by
  classical
  have self : ∃ M a b : ℕ, 0 < M ∧ (u i / u j) ^ M =
      ((u i / u j) ^ a / (u i / u j) ^ b) ^ M := ⟨1,1,0,by decide,by simp⟩
  by_cases hmem : i ∈ s ∧ j ∈ s
  · obtain ⟨hi,hj⟩ := hmem
    by_cases ht : ∃ M : ℕ, 0 < M ∧ (u i / u j) ^ M = 1
    · obtain ⟨M,hm,ht⟩ := ht
      refine ⟨1,Polynomial.X - Polynomial.C 1, X_sub_C_ne_zero 1, ⟨M,0,0,hm, by simpa using ht⟩, ?_⟩
      intro k
      exact Eventually.of_forall fun m _ => Eventually.of_forall fun X => by simp
    by_cases hcyc : ∃ (v w : Rˣ) (M : ℕ) (e : Fin d → ℕ), 0 < M ∧
        ∀ l ∈ s, (u l * w) ^ M = (v ^ e l) ^ M
    · obtain ⟨v,w,M,e,hm,he⟩ := hcyc
      have hrel : (u i / u j) ^ M = (v ^ e i / v ^ e j) ^ M := by
        rw [div_pow (v ^ e i), ← he i hi, ← he j hj, ← div_pow, mul_div_mul_right_eq_div]
      have hne : e i ≠ e j := by
        intro h
        exact ht ⟨M,hm, by rw [hrel,h,div_self',one_pow]⟩
      obtain ⟨P,hP,hcap⟩ := capture_cyclic c u s hi hj v w M hm e he hne
      refine ⟨v,P,hP,⟨M,e i,e j,hm,hrel⟩,fun k => ?_⟩
      refine Eventually.of_forall fun m _ => Eventually.of_forall fun X => ?_
      intro A B
      have heB : B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro p ⟨_,_,_,n,hs,ht',hbad⟩
        exact hbad (hcap p n hs ht')
      simp [heB]
    obtain ⟨P,hP,hbad⟩ := h₂ K R hint hN d c u hc hu s i j hi hj ht hcyc
    exact ⟨u i / u j,P,hP,self,by simpa only [hi,hj,true_and] using hbad⟩
  · refine ⟨u i / u j,1,one_ne_zero,self,fun k => ?_⟩
    refine Eventually.of_forall fun m _ => Eventually.of_forall fun X => ?_
    intro A B
    have heB : B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun p h => hmem ⟨h.2.1,h.2.2.1⟩
    simp [heB]

/-- Combine the tests before choosing a prime. Then fix one of the finitely many normalized systems. -/
theorem common_certificate (h₁ : H1) (h₂ : H2)
    (K : Type) [Field K] [NumberField K] (R : Subring K)
    (hint : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    (hN : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    {d : ℕ} (c : Fin d → R) (u : Fin d → Rˣ)
    (hc : ∀ l, c l ≠ 0) (hu : Function.Injective u)
    (hnper : ¬ ∃ (M : ℕ) (w : Rˣ), 0 < M ∧ ∀ i, u i ^ M = w)
    (hz : HasZeroAtEveryPrime (recurrence c u)) :
    ∃ (a : ℤ) (b : ℕ) (j : Fin d → Fin d), 0 < b ∧
      ∀ x : R, x ≠ 0 → ∃ p : Ideal R, x ∉ p ∧ ∃ y : Fin d → R,
        (∀ i, y i ^ b - ((u i / u (j i)) ^ a : Rˣ).val ∈ p) ∧
        ∀ t, ∑ i ∈ Finset.univ.filter (fun i => j i = t), c i * y i ∈ p := by
  classical
  let I := Finset (Fin d) × Fin d × Fin d
  choose v P hP hrel hrare using fun a : I =>
    ratio_control h₂ K R hint hN c u hc hu a.1 a.2.1 a.2.2
  let V := Finset.univ.image v
  let F := ∏ a, P a
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP i
  obtain ⟨T,hT⟩ := h₁ K R hint hN d u hu hnper V F hF
  let U := T.filter (fun t => 0 < t.2)
  let J := ↥U × (Fin d → Fin d)
  let Q (r : J) (p : Ideal R) : Prop := ∃ y : Fin d → R,
    (∀ i, y i ^ r.1.val.2 - ((u i / u (r.2 i)) ^ r.1.val.1 : Rˣ).val ∈ p) ∧
    ∀ t, ∑ i ∈ Finset.univ.filter (fun i => r.2 i = t), c i * y i ∈ p
  suffices hh : ∀ x : R, x ≠ 0 → ∃ r p, x ∉ p ∧ Q r p by
    obtain ⟨r,hr⟩ := fix_witness Q hh
    exact ⟨r.1.val.1,r.1.val.2,r.2,(Finset.mem_filter.mp r.1.property).2,hr⟩
  intro x hx
  obtain ⟨k,hk⟩ := hT x hx
  let L := k * Fintype.card I + 1
  let A (m X : ℕ) : Set (Ideal R) := {p | p.IsPrime ∧ p ≠ ⊥ ∧
    ∃ q h : ℕ, q.Prime ∧ q ≤ X ∧ Nat.card (R ⧸ p) = q ∧ q = m * h + 1 ∧
      ∀ i, (u i ^ h : Rˣ).val - 1 ∈ p}
  let B (m X : ℕ) (a : I) : Set (Ideal R) := {p ∈ A m X |
    a.2.1 ∈ a.1 ∧ a.2.2 ∈ a.1 ∧ ∃ n : ℤ,
    (∑ l ∈ a.1, c l * (u l ^ n : Rˣ).val) ∈ p ∧
    (∀ t, t ⊂ a.1 → t.Nonempty → ∑ l ∈ t, c l * (u l ^ n : Rˣ).val ∉ p) ∧
    (P a).eval (v a ^ n : Rˣ).val ∉ p}
  have rare : ∀ᶠ m : ℕ in atTop, ∀ a : I, m.Prime → ∀ᶠ X : ℕ in atTop,
      L * (B m X a).ncard ≤ (A m X).ncard :=
    eventually_all.mpr fun a => hrare a L
  obtain ⟨m,⟨hm,hm'⟩,hr⟩ := (hk.and_eventually rare).exists
  have rare' : ∀ᶠ X : ℕ in atTop, ∀ a : I, L * (B m X a).ncard ≤ (A m X).ncard :=
    eventually_all.mpr fun a => hr a hm
  obtain ⟨X,⟨hfin,hgood⟩,hsmall⟩ := (hm'.and_eventually rare').exists
  obtain ⟨p,⟨hp,hxp,hit⟩,hout⟩ := find_outside (A m X) _ (B m X) k hfin hgood
    (fun _ _ h => h.1) hsmall
  obtain ⟨n,hn⟩ := hz p hp.1 hp.2.1
  obtain ⟨t,ht,htpos,hpair⟩ := hit n
  let E (i j : Fin d) := ((u i / u j) ^ n : Rˣ).val ^ t.2 - ((u i / u j) ^ t.1 : Rˣ).val ∈ p
  have control : ∀ s : Finset (Fin d), s.Nonempty → (∑ i ∈ s, c i * (u i ^ n : Rˣ).val) ∈ p →
      (∀ r, r ⊂ s → r.Nonempty → ∑ i ∈ r, c i * (u i ^ n : Rˣ).val ∉ p) →
      ∀ i ∈ s, ∀ j ∈ s, E i j := by
    intro s _ hs hmin i hi j hj
    let a : I := (s,i,j)
    have heval : (P a).eval (v a ^ n : Rˣ).val ∈ p := by
      by_contra hbad
      exact hout a ⟨hp,hi,hj,n,hs,hmin,hbad⟩
    apply hpair i j
    refine ⟨v a,Finset.mem_image_of_mem v (Finset.mem_univ a),?_,hrel a⟩
    unfold F
    rw [eval_prod]
    exact p.mem_of_dvd (Finset.dvd_prod_of_mem (fun l => (P l).eval (v a ^ n : Rˣ).val)
      (Finset.mem_univ a)) heval
  obtain ⟨j,hj,hs⟩ := group_zero p (fun i => c i * (u i ^ n : Rˣ).val) E control Finset.univ hn
  exact ⟨(⟨t,Finset.mem_filter.mpr ⟨ht,htpos⟩⟩,j),p,hxp,
    normalize_blocks p c u j n t.1 t.2 (fun i => hj i (Finset.mem_univ i)) hs⟩

/-- Lift the normalized roots and put back a common b-th root for each block. -/
theorem local_to_twisted (h₁ : H1) (h₂ : H2)
    (K : Type) [Field K] [NumberField K] (R : Subring K)
    (hint : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    (hN : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    {d : ℕ} (c : Fin d → R) (u : Fin d → Rˣ)
    (hc : ∀ l, c l ≠ 0) (hu : Function.Injective u)
    (hnper : ¬ ∃ (M : ℕ) (w : Rˣ), 0 < M ∧ ∀ i, u i ^ M = w)
    (hz : HasZeroAtEveryPrime (recurrence c u)) :
    HasTwistedRationalZero (fun i => (c i : K)) (fun i => ((u i).val : K)) := by
  obtain ⟨a,b,j,hb,H⟩ := common_certificate h₁ h₂ K R hint hN c u hc hu hnper hz
  let g := (algebraMap K (AlgebraicClosure K)).comp R.subtype
  have hg : Function.Injective g := (algebraMap K (AlgebraicClosure K)).injective.comp
    (show Function.Injective R.subtype from fun _ _ h => Subtype.ext h)
  obtain ⟨z,hz',hs⟩ := lift_residue_system g hg c
    (fun i => ((u i / u (j i)) ^ a : Rˣ).val) j b hb H
  choose ρ hρ using fun t : Fin d =>
    IsAlgClosed.exists_pow_nat_eq (g (u t ^ a : Rˣ).val) hb
  apply (absorb_twists _ _).mpr
  refine ⟨a,b,hb,fun i => z i * ρ (j i),fun i => ?_,?_⟩
  · have hu' : R.subtype (u i ^ a : Rˣ).val = ((u i).val : K) ^ a := by
      have h := Units.val_zpow_eq_zpow_val (Units.map (R.subtype : R →* K) (u i)) a
      rw [← map_zpow] at h
      exact h
    rw [mul_pow,hz',hρ,← map_mul,← Units.val_mul,← mul_zpow,div_mul_cancel,
      RingHom.comp_apply,hu']
  · change ∑ i, g (c i) * (z i * ρ (j i)) = 0
    rw [← Finset.sum_fiberwise Finset.univ j]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc
      _ = (∑ i ∈ Finset.univ.filter (fun i => j i = t), g (c i) * z i) * ρ t := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2, mul_assoc]
      _ = 0 := by rw [hs,zero_mul]

/- The transport, prime avoidance and denominator lemmas in this section are adapted
from the existing reduction, reductions/arxiv-2609.16392.R1.lean,
https://github.com/lefttosolve2/open-math-agents/pull/159233 (Apache-2.0).
The argument below uses them to transfer the polynomial tests. -/

/-- The prime power condition implies the prime condition. -/
theorem hasZero_of_hasZeroPower {R : Type u} [CommRing R] {seq : ℤ → R}
    (h : HasZeroAtEveryPrimePower seq) : HasZeroAtEveryPrime seq := by
  intro p hp hne
  obtain ⟨n, hn⟩ := h p hp hne 1 Nat.one_pos
  exact ⟨n, by rwa [pow_one] at hn⟩

/-- A ring homomorphism commutes with the sequence. -/
theorem recurrence_map {A : Type u} {B : Type} [CommRing A] [CommRing B] (f : A →+* B) {d : ℕ}
    (coeff : Fin d → A) (base : Fin d → Aˣ) (n : ℤ) :
    recurrence (fun i => f (coeff i)) (fun i => Units.map (f : A →* B) (base i)) n =
      f (recurrence coeff base n) := by
  unfold recurrence
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : ((Units.map (f : A →* B) (base i) ^ n : Bˣ) : B) = f ((base i ^ n : Aˣ) : A) := by
    rw [← map_zpow]
    exact Units.coe_map (f : A →* B) (base i ^ n)
  rw [hz, map_mul]

/-- The local condition passes along a surjective ring homomorphism. -/
theorem hasZero_map {A : Type u} {B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) {d : ℕ} (coeff : Fin d → A) (base : Fin d → Aˣ)
    (h : HasZeroAtEveryPrime (recurrence coeff base)) :
    HasZeroAtEveryPrime
      (recurrence (fun i => f (coeff i)) (fun i => Units.map (f : A →* B) (base i))) := by
  intro p hp hne
  have hcne : p.comap f ≠ ⊥ := by
    intro hbot
    apply hne
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ p.comap f := hy
    rw [hbot, Ideal.mem_bot] at hx
    rw [hx, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨n, hn⟩ := h (p.comap f) (Ideal.comap_isPrime f p) hcne
  refine ⟨n, ?_⟩
  rw [recurrence_map]
  exact hn

/-- A twisted rational zero passes along a homomorphism of fields. -/
theorem hasTRZ_map {F : Type} {E : Type u} [Field F] [Field E] (σ : F →+* E) {d : ℕ}
    (c b : Fin d → F) (c' b' : Fin d → E) (hc : ∀ i, σ (c i) = c' i) (hb : ∀ i, σ (b i) = b' i)
    (h : HasTwistedRationalZero c b) : HasTwistedRationalZero c' b' := by
  obtain ⟨a, m, hm, root, twist, hroot, htw, hsum⟩ := h
  let _ : Algebra F (AlgebraicClosure E) := ((algebraMap E (AlgebraicClosure E)).comp σ).toAlgebra
  let ψ : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  have hψ : ∀ x : F,
      ψ (algebraMap F (AlgebraicClosure F) x) = algebraMap E (AlgebraicClosure E) (σ x) :=
    fun x => ψ.commutes x
  refine ⟨a, m, hm, fun i => ψ (root i), fun i => ψ (twist i), fun i => ?_, fun i => ?_, ?_⟩
  · have hroot' : root i ^ m = algebraMap F (AlgebraicClosure F) (b i ^ a) := hroot i
    show ψ (root i) ^ m = algebraMap E (AlgebraicClosure E) (b' i ^ a)
    rw [← hb i, ← map_pow, hroot', hψ, map_zpow₀]
  · obtain ⟨j, hj, hj1⟩ := htw i
    exact ⟨j, hj, by rw [← map_pow, hj1, map_one]⟩
  · have hsum' : (∑ i, twist i * algebraMap F (AlgebraicClosure F) (c i) * root i) = 0 := hsum
    have h3 := congrArg ψ hsum'
    rw [map_sum, map_zero] at h3
    have h4 : (∑ i, ψ (twist i) * algebraMap E (AlgebraicClosure E) (c' i) * ψ (root i))
        = ∑ i, ψ (twist i * algebraMap F (AlgebraicClosure F) (c i) * root i) :=
      Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, hψ, hc i]
    exact h4.trans h3

section SIntegers

variable {K : Type u} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- Integer powers of units of the ring of `S`-integers, read in the field. -/
theorem coe_unit_zpow (w : (S.integer K)ˣ) (n : ℤ) :
    (((w ^ n : (S.integer K)ˣ) : S.integer K) : K) = ((w : S.integer K) : K) ^ n := by
  have h := Units.val_zpow_eq_zpow_val
    (Units.map ((S.integer K).val.toRingHom : S.integer K →* K) w) n
  rw [← map_zpow] at h
  exact h

/-- The sequence, read in the field. -/
theorem coe_recurrence {d : ℕ} (coeff : Fin d → S.integer K) (base : Fin d → (S.integer K)ˣ)
    (n : ℤ) :
    ((recurrence coeff base n : S.integer K) : K) =
      ∑ i, (coeff i : K) * ((base i : S.integer K) : K) ^ n := by
  have h : ((recurrence coeff base n : S.integer K) : K) =
      (S.integer K).val (∑ i, coeff i * ((base i ^ n : (S.integer K)ˣ) : S.integer K)) := rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg (fun t => (coeff i : K) * t) (coe_unit_zpow (base i) n)

/-- An integer zero is a twisted rational zero. -/
theorem hasTRZ_of_zero {d : ℕ} (coeff : Fin d → S.integer K) (base : Fin d → (S.integer K)ˣ)
    (n : ℤ) (h : recurrence coeff base n = 0) :
    HasTwistedRationalZero (fun i => (coeff i : K)) (fun i => ((base i).val : K)) := by
  have h2 : (∑ i, (coeff i : K) * ((base i : S.integer K) : K) ^ n) = 0 :=
    (coe_recurrence coeff base n).symm.trans (congrArg (fun x : S.integer K => (x : K)) h)
  refine ⟨n, 1, Nat.one_pos, fun i => algebraMap K (AlgebraicClosure K) (((base i).val : K) ^ n),
    fun _ => 1, fun i => pow_one _, fun _ => ⟨1, Nat.one_pos, pow_one _⟩, ?_⟩
  have h3 : ∀ i, (1 : AlgebraicClosure K) * algebraMap K (AlgebraicClosure K) (coeff i : K)
      * algebraMap K (AlgebraicClosure K) (((base i).val : K) ^ n)
      = algebraMap K (AlgebraicClosure K) ((coeff i : K) * ((base i : S.integer K) : K) ^ n) := by
    intro i
    rw [one_mul, map_mul]
  show (∑ i, (1 : AlgebraicClosure K) * algebraMap K (AlgebraicClosure K) (coeff i : K)
      * algebraMap K (AlgebraicClosure K) (((base i).val : K) ^ n)) = 0
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← map_sum, h2, map_zero]

/-- Every rational prime lies in some height one prime of the ring of integers. -/
theorem exists_place_over_prime (p : ℕ) (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 K), ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have hx0 : ((x : ℤ) : 𝓞 K) = 0 := by simpa using hx
      rw [Int.cast_eq_zero.mp hx0]
      exact Ideal.zero_mem _)
  have hmem : ((p : ℕ) : 𝓞 K) ∈ Q := by
    have h1 : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := by
      rw [hQc]
      exact Ideal.subset_span rfl
    simpa using h1
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  have h0 : ((p : ℕ) : 𝓞 K) = 0 := by simpa using hmem
  exact hp.ne_zero (by exact_mod_cast h0)

/-- A number field has a height one prime outside any finite set of them. -/
theorem exists_place_notMem_finite (T : Set (HeightOneSpectrum (𝓞 K))) (hT : T.Finite) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ T := by
  by_contra hcon
  choose f hf using fun p : Nat.Primes => exists_place_over_prime (K := K) p.1 p.2
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have hcop : IsCoprime ((p.1 : ℕ) : ℤ) ((q.1 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes p.2 q.2).mpr fun h => hne (Subtype.ext h))
    obtain ⟨a, b, hab⟩ := hcop
    have h2 : (a : 𝓞 K) * ((p.1 : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((q.1 : ℕ) : 𝓞 K) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hab
    have hq : ((q.1 : ℕ) : 𝓞 K) ∈ (f p).asIdeal := by
      rw [hpq]
      exact hf q
    have h1 := Ideal.add_mem _ (Ideal.mul_mem_left _ (a : 𝓞 K) (hf p))
      (Ideal.mul_mem_left _ (b : 𝓞 K) hq)
    rw [h2] at h1
    exact (f p).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact Set.infinite_of_injective_forall_mem hinj
    (fun p => not_not.mp (not_exists.mp hcon (f p))) hT

/-- A height one prime outside `S` gives a nonzero prime ideal of the ring of `S`-integers,
whose elements have valuation less than `1`. -/
theorem exists_prime_of_place (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    ∃ p : Ideal (S.integer K), p.IsPrime ∧ p ≠ ⊥ ∧
      ∀ x : S.integer K, x ∈ p → v.valuation K (x : K) < 1 := by
  let p : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      add_mem' := by
        intro a b ha hb
        show v.valuation K ((a + b : S.integer K) : K) < 1
        rw [Subalgebra.coe_add]
        exact (v.valuation K).map_add_lt ha hb
      zero_mem' := by
        show v.valuation K ((0 : S.integer K) : K) < 1
        rw [Subalgebra.coe_zero, map_zero]
        exact zero_lt_one
      smul_mem' := by
        intro c x hx
        show v.valuation K ((c * x : S.integer K) : K) < 1
        rw [Subalgebra.coe_mul, map_mul]
        exact lt_of_le_of_lt
          ((mul_le_mul' (S.integer_valuation_le_one K c hv) le_rfl).trans_eq (one_mul _)) hx }
  have hmem : ∀ x : S.integer K, x ∈ p ↔ v.valuation K (x : K) < 1 := fun x => Iff.rfl
  refine ⟨p, ?_, ?_, fun x hx => (hmem x).mp hx⟩
  · rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]
      intro h1
      rw [hmem, Subalgebra.coe_one, map_one] at h1
      exact lt_irrefl _ h1
    · intro x y hxy
      have h := (hmem _).mp hxy
      rw [Subalgebra.coe_mul, map_mul] at h
      by_contra hcon
      rw [not_or] at hcon
      have hx1 : v.valuation K (x : K) = 1 :=
        le_antisymm (S.integer_valuation_le_one K x hv) (not_lt.mp fun hlt => hcon.1 ((hmem x).mpr hlt))
      have hy1 : v.valuation K (y : K) = 1 :=
        le_antisymm (S.integer_valuation_le_one K y hv) (not_lt.mp fun hlt => hcon.2 ((hmem y).mpr hlt))
      rw [hx1, hy1, one_mul] at h
      exact lt_irrefl _ h
  · obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hbot
    have hrp : algebraMap (𝓞 K) (S.integer K) r ∈ p := by
      rw [hmem]
      exact (v.valuation_lt_one_iff_mem r).mpr hr
    rw [hbot, Ideal.mem_bot] at hrp
    have h0 : algebraMap (𝓞 K) K r = 0 := congrArg (fun x : S.integer K => (x : K)) hrp
    exact hr0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mp h0)

/-- For `S` finite, a nonzero `S`-integer lies outside some nonzero prime ideal. -/
theorem exists_prime_notMem (hS : S.Finite) (c : S.integer K) (hc : c ≠ 0) :
    ∃ p : Ideal (S.integer K), p.IsPrime ∧ p ≠ ⊥ ∧ c ∉ p := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (c : K)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact hc (ZeroMemClass.coe_eq_zero.mp hab.symm)
  have hspan : Ideal.span {a} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact ha
  have hfin : (S ∪ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {a}}).Finite :=
    hS.union (Ideal.finite_factors hspan)
  obtain ⟨v, hv⟩ := exists_place_notMem_finite _ hfin
  rw [Set.mem_union, not_or] at hv
  obtain ⟨hvS, hva⟩ := hv
  obtain ⟨p, hp, hpbot, hpv⟩ := exists_prime_of_place (S := S) v hvS
  refine ⟨p, hp, hpbot, fun hcp => ?_⟩
  have hc1 : v.valuation K (c : K) < 1 := hpv c hcp
  have hva1 : v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    le_antisymm (v.valuation_le_one a)
      (not_lt.mp fun h => hva ((v.valuation_lt_one_iff_dvd a).mp h))
  have hvb : v.valuation K (algebraMap (𝓞 K) K b) ≤ 1 := v.valuation_le_one b
  have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hb)
  have heq : (c : K) * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a := by
    rw [← hab, div_mul_cancel₀ _ hbK]
  have h1 := congrArg (v.valuation K) heq
  rw [map_mul, hva1] at h1
  have hlt : v.valuation K (c : K) * v.valuation K (algebraMap (𝓞 K) K b) < 1 :=
    lt_of_le_of_lt ((mul_le_mul' le_rfl hvb).trans_eq (mul_one _)) hc1
  rw [h1] at hlt
  exact lt_irrefl _ hlt

/-- For `S` finite, some fixed nonzero natural number clears the denominators of every
`S`-integer after raising it to a suitable power. -/
theorem exists_nat_clearing (hS : S.Finite) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x : S.integer K, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * (x : K)) := by
  classical
  obtain ⟨N, hN0, hNmem⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, ((N : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    refine ⟨∏ v ∈ hS.toFinset, Ideal.absNorm v.asIdeal, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.mpr fun v _ => by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact v.ne_bot
    · intro v hv
      obtain ⟨t, ht⟩ := Nat.cast_dvd_cast (α := 𝓞 K)
        (Finset.dvd_prod_of_mem (fun w : HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal)
          (hS.mem_toFinset.mpr hv))
      rw [ht]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hNv : ∀ v ∈ S, v.valuation K (N : K) < 1 := by
    intro v hv
    have h1 : v.valuation K (algebraMap (𝓞 K) K ((N : ℕ) : 𝓞 K)) < 1 :=
      (v.valuation_lt_one_iff_mem _).mpr (hNmem v hv)
    rwa [map_natCast] at h1
  have hNle : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (N : K) ≤ 1 := by
    intro v
    have h1 : v.valuation K (algebraMap (𝓞 K) K ((N : ℕ) : 𝓞 K)) ≤ 1 := v.valuation_le_one _
    rwa [map_natCast] at h1
  refine ⟨N, hN0, fun x => ?_⟩
  have hk : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S →
      ∃ k : ℕ, v.valuation K (N : K) ^ k * v.valuation K (x : K) ≤ 1 := by
    intro v hv
    rcases eq_or_ne (v.valuation K (N : K)) 0 with h0 | h0
    · exact ⟨1, by rw [h0, pow_one, zero_mul]; exact zero_le⟩
    · obtain ⟨k, hk⟩ := MulArchimedean.arch (v.valuation K (x : K))
        ((one_lt_inv₀ (zero_lt_iff.mpr h0)).mpr (hNv v hv))
      refine ⟨k, ?_⟩
      calc v.valuation K (N : K) ^ k * v.valuation K (x : K)
          ≤ v.valuation K (N : K) ^ k * (v.valuation K (N : K))⁻¹ ^ k := mul_le_mul' le_rfl hk
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  choose! kf hkf using hk
  refine ⟨∑ v ∈ hS.toFinset, kf v, ?_⟩
  have hval : ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K ((N : K) ^ (∑ w ∈ hS.toFinset, kf w) * (x : K)) ≤ 1 := by
    intro v
    rw [map_mul, map_pow]
    by_cases hv : v ∈ S
    · have hle : kf v ≤ ∑ w ∈ hS.toFinset, kf w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hS.mem_toFinset.mpr hv)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      rw [hj, pow_add, mul_right_comm]
      exact mul_le_one₀ (hkf v hv) zero_le (pow_le_one₀ zero_le (hNle v))
    · exact mul_le_one₀ (pow_le_one₀ zero_le (hNle v)) zero_le
        (S.integer_valuation_le_one K x hv)
  obtain ⟨r, hr⟩ := RingHom.mem_range.mp
    (HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hval)
  rw [← hr]
  exact NumberField.RingOfIntegers.isIntegral_coe r

/-- A copy of the ring of `S`-integers inside a number field in `Type`. -/
theorem exists_small_model (hS : S.Finite) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀) (R : Subring K₀) (e : K ≃+* K₀)
      (f : S.integer K →+* R),
      Function.Bijective f ∧ (∀ x : S.integer K, ((f x : R) : K₀) = e (x : K)) ∧
      (∀ x : K₀, IsIntegral ℤ x → x ∈ R) ∧
      (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K₀) ^ k * x)) := by
  have : Countable K := by
    have h : Set.Countable {x : K | IsAlgebraic ℚ x} := Algebraic.countable (R := ℚ) (A := K)
    have huniv : {x : K | IsAlgebraic ℚ x} = Set.univ :=
      Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
    rw [huniv] at h
    exact Set.countable_univ_iff.mp h
  have : Small.{0} K := Countable.toSmall K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  let g : S.integer K →+* Shrink.{0} K :=
    (e : K →+* Shrink.{0} K).comp (S.integer K).val.toRingHom
  refine ⟨Shrink.{0} K, inferInstance, NumberField.of_ringEquiv (e := e), g.range, e, g.rangeRestrict,
    ⟨?_, g.rangeRestrict_surjective⟩, fun x => rfl, ?_, ?_⟩
  · intro x y hxy
    have h1 : e (x : K) = e (y : K) := congrArg Subtype.val hxy
    exact Subtype.ext (e.injective h1)
  · intro x₀ hx₀
    have hx : IsIntegral ℤ (e.symm x₀) := map_isIntegral_int e.symm hx₀
    have hmem : e.symm x₀ ∈ S.integer K := by
      have h := (S.integer K).algebraMap_mem (IsIntegralClosure.mk' (𝓞 K) (e.symm x₀) hx)
      rwa [IsIntegralClosure.algebraMap_mk'] at h
    exact RingHom.mem_range.mpr ⟨⟨e.symm x₀, hmem⟩, e.apply_symm_apply x₀⟩
  · obtain ⟨N, hN0, hN⟩ := exists_nat_clearing (K := K) hS
    refine ⟨N, hN0, fun x₀ hx₀ => ?_⟩
    obtain ⟨x, rfl⟩ := RingHom.mem_range.mp hx₀
    obtain ⟨k, hk⟩ := hN x
    refine ⟨k, ?_⟩
    have h1 := map_isIntegral_int e hk
    rwa [map_mul, map_pow, map_natCast] at h1

end SIntegers

/-- The periodic-ratio family holds for all finite S with no counting hypotheses. -/
theorem periodic_case {K : Type u} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {d : ℕ}
    (c : Fin d → S.integer K) (u : Fin d → (S.integer K)ˣ)
    (M : ℕ) (hM : 0 < M) (w : (S.integer K)ˣ) (hw : ∀ i, u i ^ M = w)
    (hz : HasZeroAtEveryPrime (recurrence c u)) :
    HasTwistedRationalZero (fun i => (c i : K)) (fun i => ((u i).val : K)) := by
  obtain ⟨n,hn⟩ := zero_of_periodic_ratio (exists_prime_notMem hS) c u M hM w hw hz
  exact hasTRZ_of_zero c u n hn

/-- Transfer to a small model in the nonperiodic case and deduce both implications. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_16392.main := by
  intro h₁ h₂ K _ _ S hS d hd c u hc hu
  have key : HasZeroAtEveryPrime (recurrence c u) →
      HasTwistedRationalZero (fun i => (c i : K)) (fun i => ((u i).val : K)) := by
    intro hz
    by_cases hp : ∃ (M : ℕ) (w : (S.integer K)ˣ), 0 < M ∧ ∀ i, u i ^ M = w
    · obtain ⟨M,w,hM,hw⟩ := hp
      exact periodic_case hS c u M hM w hw hz
    obtain ⟨F,i₁,i₂,R,e,f,hf,hfe,hint,hN⟩ := exists_small_model (K := K) hS
    let g := Units.map (f : S.integer K →* R)
    have hg : Function.Injective g := by
      intro x y h
      exact Units.ext (hf.1 (show f x.val = f y.val from congrArg Units.val h))
    have hnper : ¬ ∃ (M : ℕ) (w : Rˣ), 0 < M ∧ ∀ i, g (u i) ^ M = w := by
      rintro ⟨M,w,hM,hw⟩
      let j : Fin d := ⟨0,hd⟩
      apply hp
      refine ⟨M,u j ^ M,hM,fun i => hg ?_⟩
      rw [map_pow,map_pow,hw,hw]
    have ht := local_to_twisted h₁ h₂ F R hint hN (fun i => f (c i)) (fun i => g (u i))
      (fun i h => hc i (hf.1 (h.trans (map_zero f).symm))) (hg.comp hu) hnper
      (hasZero_map f hf.2 c u hz)
    refine hasTRZ_map (e.symm : F →+* K) _ _ _ _ (fun i => ?_) (fun i => ?_) ht
    · show e.symm ((f (c i) : R) : F) = (c i : K)
      rw [hfe,e.symm_apply_apply]
    · show e.symm ((f (u i).val : R) : F) = ((u i).val : K)
      rw [hfe,e.symm_apply_apply]
  exact ⟨key,fun h => key (hasZero_of_hasZeroPower h)⟩

end OMA.R_arxiv_2609_16392_R2
