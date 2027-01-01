import OMAStatements.S_mo_446409_c2
import Mathlib

/-
Proof of mo-446409-c2.

Part 1 (namespace Mo446409), the order 16 for ℚ(i): this is the merged proof of the earlier
edition mo-446409 by @xor2k (batch PR 188749, commit ae1beddbf4), copied with only the open line
changed and the final step named card_qi.

Part 2 (namespace Mo19), ℚ(√-19):
* B = ℤ[ω], ω² = ω - 5, with norm x² + xy + 5y². B is a principal ideal domain by the
  Dedekind-Hasse argument: for a ≠ 0 not dividing b, some s b - t a has norm strictly between 0
  and N(a) (with s = 1, or s = 2, or, when 2b/a lies in B, s an inverse of 2b/a modulo 2); an
  element of least nonzero norm then generates any nonzero ideal.
* B ≃ 𝓞 K19: the embedding is integral, and an integral element of ℚ[ω] has integer trace and
  norm, hence integer coordinates. The coordinate step (coords) is adapted from
  exists_int_coords_of_isIntegral of R. Morley-Smith, github.com/rmorleysmith/morley-smith-workshop,
  commit 5538091629b5, tau-track/TauTrack/Index11/FieldsNeg19Neg43.lean (Apache-2.0).
* The Selmer count then follows the pattern of @xor2k's proof (lemmas count_val to val_card and
  ker_card are his, with S replaced by S19): the valuations at (2), (3 + ω), (4 - ω) map K(S,2)
  onto (ℤ/2)³, and the kernel is the unit classes {1, -1} (units are ±1, and -1 is not a square
  in K19), so the order is 16.
* Representatives: the class of each rep e lies in K(S,2), the valuations at the three places
  and the fact that -1 is not a square separate the 16 classes, and 16 distinct classes in a
  group of order 16 are all of it.
-/

open OMA.S_mo_446409_c2
open IsDedekindDomain

open scoped nonZeroDivisors

namespace Mo446409

abbrev R := GaussianInt
abbrev K := FractionRing R
abbrev V := HeightOneSpectrum R
abbrev Q := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range
abbrev A := FractionalIdeal R⁰ K
abbrev G := ↥(selmerGroup (K := K) (S := S) (n := 2))

lemma count_val (v : V) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      -FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) := by
  let d := IsLocalization.sec R⁰ (x : K)
  have hd : algebraMap R K (d.2 : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) d.2.property
  have hx : (x : K) = (algebraMap R K (d.2 : R))⁻¹ * algebraMap R K d.1 := by
    rw [mul_comm, ← div_eq_mul_inv, eq_div_iff hd]
    exact IsLocalization.sec_spec R⁰ (x : K)
  have hspan : FractionalIdeal.spanSingleton R⁰ (x : K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (d.2 : R))⁻¹ *
        ((Ideal.span {d.1} : Ideal R) : A) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton, ← hx]
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero) hspan]
  change -(_ : ℤ) - _ = -(_ - _)
  dsimp only [d]
  omega

lemma mod_val (v : V) (x : Kˣ) :
    (v.valuationOfNeZeroMod 2 (x : Q)).toAdd =
      ((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ZMod 2) := by
  rfl

lemma val_count (v : V) (x : Kˣ) :
    (v.valuationOfNeZeroMod 2 (x : Q)).toAdd =
      ((-FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) : ℤ) :
        ZMod 2) := by
  rw [mod_val, count_val]

lemma prime_of_norm {x : R} (h : Nat.Prime x.norm.natAbs) : Prime x := by
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro hx
    exact h.ne_one (Zsqrtd.norm_eq_one_iff.mpr hx)
  · intro a b hab
    have hh : a.norm.natAbs * b.norm.natAbs = x.norm.natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases (Nat.dvd_prime h).mp (Dvd.intro b.norm.natAbs hh) with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by nlinarith [h.pos]))

def gi : R := ⟨0, 1⟩

def pi (j : Fin 3) : R := ![⟨1, 1⟩, ⟨4, 1⟩, ⟨4, -1⟩] j

lemma pi_prime (j : Fin 3) : Prime (pi j) := by
  apply prime_of_norm
  fin_cases j <;> first | exact (by decide : Nat.Prime 2) | exact (by decide : Nat.Prime 17)

def place (j : Fin 3) : V :=
  ⟨Ideal.span {pi j}, Ideal.span_singleton_prime (pi_prime j).ne_zero |>.mpr (pi_prime j),
    by simpa using (pi_prime j).ne_zero⟩

lemma two_factor : (2 : R) = pi 0 * pi 0 * (-gi) := by decide

lemma seventeen_factor : (17 : R) = pi 1 * pi 2 := by decide

lemma place_inj : Function.Injective place := by
  intro j k hjk
  have h : pi j ∈ (place k).asIdeal := hjk ▸ Ideal.subset_span (by simp)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
  have hr := congrArg Zsqrtd.re hc
  have hi := congrArg Zsqrtd.im hc
  fin_cases j <;> fin_cases k <;> first | rfl |
    (norm_num [pi, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi; omega)

lemma place_mem (j : Fin 3) : place j ∈ S := by
  have h : pi j ∈ (place j).asIdeal := Ideal.subset_span (by simp)
  change (2 : R) ∈ (place j).asIdeal ∨ (17 : R) ∈ (place j).asIdeal
  rw [two_factor, seventeen_factor]
  fin_cases j
  · exact Or.inl (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  · exact Or.inr (Ideal.mul_mem_right _ _ h)
  · exact Or.inr (Ideal.mul_mem_left _ _ h)

lemma place_eq_of_mem (v : V) (j : Fin 3) (h : pi j ∈ v.asIdeal) : place j = v := by
  apply HeightOneSpectrum.ext
  exact (place j).isMaximal.eq_of_le v.isPrime.ne_top
    (Ideal.span_le.mpr (by simpa using h))

lemma place_surj (v : V) (hv : v ∈ S) : ∃ j, place j = v := by
  change (2 : R) ∈ v.asIdeal ∨ (17 : R) ∈ v.asIdeal at hv
  rw [two_factor, seventeen_factor] at hv
  rcases hv with h | h
  · rcases v.isPrime.mem_or_mem h with h | h
    · rcases v.isPrime.mem_or_mem h with h | h <;> exact ⟨0, place_eq_of_mem v 0 h⟩
    · have hgi : (-gi) * gi = (1 : R) := by decide
      have hh := Ideal.mul_mem_right gi v.asIdeal h
      rw [hgi] at hh
      exact (v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one)).elim
  · rcases v.isPrime.mem_or_mem h with h | h
    · exact ⟨1, place_eq_of_mem v 1 h⟩
    · exact ⟨2, place_eq_of_mem v 2 h⟩

lemma exists_counts (e : V → ℤ) (he : ∀ᶠ v in Filter.cofinite, e v = 0) :
    ∃ x : Kˣ, ∀ v, FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) =
      e v := by
  classical
  let J : A := ∏ᶠ v : V, (v.asIdeal : A) ^ e v
  have hcount (v : V) : FractionalIdeal.count K v J = e v :=
    FractionalIdeal.count_finprod K v e he
  have hJ : J ≠ 0 := by
    intro hz
    have hzero (v : V) : e v = 0 := by
      rw [← hcount v, hz, FractionalIdeal.count_zero]
    have hone : J = 1 := by
      simp only [J, hzero, zpow_zero, finprod_one]
    exact one_ne_zero (hone.symm.trans hz)
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff J).mp (FractionalIdeal.isPrincipal J)
  have hx0 : x ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp (hx ▸ hJ)
  refine ⟨Units.mk0 x hx0, fun v => ?_⟩
  change FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) = e v
  rw [← hx]
  exact hcount v

lemma count_ext {I J : A} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count K v I = FractionalIdeal.count K v J) : I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => by rw [h v]

abbrev G0 := ↥(selmerGroup (R := R) (K := K) (S := ∅) (n := 2))

lemma fromUnit_surj :
    Function.Surjective (selmerGroup.fromUnit : Rˣ →* G0) := by
  intro b
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Kˣ →* Kˣ).range b.val
  change (x : Q) = b.val at hx
  let I : A := FractionalIdeal.spanSingleton R⁰ (x : K)
  have hI : I ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero
  have he (v : V) : (2 : ℤ) ∣ FractionalIdeal.count K v I := by
    have h := b.property v (Set.notMem_empty v)
    rw [← hx] at h
    have h' := val_count v x
    rw [h] at h'
    have hz : ((-FractionalIdeal.count K v I : ℤ) : ZMod 2) = 0 := h'.symm
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    omega
  obtain ⟨y, hy⟩ := exists_counts (fun v => FractionalIdeal.count K v I / 2)
    ((FractionalIdeal.finite_factors I).mono fun v hv => by rw [hv]; decide)
  have hspan : FractionalIdeal.spanSingleton R⁰ ((y : K) ^ 2) = I := by
    apply count_ext (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (pow_ne_zero _ y.ne_zero)) hI
    intro v
    rw [← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow, hy]
    have := he v
    norm_num
    omega
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan
  have hu' : Units.map (algebraMap R K).toMonoidHom u * y ^ 2 = x := by
    apply Units.ext
    change (algebraMap R K) (u : R) * (y : K) ^ 2 = (x : K)
    change (↑u : R) • (y : K) ^ 2 = (x : K) at hu
    simpa only [Algebra.smul_def] using hu
  refine ⟨u, Subtype.ext ?_⟩
  change ((Units.map (algebraMap R K).toMonoidHom u : Kˣ) : Q) = b.val
  rw [← hx, ← hu', QuotientGroup.mk_mul]
  have hs : ((y ^ 2 : Kˣ) : Q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  rw [hs]
  exact (mul_one (M := Q) _).symm

abbrev M := Multiplicative (ZMod 2)

lemma val_surj : Function.Surjective (selmerGroup.valuation : G →* (S → M)) := by
  classical
  intro f
  let e (v : V) : ℤ := if hv : v ∈ S then -(f ⟨v, hv⟩).toAdd.val else 0
  have hS : S.Finite := by
    apply (Set.finite_range place).subset
    exact fun v hv => place_surj v hv
  have he : ∀ᶠ v in Filter.cofinite, e v = 0 := by
    filter_upwards [hS.compl_mem_cofinite] with v hv
    exact dif_neg hv
  obtain ⟨x, hx⟩ := exists_counts e he
  have hval (v : V) : (v.valuationOfNeZeroMod 2 (x : Q)).toAdd = ((-e v : ℤ) : ZMod 2) := by
    rw [val_count, hx]
  have hmem : (x : Q) ∈ (selmerGroup (K := K) (S := S) (n := 2)) := by
    intro v hv
    change (v.valuationOfNeZeroMod 2 (x : Q)).toAdd = (0 : ZMod 2)
    rw [hval v, show e v = 0 from dif_neg hv]
    rfl
  refine ⟨⟨(x : Q), hmem⟩, ?_⟩
  funext v
  change (v.val.valuationOfNeZeroMod 2 (x : Q)).toAdd = (f v).toAdd
  rw [hval, show e v.val = -(↑(f v).toAdd.val : ℤ) from dif_pos v.property]
  simp

lemma subgroup_card (f : G →* (S → M)) (hf : Function.Surjective f) :
    Nat.card G = Nat.card (S → M) * Nat.card f.ker := by
  rw [← f.ker.index_mul_card]
  change Nat.card (G ⧸ f.ker) * Nat.card f.ker = _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

lemma val_card : Nat.card (S → M) = 8 := by
  classical
  let e : Fin 3 ≃ S := Equiv.ofBijective (fun j => ⟨place j, place_mem j⟩)
    ⟨fun _ _ h => place_inj (congrArg Subtype.val h),
     fun ⟨v, hv⟩ => by
       obtain ⟨j, hj⟩ := place_surj v hv
       exact ⟨j, Subtype.ext hj⟩⟩
  rw [Nat.card_congr (Equiv.arrowCongr e.symm (Equiv.refl M))]
  change Nat.card (Fin 3 → ZMod 2) = 8
  simp [Nat.card_eq_fintype_card, Fintype.card_pi]

def iu : Rˣ := ⟨gi, -gi, by decide, by decide⟩

lemma unit_cases (u : Rˣ) : u = 1 ∨ u = -1 ∨ u = iu ∨ u = (-1) * iu := by
  let a := (u : R).re
  let b := (u : R).im
  have hn := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  have hh : (u : R).norm = 1 := by
    rw [← GaussianInt.abs_natCast_norm, hn]
    rfl
  change a * a - (-1) * b * b = 1 at hh
  have ha₁ : -1 ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have ha₂ : a ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have hb₁ : -1 ≤ b := by nlinarith [sq_nonneg (b + 1), sq_nonneg a]
  have hb₂ : b ≤ 1 := by nlinarith [sq_nonneg (b - 1), sq_nonneg a]
  have hchoose (w : Rˣ) (ha : a = (w : R).re) (hb : b = (w : R).im) : u = w :=
    Units.ext (Zsqrtd.ext ha hb)
  interval_cases a <;> interval_cases b <;> norm_num at hh <;>
    first
    | exact Or.inl (hchoose 1 rfl rfl)
    | exact Or.inr (Or.inl (hchoose (-1) rfl rfl))
    | exact Or.inr (Or.inr (Or.inl (hchoose iu rfl rfl)))
    | exact Or.inr (Or.inr (Or.inr (hchoose ((-1) * iu) rfl rfl)))

lemma unit_card : Nat.card G0 = 2 := by
  classical
  let : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  let f : Rˣ →* G0 := selmerGroup.fromUnit
  have hk : f.ker = (powMonoidHom 2 : Rˣ →* Rˣ).range := selmerGroup.fromUnit_ker
  have hsq : iu ^ 2 = (-1 : Rˣ) := by
    apply Units.ext
    decide
  have hneg : f (-1) = 1 := by
    change (-1 : Rˣ) ∈ f.ker
    rw [hk]
    exact ⟨iu, hsq⟩
  have hne : f iu ≠ 1 := by
    intro hi
    have hh : iu ∈ f.ker := hi
    rw [hk] at hh
    obtain ⟨u, hu⟩ := hh
    change u ^ 2 = iu at hu
    rcases unit_cases u with rfl | rfl | rfl | rfl <;>
      exact (by decide : ¬ (_ : R) = _) (congrArg Units.val hu)
  let g : Bool → G0 := fun b => if b then f iu else 1
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp_all [g]
    · intro x
      obtain ⟨u, rfl⟩ := fromUnit_surj x
      change ∃ b, g b = f u
      rcases unit_cases u with rfl | rfl | rfl | rfl
      · exact ⟨false, (map_one f).symm⟩
      · exact ⟨false, hneg.symm⟩
      · exact ⟨true, rfl⟩
      · refine ⟨true, ?_⟩
        change f iu = f ((-1) * iu)
        rw [f.map_mul, hneg, one_mul]
  rw [← Nat.card_congr (Equiv.ofBijective g hg)]
  simp

lemma ker_card : Nat.card (selmerGroup.valuation : G →* (S → M)).ker = 2 := by
  rw [selmerGroup.valuation_ker_eq]
  let e : (selmerGroup (R := R) (K := K) (S := ∅) (n := 2)).subgroupOf
      (selmerGroup (K := K) (S := S) (n := 2)) ≃ G0 :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, fun v _ => x.property v (Set.notMem_empty v)⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans unit_card
lemma card_qi : Nat.card G = 16 := by
  rw [subgroup_card _ val_surj, val_card, ker_card]

end Mo446409

open OMA.S_mo_446409_c2
open IsDedekindDomain NumberField QuadraticAlgebra

open scoped nonZeroDivisors

namespace Mo19
abbrev B := QuadraticAlgebra ℤ (-5) 1



def nB (z : B) : ℤ := z.re * z.re + z.re * z.im + 5 * z.im * z.im

lemma norm_eq (z : B) : QuadraticAlgebra.norm z = nB z := by
  rw [QuadraticAlgebra.norm_def]; unfold nB; ring

lemma nB_mul (z w : B) : nB (z * w) = nB z * nB w := by
  rw [← norm_eq, ← norm_eq, ← norm_eq, map_mul]

lemma four_nB (z : B) : 4 * nB z = (2 * z.re + z.im) ^ 2 + 19 * z.im ^ 2 := by
  unfold nB; ring

lemma nB_nonneg (z : B) : 0 ≤ nB z := by
  nlinarith [four_nB z, sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma nB_eq_zero {z : B} (h : nB z = 0) : z = 0 := by
  have h4 := four_nB z
  have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have hre : z.re = 0 := by rw [him, h] at h4; nlinarith [sq_nonneg z.re]
  ext <;> simp [hre, him]

lemma nB_zero : nB 0 = 0 := by simp [nB]

lemma nB_pos {z : B} (h : z ≠ 0) : 0 < nB z :=
  lt_of_le_of_ne (nB_nonneg z) (fun h' => h (nB_eq_zero h'.symm))

instance : NoZeroDivisors B := ⟨fun {a b} h => by
  have h' := congrArg nB h
  rw [nB_mul, nB_zero] at h'
  rcases mul_eq_zero.mp h' with h | h
  exacts [Or.inl (nB_eq_zero h), Or.inr (nB_eq_zero h)]⟩

instance : IsDomain B := NoZeroDivisors.to_isDomain B

lemma mul_star_eq (a : B) : a * star a = ((nB a : ℤ) : B) := by
  rw [← norm_eq, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; rfl

lemma nB_star (a : B) : nB (star a) = nB a := by
  rw [← norm_eq, ← norm_eq, QuadraticAlgebra.norm_star]

lemma nB_mk (x y : ℤ) : nB (⟨x, y⟩ : B) = x * x + x * y + 5 * y * y := rfl

lemma near (u r n : ℤ) (hn : 0 < n) : ∃ j : ℤ, (2 * (u - j * n) + r) ^ 2 ≤ n ^ 2 := by
  refine ⟨(2 * u + r + n) / (2 * n), ?_⟩
  have h1 := Int.mul_ediv_add_emod (2 * u + r + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * u + r + n) (show 2 * n ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * u + r + n) (show 0 < 2 * n by omega)
  set m := (2 * u + r + n) % (2 * n)
  set j := (2 * u + r + n) / (2 * n)
  have : 2 * (u - j * n) + r = m - n := by linarith
  rw [this]
  nlinarith

lemma nearY (v n : ℤ) (hn : 0 < n) : ∃ k : ℤ, -n ≤ 2 * (v - k * n) ∧ 2 * (v - k * n) < n := by
  refine ⟨(2 * v + n) / (2 * n), ?_⟩
  have h1 := Int.mul_ediv_add_emod (2 * v + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * v + n) (show 2 * n ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * v + n) (show 0 < 2 * n by omega)
  constructor <;> nlinarith

lemma quad1 (r n : ℤ) (hn : 0 < n) (h0 : 0 ≤ r) (h1 : 2 * r < n) (h : 3 * n ^ 2 ≤ 19 * r ^ 2) :
    19 * (2 * r - n) ^ 2 < 3 * n ^ 2 := by
  nlinarith

lemma quad2 (r n : ℤ) (hn : 0 < n) (h0 : r < 0) (h1 : -n ≤ 2 * r) (h : 3 * n ^ 2 ≤ 19 * r ^ 2) :
    19 * (2 * r + n) ^ 2 < 3 * n ^ 2 := by
  nlinarith


lemma key (a b q : B) : b * star a - q * ((nB a : ℤ) : B) = star a * (b - q * a) := by
  rw [← mul_star_eq]; ring

lemma nB_key (a b q : B) : nB (b * star a - q * ((nB a : ℤ) : B)) = nB a * nB (b - q * a) := by
  rw [key, nB_mul, nB_star]

lemma sub_mk (c : B) (j k n : ℤ) :
    c - (⟨j, k⟩ : B) * ((n : ℤ) : B) = ⟨c.re - j * n, c.im - k * n⟩ := by
  ext <;> simp

lemma two_mul_re (c : B) : (2 * c).re = 2 * c.re := by simp
lemma two_mul_im (c : B) : (2 * c).im = 2 * c.im := by simp

lemma last_case (a b q : B) (ha : a ≠ 0) (hab : ¬ a ∣ b) (h : 2 * b = q * a) :
    ∃ s t : B, 0 < nB (s * b - t * a) ∧ nB (s * b - t * a) < nB a := by
  have hn := nB_pos ha
  have hfin : ∀ s t : B, s * q = 1 + 2 * t →
      0 < nB (s * b - t * a) ∧ nB (s * b - t * a) < nB a := by
    intro s t hst
    have h2 : 2 * (s * b - t * a) = a := by
      have : 2 * (s * b - t * a) = s * (2 * b) - 2 * t * a := by ring
      rw [this, h, ← mul_assoc, hst]; ring
    have h4 : nB (2 * (s * b - t * a)) = 4 * nB (s * b - t * a) := by
      rw [nB_mul]; rfl
    rw [h2] at h4
    constructor <;> omega
  obtain ⟨α, β⟩ := q
  rcases Int.emod_two_eq_zero_or_one α with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one β with h2 | h2
  · exfalso
    apply hab
    refine ⟨⟨α / 2, β / 2⟩, ?_⟩
    have hq : (⟨α, β⟩ : B) = 2 * ⟨α / 2, β / 2⟩ := by
      ext <;> simp <;> omega
    rw [hq, mul_assoc] at h
    have := mul_left_cancel₀ (two_ne_zero) h
    rw [this, mul_comm]
  · refine ⟨⟨1, 1⟩, ⟨(α - 5 * β - 1) / 2, (α + 2 * β) / 2⟩, hfin _ _ ?_⟩
    ext <;> simp <;> omega
  · refine ⟨1, ⟨(α - 1) / 2, β / 2⟩, hfin _ _ ?_⟩
    ext <;> simp <;> omega
  · refine ⟨⟨0, 1⟩, ⟨(-5 * β - 1) / 2, (α + β) / 2⟩, hfin _ _ ?_⟩
    ext <;> simp <;> omega


lemma dh (a b : B) (ha : a ≠ 0) (hab : ¬ a ∣ b) :
    ∃ s t : B, 0 < nB (s * b - t * a) ∧ nB (s * b - t * a) < nB a := by
  have hn := nB_pos ha
  obtain ⟨k, hk1, hk2⟩ := nearY (b * star a).im (nB a) hn
  by_cases hsmall : 19 * ((b * star a).im - k * nB a) ^ 2 < 3 * nB a ^ 2
  · obtain ⟨j, hj⟩ := near (b * star a).re ((b * star a).im - k * nB a) (nB a) hn
    refine ⟨1, ⟨j, k⟩, ?_⟩
    have hN := nB_key a b ⟨j, k⟩
    rw [sub_mk] at hN
    have h4 := four_nB (⟨(b * star a).re - j * nB a, (b * star a).im - k * nB a⟩ : B)
    simp only at h4
    have hne : b - ⟨j, k⟩ * a ≠ 0 := fun h =>
      hab ⟨⟨j, k⟩, by rw [sub_eq_zero] at h; rw [h, mul_comm]⟩
    have hpos := nB_pos hne
    rw [one_mul]
    refine ⟨hpos, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hn.le]
  · rw [not_lt] at hsmall
    obtain ⟨k', r', hr', hsm'⟩ : ∃ k' r' : ℤ,
        2 * (b * star a).im - k' * nB a = r' ∧ 19 * r' ^ 2 < 3 * nB a ^ 2 := by
      by_cases h0 : 0 ≤ (b * star a).im - k * nB a
      · exact ⟨2 * k + 1, 2 * ((b * star a).im - k * nB a) - nB a, by ring,
          quad1 _ _ hn h0 (by omega) hsmall⟩
      · exact ⟨2 * k - 1, 2 * ((b * star a).im - k * nB a) + nB a, by ring,
          quad2 _ _ hn (by omega) hk1 hsmall⟩
    obtain ⟨j, hj⟩ := near (2 * (b * star a).re) r' (nB a) hn
    by_cases hz : 2 * b - ⟨j, k'⟩ * a = 0
    · exact last_case a b ⟨j, k'⟩ ha hab (sub_eq_zero.mp hz)
    · refine ⟨2, ⟨j, k'⟩, nB_pos hz, ?_⟩
      have hN := nB_key a (2 * b) ⟨j, k'⟩
      rw [sub_mk] at hN
      have e1 : (2 * b * star a).re = 2 * (b * star a).re := by rw [mul_assoc]; simp
      have e2 : (2 * b * star a).im = 2 * (b * star a).im := by rw [mul_assoc]; simp
      rw [e1, e2, hr'] at hN
      have h4 := four_nB (⟨2 * (b * star a).re - j * nB a, r'⟩ : B)
      simp only at h4
      have hpos := nB_pos hz
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon hn.le]

instance : IsPrincipalIdealRing B := by
  constructor
  intro I
  classical
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hex : ∃ m : ℕ, ∃ a ∈ I, a ≠ 0 ∧ (nB a).toNat = m := by
    obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, a, haI, ha, rfl⟩
  obtain ⟨a, haI, ha, hm⟩ := Nat.find_spec hex
  refine ⟨⟨a, le_antisymm ?_ ?_⟩⟩
  · intro b hb
    change b ∈ Ideal.span {a}
    rw [Ideal.mem_span_singleton]
    by_contra hab
    obtain ⟨s, t, h1, h2⟩ := dh a b ha hab
    have hmem : s * b - t * a ∈ I := I.sub_mem (I.mul_mem_left s hb) (I.mul_mem_left t haI)
    have hw : s * b - t * a ≠ 0 := fun h => by rw [h, nB_zero] at h1; exact lt_irrefl _ h1
    have := Nat.find_min' hex ⟨_, hmem, hw, rfl⟩
    omega
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact haI




lemma omega_sq : (ω : K19) * ω = (-5 : ℤ) • 1 + (1 : ℤ) • ω := by
  ext <;> simp

noncomputable def φ : B →ₐ[ℤ] K19 := QuadraticAlgebra.lift ⟨ω, omega_sq⟩

lemma φ_apply (z : B) : φ z = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  simp only [φ, lift_apply_apply]
  ext <;> simp

lemma isInt (z : B) : IsIntegral ℤ (φ z) := (Algebra.IsIntegral.isIntegral z).map φ

lemma int_of_isIntegral {q : ℚ} (h : IsIntegral ℤ (algebraMap ℚ K19 q)) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have h' : IsIntegral ℤ q :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ K19).restrictScalars ℤ)
      (algebraMap ℚ K19).injective).mp h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  exact ⟨m, by simpa using hm⟩

lemma trace_norm_int {z : K19} (hz : IsIntegral ℤ z) :
    ∃ t n : ℤ, (t : ℚ) = 2 * z.re + z.im ∧ (n : ℚ) = z.re ^ 2 + z.re * z.im + 5 * z.im ^ 2 := by
  have hs : IsIntegral ℤ (star z) := hz.map ((starRingEnd K19).toIntAlgHom)
  have ht : IsIntegral ℤ (algebraMap ℚ K19 (trace z)) := by
    have e : algebraMap ℚ K19 (trace z) = z + star z := by
      rw [show algebraMap ℚ K19 (trace z) = ⟨trace z, 0⟩ from rfl]
      ext <;> simp [trace_def] <;> ring
    rw [e]; exact hz.add hs
  have hn : IsIntegral ℤ (algebraMap ℚ K19 (norm z)) := by
    have e : algebraMap ℚ K19 (norm z) = z * star z := by
      rw [show algebraMap ℚ K19 (norm z) = ⟨norm z, 0⟩ from rfl]
      ext <;> simp [norm_def] <;> ring
    rw [e]; exact hz.mul hs
  obtain ⟨t, ht⟩ := int_of_isIntegral ht
  obtain ⟨n, hn⟩ := int_of_isIntegral hn
  rw [trace_def] at ht
  rw [norm_def] at hn
  exact ⟨t, n, by rw [ht]; ring, by rw [hn]; ring⟩


/- Adapted from `exists_int_coords_of_isIntegral` of R. Morley-Smith's morley-smith-workshop
(tau-track/TauTrack/Index11/FieldsNeg19Neg43.lean, Apache-2.0), specialised to m = 5. -/
lemma coords {z : K19} (hz : IsIntegral ℤ z) : ∃ u v : ℤ, z = ⟨(u : ℚ), (v : ℚ)⟩ := by
  obtain ⟨t, n, ht', hn'⟩ := trace_norm_int hz
  have hds : ((19 : ℤ) : ℚ) * z.im ^ 2 = ((4 * n - t ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hn', ht']
    ring
  set s : ℚ := z.im with hs
  have hs_den : s.den = 1 := by
    have hmul : (19 : ℤ) * s.num ^ 2 = (4 * n - t ^ 2) * (s.den : ℤ) ^ 2 := by
      have h1 : ((19 : ℤ) : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) ^ 2 =
          ((4 * n - t ^ 2 : ℤ) : ℚ) := by
        rw [Rat.num_div_den]
        exact hds
      have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have h2 : ((19 : ℤ) : ℚ) * (s.num : ℚ) ^ 2 =
          ((4 * n - t ^ 2 : ℤ) : ℚ) * (s.den : ℚ) ^ 2 := by
        field_simp at h1
        linarith
      exact_mod_cast h2
    have hcop : IsCoprime ((s.den : ℤ) ^ 2) (s.num ^ 2) :=
      (Rat.isCoprime_num_den s).symm.pow
    have hdvd : (s.den : ℤ) ^ 2 ∣ 19 :=
      hcop.dvd_of_dvd_mul_right ⟨4 * n - t ^ 2, by linarith⟩
    have hle : (s.den : ℤ) ^ 2 ≤ 19 := Int.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < s.den := s.den_pos
    have hle' : s.den ≤ 4 := by nlinarith
    interval_cases h : s.den
    · rfl
    all_goals norm_num at hdvd
  have hs_eq : s = (s.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den s, hs_den]
    simp
  have h4n : t ^ 2 + 19 * s.num ^ 2 = 4 * n := by
    have h1 : ((t ^ 2 + 19 * s.num ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast at hds ⊢
      rw [← hs_eq]
      linarith
    exact_mod_cast h1
  have hpar : (2 : ℤ) ∣ t - s.num := by
    have h2 : (t - s.num) % 2 = 0 := by
      have hsq : (t * t - s.num * s.num) % 4 = 0 := by
        have : t * t - s.num * s.num = 4 * (n - 5 * (s.num * s.num)) := by linarith
        omega
      rcases Int.emod_two_eq_zero_or_one t with h | h <;>
        rcases Int.emod_two_eq_zero_or_one s.num with h' | h'
      · omega
      · exfalso
        obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' := ⟨t / 2, by omega⟩
        obtain ⟨v', hv'⟩ : ∃ v', s.num = 2 * v' + 1 := ⟨s.num / 2, by omega⟩
        rw [hv'] at hsq
        ring_nf at hsq
        omega
      · exfalso
        obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' + 1 := ⟨t / 2, by omega⟩
        obtain ⟨v', hv'⟩ : ∃ v', s.num = 2 * v' := ⟨s.num / 2, by omega⟩
        rw [hv'] at hsq
        ring_nf at hsq
        omega
      · omega
    exact Int.dvd_of_emod_eq_zero h2
  obtain ⟨u, hu⟩ := hpar
  refine ⟨u, s.num, ?_⟩
  ext
  · change z.re = (u : ℚ)
    have h2 : (t : ℚ) - (s.num : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu
    rw [← hs_eq] at h2
    linarith
  · exact hs_eq

noncomputable def ψ : B →+* 𝓞 K19 where
  toFun z := ⟨φ z, isInt z⟩
  map_one' := by apply RingOfIntegers.ext; exact map_one φ
  map_mul' x y := by apply RingOfIntegers.ext; exact map_mul φ x y
  map_zero' := by apply RingOfIntegers.ext; exact map_zero φ
  map_add' x y := by apply RingOfIntegers.ext; exact map_add φ x y

lemma ψ_val (z : B) : ((ψ z : 𝓞 K19) : K19) = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := φ_apply z

lemma ψ_inj : Function.Injective ψ := by
  intro x y h
  have h' := congrArg (fun w : 𝓞 K19 => (w : K19)) h
  simp only [ψ_val] at h'
  have h1 := congrArg QuadraticAlgebra.re h'
  have h2 := congrArg QuadraticAlgebra.im h'
  simp only at h1 h2
  ext
  · exact_mod_cast h1
  · exact_mod_cast h2

lemma ψ_surj : Function.Surjective ψ := by
  intro y
  obtain ⟨u, v, huv⟩ := coords y.isIntegral_coe
  refine ⟨⟨u, v⟩, ?_⟩
  apply RingOfIntegers.ext
  rw [ψ_val]
  exact huv.symm

noncomputable def iso : B ≃+* 𝓞 K19 := RingEquiv.ofBijective ψ ⟨ψ_inj, ψ_surj⟩

lemma iso_apply (z : B) : iso z = ψ z := rfl

instance : IsPrincipalIdealRing (𝓞 K19) := IsPrincipalIdealRing.of_surjective ψ ψ_surj

abbrev R := 𝓞 K19
abbrev K := K19
abbrev V := HeightOneSpectrum R
abbrev Q := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range
abbrev A := FractionalIdeal R⁰ K
abbrev G := ↥(selmerGroup (K := K) (S := S19) (n := 2))

lemma count_val (v : V) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      -FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) := by
  let d := IsLocalization.sec R⁰ (x : K)
  have hd : algebraMap R K (d.2 : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) d.2.property
  have hx : (x : K) = (algebraMap R K (d.2 : R))⁻¹ * algebraMap R K d.1 := by
    rw [mul_comm, ← div_eq_mul_inv, eq_div_iff hd]
    exact IsLocalization.sec_spec R⁰ (x : K)
  have hspan : FractionalIdeal.spanSingleton R⁰ (x : K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (d.2 : R))⁻¹ *
        ((Ideal.span {d.1} : Ideal R) : A) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton, ← hx]
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero) hspan]
  change -(_ : ℤ) - _ = -(_ - _)
  dsimp only [d]
  omega

lemma mod_val (v : V) (x : Kˣ) :
    (v.valuationOfNeZeroMod 2 (x : Q)).toAdd =
      ((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ZMod 2) := by
  rfl

lemma val_count (v : V) (x : Kˣ) :
    (v.valuationOfNeZeroMod 2 (x : Q)).toAdd =
      ((-FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) : ℤ) :
        ZMod 2) := by
  rw [mod_val, count_val]

lemma nB_one : nB 1 = 1 := by decide

lemma nB_unit {z : B} (h : IsUnit z) : nB z = 1 := by
  obtain ⟨w, hw⟩ := h.exists_right_inv
  have h1 := congrArg nB hw
  rw [nB_mul, nB_one] at h1
  exact Int.eq_one_of_mul_eq_one_right (nB_nonneg z) h1

lemma isUnit_of_nB {z : B} (h : nB z = 1) : IsUnit z := by
  refine IsUnit.of_mul_eq_one (star z) ?_
  rw [mul_star_eq, h, Int.cast_one]

lemma B_units (z : B) (h : IsUnit z) : z = 1 ∨ z = -1 := by
  have h1 := four_nB z
  rw [nB_unit h] at h1
  have him : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h2 | h2 | h2
    · nlinarith [sq_nonneg (2 * z.re + z.im)]
    · exact h2
    · nlinarith [sq_nonneg (2 * z.re + z.im)]
  rw [him] at h1
  have h2 : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; ext <;> simp [him]; omega
  · right; ext <;> simp [him]; omega

lemma nB_ne_two (z : B) : nB z ≠ 2 := by
  intro h
  have h1 := four_nB z
  rw [h] at h1
  have him : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h2 | h2 | h2
    · nlinarith [sq_nonneg (2 * z.re + z.im)]
    · exact h2
    · nlinarith [sq_nonneg (2 * z.re + z.im)]
  rw [him] at h1
  have h3 : z.re ≤ 2 := by nlinarith
  have h4 : -2 ≤ z.re := by nlinarith
  interval_cases z.re <;> omega

def pB : Fin 3 → B := ![2, ⟨3, 1⟩, ⟨4, -1⟩]

lemma pB_prime (j : Fin 3) : Prime (pB j) := by
  apply (UniqueFactorizationMonoid.irreducible_iff_prime).mp
  rw [irreducible_iff]
  have hn : nB (pB j) = 4 ∨ nB (pB j) = 17 := by fin_cases j <;> decide
  refine ⟨fun hu => by have := nB_unit hu; omega, fun a b hab => ?_⟩
  have hab' := congrArg nB hab
  rw [nB_mul] at hab'
  have ha := nB_nonneg a
  have hb := nB_nonneg b
  have ha2 := nB_ne_two a
  have hb2 := nB_ne_two b
  obtain ⟨k, hk⟩ : ∃ k, k = nB a := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = nB b := ⟨_, rfl⟩
  rw [← hk, ← hm] at hab'
  rw [← hk] at ha ha2
  rw [← hm] at hb hb2
  have hm0 : m ≠ 0 := by
    rintro rfl
    rcases hn with h | h <;> rw [h] at hab' <;> simp at hab'
  have hm1 : 1 ≤ m := by omega
  have hk17 : k ≤ 17 := by
    rcases hn with h | h <;> rw [h] at hab' <;> nlinarith
  suffices k = 1 ∨ m = 1 by
    rcases this with h | h
    · exact Or.inl (isUnit_of_nB (hk ▸ h))
    · exact Or.inr (isUnit_of_nB (hm ▸ h))
  interval_cases k <;> omega

noncomputable def pi (j : Fin 3) : R := iso (pB j)

lemma pi_prime (j : Fin 3) : Prime (pi j) := (MulEquiv.prime_iff iso).mpr (pB_prime j)

noncomputable def place (j : Fin 3) : V :=
  ⟨Ideal.span {pi j}, Ideal.span_singleton_prime (pi_prime j).ne_zero |>.mpr (pi_prime j),
    by simpa using (pi_prime j).ne_zero⟩

lemma two_factor : (2 : R) = pi 0 := (map_ofNat iso 2).symm

lemma seventeen_factor : (17 : R) = pi 1 * pi 2 := by
  rw [pi, pi, ← map_mul]
  have h : pB 1 * pB 2 = 17 := by decide
  rw [h, map_ofNat]

lemma place_inj : Function.Injective place := by
  intro j k hjk
  have h : pi j ∈ (place k).asIdeal := hjk ▸ Ideal.subset_span (by simp)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
  have hc' : pB j = pB k * iso.symm c := by
    apply iso.injective
    rw [map_mul, RingEquiv.apply_symm_apply]
    exact hc
  have hr := congrArg QuadraticAlgebra.re hc'
  have hi := congrArg QuadraticAlgebra.im hc'
  fin_cases j <;> fin_cases k <;> first | rfl |
    (simp [pB] at hr hi; omega)

lemma place_mem (j : Fin 3) : place j ∈ S19 := by
  have h : pi j ∈ (place j).asIdeal := Ideal.subset_span (by simp)
  change (2 : R) ∈ (place j).asIdeal ∨ (17 : R) ∈ (place j).asIdeal
  rw [two_factor, seventeen_factor]
  fin_cases j
  · exact Or.inl h
  · exact Or.inr (Ideal.mul_mem_right _ _ h)
  · exact Or.inr (Ideal.mul_mem_left _ _ h)

lemma place_eq_of_mem (v : V) (j : Fin 3) (h : pi j ∈ v.asIdeal) : place j = v := by
  apply HeightOneSpectrum.ext
  exact (place j).isMaximal.eq_of_le v.isPrime.ne_top
    (Ideal.span_le.mpr (by simpa using h))

lemma place_surj (v : V) (hv : v ∈ S19) : ∃ j, place j = v := by
  change (2 : R) ∈ v.asIdeal ∨ (17 : R) ∈ v.asIdeal at hv
  rw [two_factor, seventeen_factor] at hv
  rcases hv with h | h
  · exact ⟨0, place_eq_of_mem v 0 h⟩
  · rcases v.isPrime.mem_or_mem h with h | h
    · exact ⟨1, place_eq_of_mem v 1 h⟩
    · exact ⟨2, place_eq_of_mem v 2 h⟩
lemma exists_counts (e : V → ℤ) (he : ∀ᶠ v in Filter.cofinite, e v = 0) :
    ∃ x : Kˣ, ∀ v, FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) =
      e v := by
  classical
  let J : A := ∏ᶠ v : V, (v.asIdeal : A) ^ e v
  have hcount (v : V) : FractionalIdeal.count K v J = e v :=
    FractionalIdeal.count_finprod K v e he
  have hJ : J ≠ 0 := by
    intro hz
    have hzero (v : V) : e v = 0 := by
      rw [← hcount v, hz, FractionalIdeal.count_zero]
    have hone : J = 1 := by
      simp only [J, hzero, zpow_zero, finprod_one]
    exact one_ne_zero (hone.symm.trans hz)
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff J).mp (FractionalIdeal.isPrincipal J)
  have hx0 : x ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp (hx ▸ hJ)
  refine ⟨Units.mk0 x hx0, fun v => ?_⟩
  change FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) = e v
  rw [← hx]
  exact hcount v

lemma count_ext {I J : A} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count K v I = FractionalIdeal.count K v J) : I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => by rw [h v]

abbrev G0 := ↥(selmerGroup (R := R) (K := K) (S := ∅) (n := 2))

lemma fromUnit_surj :
    Function.Surjective (selmerGroup.fromUnit : Rˣ →* G0) := by
  intro b
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Kˣ →* Kˣ).range b.val
  change (x : Q) = b.val at hx
  let I : A := FractionalIdeal.spanSingleton R⁰ (x : K)
  have hI : I ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero
  have he (v : V) : (2 : ℤ) ∣ FractionalIdeal.count K v I := by
    have h := b.property v (Set.notMem_empty v)
    rw [← hx] at h
    have h' := val_count v x
    rw [h] at h'
    have hz : ((-FractionalIdeal.count K v I : ℤ) : ZMod 2) = 0 := h'.symm
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    omega
  obtain ⟨y, hy⟩ := exists_counts (fun v => FractionalIdeal.count K v I / 2)
    ((FractionalIdeal.finite_factors I).mono fun v hv => by rw [hv]; decide)
  have hspan : FractionalIdeal.spanSingleton R⁰ ((y : K) ^ 2) = I := by
    apply count_ext (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (pow_ne_zero _ y.ne_zero)) hI
    intro v
    rw [← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow, hy]
    have := he v
    norm_num
    omega
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan
  have hu' : Units.map (algebraMap R K).toMonoidHom u * y ^ 2 = x := by
    apply Units.ext
    change (algebraMap R K) (u : R) * (y : K) ^ 2 = (x : K)
    change (↑u : R) • (y : K) ^ 2 = (x : K) at hu
    simpa only [Algebra.smul_def] using hu
  refine ⟨u, Subtype.ext ?_⟩
  change ((Units.map (algebraMap R K).toMonoidHom u : Kˣ) : Q) = b.val
  rw [← hx, ← hu', QuotientGroup.mk_mul]
  have hs : ((y ^ 2 : Kˣ) : Q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  rw [hs]
  exact (mul_one (M := Q) _).symm

abbrev M := Multiplicative (ZMod 2)

lemma val_surj : Function.Surjective (selmerGroup.valuation : G →* (S19 → M)) := by
  classical
  intro f
  let e (v : V) : ℤ := if hv : v ∈ S19 then -(f ⟨v, hv⟩).toAdd.val else 0
  have hS : S19.Finite := by
    apply (Set.finite_range place).subset
    exact fun v hv => place_surj v hv
  have he : ∀ᶠ v in Filter.cofinite, e v = 0 := by
    filter_upwards [hS.compl_mem_cofinite] with v hv
    exact dif_neg hv
  obtain ⟨x, hx⟩ := exists_counts e he
  have hval (v : V) : (v.valuationOfNeZeroMod 2 (x : Q)).toAdd = ((-e v : ℤ) : ZMod 2) := by
    rw [val_count, hx]
  have hmem : (x : Q) ∈ (selmerGroup (K := K) (S := S19) (n := 2)) := by
    intro v hv
    change (v.valuationOfNeZeroMod 2 (x : Q)).toAdd = (0 : ZMod 2)
    rw [hval v, show e v = 0 from dif_neg hv]
    rfl
  refine ⟨⟨(x : Q), hmem⟩, ?_⟩
  funext v
  change (v.val.valuationOfNeZeroMod 2 (x : Q)).toAdd = (f v).toAdd
  rw [hval, show e v.val = -(↑(f v).toAdd.val : ℤ) from dif_pos v.property]
  simp

lemma subgroup_card (f : G →* (S19 → M)) (hf : Function.Surjective f) :
    Nat.card G = Nat.card (S19 → M) * Nat.card f.ker := by
  rw [← f.ker.index_mul_card]
  change Nat.card (G ⧸ f.ker) * Nat.card f.ker = _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

lemma val_card : Nat.card (S19 → M) = 8 := by
  classical
  let e : Fin 3 ≃ S19 := Equiv.ofBijective (fun j => ⟨place j, place_mem j⟩)
    ⟨fun _ _ h => place_inj (congrArg Subtype.val h),
     fun ⟨v, hv⟩ => by
       obtain ⟨j, hj⟩ := place_surj v hv
       exact ⟨j, Subtype.ext hj⟩⟩
  rw [Nat.card_congr (Equiv.arrowCongr e.symm (Equiv.refl M))]
  change Nat.card (Fin 3 → ZMod 2) = 8
  simp [Nat.card_eq_fintype_card, Fintype.card_pi]

lemma unit_cases (u : Rˣ) : u = 1 ∨ u = -1 := by
  have hu : IsUnit (iso.symm (u : R)) := u.isUnit.map iso.symm
  rcases B_units _ hu with h | h
  · left
    apply Units.ext
    rw [← iso.apply_symm_apply (u : R), h, map_one, Units.val_one]
  · right
    apply Units.ext
    rw [← iso.apply_symm_apply (u : R), h, map_neg, map_one, Units.val_neg, Units.val_one]

lemma neg_one_not_sq (y : K) (h : y ^ 2 = -1) : False := by
  have hint : IsIntegral ℤ y := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [h]
    exact isIntegral_one.neg
  obtain ⟨u, v, rfl⟩ := coords hint
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp [sq] at h1 h2
  have h1' : u * u - 5 * (v * v) = -1 := by
    have : ((u * u - 5 * (v * v) : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have h2' : v * (2 * u + v) = 0 := by
    have : ((v * (2 * u + v) : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  rcases mul_eq_zero.mp h2' with h3 | h3
  · rw [h3] at h1'
    nlinarith [sq_nonneg u]
  · have h4 : v = -2 * u := by linarith
    rw [h4] at h1'
    have h5 : (19 : ℤ) ∣ 1 := ⟨u * u, by linarith⟩
    norm_num at h5

lemma unit_card : Nat.card G0 = 2 := by
  classical
  let : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  let f : Rˣ →* G0 := selmerGroup.fromUnit
  have hk : f.ker = (powMonoidHom 2 : Rˣ →* Rˣ).range := selmerGroup.fromUnit_ker
  have hne : f (-1) ≠ 1 := by
    intro hi
    have hh : (-1 : Rˣ) ∈ f.ker := hi
    rw [hk] at hh
    obtain ⟨u, hu⟩ := hh
    change u ^ 2 = -1 at hu
    apply neg_one_not_sq ((u : R) : K)
    have h2 := congrArg (fun w : Rˣ => ((w : R) : K)) hu
    simpa using h2
  let g : Bool → G0 := fun b => if b then f (-1) else 1
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp_all [g]
    · intro x
      obtain ⟨u, rfl⟩ := fromUnit_surj x
      change ∃ b, g b = f u
      rcases unit_cases u with rfl | rfl
      · exact ⟨false, (map_one f).symm⟩
      · exact ⟨true, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg)]
  simp

lemma ker_card : Nat.card (selmerGroup.valuation : G →* (S19 → M)).ker = 2 := by
  rw [selmerGroup.valuation_ker_eq]
  let e : (selmerGroup (R := R) (K := K) (S := ∅) (n := 2)).subgroupOf
      (selmerGroup (K := K) (S := S19) (n := 2)) ≃ G0 :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, fun v _ => x.property v (Set.notMem_empty v)⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans unit_card

theorem card19 : Nat.card G = 16 := by
  rw [subgroup_card _ val_surj, val_card, ker_card]

lemma pi_ne (j : Fin 3) : pi j ≠ 0 := (pi_prime j).ne_zero

noncomputable def gR : Fin 4 → R := ![-1, pi 0, pi 1, pi 2]

lemma gR_ne (i : Fin 4) : algebraMap R K (gR i) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
  fin_cases i <;> simp [gR, pi_ne]

noncomputable def gU (i : Fin 4) : Kˣ := Units.mk0 _ (gR_ne i)

noncomputable def repU (t : Fin 4 → Fin 2) : Kˣ :=
  gU 0 ^ (t 0 : ℕ) * gU 1 ^ (t 1 : ℕ) * gU 2 ^ (t 2 : ℕ) * gU 3 ^ (t 3 : ℕ)

lemma gU0 : ((gU 0 : Kˣ) : K) = -1 := by simp [gU, gR]

lemma gU1 : ((gU 1 : Kˣ) : K) = 2 := by
  simp only [gU, gR, Units.val_mk0]
  change algebraMap R K (pi 0) = 2
  rw [← two_factor, map_ofNat]

lemma gU2 : ((gU 2 : Kˣ) : K) = 3 + ω := by
  simp only [gU, gR, Units.val_mk0]
  change ((iso (pB 1) : R) : K) = 3 + ω
  rw [iso_apply, ψ_val]
  ext <;> simp [pB]

lemma gU3 : ((gU 3 : Kˣ) : K) = 4 - ω := by
  simp only [gU, gR, Units.val_mk0]
  change ((iso (pB 2) : R) : K) = 4 - ω
  rw [iso_apply, ψ_val]
  ext <;> simp [pB]

lemma repU_val (t : Fin 4 → Fin 2) : ((repU t : Kˣ) : K) = rep t := by
  simp only [repU, Units.val_mul, Units.val_pow_eq_pow_val, gU0, gU1, gU2, gU3, rep]

lemma val_eq (v : V) (i : Fin 4) :
    ((v.valuationOfNeZero (gU i) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = v.intValuation (gR i) := by
  rw [HeightOneSpectrum.valuationOfNeZero_eq]
  exact HeightOneSpectrum.valuation_of_algebraMap v (gR i)

lemma val_zero (v : V) (i : Fin 4) (h : gR i ∉ v.asIdeal) :
    Multiplicative.toAdd (v.valuationOfNeZero (gU i)) = 0 := by
  have h1 := val_eq v i
  rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr h] at h1
  have h2 : v.valuationOfNeZero (gU i) = 1 := WithZero.coe_inj.mp (by rw [h1]; rfl)
  rw [h2]
  rfl

lemma val_neg_one (v : V) (i : Fin 4) (hr : gR i ≠ 0) (h : v.asIdeal = Ideal.span {gR i}) :
    Multiplicative.toAdd (v.valuationOfNeZero (gU i)) = -1 := by
  have h1 := val_eq v i
  rw [HeightOneSpectrum.intValuation_singleton v hr h] at h1
  have h2 : v.valuationOfNeZero (gU i) = Multiplicative.ofAdd (-1) :=
    WithZero.coe_inj.mp (by rw [h1]; rfl)
  rw [h2]
  rfl

lemma gR0_not_mem (v : V) : gR 0 ∉ v.asIdeal := by
  intro h
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (by simp [gR]))

lemma val_repU (v : V) (t : Fin 4 → Fin 2) :
    Multiplicative.toAdd (v.valuationOfNeZero (repU t)) =
      (t 0 : ℕ) * Multiplicative.toAdd (v.valuationOfNeZero (gU 0)) +
      (t 1 : ℕ) * Multiplicative.toAdd (v.valuationOfNeZero (gU 1)) +
      (t 2 : ℕ) * Multiplicative.toAdd (v.valuationOfNeZero (gU 2)) +
      (t 3 : ℕ) * Multiplicative.toAdd (v.valuationOfNeZero (gU 3)) := by
  simp only [repU, map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul]

lemma gR_succ (j : Fin 3) : gR j.succ = pi j := by
  fin_cases j <;> rfl

lemma val_off (v : V) (hv : v ∉ S19) (i : Fin 4) :
    Multiplicative.toAdd (v.valuationOfNeZero (gU i)) = 0 := by
  apply val_zero
  refine Fin.cases (gR0_not_mem v) (fun j => ?_) i
  rw [gR_succ]
  intro h
  exact hv (place_eq_of_mem v j h ▸ place_mem j)

lemma val_at (j : Fin 3) (i : Fin 4) :
    Multiplicative.toAdd ((place j).valuationOfNeZero (gU i)) = if i = j.succ then -1 else 0 := by
  split_ifs with h
  · subst h
    exact val_neg_one _ _ (by rw [gR_succ]; exact pi_ne j) (by rw [gR_succ]; rfl)
  · apply val_zero
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact gR0_not_mem _
    · rw [gR_succ]
      intro hmem
      exact h (by rw [place_inj (place_eq_of_mem _ k hmem)])

lemma repU_mem (t : Fin 4 → Fin 2) :
    ((repU t : Kˣ) : Q) ∈ selmerGroup (K := K) (S := S19) (n := 2) := by
  intro v hv
  change (v.valuationOfNeZeroMod 2 ((repU t : Kˣ) : Q)).toAdd = (0 : ZMod 2)
  rw [mod_val, val_repU, val_off v hv, val_off v hv, val_off v hv, val_off v hv]
  simp

lemma fin2_eq {a b : Fin 2} (h : (((-(a : ℕ) : ℤ)) : ZMod 2) = (((-(b : ℕ) : ℤ)) : ZMod 2)) :
    a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

lemma repU_inj (t t' : Fin 4 → Fin 2) (h : ((repU t : Kˣ) : Q) = ((repU t' : Kˣ) : Q)) :
    t = t' := by
  have hv (j : Fin 3) :
      ((Multiplicative.toAdd ((place j).valuationOfNeZero (repU t)) : ℤ) : ZMod 2) =
      ((Multiplicative.toAdd ((place j).valuationOfNeZero (repU t')) : ℤ) : ZMod 2) := by
    rw [← mod_val, ← mod_val, h]
  have hj (j : Fin 3) : t j.succ = t' j.succ := by
    have h1 := hv j
    rw [val_repU, val_repU, val_at, val_at, val_at, val_at] at h1
    apply fin2_eq
    fin_cases j <;> simpa using h1
  have h1 := hj 0
  have h2 := hj 1
  have h3 := hj 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2 h3
  have h3' : t 3 = t' 3 := h3
  have h0 : t 0 = t' 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := QuotientGroup.eq.mp h
    change y ^ 2 = (repU t)⁻¹ * repU t' at hy
    have hy' : ((y : K)) ^ 2 * rep t = rep t' := by
      rw [← repU_val, ← repU_val, ← Units.val_pow_eq_pow_val, hy, ← Units.val_mul]
      congr 1
      rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    have hP : (2 : K) ^ (t 1 : ℕ) * (3 + ω) ^ (t 2 : ℕ) * (4 - ω) ^ (t 3 : ℕ) ≠ 0 := by
      rw [← gU1, ← gU2, ← gU3]
      simp
    simp only [rep, ← h1, ← h2, ← h3'] at hy'
    apply neg_one_not_sq (y : K)
    have hsplit : (t 0 = 0 ∧ t' 0 = 1) ∨ (t 0 = 1 ∧ t' 0 = 0) := by
      revert hne
      generalize t 0 = a
      generalize t' 0 = b
      fin_cases a <;> fin_cases b <;> simp
    rcases hsplit with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hy'
      apply mul_right_cancel₀ hP
      simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one] at hy'
      linear_combination hy'
    · rw [ha, hb] at hy'
      apply mul_right_cancel₀ hP
      simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one] at hy'
      linear_combination -hy'
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3'

lemma classes_bij :
    Function.Bijective (fun t : Fin 4 → Fin 2 => (⟨_, repU_mem t⟩ : G)) := by
  have hinj : Function.Injective (fun t : Fin 4 → Fin 2 => (⟨_, repU_mem t⟩ : G)) :=
    fun t t' h => repU_inj t t' (congrArg Subtype.val h)
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [card19]; norm_num)
  refine hinj.bijective_of_nat_card_le ?_
  rw [card19]
  simp [Nat.card_eq_fintype_card]

lemma sq_class (y : Kˣ) : (((y ^ 2 : Kˣ)) : Q) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩

lemma conj3 (x : Kˣ) :
    ((x : Q) ∈ selmerGroup (K := K) (S := S19) (n := 2)) ↔
      ∃ t : Fin 4 → Fin 2, ∃ y : K, (x : K) = rep t * y ^ 2 := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := classes_bij.2 ⟨_, hx⟩
    have h := congrArg Subtype.val ht
    obtain ⟨y, hy⟩ := QuotientGroup.eq.mp h
    change y ^ 2 = (repU t)⁻¹ * x at hy
    refine ⟨t, (y : K), ?_⟩
    have hx' : x = repU t * y ^ 2 := by
      rw [hy, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hx', Units.val_mul, Units.val_pow_eq_pow_val, repU_val]
  · rintro ⟨t, y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hx : x = repU t * (Units.mk0 y hy0) ^ 2 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val, repU_val, Units.val_mk0, hy]
    rw [hx, QuotientGroup.mk_mul, sq_class, mul_one]
    exact repU_mem t

lemma conj4 (t t' : Fin 4 → Fin 2) (h : ∃ y : K, rep t = rep t' * y ^ 2) : t = t' := by
  obtain ⟨y, hy⟩ := h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [← repU_val] at hy
    simp at hy
  apply repU_inj
  have hx : repU t = repU t' * (Units.mk0 y hy0) ^ 2 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val, repU_val, repU_val, Units.val_mk0, hy]
  rw [hx, QuotientGroup.mk_mul, sq_class, mul_one]

end Mo19

theorem OMA.solution : type_of% @OMA.S_mo_446409_c2.main :=
  ⟨Mo446409.card_qi, Mo19.card19, Mo19.conj3, Mo19.conj4⟩
