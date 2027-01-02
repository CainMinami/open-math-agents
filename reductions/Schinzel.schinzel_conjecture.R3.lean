import FormalConjectures.Wikipedia.Schinzel
import Mathlib

/-
# Registered R3 Reduction of Schinzel's Hypothesis H

Reduces `Schinzel.schinzel_conjecture` to three clean components with zero over-strengthening:
- Unconditional closure in this file of the empty family (`fs = ∅`) and every single linear
  polynomial (`fs.card = 1`, `f.natDegree = 1`) via Dirichlet's Theorem on primes in arithmetic
  progressions (`Nat.forall_exists_prime_gt_and_modEq`), plus affine-substitution injectivity and
  the `Infinite` lifting argument.
- `H1`: Primorial CRT pre-sieving and strict positivity (`f(M * m + N) ≥ 2`, `p ∣ M` iff `p ≤ D`,
  and `p ∤ f(N)` for all primes `p ≤ D = ∑ f ∈ fs, f.natDegree`).
- `H2`: Gauss-lemma affine-substitution irreducibility preservation (`f` Bunyakovsky and
  `∀ p ∣ M, p ∤ f(N)` implies `f(M * X + N)` is Bunyakovsky of the exact same degree).
- `H3`: Canonical positive pre-sieved single-hit Schinzel open core (equivalent to
  `Schinzel.schinzel_conjecture` via the Lagrange root bound over `ZMod p` for `p > D`).
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R3

open Polynomial Finset

private lemma bunyakovsky_ne_zero {f : ℤ[X]} (hf : BunyakovskyCondition f) : f ≠ 0 :=
  hf.2.1.ne_zero

private lemma bunyakovsky_natDegree_pos {f : ℤ[X]} (hf : BunyakovskyCondition f) :
    1 ≤ f.natDegree := by
  have hne : f ≠ 0 := bunyakovsky_ne_zero hf
  have hdeg : (1 : WithBot ℕ) ≤ f.degree := hf.1
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact WithBot.coe_le_coe.mp hdeg

private lemma bunyakovsky_linear_coprime {f : ℤ[X]} (hf : BunyakovskyCondition f)
    (hdeg : f.natDegree = 1) :
    Nat.Coprime (f.coeff 1).natAbs (f.coeff 0).natAbs := by
  have ha_pos : 0 < f.coeff 1 := by
    have hlc : f.leadingCoeff = f.coeff 1 := by
      rw [Polynomial.leadingCoeff, hdeg]
    linarith [hf.2.2]
  have hfeq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hdeg))
  set d := Nat.gcd (f.coeff 1).natAbs (f.coeff 0).natAbs
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega))
  have hd1 : (d : ℤ) ∣ f.coeff 1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hd0 : (d : ℤ) ∣ f.coeff 0 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  rcases hd1 with ⟨a', ha'⟩
  rcases hd0 with ⟨b', hb'⟩
  have hfac : f = C (d : ℤ) * (C a' * X + C b') := by
    rw [hfeq, ha', hb']
    simp [mul_add, mul_assoc, map_mul]
  rcases hf.2.1.isUnit_or_isUnit hfac with hu | hu
  · have hd_unit : IsUnit (d : ℤ) := Polynomial.isUnit_C.mp hu
    have hnat : (d : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hd_unit
    simpa [Int.natAbs_natCast] using hnat
  · exfalso
    have hq0 : (C a' * X + C b').natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    have hfd : f.natDegree = (C a' * X + C b').natDegree := by
      rw [hfac, Polynomial.natDegree_C_mul hd_ne]
    omega

private lemma dirichlet_single_linear {f : ℤ[X]} (hf : BunyakovskyCondition f)
    (hdeg : f.natDegree = 1) :
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime} := by
  have ha_pos : 0 < f.coeff 1 := by
    have hlc : f.leadingCoeff = f.coeff 1 := by
      rw [Polynomial.leadingCoeff, hdeg]
    linarith [hf.2.2]
  have hfeq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hdeg))
  have hcop : Nat.Coprime (f.coeff 1).natAbs (f.coeff 0).natAbs :=
    bunyakovsky_linear_coprime hf hdeg
  set a : ℤ := f.coeff 1
  set b : ℤ := f.coeff 0
  set q : ℕ := a.natAbs
  have hq_eq : (q : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha_pos)
  have hq_ne : q ≠ 0 := by omega
  set r : ℕ := (b % (q : ℤ)).toNat
  have hmod_nn : 0 ≤ b % (q : ℤ) := Int.emod_nonneg b (by omega)
  have hr_eq : (r : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hcop_rq : Nat.Coprime r q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd r q
    have hg_r : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left r q)
    have hg_q : (g : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right r q)
    have hg_b : (g : ℤ) ∣ b := by
      have hdiv : (q : ℤ) * (b / (q : ℤ)) + b % (q : ℤ) = b := Int.mul_ediv_add_emod b (q : ℤ)
      rw [← hdiv, ← hr_eq]
      exact dvd_add (dvd_mul_of_dvd_left hg_q _) hg_r
    have hg_babs : g ∣ b.natAbs := Int.ofNat_dvd_left.mp hg_b
    have hg_aabs : g ∣ a.natAbs := Nat.gcd_dvd_right r q
    have hg_one : g ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hg_aabs hg_babs
    exact Nat.dvd_one.mp hg_one
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro K
  set B : ℕ := q * (K + 1) + b.natAbs
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq B hq_ne hcop_rq
  have hq_dvd_pr : (q : ℤ) ∣ (p : ℤ) - (r : ℤ) := by
    have hzeq : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hp_mod
    exact hzeq.symm.dvd
  have hq_dvd_rb : (q : ℤ) ∣ (r : ℤ) - b := by
    rw [hr_eq]
    have hdiv : (q : ℤ) * (b / (q : ℤ)) + b % (q : ℤ) = b := Int.mul_ediv_add_emod b (q : ℤ)
    refine ⟨-(b / (q : ℤ)), ?_⟩
    linarith
  have hq_dvd_pb : (q : ℤ) ∣ (p : ℤ) - b := by
    have hsum : (p : ℤ) - b = ((p : ℤ) - (r : ℤ)) + ((r : ℤ) - b) := by ring
    rw [hsum]
    exact dvd_add hq_dvd_pr hq_dvd_rb
  rcases hq_dvd_pb with ⟨k, hk⟩
  have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
  have hk_gt : (K : ℤ) < k := by
    have hp_ineq : (q : ℤ) * ((K : ℤ) + 1) + (b.natAbs : ℤ) < (p : ℤ) := by
      exact_mod_cast hp_gt
    have hqk : (q : ℤ) * ((K : ℤ) + 1) < (q : ℤ) * k := by linarith
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    nlinarith
  set n : ℕ := k.toNat
  have hn_eq : (n : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hn_gt : K < n := by omega
  have heval : f.eval (n : ℤ) = (p : ℤ) := by
    rw [hfeq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hn_eq, ← hq_eq]
    linarith
  refine ⟨n, ?_, hn_gt⟩
  change (f.eval (n : ℤ)).natAbs.Prime
  rw [heval, Int.natAbs_natCast]
  exact hp_prime

private lemma affine_poly_natDegree {M N : ℕ} (hM : 1 ≤ M) :
    (C (M : ℤ) * X + C (N : ℤ)).natDegree = 1 := by
  have hM0 : (M : ℤ) ≠ 0 := by omega
  have h1 : (C (M : ℤ) * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hM0, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · rw [Polynomial.natDegree_C, h1]
    exact Nat.zero_lt_one

private lemma affine_comp_injective {M N : ℕ} (hM : 1 ≤ M) :
    Function.Injective (fun f : ℤ[X] => f.comp (C (M : ℤ) * X + C (N : ℤ))) := by
  intro f g hfg
  dsimp only at hfg
  set L : ℤ[X] := C (M : ℤ) * X + C (N : ℤ)
  have hLdeg : L.natDegree = 1 := affine_poly_natDegree hM
  have hsub : (f - g).comp L = 0 := by
    rw [Polynomial.sub_comp, hfg, sub_self]
  by_contra hne
  have hdiff_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  by_cases hdeg0 : (f - g).natDegree = 0
  · have hC : f - g = C ((f - g).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hC, Polynomial.C_comp] at hsub
    exact hdiff_ne (hC.trans hsub)
  · have hcomp_deg : ((f - g).comp L).natDegree = (f - g).natDegree * L.natDegree :=
      Polynomial.natDegree_comp
    rw [hsub, Polynomial.natDegree_zero, hLdeg, mul_one] at hcomp_deg
    exact hdeg0 hcomp_deg.symm

/-- Primorial CRT pre-sieving and strict positivity: for every Schinzel-admissible family `fs`
of Bunyakovsky polynomials and every threshold `K`, there exist a `D`-smooth modulus `M ≥ 1`
(where `D = ∑ f ∈ fs, f.natDegree`) and a shift `N ≥ K` such that every prime `p ≤ D` divides
`M` and avoids `f(N)`, every prime `p ∣ M` satisfies `p ≤ D`, and `f(M * m + N) ≥ 2` for all
`f ∈ fs` and `m : ℕ`. -/
def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]),
    (∀ f ∈ fs, BunyakovskyCondition f) →
    SchinzelCondition fs →
    ∀ K : ℕ, ∃ M N : ℕ,
      1 ≤ M ∧ K ≤ N ∧
      (∀ p : ℕ, p.Prime → p ≤ ∑ f ∈ fs, f.natDegree →
        p ∣ M ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (N : ℤ)) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ ∑ f ∈ fs, f.natDegree) ∧
      (∀ f ∈ fs, ∀ m : ℕ, 2 ≤ f.eval ((M * m + N : ℕ) : ℤ))

/-- Gauss-lemma affine-substitution irreducibility preservation: if `f ∈ ℤ[X]` satisfies the
Bunyakovsky condition and `M ≥ 1`, `N : ℕ` satisfy `¬ (p : ℤ) ∣ f(N)` for every prime `p ∣ M`,
then `g = f(M * X + N)` still satisfies the Bunyakovsky condition and has `g.natDegree = f.natDegree`. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]) (M N : ℕ),
    BunyakovskyCondition f →
    1 ≤ M →
    (∀ p : ℕ, p.Prime → p ∣ M → ¬ (p : ℤ) ∣ f.eval (N : ℤ)) →
    let g := f.comp (Polynomial.C (M : ℤ) * Polynomial.X + Polynomial.C (N : ℤ))
    BunyakovskyCondition g ∧ g.natDegree = f.natDegree

/-- Open core (canonical positive pre-sieved single-hit Schinzel): every nonempty nonlinear or
multi-polynomial Bunyakovsky family `fs` that is strictly `≥ 2` on `ℕ` and satisfies
`¬ (p : ℤ) ∣ f(0)` for all `f ∈ fs` and all primes `p ≤ ∑ f ∈ fs, f.natDegree` has at least one
`m : ℕ` where `|f(m)|` is prime for all `f ∈ fs`. -/
def H3 : Prop :=
  ∀ fs : Finset ℤ[X],
    fs.Nonempty →
    (2 ≤ fs.card ∨ ∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ f ∈ fs, BunyakovskyCondition f) →
    (∀ f ∈ fs, ∀ m : ℕ, 2 ≤ f.eval (m : ℤ)) →
    (∀ p : ℕ, p.Prime → p ≤ ∑ f ∈ fs, f.natDegree →
      ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval 0) →
    ∃ m : ℕ, ∀ f ∈ fs, (f.eval (m : ℤ)).natAbs.Prime

theorem main : H1 → H2 → H3 → type_of% @Schinzel.schinzel_conjecture := by
  intro h1 h2 h3 fs hfs hfs'
  by_cases hempty : fs = ∅
  · subst hempty
    have huniv : {n : ℕ | ∀ f ∈ (∅ : Finset ℤ[X]), (f.eval (n : ℤ)).natAbs.Prime} = Set.univ := by
      ext n
      simp
    rw [huniv]
    exact Set.infinite_coe_iff.mpr Set.infinite_univ
  · have hne : fs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    by_cases hlin : fs.card = 1 ∧ ∀ f ∈ fs, f.natDegree = 1
    · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hlin.1
      have hf : BunyakovskyCondition f := hfs f (Finset.mem_singleton_self f)
      have hdeg : f.natDegree = 1 := hlin.2 f (Finset.mem_singleton_self f)
      have hinf := dirichlet_single_linear hf hdeg
      have heq : {n : ℕ | ∀ g ∈ ({f} : Finset ℤ[X]), (g.eval (n : ℤ)).natAbs.Prime} =
          {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime} := by
        ext n
        simp
      rw [heq]
      exact hinf
    · have hcore : 2 ≤ fs.card ∨ ∃ f ∈ fs, 2 ≤ f.natDegree := by
        by_cases hc : fs.card = 1
        · right
          have hnot : ¬ ∀ f ∈ fs, f.natDegree = 1 := fun hall => hlin ⟨hc, hall⟩
          push Not at hnot
          obtain ⟨f, hf, hdegne⟩ := hnot
          have hpos := bunyakovsky_natDegree_pos (hfs f hf)
          exact ⟨f, hf, by omega⟩
        · left
          have hpos : 0 < fs.card := Finset.card_pos.mpr hne
          omega
      apply Set.infinite_coe_iff.mpr
      apply Set.infinite_of_forall_exists_gt
      intro K
      obtain ⟨M, N, hM, hNK, hsmall, hsmooth, hpos⟩ := h1 fs hfs hfs' (K + 1)
      let φ : ℤ[X] → ℤ[X] := fun f => f.comp (C (M : ℤ) * X + C (N : ℤ))
      have hinj : Function.Injective φ := affine_comp_injective hM
      let gs : Finset ℤ[X] := fs.image φ
      have hgs_ne : gs.Nonempty := hne.image φ
      have hgs_card : gs.card = fs.card := Finset.card_image_of_injective fs hinj
      have hpres : ∀ f ∈ fs, BunyakovskyCondition (φ f) ∧ (φ f).natDegree = f.natDegree := by
        intro f hf
        exact h2 f M N (hfs f hf) hM fun p hp hpM =>
          (hsmall p hp (hsmooth p hp hpM)).2 f hf
      have hgs_bun : ∀ g ∈ gs, BunyakovskyCondition g := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        exact (hpres f hf).1
      have hgs_sum : ∑ g ∈ gs, g.natDegree = ∑ f ∈ fs, f.natDegree := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        exact Finset.sum_congr rfl fun f hf => (hpres f hf).2
      have hgs_core : 2 ≤ gs.card ∨ ∃ g ∈ gs, 2 ≤ g.natDegree := by
        rcases hcore with hc | ⟨f, hf, hfd⟩
        · left; omega
        · right
          refine ⟨φ f, Finset.mem_image_of_mem φ hf, ?_⟩
          rw [(hpres f hf).2]
          exact hfd
      have hgs_pos : ∀ g ∈ gs, ∀ m : ℕ, 2 ≤ g.eval (m : ℤ) := by
        intro g hg m
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        have hev : (φ f).eval (m : ℤ) = f.eval ((M * m + N : ℕ) : ℤ) := by
          simp only [φ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul]
        rw [hev]
        exact hpos f hf m
      have hgs_zero : ∀ p : ℕ, p.Prime → p ≤ ∑ g ∈ gs, g.natDegree →
          ∀ g ∈ gs, ¬ (p : ℤ) ∣ g.eval 0 := by
        intro p hp hpD g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rw [hgs_sum] at hpD
        have hev0 : (φ f).eval 0 = f.eval (N : ℤ) := by
          simp only [φ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_add]
        rw [hev0]
        exact (hsmall p hp hpD).2 f hf
      obtain ⟨m, hm⟩ := h3 gs hgs_ne hgs_core hgs_bun hgs_pos hgs_zero
      refine ⟨M * m + N, ?_, by omega⟩
      intro f hf
      have hgm := hm (φ f) (Finset.mem_image_of_mem φ hf)
      have hev : (φ f).eval (m : ℤ) = f.eval ((M * m + N : ℕ) : ℤ) := by
        simp only [φ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul]
      simpa [hev] using hgm

end OMA.R_Schinzel_schinzel_conjecture_R3
