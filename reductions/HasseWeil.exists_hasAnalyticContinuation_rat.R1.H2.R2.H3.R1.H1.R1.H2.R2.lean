import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2.R2 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2
-- Credit: @kumagi

/-!
# Integral characters from finite Hecke tests with unbounded moduli

The moduli can all be powers of the same prime. They need not be compatible,
and neither the forms nor the finite integral decompositions need stabilize.
A word in operators sees only finitely many coefficients at each fixed index.
Its integer label is therefore unique by testing at the first coefficient.
This constructs one characteristic-zero character before any reduction mod ℓ.

The target is the non-semistable step of @drdedge. The arithmetic motivation
for the second input is the modularity theorem of Breuil, Conrad, Diamond and
Taylor (2001). Neither modularity nor the integral spanning input is assumed
to be available in Mathlib.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R2

open UpperHalfPlane Filter
open scoped Classical

/-- Integral q-expansion profiles span at each fixed level. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ r : ℕ, ∃ c : Fin r → ℂ, ∃ x : Fin r → ℕ → ℤ,
      (∀ i, ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n, (qExpansion 1 g).coeff n = (x i n : ℂ)) ∧
      ∀ n, (qExpansion 1 f).coeff n = ∑ i, c i * (x i n : ℂ)

/-- Only the tested defects need be integral. One may use arbitrary large
composite moduli and different normalized forms in different boxes. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (qExpansion 1 f).coeff n
        a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → p ≤ k →
          ∀ n : ℕ, 0 < n → n.Coprime N → n ≤ k → ∃ w : ℤ,
            a (p*n) + (if p ∣ n then (p : ℂ) * a (n/p) else 0) =
              (E.LFunction p : ℂ) * a n + (m : ℂ) * w

/-- An integer divisible by unbounded moduli is zero. -/
lemma separate {m : ℕ → ℕ} (hm : ∀ k, k < m k) (z : ℤ)
    (h : ∀ᶠ k in atTop, ∃ w : ℤ, (z : ℂ) = (m k : ℂ) * w) : z = 0 := by
  obtain ⟨k, ⟨w, hw⟩, hbig⟩ := (h.and (eventually_ge_atTop z.natAbs)).exists
  have hd : (m k : ℤ) ∣ z := ⟨w, by exact_mod_cast hw⟩
  by_contra hz
  have := Int.natAbs_le_of_dvd_ne_zero hd hz
  rw [Int.natAbs_natCast] at this
  exact (hm k).not_ge (this.trans hbig)

/-- Package left multiplication on labelled tests into a ring homomorphism.
No commutativity of the ambient endomorphism ring is required. -/
theorem assemble {A ι : Type} [Ring A] [Algebra ℤ A] (g : ι → A) (e : ι → ℤ)
    (test : A → ℤ → Prop) (unit : test 1 1)
    (uniq : ∀ a z t, test a z → test a t → z = t)
    (plus : ∀ a b z t, test a z → test b t → test (a + b) (z + t))
    (scal : ∀ r : ℤ, ∀ b t, test b t → test (algebraMap ℤ A r * b) (r * t))
    (gen : ∀ i b t, test b t → test (g i * b) (e i * t)) :
    ∃ χ : Algebra.adjoin ℤ (Set.range g) →+* ℤ,
      (∀ a, test a.val (χ a)) ∧
      ∀ i, χ ⟨g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = e i := by
  let R := Algebra.adjoin ℤ (Set.range g)
  let acts := fun a z => ∀ b t, test b t → test (a * b) (z * t)
  have labels (a : R) : ∃ z, acts a.val z := by
    refine Algebra.adjoin_induction (p := fun u _ => ∃ z, acts u z) ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, gen i⟩
    · exact fun r => ⟨_, scal r⟩
    · rintro a b _ _ ⟨z, hz⟩ ⟨t, ht⟩
      refine ⟨z+t, fun u v hv => ?_⟩
      rw [add_mul, add_mul]
      exact plus _ _ _ _ (hz u v hv) (ht u v hv)
    · rintro a b _ _ ⟨z, hz⟩ ⟨t, ht⟩
      refine ⟨z*t, fun u v hv => ?_⟩
      rw [mul_assoc, mul_assoc]
      exact hz _ _ (ht u v hv)
  choose c hc using labels
  have val (a : R) : test a.val (c a) := by simpa using hc a 1 1 unit
  let χ : R →+* ℤ := {
    toFun := c
    map_zero' := uniq _ _ _ (val 0) (by simpa using scal 0 1 1 unit)
    map_one' := uniq _ _ _ (val 1) unit
    map_add' := fun a b => uniq _ _ _ (val (a+b)) (plus _ _ _ _ (val a) (val b))
    map_mul' := fun a b => uniq _ _ _ (val (a*b)) (hc a _ _ (val b)) }
  refine ⟨χ, val, fun i => ?_⟩
  exact uniq _ _ _ (val _) (by simpa using gen i 1 1 unit)

set_option maxHeartbeats 900000 in
/-- Transfer finite coefficient congruences to an exact character. The
observation v records the effect of an operator on a varying form. -/
theorem transfer {A : Type} [Ring A] [Algebra ℤ A] (N bound : ℕ)
    (T : ℕ → A) (e : ℕ → ℤ) (v : A → ℕ → ℕ → ℂ) (m : ℕ → ℕ)
    (hm : ∀ k, k < m k) (hone : ∀ k, v 1 k 1 = 1)
    (ha : ∀ a b k n, v (a+b) k n = v a k n + v b k n)
    (hs : ∀ (r : ℤ) b k n, v (algebraMap ℤ A r * b) k n = (r : ℂ) * v b k n)
    (ht : ∀ p b k n, v (T p * b) k n = v b k (p*n) +
      if p ∣ n then (p : ℂ) * v b k (n/p) else 0)
    (he : ∀ k p, p.Prime → ¬ p ∣ N → p ≤ k → ∀ n : ℕ, 0 < n → n.Coprime N → n ≤ k →
      ∃ w : ℤ, v 1 k (p*n) + (if p ∣ n then (p : ℂ) * v 1 k (n/p) else 0) =
        (e p : ℂ) * v 1 k n + (m k : ℂ) * w) :
    let P := {p : ℕ // p.Prime ∧ ¬ p ∣ N ∧ p ≤ bound}
    let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
    ∃ χ : R →+* ℤ, (∀ a : R, (∀ k, v a.val k 1 = 0) → χ a = 0) ∧
      ∀ p : P, χ ⟨T p, Algebra.subset_adjoin ⟨p, rfl⟩⟩ = e p := by
  intro P R
  let test := fun (a : A) (z : ℤ) => ∀ n : ℕ, 0 < n → n.Coprime N →
    ∀ᶠ k in atTop, ∃ w : ℤ, v a k n = (z : ℂ) * v 1 k n + (m k : ℂ) * w
  have unit : test 1 1 := by
    intro n _ _
    exact Eventually.of_forall fun k => ⟨0, by simp⟩
  have uniq (a : A) (z t : ℤ) (hz : test a z) (ht' : test a t) : z = t := by
    apply sub_eq_zero.mp
    apply separate hm
    filter_upwards [hz 1 one_pos (Nat.coprime_one_left _),
      ht' 1 one_pos (Nat.coprime_one_left _)] with k hk hk'
    obtain ⟨w, hw⟩ := hk
    obtain ⟨u, hu⟩ := hk'
    rw [hone, mul_one] at hw hu
    refine ⟨u-w, ?_⟩
    push_cast
    linear_combination hu - hw
  have plus (a b : A) (z t : ℤ) (hz : test a z) (ht' : test b t) :
      test (a+b) (z+t) := by
    intro n hn hc
    filter_upwards [hz n hn hc, ht' n hn hc] with k hk hk'
    obtain ⟨w, hw⟩ := hk
    obtain ⟨u, hu⟩ := hk'
    refine ⟨w+u, ?_⟩
    rw [ha, hw, hu]
    push_cast
    ring
  have scal (r : ℤ) (b : A) (t : ℤ) (h : test b t) :
      test (algebraMap ℤ A r * b) (r*t) := by
    intro n hn hc
    filter_upwards [h n hn hc] with k hk
    obtain ⟨w, hw⟩ := hk
    refine ⟨r*w, ?_⟩
    rw [hs, hw]
    push_cast
    ring
  have gen (i : P) (b : A) (t : ℤ) (h : test b t) :
      test (T i * b) (e i * t) := by
    obtain ⟨p, hp, hN, _⟩ := i
    intro n hn hc
    have hd : ∀ᶠ k in atTop, ∃ u : ℤ,
        (if p ∣ n then (p : ℂ) * v b k (n/p) else 0) =
        (t : ℂ) * (if p ∣ n then (p : ℂ) * v 1 k (n/p) else 0) + (m k : ℂ) * u := by
      by_cases hpn : p ∣ n
      · filter_upwards [h (n/p) (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)
          (hc.coprime_div_left hpn)] with k hk
        obtain ⟨w, hw⟩ := hk
        refine ⟨(p : ℤ)*w, ?_⟩
        rw [if_pos hpn, if_pos hpn, hw]
        push_cast
        ring
      · exact Eventually.of_forall fun k => ⟨0, by simp [hpn]⟩
    filter_upwards [eventually_ge_atTop p, eventually_ge_atTop n, hd,
      h (p*n) (Nat.mul_pos hp.pos hn) ((hp.coprime_iff_not_dvd.mpr hN).mul_left hc)]
      with k hpk hnk hk hk'
    obtain ⟨u, hu⟩ := hk
    obtain ⟨w, hw⟩ := hk'
    obtain ⟨s, hrel⟩ := he k p hp hN hpk n hn hc hnk
    refine ⟨w+u+t*s, ?_⟩
    rw [ht, hw, hu]
    push_cast
    linear_combination (t : ℂ) * hrel
  obtain ⟨χ, eval, values⟩ := assemble (fun i : P => T i) (fun i => e i) test
    unit uniq plus scal gen
  refine ⟨χ, fun a hzero => ?_, values⟩
  apply separate hm
  filter_upwards [eval a 1 one_pos (Nat.coprime_one_left _)] with k hk
  obtain ⟨w, hw⟩ := hk
  rw [hzero, hone, mul_one] at hw
  refine ⟨-w, ?_⟩
  push_cast
  linear_combination -hw

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro span boxes A B hab E nonsemi T act
  obtain ⟨N, hN, allboxes⟩ := boxes A B hab nonsemi
  choose m hm f hf using allboxes
  choose r c x hx hq using fun k => span N hN (f k)
  let v := fun (a : Module.End ℤ (ℕ → ℤ)) (k n : ℕ) =>
    ∑ i : Fin (r k), c k i * (a (x k i) n : ℂ)
  have hv (k n : ℕ) : v 1 k n = (qExpansion 1 (f k)).coeff n := (hq k n).symm
  have ha (a b : Module.End ℤ (ℕ → ℤ)) (k n : ℕ) :
      v (a+b) k n = v a k n + v b k n := by
    simp [v, mul_add, Finset.sum_add_distrib]
  have hs (s : ℤ) (b : Module.End ℤ (ℕ → ℤ)) (k n : ℕ) :
      v (algebraMap ℤ _ s * b) k n = (s : ℂ) * v b k n := by
    unfold v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    ring
  have ht (p : ℕ) (b : Module.End ℤ (ℕ → ℤ)) (k n : ℕ) :
      v (T p * b) k n = v b k (p*n) + if p ∣ n then (p : ℂ) * v b k (n/p) else 0 := by
    by_cases hd : p ∣ n
    · simp only [v, Module.End.mul_apply, act, if_pos hd, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [v, act, hd]
  refine ⟨N, hN, fun bound b => ?_⟩
  have h1 (k : ℕ) : v 1 k 1 = 1 := (hv k 1).trans (hf k).1
  obtain ⟨χ, vanish, eigen⟩ := transfer N bound T (fun p => E.LFunction p)
    v m hm h1 ha hs ht (by
      intro k p hp hpn hpk n hn hc hnk
      simp only [hv]
      exact (hf k).2 p hp hpn hpk n hn hc hnk)
  obtain ⟨ℓ, hℓ, prime⟩ := Nat.exists_infinite_primes (b+1)
  refine ⟨ℓ, hℓ, prime, (Int.castRingHom (ZMod ℓ)).comp χ, ?_, ?_⟩
  · intro a hz
    have zero := vanish a (by
      intro k
      exact Finset.sum_eq_zero fun i _ => by
        rw [hz _ (hx k i) 1 one_pos (Nat.coprime_one_left _), Int.cast_zero, mul_zero])
    rw [RingHom.comp_apply, zero, map_zero]
  · intro p
    rw [RingHom.comp_apply, eigen]
    rfl

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R2
