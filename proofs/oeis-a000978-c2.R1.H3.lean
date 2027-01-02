import OMAReductions.R_oeis_a000978_c2_R1
import Mathlib

/-!
Step `oeis-a000978-c2.R1.H3`: an inert prime factor `q | W p` can never satisfy the local
Vrba-Reix congruence `S q (p-1) = S q 0`. (Without the congruence an inert prime factor is
possible: `W 29 = 59 * 3033169`, and 59 is inert in `Q(sqrt(-7))`.)

Work in `A = F_q[X]/(X^2 - (3/2) X + 1)`, a field when `-7` is not a square mod `q`, with
`alpha` the image of `X`.  Since `q | W p`, `alpha^(q+1) = 1` (Frobenius swaps the two roots
`alpha`, `alpha^{-1}`), and `S q i = alpha^(2^i) + alpha^(-2^i)`.  The local congruence gives
`alpha^N = alpha^{±1}` for `N = 2^(p-1)`, so the order `m` of `alpha` divides the odd number
`N ∓ 1` and is odd.  Then `gamma = alpha^((m+1)/2)` has `gamma^2 = alpha` and
`gamma^(q+1) = 1`, so `x = gamma + gamma^{-1}` is fixed by Frobenius, i.e. `x` lies in the
prime subfield `F_q`, and `x^2 = alpha + alpha^{-1} + 2 = 7/2`.  Hence `14 = (2x)^2` is a
square mod `q`, so `(7/q) = (2/q)`.  Writing `q - 1 = 2 p k`, `2^p ≡ -1 (mod q)` gives
`(2/q) = 2^((q-1)/2) = (-1)^k = (-1/q)`, so `(-7/q) = (-1/q)(7/q) = 1`, which contradicts
inertness.  Nothing meets all the hypotheses of H3.
-/

namespace Aux

open OMA.S_oeis_a000978_c2 OMA.R_oeis_a000978_c2_R1
open Polynomial

private lemma two_ne_zero_zmod {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have := (Fact.out (p := q.Prime)).two_le
  omega

private lemma core {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime)
    (hqW : q ∣ W p) (hS : S q (p - 1) = S q 0) : IsSquare (-7 : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq5, hq7, hord⟩ := orderOf_two_mod_prime_dvd_W hp hp3 hq hqW
  have h2p : 2 * p ∣ q - 1 := two_mul_prime_dvd_pred hp hp3 hq hqW
  have hq2 : q ≠ 2 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq2
  -- 2 ^ p = -1 in ZMod q
  have hpow_neg : (2 : ZMod q) ^ p = -1 := by
    have hq_dvd : q ∣ 2 ^ p + 1 :=
      dvd_trans hqW ⟨3, by rw [mul_comm, three_mul_W hp hp3]⟩
    have h0 : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq_dvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  by_cases hsquare : IsSquare (-7 : ZMod q)
  · exact hsquare
  exfalso
  let t : ZMod q := 3 * (2 : ZMod q)⁻¹
  let f : (ZMod q)[X] := X ^ 2 - C t * X + 1
  have h4t : (4 : ZMod q) * t ^ 2 = 9 := by
    have h2 : (2 : ZMod q) * 2⁻¹ = 1 := mul_inv_cancel₀ h2ne
    dsimp only [t]
    linear_combination 9 * ((2 : ZMod q) * 2⁻¹ + 1) * h2
  -- a root of f in ZMod q makes -7 a square
  have root_gives : ∀ x : ZMod q, x ^ 2 - t * x + 1 = 0 → IsSquare (-7 : ZMod q) := by
    intro x hx
    refine ⟨2 * (2 * x - t), ?_⟩
    have hexp : 2 * (2 * x - t) * (2 * (2 * x - t))
        = 16 * (x ^ 2 - t * x + 1) + (4 * t ^ 2 - 9) - 7 := by ring
    rw [hexp, hx, h4t]
    norm_num
  have hnat : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hfne : f ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hnat; exact absurd hnat (by decide)
  have hirr : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc]; rw [hnat]; decide
    · intro x hx
      rw [IsRoot] at hx
      have hxe : f.eval x = x ^ 2 - t * x + 1 := by
        simp only [f, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      rw [hxe] at hx
      exact hsquare (root_gives x hx)
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  have hinj : Function.Injective (algebraMap (ZMod q) (AdjoinRoot f)) := by
    rw [AdjoinRoot.algebraMap_eq]
    refine AdjoinRoot.of.injective_of_degree_ne_zero ?_
    have hdeg : f.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hfne, hnat]; norm_num
    rw [hdeg]; norm_num
  haveI hchar : CharP (AdjoinRoot f) q := charP_of_injective_algebraMap hinj q
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hα : α ^ 2 - (algebraMap (ZMod q) (AdjoinRoot f)) t * α + 1 = 0 := by
    have h1 : aeval α f = 0 := by
      rw [show α = AdjoinRoot.root f from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [f] using h1
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    norm_num at hα
  have hinv1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_ne
  have hTA : (algebraMap (ZMod q) (AdjoinRoot f)) t = α + α⁻¹ := by
    have h2 : α * (α + α⁻¹ - (algebraMap (ZMod q) (AdjoinRoot f)) t) = 0 := by
      linear_combination hα + hinv1
    have h3 := (mul_eq_zero.1 h2).resolve_left hα_ne
    linear_combination -h3
  -- Frobenius: alpha^q is a root of f
  have hTq : ((algebraMap (ZMod q) (AdjoinRoot f)) t) ^ q = (algebraMap (ZMod q) (AdjoinRoot f)) t := by
    rw [← map_pow, ZMod.pow_card]
  have hα2 : α ^ 2 = (algebraMap (ZMod q) (AdjoinRoot f)) t * α - 1 := by
    linear_combination hα
  have hαq_root : (α ^ q) ^ 2 - (algebraMap (ZMod q) (AdjoinRoot f)) t * α ^ q + 1 = 0 := by
    have hsq : (α ^ q) ^ 2 = ((algebraMap (ZMod q) (AdjoinRoot f)) t) * α ^ q - 1 := by
      calc (α ^ q) ^ 2 = (α ^ 2) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = ((algebraMap (ZMod q) (AdjoinRoot f)) t * α - 1) ^ q := by rw [hα2]
        _ = ((algebraMap (ZMod q) (AdjoinRoot f)) t * α) ^ q - 1 ^ q :=
              sub_pow_char ((algebraMap (ZMod q) (AdjoinRoot f)) t * α) 1
        _ = ((algebraMap (ZMod q) (AdjoinRoot f)) t) ^ q * α ^ q - 1 := by
              rw [mul_pow, one_pow]
        _ = ((algebraMap (ZMod q) (AdjoinRoot f)) t) * α ^ q - 1 := by rw [hTq]
    linear_combination hsq
  have hαq_cases : α ^ q = α ∨ α ^ q = α⁻¹ := by
    have hfac : (α ^ q - α) * (α ^ q - α⁻¹) = 0 := by
      have hsum0 : α + α⁻¹ - (algebraMap (ZMod q) (AdjoinRoot f)) t = 0 := by
        linear_combination -hTA
      linear_combination hαq_root + hinv1 - (α ^ q) * hsum0
    rcases mul_eq_zero.1 hfac with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  -- alpha is not in the prime subfield
  have hcast : (ZMod.castHom (m := q) dvd_rfl (AdjoinRoot f)) =
      algebraMap (ZMod q) (AdjoinRoot f) := by
    ext b
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective b
    simp
  have hmem_bot : ∀ y : AdjoinRoot f, y ∈ (⊥ : Subfield (AdjoinRoot f)) →
      ∃ a : ZMod q, (algebraMap (ZMod q) (AdjoinRoot f)) a = y := by
    intro y hy
    have hbot : (⊥ : Subfield (AdjoinRoot f)) =
        (ZMod.castHom (m := q) dvd_rfl (AdjoinRoot f)).fieldRange :=
      (ZMod.fieldRange_castHom_eq_bot q).symm
    rw [hbot] at hy
    rw [RingHom.mem_fieldRange] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨a, by rw [← hcast]; exact ha⟩
  have hα_not_bot : α ∉ (⊥ : Subfield (AdjoinRoot f)) := by
    intro hmem
    obtain ⟨a, ha⟩ := hmem_bot α hmem
    have hfa : a ^ 2 - t * a + 1 = 0 := by
      have hthis := hα
      rw [← ha] at hthis
      have hmap : (algebraMap (ZMod q) (AdjoinRoot f)) (a ^ 2 - t * a + 1) = 0 := by
        rw [map_add, map_sub, map_mul, map_pow, map_one]
        exact hthis
      exact hinj (by rw [hmap, map_zero])
    exact hsquare (root_gives a hfa)
  have hαq_inv : α ^ q = α⁻¹ := by
    rcases hαq_cases with h | h
    · exact absurd ((Subfield.mem_bot_iff_pow_eq_self (AdjoinRoot f) q).2 h) hα_not_bot
    · exact h
  have hαq1 : α ^ (q + 1) = 1 := by
    rw [pow_succ, hαq_inv, inv_mul_cancel₀ hα_ne]
  -- closed form of S in A
  have hSform : ∀ i : ℕ, (algebraMap (ZMod q) (AdjoinRoot f)) (S q i)
      = α ^ (2 ^ i) + (α ^ (2 ^ i))⁻¹ := by
    intro i
    induction i with
    | zero =>
      have h0 : S q 0 = t := rfl
      rw [h0]
      simpa using hTA
    | succ i ih =>
      change (algebraMap (ZMod q) (AdjoinRoot f)) (S q i ^ 2 - 2)
        = α ^ (2 ^ (i + 1)) + (α ^ (2 ^ (i + 1)))⁻¹
      rw [map_sub, map_pow, map_ofNat, ih]
      have hy : α ^ (2 ^ i) * (α ^ (2 ^ i))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hα_ne)
      have hsq : α ^ (2 ^ (i + 1)) = α ^ (2 ^ i) * α ^ (2 ^ i) := by
        rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i from by rw [pow_succ]; ring, pow_add]
      have hinv : (α ^ (2 ^ (i + 1)))⁻¹ = (α ^ (2 ^ i))⁻¹ * (α ^ (2 ^ i))⁻¹ := by
        rw [hsq, mul_inv]
      rw [hinv, hsq]
      linear_combination 2 * hy
  -- the local congruence gives alpha^N = alpha or alpha^(-1)
  have hNcases : α ^ (2 ^ (p - 1)) = α ∨ α ^ (2 ^ (p - 1)) = α⁻¹ := by
    have hS' := congrArg (algebraMap (ZMod q) (AdjoinRoot f)) hS
    rw [hSform (p - 1), hSform 0] at hS'
    simp only [pow_zero, pow_one] at hS'
    have hfac : (α ^ (2 ^ (p - 1)) - α) * (α ^ (2 ^ (p - 1)) - α⁻¹) = 0 := by
      have h := congrArg (fun w => w * α ^ (2 ^ (p - 1))) hS'
      have hinvz : (α ^ (2 ^ (p - 1)))⁻¹ * α ^ (2 ^ (p - 1)) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hα_ne)
      linear_combination h + hinv1 - hinvz
    rcases mul_eq_zero.1 hfac with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  -- order of alpha
  set m := orderOf α with hmdef
  have hαm : α ^ m = 1 := by rw [hmdef]; exact pow_orderOf_eq_one α
  have hmdvd : m ∣ q + 1 := by
    rw [hmdef]; exact orderOf_dvd_of_pow_eq_one hαq1
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd (by omega)
  have hNge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hN_even : Even (2 ^ (p - 1)) := by
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    exact ⟨2 ^ (p - 2), by rw [hp1, pow_succ]; ring⟩
  have hm_odd : Odd m := by
    have hdvd : m ∣ 2 ^ (p - 1) - 1 ∨ m ∣ 2 ^ (p - 1) + 1 := by
      rcases hNcases with h | h
      · left
        rw [hmdef, orderOf_dvd_iff_pow_eq_one]
        have hstep : α ^ (2 ^ (p - 1) - 1) * α = 1 * α := by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hNge, h]
        exact mul_right_cancel₀ hα_ne hstep
      · right
        rw [hmdef, orderOf_dvd_iff_pow_eq_one]
        rw [pow_succ', h, mul_inv_cancel₀ hα_ne]
    rcases hdvd with h | h
    · obtain ⟨s, hs⟩ := hN_even
      exact Odd.of_dvd_nat ⟨s - 1, by omega⟩ h
    · obtain ⟨s, hs⟩ := hN_even
      exact Odd.of_dvd_nat ⟨s, by omega⟩ h
  -- gamma with gamma^2 = alpha and gamma^(q+1) = 1
  set hh : ℕ := (m + 1) / 2 with hhdef
  have hh2 : 2 * hh = m + 1 := by
    obtain ⟨t', ht'⟩ := hm_odd
    have hme : m + 1 = 2 * (t' + 1) := by omega
    have hhval : hh = t' + 1 := by
      rw [hhdef, hme, Nat.mul_div_cancel_left (t' + 1) (by decide : 0 < 2)]
    rw [hhval, hme]
  set γ : AdjoinRoot f := α ^ hh with hγdef
  have hγ2 : γ ^ 2 = α := by
    rw [hγdef]
    calc (α ^ hh) ^ 2 = α ^ (hh * 2) := by rw [← pow_mul]
      _ = α ^ (m + 1) := by rw [show hh * 2 = m + 1 by omega]
      _ = α ^ m * α := by rw [pow_succ]
      _ = α := by rw [hαm, one_mul]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0] at hγ2
    norm_num at hγ2
    exact hα_ne hγ2.symm
  have hγq1 : γ ^ (q + 1) = 1 := by
    obtain ⟨s, hs⟩ := hmdvd
    have h1 : γ ^ (q + 1) = α ^ (hh * (q + 1)) := by
      rw [hγdef, ← pow_mul]
    rw [h1, hs]
    have h2 : hh * (m * s) = m * (hh * s) := by ring
    rw [h2, pow_mul, hαm, one_pow]
  have hγq : γ ^ q = γ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ', hγq1]
  -- x = gamma + gamma^{-1} lies in the prime subfield
  have hxq : (γ + γ⁻¹) ^ q = γ + γ⁻¹ := by
    rw [add_pow_char]
    have hinvq : (γ⁻¹) ^ q = γ := by
      rw [inv_pow, hγq, inv_inv]
    rw [hγq, hinvq]
    exact add_comm _ _
  have hx2 : (γ + γ⁻¹) ^ 2 = (algebraMap (ZMod q) (AdjoinRoot f)) t + 2 := by
    have hgg : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ_ne
    have hinv2 : (γ⁻¹) ^ 2 = α⁻¹ := by
      rw [← hγ2]
      exact inv_pow γ 2
    have hexp : (γ + γ⁻¹) ^ 2 = γ ^ 2 + 2 * (γ * γ⁻¹) + (γ⁻¹) ^ 2 := by ring
    rw [hexp, hγ2, hinv2]
    linear_combination 2 * hgg - hTA
  obtain ⟨a, ha⟩ := hmem_bot (γ + γ⁻¹) ((Subfield.mem_bot_iff_pow_eq_self (AdjoinRoot f) q).2 hxq)
  -- a^2 = 7/2 in ZMod q
  have ht72 : t + 2 = 7 * (2 : ZMod q)⁻¹ := by
    have h2 : (2 : ZMod q) * 2⁻¹ = 1 := mul_inv_cancel₀ h2ne
    dsimp only [t]
    linear_combination -2 * h2
  have ha2 : a ^ 2 = 7 * (2 : ZMod q)⁻¹ := by
    have h1 : (algebraMap (ZMod q) (AdjoinRoot f)) (a ^ 2) =
        (algebraMap (ZMod q) (AdjoinRoot f)) (7 * (2 : ZMod q)⁻¹) := by
      rw [map_pow, ha, hx2, ← ht72, map_add, map_ofNat]
    exact hinj h1
  have h14 : IsSquare (14 : ZMod q) := by
    refine ⟨2 * a, ?_⟩
    have h2 : (2 : ZMod q) * 2⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have h4 : a * a = 7 * 2⁻¹ := by rw [← sq, ha2]
    calc (14 : ZMod q) = 14 * (2 * 2⁻¹) := by rw [h2, mul_one]
      _ = 28 * 2⁻¹ := by ring
      _ = 4 * (7 * 2⁻¹) := by ring
      _ = 4 * (a * a) := by rw [h4]
      _ = 2 * a * (2 * a) := by ring
  -- Legendre symbols
  set k : ℕ := (q - 1) / (2 * p) with hkdef
  have hqk : q - 1 = 2 * p * k := by
    have h := Nat.div_mul_cancel h2p
    rw [hkdef, mul_comm (2 * p)]
    exact h.symm
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hqhalf : q / 2 = (q - 1) / 2 := by
    obtain ⟨t', ht'⟩ := hqodd
    have hq2' : q = 2 * t' + 1 := by omega
    have h1 : (2 * t' + 1) / 2 = t' := by
      rw [Nat.mul_add_div (by decide : 0 < 2) t' 1]
      norm_num
    have h2 : (2 * t' + 1 - 1) / 2 = t' := by
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left t' (by decide : 0 < 2)]
    rw [hq2', h1, h2]
  have hhalf : (q - 1) / 2 = p * k := by
    rw [hqk, show 2 * p * k = 2 * (p * k) by ring]
    exact Nat.mul_div_cancel_left (p * k) (by decide : 0 < 2)
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hcast_neg1 : ((legendreSym q (-1) : ℤ) : ZMod q) = (-1 : ZMod q) ^ k := by
    rw [legendreSym.eq_pow q (-1)]
    push_cast
    rw [hqhalf, hhalf, pow_mul, hpodd.neg_one_pow]
  have hcast_two : ((legendreSym q 2 : ℤ) : ZMod q) = (-1 : ZMod q) ^ k := by
    rw [legendreSym.eq_pow q 2]
    push_cast
    rw [hqhalf, hhalf, pow_mul, hpow_neg]
  have h1ne : ((-1 : ℤ) : ZMod q) ≠ 0 := by
    push_cast
    exact neg_ne_zero.2 one_ne_zero
  have hleg_eq : legendreSym q (-1) = legendreSym q 2 := by
    have key : ((legendreSym q (-1) : ℤ) : ZMod q) = ((legendreSym q 2 : ℤ) : ZMod q) := by
      rw [hcast_neg1, hcast_two]
    have h1 : legendreSym q (-1) = 1 ∨ legendreSym q (-1) = -1 :=
      legendreSym.eq_one_or_neg_one q h1ne
    have h2 : legendreSym q 2 = 1 ∨ legendreSym q 2 = -1 :=
      legendreSym.eq_one_or_neg_one q (by simpa using h2ne)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · exfalso
      rw [h1, h2] at key
      push_cast at key
      exact h2ne (by linear_combination key)
    · exfalso
      rw [h1, h2] at key
      push_cast at key
      exact h2ne (by linear_combination -key)
  have h14ne : ((14 : ℤ) : ZMod q) ≠ 0 := by
    push_cast
    intro h
    have hdvd : q ∣ 14 := (ZMod.natCast_eq_zero_iff 14 q).1 (by simpa using h)
    have hdvd2 : q ∣ 2 * 7 := by simpa using hdvd
    rcases hq.dvd_mul.mp hdvd2 with h | h
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).1 h
      omega
  have hleg14 : legendreSym q 14 = 1 := by
    rw [legendreSym.eq_one_iff q h14ne]
    simpa using h14
  have hleg7 : legendreSym q 7 = legendreSym q 2 := by
    have hmul : legendreSym q 14 = legendreSym q 2 * legendreSym q 7 := by
      rw [show (14 : ℤ) = 2 * 7 by norm_num, legendreSym.mul q 2 7]
    rw [hleg14] at hmul
    have h2 : legendreSym q 2 = 1 ∨ legendreSym q 2 = -1 :=
      legendreSym.eq_one_or_neg_one q (by simpa using h2ne)
    rcases h2 with h2 | h2
    · rw [h2] at hmul ⊢; linarith
    · rw [h2] at hmul ⊢; linarith
  have hlegneg7 : legendreSym q (-7) = 1 := by
    rw [show (-7 : ℤ) = (-1) * 7 by norm_num, legendreSym.mul q (-1) 7, hleg_eq, hleg7]
    simpa [sq] using legendreSym.sq_one q (by simpa using h2ne)
  have hneg7ne : ((-7 : ℤ) : ZMod q) ≠ 0 := by
    push_cast
    intro h
    have h7 : (7 : ZMod q) = 0 := neg_eq_zero.1 h
    have hdvd : q ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q).1 h7
    exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).1 hdvd)
  refine hsquare ?_
  have h := (legendreSym.eq_one_iff q hneg7ne).1 hlegneg7
  have hcast7 : ((-7 : ℤ) : ZMod q) = (-7 : ZMod q) := by push_cast; ring
  rwa [hcast7] at h

end Aux

theorem OMA.solution : OMA.R_oeis_a000978_c2_R1.H3 := by
  intro p hp hp3 _ _ h
  obtain ⟨q, hq, hqW, hnsq, -, hS⟩ := h
  exact absurd (Aux.core hp hp3 hq hqW hS) hnsq
