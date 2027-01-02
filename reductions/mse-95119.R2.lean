import OMAStatements.S_mse_95119

-- Reduction mse-95119.R2 of Are there infinitely many primes of the form $6^{2n}+1$ or only finitely many?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mse_95119_R2

/-
Write p = 6^(2^j) + 1. For prime p, a cubic character χ takes the value 1
on 6 since the order of 6 is a power of two. We compute the Jacobi sum
of χ with itself modulo 6 and sharpen one coordinate using a product
over its kernel. Its norm then gives x² + 243y² equal to p or 7p.

For either multiplier the representation in nonnegative coordinates is
unique when it exists. For j ≥ 2 the coordinates have prescribed residues
modulo 2 and 4. Substituting gives the counts in the two hypotheses.
Each hypothesis allows any even number of representations.

For the classical cubic character arguments see P. Pollack, Not Always
Buried Deep, Chapter 2, Section 7.2, https://www.pollack-math.net/NABDofficial.pdf.
-/

/-- Parity of the coefficient at m in the product of the two series with
exponents r(r+1) and 972s², for nonnegative r and s. -/
def H1 : Prop :=
  {k : ℕ | let m := 6 ^ (2 ^ (k+2)) / 4
           Odd (((Finset.range (m+1) ×ˢ Finset.range (m+1)).filter
             (fun z : ℕ × ℕ => z.1 * (z.1+1) + 972 * z.2 ^ 2 = m)).card)}.Finite

/-- Parity of the coefficient at 7m in the product with exponents
4r(r+1) and 243s(s+1)+60. -/
def H2 : Prop :=
  {k : ℕ | let m := 6 ^ (2 ^ (k+2)) / 4
           Odd (((Finset.range (7*m+1) ×ˢ Finset.range (7*m+1)).filter
             (fun z : ℕ × ℕ => 4 * z.1 * (z.1+1) + 243 * z.2 * (z.2+1) + 60 = 7*m)).card)}.Finite

open Finset

lemma cube {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hc : orderOf χ = 3) {x : ZMod p} (hx : x ≠ 0) :
    χ x ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by decide : 3 ≠ 0), ← hc, pow_orderOf_eq_one,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

lemma mone {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hc : orderOf χ = 3) : χ (-1) = 1 := by
  have h := cube hc (neg_ne_zero.mpr one_ne_zero)
  rw [← map_pow, show (-1 : ZMod p) ^ 3 = -1 by ring] at h
  exact h

lemma square {p : ℕ} {χ : MulChar (ZMod p) ℂ}
    (hc : orderOf χ = 3) : χ ^ 2 = χ⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show 2 + 1 = orderOf χ from hc.symm, pow_orderOf_eq_one]

/-- On nonzero arguments, 1 + χ + χ⁻¹ selects the kernel with weight three. -/
lemma basic {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hc : orderOf χ = 3) :
    jacobiSum χ χ = 2 + 3 * ∑ x ∈ univ.filter (fun x : ZMod p => χ x = 1 ∧ x ≠ 1),
      χ (1 - x) := by
  classical
  have hne : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    contradiction
  have hsum : jacobiSum 1 χ + jacobiSum χ χ + jacobiSum χ⁻¹ χ =
      3 * ∑ x ∈ univ.filter (fun x : ZMod p => χ x = 1 ∧ x ≠ 1), χ (1 - x) := by
    unfold jacobiSum
    rw [← sum_add_distrib, ← sum_add_distrib, sum_filter, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← square hc, MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    by_cases hx1 : x = 1
    · simp [hx1, MulChar.map_zero]
    by_cases h : χ x = 1
    · rw [if_pos ⟨h,hx1⟩, h]
      ring
    rw [if_neg fun hs => h hs.1, mul_zero]
    have he : χ x ^ 2 + χ x + 1 = 0 := by
      apply (mul_eq_zero.mp (show (χ x - 1) * (χ x ^ 2 + χ x + 1) = 0 by
        linear_combination cube hc hx)).resolve_left (sub_ne_zero.mpr h)
    linear_combination χ (1 - x) * he
  rw [jacobiSum_one_nontrivial hne, jacobiSum_comm χ⁻¹ χ,
    jacobiSum_nontrivial_inv hne, mone hc] at hsum
  linear_combination hsum

/-- The nonidentity kernel elements are the nontrivial (t+1)-st roots of unity. -/
lemma kernelProd {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hc : orderOf χ = 3) (t : ℕ) (ht : p - 1 = 3 * (t + 1)) :
    ∏ x ∈ univ.filter (fun x : ZMod p => χ x = 1 ∧ x ≠ 1), (1 - x) = (t : ZMod p) + 1 := by
  classical
  obtain ⟨v, hv⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  let g := (v : ZMod p)
  have hg : IsPrimitiveRoot g (p - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] using hv
  have hp : 0 < p - 1 := by omega
  let : NeZero (p - 1) := ⟨hp.ne'⟩
  have hn : χ g ≠ 1 := by
    intro he
    have htriv : χ = 1 := by
      apply MulChar.ext
      intro a
      obtain ⟨i, _, hi⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one a.ne_zero)
      rw [MulChar.one_apply a.isUnit, ← hi, map_pow, he, one_pow]
    rw [htriv, orderOf_one] at hc
    contradiction
  have hg3 : IsPrimitiveRoot (χ g) 3 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (cube hc v.ne_zero) hn)
  let z := g ^ 3
  have hz : IsPrimitiveRoot z (t + 1) := hg.pow hp ht
  rw [← hz.prod_one_sub_pow_eq_order]
  symm
  refine prod_bij (fun i _ => z ^ (i + 1)) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    have hi' := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · unfold z
      rw [map_pow, map_pow, hg3.pow_eq_one, one_pow]
    · intro h
      have := hz.pow_inj (show i + 1 < t + 1 by omega) (Nat.succ_pos t)
        (h.trans (pow_zero z).symm)
      omega
  · intro i hi j hj he
    simp only [mem_range] at hi hj
    have := hz.pow_inj (show i + 1 < t + 1 by omega) (show j + 1 < t + 1 by omega) he
    omega
  · intro x hx
    obtain ⟨-, hx, hne⟩ := mem_filter.mp hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, MulChar.map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨i, hi, he⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
    rw [← he, map_pow] at hx
    obtain ⟨j, rfl⟩ := hg3.dvd_of_pow_eq_one i hx
    rw [pow_mul] at he
    have hj : j ≠ 0 := by
      intro h
      rw [h, pow_zero] at he
      exact hne he.symm
    exact ⟨j - 1, mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]; exact he⟩

/-- Pair inverse elements away from ±1. Each pair contributes the same character value twice. -/
lemma pairs {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    {w : ℂ} (hw : IsPrimitiveRoot w 3) (hc : orderOf χ = 3)
    (s : Finset (ZMod p)) (hs : ∀ x ∈ s, χ x = 1 ∧ x ≠ 1 ∧ x ≠ -1)
    (hcl : ∀ x ∈ s, x⁻¹ ∈ s) :
    ∃ a b c : ℕ,
      (∑ x ∈ s, χ (1 - x)) = 2 * (a + b * w + c * w ^ 2) ∧
      (∑ x ∈ s, χ (1 - x) ^ 2) = 2 * (a + b * w ^ 2 + c * w) ∧
      (∏ x ∈ s, χ (1 - x)) = w ^ (2 * b + 4 * c) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, 0, 0, by simp⟩
    obtain ⟨hxχ, hx1, hxm⟩ := hs x hx
    have hx0 : x ≠ 0 := by
      intro hz
      rw [hz, MulChar.map_zero] at hxχ
      exact zero_ne_one hxχ
    have hi : x⁻¹ ≠ x := by
      intro h
      have hsq : x ^ 2 = 1 := by simpa only [h, sq] using inv_mul_cancel₀ hx0
      exact (sq_eq_one_iff.mp hsq).elim hx1 hxm
    have hy := mem_erase.mpr ⟨hi, hcl x hx⟩
    let t := (s.erase x).erase x⁻¹
    have hsub : t ⊂ s := (erase_ssubset hy).trans (erase_ssubset hx)
    have ht : ∀ z ∈ t, z⁻¹ ∈ t := by
      intro z hz
      simp only [t, mem_erase] at hz ⊢
      exact ⟨fun h => hz.2.1 (inv_injective h), fun h => hz.1 (by rw [← h, inv_inv]),
        hcl z hz.2.2⟩
    obtain ⟨a,b,c,h1,h2,h3⟩ := ih t hsub (fun z hz => hs z (hsub.1 hz)) ht
    have he : χ (1 - x⁻¹) = χ (1 - x) := by
      rw [← mul_one (χ (1 - x⁻¹)), ← hxχ, ← map_mul, sub_mul, inv_mul_cancel₀ hx0, one_mul,
        show x - 1 = -1 * (1 - x) by ring, map_mul, mone hc, one_mul]
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ (fun z => χ (1-z)) hy,
      ← add_sum_erase s (fun z => χ (1-z) ^ 2) hx,
      ← add_sum_erase _ (fun z => χ (1-z) ^ 2) hy,
      ← mul_prod_erase _ _ hx, ← mul_prod_erase _ _ hy, h1, h2, h3, he]
    obtain ⟨i, hi', hv⟩ := hw.eq_pow_of_pow_eq_one (cube hc (sub_ne_zero.mpr hx1.symm))
    rw [← hv]
    have hw4 : (w ^ 2) ^ 2 = w := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hw.pow_eq_one, one_mul]
    interval_cases i
    · exact ⟨a+1, b, c, by simp; constructor <;> ring⟩
    · refine ⟨a, b+1, c, ?_, ?_, ?_⟩
      · push_cast; ring
      · push_cast; ring
      · rw [show 2 * (b+1) + 4*c = 2 + (2*b+4*c) by omega, pow_add]; ring
    · refine ⟨a, b, c+1, ?_, ?_, ?_⟩
      · push_cast; ring
      · rw [hw4]; push_cast; ring
      · rw [show 2*b + 4*(c+1) = 4 + (2*b+4*c) by omega, pow_add]; ring

/-- The kernel product is χ(2) when χ(6) = 1. Removing the fixed point −1
leaves product one. Thus the two nonreal pair counts agree modulo three. -/
lemma evalJac {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    {w : ℂ} (hw : IsPrimitiveRoot w 3) (hc : orderOf χ = 3)
    (h6 : χ 6 = 1) (t : ℕ) (ht : p - 1 = 3 * (t + 1)) :
    ∃ A B : ℤ, jacobiSum χ χ = 2 + 3 * χ 2 + 6 * A + 18 * B * w ∧
      jacobiSum χ⁻¹ χ⁻¹ = 2 + 3 * χ 2 ^ 2 + 6 * A + 18 * B * w ^ 2 := by
  classical
  let s := univ.filter (fun x : ZMod p => χ x = 1 ∧ x ≠ 1)
  have h23 : χ 2 * χ 3 = 1 := by rw [← map_mul, show (2 : ZMod p) * 3 = 6 by norm_num, h6]
  have h2n : χ 2 ≠ 0 := left_ne_zero_of_mul_eq_one h23
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, MulChar.map_zero] at h2n
    exact h2n rfl
  have hm : (-1 : ZMod p) ∈ s :=
    mem_filter.mpr ⟨mem_univ _, mone hc, fun he => h2 (by linear_combination -he)⟩
  have hall : ∀ x ∈ s.erase (-1), χ x = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
    intro x hx
    simp only [s, mem_erase, mem_filter, mem_univ, true_and] at hx
    exact ⟨hx.2.1, hx.2.2, hx.1⟩
  have hinv : ∀ x ∈ s.erase (-1), x⁻¹ ∈ s.erase (-1) := by
    intro x hx
    obtain ⟨hxχ, hx1, hxm⟩ := hall x hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, MulChar.map_zero] at hxχ
      exact zero_ne_one hxχ
    refine mem_erase.mpr ⟨fun h => hxm (by simpa using congrArg Inv.inv h),
      mem_filter.mpr ⟨mem_univ _, ?_, by simpa using hx1⟩⟩
    rw [← mul_one (χ x⁻¹), ← hxχ, ← map_mul, inv_mul_cancel₀ hx0, map_one, hxχ]
  obtain ⟨a,b,c,hs,hi,hp⟩ := pairs hw hc _ hall hinv
  have hprod : (∏ x ∈ s, χ (1 - x)) = χ 2 := by
    rw [← map_prod, kernelProd hc t ht]
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h23)
    have hfield : ((t : ZMod p) + 1) * 3 = -1 := by
      have he : p = 3 * (t + 1) + 1 := by omega
      have hj : ((3 * (t + 1) + 1 : ℕ) : ZMod p) = 0 := by rw [← he, ZMod.natCast_self]
      push_cast at hj
      linear_combination hj
    rw [← map_mul, hfield, mone hc, h23]
  rw [← mul_prod_erase _ _ hm, hp, show (1 : ZMod p) - -1 = 2 by ring] at hprod
  have hd := hw.dvd_of_pow_eq_one (2*b+4*c)
    (mul_left_cancel₀ h2n (hprod.trans (mul_one (χ 2)).symm))
  have hd' : (3 : ℤ) ∣ (b : ℤ) - c := by omega
  obtain ⟨B, hB⟩ := hd'
  have hBc : (b : ℂ) - c = 3 * B := by exact_mod_cast hB
  have hpoly : w ^ 2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by
      linear_combination hw.pow_eq_one)).resolve_left (sub_ne_zero.mpr (hw.ne_one (by decide)))
  have heq : univ.filter (fun x : ZMod p => χ⁻¹ x = 1 ∧ x ≠ 1) = s := by
    ext x
    simp only [s, mem_filter, mem_univ, true_and, ← square hc, MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
    suffices χ x ^ 2 = 1 ↔ χ x = 1 by rw [this]
    constructor
    · intro h
      by_cases hx : x = 0
      · simp [hx, MulChar.map_zero] at h
      have hf := cube hc hx
      rwa [pow_succ, h, one_mul] at hf
    · intro h; rw [h, one_pow]
  refine ⟨(a : ℤ) - c, B, ?_, ?_⟩
  · rw [basic hc, ← add_sum_erase _ _ hm, hs, show (1 : ZMod p) - -1 = 2 by ring]
    push_cast
    linear_combination 6 * c * hpoly + 6 * w * hBc
  · have hci : orderOf χ⁻¹ = 3 := by rw [orderOf_inv, hc]
    rw [basic hci, heq]
    simp only [← square hc, MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
    rw [← add_sum_erase _ _ hm, hi, show (1 : ZMod p) - -1 = 2 by ring]
    push_cast
    linear_combination 6 * c * hpoly + 6 * w ^ 2 * hBc

lemma multiply {p : ℕ}
    {w : ℂ} (hw : IsPrimitiveRoot w 3) (u v : ℤ)
    (h : ((u : ℂ) + v * w) * (u + v * w ^ 2) = p) :
    u ^ 2 - u * v + v ^ 2 = (p : ℤ) := by
  have hpoly : w ^ 2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by
      linear_combination hw.pow_eq_one)).resolve_left (sub_ne_zero.mpr (hw.ne_one (by decide)))
  have he : (u : ℂ) ^ 2 - u * v + (v : ℂ) ^ 2 = p := by
    linear_combination h - u * v * hpoly - (v : ℂ)^2 * hw.pow_eq_one
  exact_mod_cast he

/-- If χ(2) is nontrivial we use it as the primitive cube root. The two possible
coordinate patterns for the Jacobi sum give the two integer representations. -/
lemma forms {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hp : p.Prime) (t : ℕ) (ht : p - 1 = 3 * (t + 1))
    (hc : orderOf χ = 3) (h6 : χ 6 = 1) :
    (∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = (p : ℤ)) ∨
      (∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = 7 * (p : ℤ)) := by
  have hne : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    contradiction
  have hsq : χ * χ ≠ 1 := by rw [← sq, square hc]; simpa using hne
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.ne_zero.symm
  have hnorm := jacobiSum_mul_jacobiSum_inv hchar hne hne hsq
  rw [ZMod.card] at hnorm
  by_cases htwo : χ 2 = 1
  · left
    have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
    obtain ⟨A,B,h1,h2⟩ := evalJac hw hc h6 t ht
    rw [h1,h2,htwo] at hnorm
    have hm := multiply (p := p) hw (5 + 6*A) (18*B) (by
      push_cast
      linear_combination hnorm)
    exact ⟨5 + 6*A - 9*B, B, by linarith⟩
  · right
    have hn : (2 : ZMod p) ≠ 0 := by
      have hh : 2 < p := by omega
      have h := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hh
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hw : IsPrimitiveRoot (χ 2) 3 :=
      IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (cube hc hn) htwo)
    obtain ⟨A,B,h1,h2⟩ := evalJac hw hc h6 t ht
    rw [h1,h2] at hnorm
    have hm := multiply (p := p) hw (2 + 6*A) (3 + 18*B) (by
      push_cast
      linear_combination hnorm)
    exact ⟨7 * (1 + 6*B) + 3*(A-2*B), A-2*B, by linarith⟩

lemma cube_pow_two {x : ℂ} (hx : x ^ 3 = 1) (j : ℕ) (hj : x ^ (2 ^ j) = 1) :
    x = 1 := by
  induction j generalizing x with
  | zero => simpa using hj
  | succ j ih =>
    have hxx : (x ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    rw [pow_succ', pow_mul] at hj
    have hs := ih hxx hj
    rwa [pow_succ, hs, one_mul] at hx

lemma alternative (j : ℕ) (hp : (6 ^ (2 ^ j) + 1).Prime) :
    (∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = (6 : ℤ) ^ (2 ^ j) + 1) ∨
    (∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = 7 * ((6 : ℤ) ^ (2 ^ j) + 1)) := by
  let q := 6 ^ (2 ^ j) + 1
  let : Fact q.Prime := ⟨hp⟩
  have hq : q - 1 = 6 ^ (2 ^ j) := Nat.add_sub_cancel _ _
  have hd : 3 ∣ q - 1 := by rw [hq]; exact dvd_pow (by decide) (by positivity)
  obtain ⟨χ, hc⟩ := MulChar.exists_mulChar_orderOf (ZMod q)
    (by rw [ZMod.card]; exact hd) (Complex.isPrimitiveRoot_exp 3 (by decide))
  have hv : (6 : ZMod q) ^ (2 ^ j) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hz := ZMod.natCast_self q
    unfold q at hz ⊢
    push_cast at hz
    exact hz
  have hn : (6 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hv
    exact neg_ne_zero.mpr one_ne_zero hv.symm
  have h6 : χ 6 = 1 := cube_pow_two (cube hc hn) j (by rw [← map_pow, hv, mone hc])
  obtain ⟨t, ht⟩ := hd
  obtain _ | t := t
  · have hpos : 0 < q - 1 := by rw [hq]; positivity
    omega
  · have h := forms hp t ht hc h6
    push_cast at h
    exact h

lemma sameSquare {p : ℕ}
    (hp : p.Prime) {a b : ℕ} (hab : a + b < p)
    (he : (a : ZMod p) ^ 2 = (b : ZMod p) ^ 2) : a = b := by
  let : Fact p.Prime := ⟨hp⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · simpa only [ZMod.val_natCast_of_lt (show a < p by omega),
      ZMod.val_natCast_of_lt (show b < p by omega)] using congrArg ZMod.val h
  · have hz : ((a + b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hab, ZMod.val_zero] at this
    omega

/-- Both cross products together are less than p. Their squares agree modulo p,
so the products coincide over the naturals and the two pairs agree. -/
lemma uniquePair {p : ℕ}
    (hp : p.Prime) {d x y u v : ℕ} (hd : 0 < d) (hd' : d ≤ 7)
    (ha : x ^ 2 + 243 * y ^ 2 = d*p) (hb : u ^ 2 + 243 * v ^ 2 = d*p) :
    x = u ∧ y = v := by
  have hbound : x*v + u*y < p := by
    have h1 : 30*(x*v) ≤ x^2 + 225*v^2 := by nlinarith [two_mul_le_add_sq x (15*v)]
    have h2 : 30*(u*y) ≤ u^2 + 225*y^2 := by nlinarith [two_mul_le_add_sq u (15*y)]
    nlinarith [Nat.mul_le_mul_right p hd', hp.pos]
  have hcross : x*v = u*y := by
    apply sameSquare hp hbound
    have h₁ : (x : ZMod p)^2 + 243 * (y : ZMod p)^2 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
        mul_zero] using congrArg (Nat.cast : ℕ → ZMod p) ha
    have h₂ : (u : ZMod p)^2 + 243 * (v : ZMod p)^2 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
        mul_zero] using congrArg (Nat.cast : ℕ → ZMod p) hb
    push_cast
    linear_combination (v : ZMod p)^2 * h₁ - (y : ZMod p)^2 * h₂
  have hys : y ^ 2 = v ^ 2 := by
    apply mul_left_cancel₀ (show d*p ≠ 0 from Nat.ne_of_gt (Nat.mul_pos hd hp.pos))
    calc
      d*p * y^2 = (u*y)^2 + 243*v^2*y^2 := by rw [← hb]; ring
      _ = d*p * v^2 := by rw [← hcross, ← ha]; ring
  have hxs : x^2 = u^2 := by omega
  constructor <;> nlinarith

lemma modEight (x y : ℕ) :
    ((x ^ 2 + 243 * y ^ 2) % 8 = 1 → x % 2 = 1 ∧ y % 4 = 0) ∧
    ((x ^ 2 + 243 * y ^ 2) % 8 = 7 → x % 4 = 2 ∧ y % 2 = 1) := by
  have h : ∀ i j : Fin 8,
      ((i.val ^ 2 + 243 * j.val ^ 2) % 8 = 1 → i.val % 2 = 1 ∧ j.val % 4 = 0) ∧
      ((i.val ^ 2 + 243 * j.val ^ 2) % 8 = 7 → i.val % 4 = 2 ∧ j.val % 2 = 1) := by
    decide +kernel
  have he := h ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩
  have hx : (x % 8) % 2 = x % 2 := by omega
  have hy : (y % 8) % 2 = y % 2 := by omega
  have hx' : (x % 8) % 4 = x % 4 := by omega
  have hy' : (y % 8) % 4 = y % 4 := by omega
  simp only [hx,hy,hx',hy'] at he
  have hr : (x ^ 2 + 243 * y ^ 2) % 8 = ((x%8) ^ 2 + 243 * (y%8) ^ 2) % 8 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  rw [hr]
  exact he

lemma absPair {d : ℕ} (hr : ∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = (d : ℤ)) :
    ∃ x y : ℕ, x ^ 2 + 243 * y ^ 2 = d := by
  obtain ⟨x,y,hxy⟩ := hr
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  zify
  simpa [sq_abs] using hxy

lemma firstCount {p : ℕ}
    (hp : p.Prime) {m : ℕ} (hm : p = 4*m+1) (h8 : p % 8 = 1)
    (hr : ∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = (p : ℤ)) :
    Odd (((range (m+1) ×ˢ range (m+1)).filter
      (fun z : ℕ × ℕ => z.1 * (z.1 + 1) + 972 * z.2 ^ 2 = m)).card) := by
  obtain ⟨x,y,he⟩ := absPair hr
  obtain ⟨hx,hy⟩ := (modEight x y).1 (he.symm ▸ h8)
  let a := x / 2
  let b := y / 4
  have ha : x = 2*a+1 := by unfold a; omega
  have hb : y = 4*b := by unfold b; omega
  have hw : a*(a+1) + 972*b^2 = m := by rw [ha,hb] at he; nlinarith
  suffices h : ((range (m+1) ×ˢ range (m+1)).filter
      (fun z : ℕ × ℕ => z.1 * (z.1 + 1) + 972 * z.2 ^ 2 = m)) = {(a,b)} by
    rw [h,card_singleton]
    exact ⟨0,rfl⟩
  ext ⟨u,v⟩
  simp only [mem_filter, mem_product, mem_range, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨_,huv⟩
    have hu : (2*u+1)^2 + 243*(4*v)^2 = 1*p := by nlinarith
    have := uniquePair hp (by decide : 0 < 1) (by decide) hu (by simpa using he : x^2+243*y^2=1*p)
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩,hw⟩

lemma secondCount {p : ℕ}
    (hp : p.Prime) {m : ℕ} (hm : p = 4*m+1) (h8 : p % 8 = 1)
    (hr : ∃ x y : ℤ, x ^ 2 + 243 * y ^ 2 = 7 * (p : ℤ)) :
    Odd (((range (7*m+1) ×ˢ range (7*m+1)).filter
      (fun z : ℕ × ℕ => 4 * z.1 * (z.1+1) + 243 * z.2 * (z.2+1) + 60 = 7*m)).card) := by
  obtain ⟨x,y,he⟩ := absPair (d := 7*p) (by push_cast; exact hr)
  obtain ⟨hx,hy⟩ := (modEight x y).2 (by rw [he]; omega)
  let a := x / 4
  let b := y / 2
  have ha : x = 4*a+2 := by unfold a; omega
  have hb : y = 2*b+1 := by unfold b; omega
  have hw : 4*a*(a+1) + 243*b*(b+1) + 60 = 7*m := by rw [ha,hb] at he; nlinarith
  suffices h : ((range (7*m+1) ×ˢ range (7*m+1)).filter
      (fun z : ℕ × ℕ => 4 * z.1 * (z.1+1) + 243 * z.2 * (z.2+1) + 60 = 7*m)) = {(a,b)} by
    rw [h,card_singleton]
    exact ⟨0,rfl⟩
  ext ⟨u,v⟩
  simp only [mem_filter, mem_product, mem_range, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨_,huv⟩
    have hu : (4*u+2)^2 + 243*(2*v+1)^2 = 7*p := by nlinarith
    have := uniquePair hp (by decide : 0 < 7) (by decide) hu he
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩,hw⟩

-- The odd-divisor argument appears in Cam McLeman's answer to Math Stack
-- Exchange 95119 and in the earlier reduction reductions/mse-95119.R1.lean.
lemma dyadic (n : ℕ) (hn : n ≠ 0) (hp : (6 ^ (2 * n) + 1).Prime) :
    ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨k, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  refine ⟨k, ?_⟩
  by_cases hd1 : d = 1
  · rw [hd1, mul_one]
  have hd2 : 1 < d := by obtain ⟨t, rfl⟩ := hd; omega
  rw [← mul_assoc, pow_mul] at hp
  let a := 6 ^ (2 * 2 ^ k)
  have ha : 1 < a := one_lt_pow₀ (by decide) (by positivity)
  have hv : a + 1 ∣ a ^ d + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow a 1 hd
  have hlt : a < a ^ d := by simpa using Nat.pow_lt_pow_right ha hd2
  rcases hp.eq_one_or_self_of_dvd _ hv with h | h
  · omega
  · change a + 1 = a ^ d + 1 at h
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_95119.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  let f : ℕ → ℕ := fun k => 6 ^ (2 ^ (k+2)) + 1
  apply Set.Finite.subset ((((h1.union h2).image f).insert 37).insert 2)
  rintro p ⟨hp,n,rfl⟩
  by_cases hn : n = 0
  · subst n; simp
  obtain ⟨j,rfl⟩ := dyadic n hn hp
  cases j with
  | zero => right; left; rfl
  | succ k =>
    rw [← pow_succ'] at hp ⊢
    right; right
    refine ⟨k,?_,rfl⟩
    let q := 6 ^ (2 ^ (k+2)) + 1
    let m := 6 ^ (2 ^ (k+2)) / 4
    have hv : 8 ∣ 6 ^ (2 ^ (k+2)) := by
      have h : 4 ≤ 2 ^ (k+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+2)
      exact dvd_trans (by decide : 8 ∣ 6 ^ 4) (pow_dvd_pow 6 h)
    have hm : q = 4*m+1 := by unfold m q; omega
    have h8 : q % 8 = 1 := by unfold q; omega
    rcases alternative (k+2) hp with h|h
    · left
      apply firstCount hp hm h8
      push_cast
      exact h
    · right
      apply secondCount hp hm h8
      push_cast
      exact h

end OMA.R_mse_95119_R2
