import OMAStatements.S_mo_30247_c2
import Mathlib

namespace CMCubic

open Finset OMA.S_mo_30247_c2

variable {p : ℕ} [Fact p.Prime]

lemma count_eq (hp2 : p ≠ 2) (D : ℤ) :
    (affineCount p D : ℤ) = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) := by
  classical
  have h1 : affineCount p D = ∑ x : ZMod p, #{y : ZMod p | y ^ 2 = x ^ 3 + D} := by
    unfold affineCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← univ_product_univ, card_filter, sum_product]
    simp_rw [card_filter]
  rw [h1]; push_cast
  have h2 : ∀ x : ZMod p, ((#{y : ZMod p | y ^ 2 = x ^ 3 + D} : ℕ) : ℤ) = quadraticChar (ZMod p) (x ^ 3 + D) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts (by rwa [ZMod.ringChar_zmod_n]) (x ^ 3 + (D : ZMod p))]
    congr 2; ext y; simp
  simp_rw [h2]
  rw [sum_add_distrib]; simp [ZMod.card, add_comm]

lemma inert (hp2 : p ≠ 2) (h3 : p % 3 = 2) (D : ℤ) : (affineCount p D : ℤ) = p := by
  rw [count_eq hp2]
  have hinv : Function.LeftInverse (fun b : ZMod p => b ^ (2 * (p / 3) + 1)) (fun x : ZMod p => x ^ 3) := by
    intro x
    simp only
    rw [← pow_mul]
    have e : 3 * (2 * (p / 3) + 1) = p + (p - 1) := by omega
    rw [e, pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, ZMod.pow_card]
  have hb : Function.Bijective (fun x : ZMod p => x ^ 3) := Finite.injective_iff_bijective.1 hinv.injective
  have hb2 : Function.Bijective (fun x : ZMod p => x ^ 3 + (D : ZMod p)) :=
    (Equiv.addRight (D : ZMod p)).bijective.comp hb
  rw [hb2.sum_comp (fun b => quadraticChar (ZMod p) b), quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n]), add_zero]

/-- pairs `(a + bω, a + bω²)` -/
def Pr (ω z w : ℂ) : Prop := ∃ a b : ℤ, z = a + b * ω ∧ w = a + b * ω ^ 2

lemma Pr.add {ω z w z' w' : ℂ} (h : Pr ω z w) (h' : Pr ω z' w') : Pr ω (z + z') (w + w') := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := h'
  exact ⟨a + c, b + d, by push_cast; ring, by push_cast; ring⟩

lemma Pr.zmul {ω z w : ℂ} (h : Pr ω z w) (n : ℤ) : Pr ω (z * n) (w * n) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨a * n, b * n, by push_cast; ring, by push_cast; ring⟩

lemma Pr.sum {ι : Type} (s : Finset ι) {ω : ℂ} (f g : ι → ℂ) (h : ∀ i, Pr ω (f i) (g i)) :
    Pr ω (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i).add ih

lemma cube_roots {ω z : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hz : z ^ 3 = 1) : z = 1 ∨ z = ω ∨ z = ω ^ 2 := by
  have : (z - 1) * ((z - ω) * (z - ω ^ 2)) = 0 := by
    linear_combination hz + (-z ^ 2 + z + ω * z - ω + 1 - z) * hω
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))

lemma Pr_root {ω z : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hz : z = 0 ∨ z ^ 3 = 1) : Pr ω z (z ^ 2) := by
  rcases hz with rfl | hz
  · exact ⟨0, 0, by simp, by simp⟩
  · rcases cube_roots hω hz with rfl | rfl | rfl
    · exact ⟨1, 0, by simp, by simp⟩
    · exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨-1, -1, ?_, ?_⟩
      · push_cast; linear_combination hω
      · push_cast; linear_combination (ω ^ 2 - ω + 1) * hω

lemma cubes_card (h3 : p % 3 = 1) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1) (hχ1 : χ ≠ 1) (b : ZMod p) :
    ((#{x : ZMod p | x ^ 3 = b} : ℕ) : ℂ) = 1 + χ b + (χ ^ 2) b := by
  classical
  have hpp : p.Prime := Fact.out
  have h3' : ∀ u : (ZMod p)ˣ, χ u ^ 3 = 1 := fun u => by
    rw [← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe]
  by_cases hb : b = 0
  · subst hb
    have : (univ.filter fun x : ZMod p => x ^ 3 = 0) = {0} := by ext x; simp
    rw [this]; simp [MulChar.map_zero]
  obtain ⟨u, rfl⟩ : ∃ u : (ZMod p)ˣ, (u : ZMod p) = b := ⟨Units.mk0 b hb, rfl⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  rw [MulChar.pow_apply_coe]
  by_cases hc : ∃ r : ZMod p, r ^ 3 = u
  · obtain ⟨r, hr⟩ := hc
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact u.ne_zero hr.symm
    obtain ⟨r', rfl⟩ : ∃ r' : (ZMod p)ˣ, (r' : ZMod p) = r := ⟨Units.mk0 r hr0, rfl⟩
    have hχu : χ u = 1 := by rw [← hr, map_pow, h3']
    have hog : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hpg : 1 < p := hpp.one_lt
    set z : ZMod p := ((g ^ ((p - 1) / 3) : (ZMod p)ˣ) : ZMod p) with hz
    have hz3 : z ^ 3 = 1 := by
      rw [hz, ← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel (by omega), ← hog, pow_orderOf_eq_one]; rfl
    have hz1 : z ≠ 1 := by
      intro h
      have h' : g ^ ((p - 1) / 3) = 1 := Units.ext h
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h')
      omega
    have hz2 : z ^ 2 + z + 1 = 0 := by
      have : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz3
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz1)
    have hz0 : z ≠ 0 := by rintro h; rw [h] at hz3; simp at hz3
    have hset : (univ.filter fun x : ZMod p => x ^ 3 = u) = {(r' : ZMod p), r' * z, r' * z ^ 2} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        have : (x - r') * ((x - r' * z) * (x - r' * z ^ 2)) = 0 := by
          linear_combination hx - hr + (-(r' : ZMod p) * x ^ 2 + r' ^ 2 * x * (1 + z) - r' ^ 3 * z + r' ^ 3 - x * r' ^ 2) * hz2
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl (sub_eq_zero.1 h)
        · rcases mul_eq_zero.1 h with h | h
          · exact Or.inr (Or.inl (sub_eq_zero.1 h))
          · exact Or.inr (Or.inr (sub_eq_zero.1 h))
      · rintro (rfl | rfl | rfl)
        · exact hr
        · rw [mul_pow, hz3, mul_one, hr]
        · rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz3, one_pow, mul_one, hr]
    have hcard : #({(r' : ZMod p), r' * z, r' * z ^ 2} : Finset (ZMod p)) = 3 := by
      refine card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · intro h; exact hz1 (mul_left_cancel₀ hr0 (by rw [← h, mul_one]))
      · intro h
        have h2 : z ^ 2 = 1 := mul_left_cancel₀ hr0 (by rw [← h, mul_one])
        apply hz1
        calc z = z * z ^ 2 := by rw [h2, mul_one]
          _ = 1 := by rw [← pow_succ', hz3]
      · intro h
        have h2 : z = z ^ 2 := mul_left_cancel₀ hr0 h
        exact hz1 (mul_left_cancel₀ hz0 (by rw [mul_one, ← sq, ← h2]))
    rw [hset, hcard, hχu]; norm_num
  · have h0 : (univ.filter fun x : ZMod p => x ^ 3 = u) = ∅ :=
      filter_eq_empty_iff.2 fun x _ hx => hc ⟨x, hx⟩
    rw [h0, card_empty, Nat.cast_zero]
    have hne : χ u ≠ 1 := by
      intro h1
      obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.2 (hg u))
      simp only at hi
      have hgne : χ g ≠ 1 := by
        intro hg1
        apply hχ1
        ext v
        obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.2 (hg v))
        simp only at hj
        rw [← hj, Units.val_pow_eq_pow_val, map_pow, hg1, one_pow, map_pow, MulChar.one_apply_coe, one_pow]
      have ho : orderOf (χ g) = 3 := orderOf_eq_prime (h3' g) hgne
      have : χ g ^ i = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, hi, h1]
      obtain ⟨j, rfl⟩ := ho ▸ orderOf_dvd_of_pow_eq_one this
      exact hc ⟨((g ^ j : (ZMod p)ˣ) : ZMod p), by rw [← hi, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]⟩
    have : (χ u - 1) * (1 + χ u + χ u ^ 2) = 0 := by linear_combination h3' u
    exact ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)).symm

lemma split (hp2 : p ≠ 2) (h3 : p % 3 = 1) (D : ℤ) (hD : (D : ZMod p) ≠ 0) {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ a b : ℤ, ((a : ℂ) + b * ω) * (a + b * ω ^ 2) = p ∧
      (affineCount p D : ℂ) = p + ((a + b * ω) + (a + b * ω ^ 2)) := by
  classical
  have hpp : p.Prime := Fact.out
  have hrc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨χ, hχo⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := 3) (R := ℂ) (by rw [ZMod.card]; omega)
    (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  have hχ : χ ^ 3 = 1 := by rw [← hχo]; exact pow_orderOf_eq_one χ
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχo
  have hχinv : χ ^ 2 = χ⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ, hχ]
  have hχ2 : χ ^ 2 ≠ 1 := by rw [hχinv]; exact inv_ne_one.2 hχ1
  set ρ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hρ
  have hρ1 : ρ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).2 (quadraticChar_ne_one hrc)
  have hρ2 : ρ ^ 2 = 1 := by
    rw [hρ, MulChar.ringHomComp_pow, (quadraticChar_isQuadratic (ZMod p)).sq_eq_one, MulChar.ringHomComp_one]
  have hρinv : ρ⁻¹ = ρ := by rw [inv_eq_iff_mul_eq_one, ← sq, hρ2]
  have hχρ : χ * ρ ≠ 1 := by
    intro h
    have : χ = ρ := by rw [← hρinv]; exact eq_inv_of_mul_eq_one_left h
    exact hχ2 (by rw [this, hρ2])
  have hρval : ∀ x, ρ x = ((quadraticChar (ZMod p) x : ℤ) : ℂ) := fun x => rfl
  -- the substitution `b = -D c`
  have hS : ∀ ψ : MulChar (ZMod p) ℂ, ∑ b : ZMod p, ψ b * ρ (b + D) = ψ (-D) * ρ D * jacobiSum ψ ρ := by
    intro ψ
    rw [jacobiSum, mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft₀ (-(D : ZMod p)) (neg_ne_zero.2 hD)) (fun b => ψ b * ρ (b + D))).symm.trans ?_
    refine sum_congr rfl fun c _ => ?_
    have : (-(D : ZMod p)) * c + D = D * (1 - c) := by ring
    rw [show (Equiv.mulLeft₀ (-(D : ZMod p)) (neg_ne_zero.2 hD)) c = -(D : ZMod p) * c from rfl, this, map_mul, map_mul]
    ring
  have hcount : (affineCount p D : ℂ) = p + ((∑ b : ZMod p, χ b * ρ (b + D)) + ∑ b : ZMod p, (χ ^ 2) b * ρ (b + D)) := by
    have h := congrArg (Int.cast : ℤ → ℂ) (count_eq (p := p) hp2 D)
    push_cast at h
    rw [h]
    congr 1
    have e1 : ∑ x : ZMod p, ((quadraticChar (ZMod p) (x ^ 3 + D) : ℤ) : ℂ)
        = ∑ b : ZMod p, (1 + χ b + (χ ^ 2) b) * ρ (b + D) := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x : ZMod p => x ^ 3) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun b _ => ?_
      rw [← cubes_card h3 χ hχ hχ1 b, sum_congr rfl (g := fun _ => ρ (b + D))
        (fun x hx => by rw [(mem_filter.1 hx).2]; rfl), sum_const, nsmul_eq_mul]
    have e2 : ∑ b : ZMod p, ρ (b + D) = 0 := by
      refine (Equiv.sum_comp (Equiv.addRight (D : ZMod p)) (fun b => ρ b)).trans ?_
      exact MulChar.sum_eq_zero_of_ne_one hρ1
    rw [e1]
    simp_rw [add_mul, one_mul]
    rw [sum_add_distrib, sum_add_distrib, e2, zero_add]
  have hpair : Pr ω (∑ b : ZMod p, χ b * ρ (b + D)) (∑ b : ZMod p, (χ ^ 2) b * ρ (b + D)) := by
    refine Pr.sum _ _ _ fun b => ?_
    rw [hρval]
    have : (χ ^ 2) b = χ b ^ 2 := MulChar.pow_apply' χ two_ne_zero b
    rw [this]
    refine (Pr_root hω ?_).zmul _
    by_cases hb : b = 0
    · left; rw [hb]; exact MulChar.map_zero χ
    · right
      rw [← MulChar.pow_apply' χ three_ne_zero, hχ]
      exact MulChar.one_apply (IsUnit.mk0 b hb)
  have hprod : (∑ b : ZMod p, χ b * ρ (b + D)) * (∑ b : ZMod p, (χ ^ 2) b * ρ (b + D)) = p := by
    rw [hS, hS, hχinv]
    have hJ := jacobiSum_mul_jacobiSum_inv (F := ZMod p) (F' := ℂ)
      (by rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]; exact hpp.ne_zero.symm) hχ1 hρ1 hχρ
    rw [hρinv, ZMod.card] at hJ
    have h1 : χ (-D) * χ⁻¹ (-D) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel]; exact MulChar.one_apply (IsUnit.mk0 _ (neg_ne_zero.2 hD))
    have h2 : ρ D * ρ D = 1 := by
      rw [← MulChar.mul_apply, ← sq, hρ2]; exact MulChar.one_apply (IsUnit.mk0 _ hD)
    calc _ = (χ (-D) * χ⁻¹ (-D)) * (ρ D * ρ D) * (jacobiSum χ ρ * jacobiSum χ⁻¹ ρ) := by ring
      _ = _ := by rw [h1, h2, hJ]; ring
  obtain ⟨a, b, ha, hb⟩ := hpair
  rw [ha, hb] at hprod hcount
  exact ⟨a, b, hprod, hcount⟩

end CMCubic

open CMCubic in
theorem OMA.solution : type_of% @OMA.S_mo_30247_c2.main := by
  intro D p ω hp hpD hω
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpD ⟨3 * D, by push_cast; ring⟩
  have hD : (D : ZMod p) ≠ 0 := by
    intro h; exact hpD (((ZMod.intCast_zmod_eq_zero_iff_dvd D p).1 h).mul_left 6)
  unfold OMA.S_mo_30247_c2.eulerFactor
  constructor
  · intro h3
    obtain ⟨a, b, h1, h2⟩ := split hp2 h3 D hD hω
    refine ⟨-a, -b, by push_cast; linear_combination h1, fun T => ?_⟩
    rw [h2]; push_cast; linear_combination (-T ^ 2) * h1
  · intro h3 T
    have : (OMA.S_mo_30247_c2.affineCount p D : ℂ) = p := by exact_mod_cast inert hp2 h3 D
    rw [this]; ring
