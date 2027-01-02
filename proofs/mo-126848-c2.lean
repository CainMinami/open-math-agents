import OMAStatements.S_mo_126848_c2
import Mathlib

namespace W12i
open OMA.S_mo_126848_c2 Function

variable {p : ℕ}

lemma per_conj {f g : ZMod p → ZMod p} (φ : ZMod p → ZMod p) (hφ : Injective φ) (h : ∀ z, φ (f z) = g (φ z))
    (x : ZMod p) : per f x = per g (φ x) := by
  have hs : Semiconj φ f g := h
  have hit : ∀ n z, φ (f^[n] z) = g^[n] (φ z) := fun n z => hs.iterate_right n z
  unfold per
  rw [← hit]
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  simp only [IsPeriodicPt, IsFixedPt, ← hit, hφ.eq_iff]

lemma per_fixed {f : ZMod p → ZMod p} {x : ZMod p} (h : f (f^[p] x) = f^[p] x) : per f x = 1 :=
  minimalPeriod_eq_one_iff_isFixedPt.2 h

variable [Fact p.Prime]

lemma two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

lemma quad_conj (hp : p ≠ 2) {a0 a1 a2 : ZMod p} (h2 : a2 ≠ 0) (x : ZMod p) :
    per (quad a0 a1 a2) x = per (fun y => y ^ 2 + (a0 * a2 + a1 / 2 - a1 ^ 2 / 4)) (a2 * x + a1 / 2) := by
  have h2' := two_ne hp
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2' h2'
  refine per_conj (fun z => a2 * z + a1 / 2) (fun u v huv => ?_) (fun z => ?_) x
  · have : a2 * u = a2 * v := by simpa using huv
    exact mul_left_cancel₀ h2 this
  · simp only [quad]; field_simp; ring

lemma sum_inner (hp : p ≠ 2) (a1 : ZMod p) {a2 : ZMod p} (h2 : a2 ≠ 0) :
    ∑ a0 : ZMod p, ∑ x : ZMod p, per (quad a0 a1 a2) x = ∑ c : ZMod p, ∑ y : ZMod p, per (fun y => y ^ 2 + c) y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let F : ZMod p × ZMod p → ZMod p × ZMod p := fun q => (q.1 * a2 + a1 / 2 - a1 ^ 2 / 4, a2 * q.2 + a1 / 2)
  have hF : Injective F := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2'⟩ := h
    have e1 : u * a2 = u' * a2 := by linear_combination h1
    have e2 : a2 * v = a2 * v' := by linear_combination h2'
    rw [mul_left_cancel₀ h2 e2, mul_right_cancel₀ h2 e1]
  refine Fintype.sum_bijective F hF.bijective_of_finite _ _ fun q => ?_
  exact quad_conj hp h2 q.2

lemma linear (a0 a1 x : ZMod p) : per (quad a0 a1 0) x =
    if a1 = 0 then 1 else if a1 = 1 then (if a0 = 0 then 1 else p)
    else if x = a0 / (1 - a1) then 1 else orderOf a1 := by
  have hq : ∀ z, quad a0 a1 0 z = a0 + a1 * z := fun z => by simp [quad]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  by_cases h1 : a1 = 0
  · rw [if_pos h1]
    apply per_fixed
    have key : ∀ n, (quad a0 a1 0)^[n+1] x = a0 := fun n => by rw [iterate_succ_apply', hq, h1]; simp
    have : (quad a0 a1 0)^[p] x = a0 := by have := key (p-1); rwa [Nat.sub_add_cancel hp1] at this
    rw [this, hq, h1]; simp
  rw [if_neg h1]
  by_cases h11 : a1 = 1
  · rw [if_pos h11]
    have hit : ∀ n z, (quad a0 a1 0)^[n] z = z + n * a0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => intro z; rw [iterate_succ_apply', ih, hq, h11]; push_cast; ring
    by_cases h0 : a0 = 0
    · rw [if_pos h0]; apply per_fixed; subst h0 h11; simp [quad]
    · rw [if_neg h0]
      unfold per
      apply minimalPeriod_eq_prime
      · unfold IsPeriodicPt IsFixedPt
        rw [hit]; simp
      · unfold IsFixedPt
        rw [hq, h11]; intro h; exact h0 (by linear_combination h)
  rw [if_neg h11]
  set c := a0 / (1 - a1) with hc
  have hne : (1 - a1) ≠ 0 := sub_ne_zero.2 (Ne.symm h11)
  have hfc : ∀ z, quad a0 a1 0 z - c = a1 * (z - c) := by
    intro z; rw [hq, hc]; field_simp; ring
  by_cases hx : x = c
  · rw [if_pos hx]
    apply per_fixed
    have : ∀ n, (quad a0 a1 0)^[n] c = c := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih]; exact sub_eq_zero.1 (by rw [hfc]; simp)
    rw [hx, this]; exact this 1
  rw [if_neg hx]
  have hxc : x - c ≠ 0 := sub_ne_zero.2 hx
  rw [per_conj (g := (a1 * ·)) (fun z => (z - c) / (x - c))
    (fun u v h => sub_left_injective ((div_left_inj' hxc).1 h))
    (fun z => by show (quad a0 a1 0 z - c) / (x - c) = a1 * ((z - c) / (x - c)); rw [hfc]; ring) x]
  simp only [div_self hxc]
  unfold per
  rw [minimalPeriod_apply_iterate]
  · rfl
  · refine mk_mem_periodicPts (n := p - 1) (by have := (Fact.out : p.Prime).two_le; omega) ?_
    unfold IsPeriodicPt IsFixedPt
    rw [mul_left_iterate]; show a1 ^ (p - 1) * 1 = 1; rw [mul_one, ZMod.pow_card_sub_one_eq_one h1]

end W12i

open OMA.S_mo_126848_c2 W12i in
theorem OMA.solution : type_of% @OMA.S_mo_126848_c2.main := by
  intro p _ hp
  refine ⟨fun a0 a1 a2 x h2 => quad_conj hp h2 x, ?_, linear⟩
  rw [Finset.sum_comm' (t' := Finset.univ.filter (· ≠ (0 : ZMod p))) (s' := fun _ => Finset.univ)
    (by intro a b; simp)]
  rw [Finset.sum_congr rfl fun a2 (ha2 : a2 ∈ Finset.univ.filter (· ≠ (0 : ZMod p))) => Finset.sum_congr rfl
    fun a1 (_ : a1 ∈ Finset.univ) => sum_inner hp a1 (Finset.mem_filter.1 ha2).2]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have : (Finset.univ.filter (· ≠ (0 : ZMod p))).card = p - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [this]; ring
