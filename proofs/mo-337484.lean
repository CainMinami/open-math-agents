import OMAStatements.S_mo_337484
import Mathlib

namespace OMA.P_mo_337484

open OMA.S_mo_337484
open Classical

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma conj_eq (i : B) (x y : W) : cs.simple i * x * cs.simple i = y ↔
    x = cs.simple i * y * cs.simple i := by
  constructor <;> rintro rfl <;> simp [mul_assoc]

/-- The action of the simple reflection `s i` on `W × ZMod 2`. -/
noncomputable def sigPerm (i : B) : Equiv.Perm (W × ZMod 2) :=
  Function.Involutive.toPerm
    (fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0))
    fun p => by
      simp only [conj_eq]
      simp [mul_assoc, add_assoc, CharTwo.add_self_eq_zero]

lemma sigPerm_pow (i j : B) (k : ℕ) : ∀ (t : W) (e : ZMod 2),
    ((sigPerm cs i * sigPerm cs j) ^ k) (t, e) =
      ((cs.simple i * cs.simple j) ^ k * t * (cs.simple j * cs.simple i) ^ k,
        e + ∑ n ∈ Finset.range (2 * k),
          if t = cs.simple j * (cs.simple i * cs.simple j) ^ n then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro t e
    have h0 : (sigPerm cs i * sigPerm cs j) (t, e) =
        (cs.simple i * (cs.simple j * t * cs.simple j) * cs.simple i,
          e + (if t = cs.simple j then 1 else 0) +
            if cs.simple j * t * cs.simple j = cs.simple i then 1 else 0) := rfl
    rw [pow_succ, Equiv.Perm.mul_apply, h0, ih, pow_succ (cs.simple i * cs.simple j),
      pow_succ' (cs.simple j * cs.simple i), Nat.mul_succ, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [↓conj_eq, mul_assoc]
    congr 1
    simp only [pow_succ', pow_zero, mul_one, mul_assoc, pow_mul_comm']
    ring

/-- The representation of `W` on `W × ZMod 2`. -/
noncomputable def Phi : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨sigPerm cs, fun i j => Equiv.ext fun ⟨t, e⟩ => by
    rw [sigPerm_pow, two_mul, Finset.sum_range_add]
    simp [pow_add, CharTwo.add_self_eq_zero]⟩

lemma Phi_simple (i : B) : Phi cs (cs.simple i) = sigPerm cs i := cs.lift_apply_simple _ i

/-- `eta w t = 1` says that `t` is a right inversion of `w` (for reflections `t`). -/
noncomputable def eta (w t : W) : ZMod 2 := (Phi cs w (t, 0)).2

lemma Phi_apply (w t : W) (e : ZMod 2) : Phi cs w (t, e) = (w * t * w⁻¹, e + eta cs w t) := by
  induction w using cs.simple_induction_left generalizing t e with
  | one => simp [eta]
  | mul_simple_left w i ih =>
    unfold eta
    simp [ih, Phi_simple, sigPerm, mul_assoc, add_assoc]

lemma eta_mul (x y t : W) : eta cs (x * y) t = eta cs y t + eta cs x (y * t * y⁻¹) := by
  rw [eta, map_mul, Equiv.Perm.mul_apply, Phi_apply cs y, Phi_apply cs x, zero_add]

lemma eta_one (t : W) : eta cs 1 t = 0 := by simp [eta]

lemma eta_simple (i : B) (t : W) : eta cs (cs.simple i) t = if t = cs.simple i then 1 else 0 := by
  rw [eta, Phi_simple]
  exact zero_add _

lemma length_lt_of_eta (w t : W) (h : eta cs w t = 1) : cs.length (w * t) < cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  refine (cs.isRightInversion_of_mem_rightInvSeq hω ?_).2
  clear hω
  induction ω with
  | nil => simp [eta_one] at h
  | cons i ω ih =>
    rw [cs.wordProd_cons, eta_mul, eta_simple] at h
    refine List.mem_cons.2 ?_
    split_ifs at h with hc
    · exact .inl (by rw [← hc]; group)
    · exact .inr (ih (by rwa [add_zero] at h))

lemma eta_refl {t : W} (ht : cs.IsReflection t) : eta cs t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  have e : u⁻¹ * (u * cs.simple i * u⁻¹) * u⁻¹⁻¹ = cs.simple i := by group
  have h := eta_mul cs u u⁻¹ (u * cs.simple i * u⁻¹)
  rw [mul_inv_cancel, eta_one, e] at h
  rw [eta_mul, e, eta_mul, mul_inv_cancel_right, eta_simple, if_pos rfl]
  linear_combination -h

lemma eta_of_lt {t w : W} (ht : cs.IsReflection t) (h : cs.length w < cs.length (w * t)) :
    eta cs (w * t) t = 1 := by
  have h1 := eta_mul cs (w * t) t t
  rw [mul_inv_cancel_right, mul_assoc, ht.mul_self, mul_one, eta_refl cs ht] at h1
  exact Fin.eq_one_of_ne_zero _ fun h0 =>
    h.asymm (length_lt_of_eta cs w t (by rw [h1, h0]; rfl))

lemma le_of_left (i : B) {a b : W} (e : b = cs.simple i * a) (h : cs.length a < cs.length b) :
    BruhatLE cs a b :=
  .single ⟨a⁻¹ * cs.simple i * a, by simpa using (cs.isReflection_simple i).conj a⁻¹,
    e.trans (by group), h⟩

/-- The lifting property. -/
lemma claims {a b : W} (h : BruhatLE cs a b) (i : B) :
    (BruhatLE cs (cs.simple i * a) b ∨ BruhatLE cs (cs.simple i * a) (cs.simple i * b)) ∧
    (BruhatLE cs a (cs.simple i * b) ∨ BruhatLE cs (cs.simple i * a) (cs.simple i * b)) := by
  induction h with
  | refl => exact ⟨.inr .refl, .inr .refl⟩
  | @tail c d hac hcb ih =>
    obtain ⟨t, ht, rfl, h⟩ := id hcb
    by_cases hne : c * t = cs.simple i * c
    · refine ⟨.inl (ih.1.elim (·.tail hcb) (hne ▸ ·)), .inl ?_⟩
      rwa [hne, cs.simple_mul_simple_cancel_left]
    have h' : BruhatLE cs (cs.simple i * c) (cs.simple i * (c * t)) := by
      refine .single ⟨t, ht, (mul_assoc _ _ _).symm, ?_⟩
      have h2 := length_lt_of_eta cs (cs.simple i * (c * t)) t ?_
      · rwa [mul_assoc, mul_assoc, ht.mul_self, mul_one] at h2
      rw [eta_mul, eta_of_lt cs ht h, eta_simple, if_neg, add_zero]
      intro hc
      rw [mul_assoc c, ht.mul_self, mul_one, mul_inv_eq_iff_eq_mul] at hc
      exact hne (by conv_rhs => rw [hc, cs.simple_mul_simple_cancel_left])
    exact ⟨ih.1.imp (·.tail hcb) (·.trans h'), ih.2.imp (·.trans h') (·.trans h')⟩

lemma le_top (w0 : W) (hmax : ∀ w, cs.length w ≤ cs.length w0) (y : W) :
    BruhatLE cs (y * w0) w0 := by
  induction y using cs.simple_induction_left with
  | one => rw [one_mul]; exact .refl
  | mul_simple_left y i ih =>
    have hd : cs.length (cs.simple i * w0) < cs.length w0 :=
      lt_of_le_of_ne (hmax _) ((cs.isReflection_simple i).length_mul_right_ne w0)
    rw [mul_assoc]
    exact (claims cs ih i).1.elim id
      (·.trans (le_of_left cs i (cs.simple_mul_simple_cancel_left i).symm hd))

end OMA.P_mo_337484

theorem OMA.solution : type_of% @OMA.S_mo_337484.main := by
  intro B W _ _ M cs I
  obtain ⟨w0, hmax⟩ := Finite.exists_max cs.length
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image
    {y | ∀ x ∈ OMA.S_mo_337484.leftQuotient cs I, OMA.S_mo_337484.BruhatLE cs x y} cs.length
    (Set.toFinite _) ⟨w0, fun x _ => by simpa using OMA.P_mo_337484.le_top cs w0 hmax (x * w0⁻¹)⟩
  refine ⟨p, fun i hi => ?_, hp⟩
  have h : cs.length p < cs.length (cs.simple i * p) :=
    lt_of_le_of_ne
      (hmin _ fun x hx => (OMA.P_mo_337484.claims cs (hp x hx) i).2.elim id (hx i hi).1.trans)
      ((cs.isReflection_simple i).length_mul_right_ne p).symm
  exact ⟨OMA.P_mo_337484.le_of_left cs i rfl h, ne_of_apply_ne _ h.ne⟩
