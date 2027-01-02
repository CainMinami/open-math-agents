import OMAStatements.S_mo_420398_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-420398-c2.lean (declaration OMA.S_mo_420398_c2.main)

-- Credit: @TataSatyaPratheek
-- Disproof (counterexample G = S₆, H = A₆, p = 3; the review issue #381874 notes that S₆ works).
-- Let a = (0 1 2), b = (3 4 5) and P = ⟨a, b⟩ (order 9, a Sylow 3-subgroup, inside A₆).
-- Definition 2 holds: every x ∈ P commutes with an odd permutation c (one of (3 4), (0 1),
-- (0 3)(1 4)(2 5), (0 3)(1 5)(2 4)), so if g is odd the even element g c conjugates x as g does.
-- Definition 1 fails for K = P and g = (0 1): A₆ is normal, but an element commuting with a and b
-- is determined by its values at 0 and 3 and lies in P, hence is even, while h⁻¹ g is odd for h ∈ A₆.

namespace W47mo420398

open Equiv

abbrev S6 := Perm (Fin 6)

def a : S6 := swap 0 1 * swap 1 2
def b : S6 := swap 3 4 * swap 4 5

def Qs : Finset S6 := {1, a, a * a, b, b * b, a * b, a * a * b, a * b * b, a * a * b * b}

theorem Qs_mul : ∀ x ∈ Qs, ∀ y ∈ Qs, x * y ∈ Qs := by decide +kernel
theorem Qs_inv : ∀ x ∈ Qs, x⁻¹ ∈ Qs := by decide +kernel
theorem Qs_card : Qs.card = 9 := by decide

def Q : Subgroup S6 where
  carrier := (Qs : Set S6)
  mul_mem' := fun hx hy => Qs_mul _ hx _ hy
  one_mem' := show (1 : S6) ∈ Qs by decide
  inv_mem' := fun hx => Qs_inv _ hx

theorem a_mem : a ∈ Q := show a ∈ Qs by decide
theorem b_mem : b ∈ Q := show b ∈ Qs by decide

theorem sign_a : Perm.sign a = 1 := by simp [a, Perm.sign_mul]
theorem sign_b : Perm.sign b = 1 := by simp [b, Perm.sign_mul]

theorem Q_le : Q ≤ alternatingGroup (Fin 6) := by
  intro x hx
  have ha : a ∈ alternatingGroup (Fin 6) := sign_a
  have hb : b ∈ alternatingGroup (Fin 6) := sign_b
  have hx' : x ∈ Qs := hx
  simp only [Qs, Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one_mem _, ha, mul_mem ha ha, hb, mul_mem hb hb, mul_mem ha hb, mul_mem (mul_mem ha ha) hb,
    mul_mem (mul_mem ha hb) hb, mul_mem (mul_mem (mul_mem ha ha) hb) hb]

def c0 : S6 := swap 3 4
def c1 : S6 := swap 0 1
def c2 : S6 := swap 0 3 * swap 1 4 * swap 2 5
def c3 : S6 := swap 0 3 * swap 1 5 * swap 2 4

theorem comm_odd : ∀ x ∈ Qs, c0 * x = x * c0 ∨ c1 * x = x * c1 ∨ c2 * x = x * c2 ∨
    c3 * x = x * c3 := by decide +kernel

theorem exists_odd_comm (x : S6) (hx : x ∈ Q) : ∃ c : S6, Perm.sign c = -1 ∧ c * x = x * c := by
  rcases comm_odd x hx with h | h | h | h
  · exact ⟨c0, by simp [c0], h⟩
  · exact ⟨c1, by simp [c1], h⟩
  · exact ⟨c2, by simp [c2, Perm.sign_mul], h⟩
  · exact ⟨c3, by simp [c3, Perm.sign_mul], h⟩

def F (i j : Fin 6) : Fin 6 → Fin 6 := ![i, a i, a (a i), j, b j, b (b j)]

theorem F_cases : ∀ i j : Fin 6, (∀ x, F i j (a x) = a (F i j x)) →
    (∀ x, F i j (b x) = b (F i j x)) → ∃ q ∈ Qs, ∀ x, q x = F i j x := by decide +kernel

theorem comm_mem (c : S6) (ha : c * a = a * c) (hb : c * b = b * c) : c ∈ Q := by
  have ha' : ∀ x, c (a x) = a (c x) := fun x => by
    have := congrArg (fun σ : S6 => σ x) ha; simpa [Perm.mul_apply] using this
  have hb' : ∀ x, c (b x) = b (c x) := fun x => by
    have := congrArg (fun σ : S6 => σ x) hb; simpa [Perm.mul_apply] using this
  have hF : ∀ x, c x = F (c 0) (c 3) x := by
    have e1 : a 0 = 1 := by decide
    have e2 : a 1 = 2 := by decide
    have e4 : b 3 = 4 := by decide
    have e5 : b 4 = 5 := by decide
    intro x
    fin_cases x
    · rfl
    · show c 1 = a (c 0); rw [← e1, ha']
    · show c 2 = a (a (c 0)); rw [← e2, ← e1, ha', ha']
    · rfl
    · show c 4 = b (c 3); rw [← e4, hb']
    · show c 5 = b (b (c 3)); rw [← e5, ← e4, hb', hb']
  obtain ⟨q, hq, hqF⟩ := F_cases (c 0) (c 3)
    (fun x => by rw [← hF, ← hF, ha']) (fun x => by rw [← hF, ← hF, hb'])
  have : q = c := Perm.ext fun x => by rw [hqF]; exact (hF x).symm
  rw [← this]; exact hq

end W47mo420398

open W47mo420398 Equiv in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420398_c2.main) := by
  intro hmain
  let e : S6 ≃* ULift S6 := MulEquiv.ulift.symm
  let H : Subgroup (ULift S6) := (alternatingGroup (Fin 6)).comap MulEquiv.ulift.toMonoidHom
  let PQ : Subgroup (ULift S6) := Q.map e.toMonoidHom
  have memH : ∀ x : ULift S6, x ∈ H ↔ Perm.sign x.down = 1 := fun x => Iff.rfl
  have memPQ : ∀ x : ULift S6, x ∈ PQ ↔ x.down ∈ Q := fun x => by
    rw [Subgroup.mem_map_equiv]; rfl
  have hcardQ : Nat.card Q = 9 := by
    change Nat.card ((Qs : Set S6)) = 9
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Qs_card]
  have hcardPQ : Nat.card PQ = 9 := by
    rw [← hcardQ]
    exact (Nat.card_congr (Q.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm
  have hcardG : Nat.card (ULift S6) = 720 := by
    rw [Nat.card_ulift, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hfac : (Nat.card (ULift S6)).factorization 3 = 2 := by
    rw [hcardG, show (720 : ℕ) = 3 ^ 2 * 80 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rfl
  let P : Sylow 3 (ULift S6) := Sylow.ofCard PQ (by rw [hcardPQ, hfac]; norm_num)
  have hPeq : P.toSubgroup = PQ := Sylow.coe_ofCard _ _
  have memP : ∀ x : ULift S6, x ∈ P.toSubgroup ↔ x.down ∈ Q := fun x => by
    rw [hPeq]; exact memPQ x
  have hPH : P.toSubgroup ≤ H := fun x hx => (memH x).2 (Q_le ((memP x).1 hx))
  have hiff := @hmain (ULift S6) _ _ 3 _ H P hPH
  -- Definition 2 holds
  have hdef2 : ∀ x ∈ P.toSubgroup, ∀ g : ULift S6, g * x * g⁻¹ ∈ P.toSubgroup →
      ∃ h ∈ H, g * x * g⁻¹ = h * x * h⁻¹ := by
    intro x hx g _
    rcases Int.units_eq_one_or (Perm.sign g.down) with hg | hg
    · exact ⟨g, (memH g).2 hg, rfl⟩
    · obtain ⟨c, hc, hcx⟩ := exists_odd_comm x.down ((memP x).1 hx)
      refine ⟨g * ULift.up c, (memH _).2 ?_, ?_⟩
      · change Perm.sign (g.down * c) = 1
        rw [Perm.sign_mul, hg, hc]; rfl
      · apply ULift.ext
        have hcx' : c * x.down * c⁻¹ = x.down := by rw [hcx, mul_inv_cancel_right]
        change g.down * x.down * g.down⁻¹ = g.down * c * x.down * (g.down * c)⁻¹
        rw [show g.down * c * x.down * (g.down * c)⁻¹ = g.down * (c * x.down * c⁻¹) * g.down⁻¹ by
          group, hcx']
  have hdef1 := hiff.2 hdef2
  -- Definition 1 fails for K = P and g = (0 1)
  have hNormal : H.Normal := Subgroup.Normal.comap alternatingGroup.normal _
  obtain ⟨h, hH, hcent⟩ := hdef1 P.toSubgroup P.isPGroup' hPH (ULift.up (swap 0 1))
    (fun x hx => hNormal.conj_mem x (hPH hx) _)
  rw [Subgroup.mem_centralizer_iff] at hcent
  have hupa : ULift.up a ∈ P.toSubgroup := (memP _).2 a_mem
  have hupb : ULift.up b ∈ P.toSubgroup := (memP _).2 b_mem
  set c : S6 := (h⁻¹ * ULift.up (swap 0 1)).down with hcdef
  have hca : c * a = a * c := by
    have := congrArg ULift.down (hcent _ hupa); exact this.symm
  have hcb : c * b = b * c := by
    have := congrArg ULift.down (hcent _ hupb); exact this.symm
  have h1 : Perm.sign c = 1 := Q_le (comm_mem c hca hcb)
  have h2 : Perm.sign c = -1 := by
    change Perm.sign (h.down⁻¹ * swap 0 1) = -1
    rw [Perm.sign_mul, map_inv, (memH h).1 hH, Perm.sign_swap (by decide)]; rfl
  rw [h1] at h2
  exact absurd h2 (by decide)
