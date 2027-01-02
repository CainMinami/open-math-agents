import OMAStatements.S_mo_238448_c2

open OMA.S_mo_238448_c2
namespace Reduction

abbrev P := Fin 4 × Fin 3
def enc : P ≃ Fin 12 := finProdFinEquiv
def left (p : P) := if p.2 = 0 then p.1 else p.1 + 1

def table (k : ℕ) (x : Fin 12) (j : Fin k) : Fin 12 ⊕ Fin 4 :=
  let p := enc.symm x
  if j.val = 0 then .inl (enc (left p, 0))
  else if j.val = 1 then .inl (enc (p.1, 0))
  else if p.2 = 0 then .inr p.1 else .inl x

variable {n m k : ℕ} (a : Fin n → Fin 4 → Fin m)
abbrev H (k : ℕ) := run (table k) a
def E (v : Fin n) (i : Fin 4) (r : Fin 3) := (v, enc (i,r))

lemma zeroEq (v w : Fin n) (p q : P) (j : Fin k) (hj : j.val = 0) :
    H a k (v,enc p) j = H a k (w,enc q) j ↔ v = w ∧ left p = left q := by
  simp [H, run, table, hj]

lemma oneEq (v w : Fin n) (p q : P) (j : Fin k) (hj : j.val = 1) :
    H a k (v,enc p) j = H a k (w,enc q) j ↔ v = w ∧ p.1 = q.1 := by
  simp [H, run, table, hj]

lemma otherEq (v w : Fin n) (p q : P) (j : Fin k) (hj : 2 ≤ j.val) :
    H a k (v,enc p) j = H a k (w,enc q) j ↔
    (p.2 = 0 ∧ q.2 = 0 ∧ a v p.1 = a w q.1) ∨
    (p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ v = w ∧ p = q) := by
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0 <;>
    simp [H, run, table, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hp, hq]

lemma inj (hk : 3 ≤ k) : Function.Injective (H a k) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  obtain ⟨p,rfl⟩ := enc.surjective x
  obtain ⟨q,rfl⟩ := enc.surjective y
  obtain ⟨rfl,h₁⟩ := (oneEq a v w p q ⟨1,by omega⟩ rfl).mp (congrFun h _)
  rcases (otherEq a v v p q ⟨2,by omega⟩ le_rfl).mp (congrFun h _) with
    ⟨hp,hq,_⟩ | ⟨_,_,_,rfl⟩
  · rw [Prod.ext h₁ (hp.trans hq.symm)]
  · rfl

lemma forward (ha : ∀ v, Function.Injective (a v)) (h : graph3 a) :
    edge3 (H a k) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e => c e.1 + (enc.symm e.2).2, ?_⟩
  rintro ⟨v,x⟩ ⟨w,y⟩ ne j he eq
  obtain ⟨p,rfl⟩ := enc.surjective x
  obtain ⟨q,rfl⟩ := enc.surjective y
  simp only [Equiv.symm_apply_apply] at eq
  by_cases h0 : j.val = 0
  · obtain ⟨rfl,hl⟩ := (zeroEq a v w p q j h0).mp he
    have hr := add_left_cancel eq
    have hi : p.1 = q.1 := by
      unfold left at hl
      rw [hr] at hl
      split at hl <;> simpa using hl
    exact ne (by rw [Prod.ext hi hr])
  by_cases h1 : j.val = 1
  · obtain ⟨rfl,hi⟩ := (oneEq a v w p q j h1).mp he
    exact ne (by rw [Prod.ext hi (add_left_cancel eq)])
  rcases (otherEq a v w p q j (by omega)).mp he with ⟨hp,hq,hae⟩ | ⟨_,_,rfl,rfl⟩
  · by_cases hv : v = w
    · subst w
      exact ne (by rw [Prod.ext (ha v hae) (hp.trans hq.symm)])
    · exact hc v w hv _ _ hae (by simpa [hp,hq] using eq)
  · exact ne rfl

end Reduction

namespace Reduction
variable {n m k : ℕ} (a : Fin n → Fin 4 → Fin m)

lemma force : ∀ x y b c : Fin 3, b ≠ c → x ≠ b → x ≠ c → y ≠ b → y ≠ c → x = y := by
  decide

lemma backward (hk : 3 ≤ k) (h : edge3 (H a k)) : graph3 a := by
  obtain ⟨c,hc⟩ := h
  have step (v : Fin n) (i : Fin 4) :
      c (E v i 0) = c (E v (i+1) 0) := by
    have row (r s : Fin 3) (hrs : r ≠ s) : c (E v i r) ≠ c (E v i s) :=
      hc _ _ (by simp [E, hrs]) ⟨1,by omega⟩
        ((oneEq a v v (i,r) (i,s) _ rfl).mpr ⟨rfl,rfl⟩)
    have col (r : Fin 3) (hr : r ≠ 0) : c (E v (i+1) 0) ≠ c (E v i r) :=
      hc _ _ (by simp [E, Ne.symm hr]) ⟨0,by omega⟩
        ((zeroEq a v v (i+1,0) (i,r) _ rfl).mpr ⟨rfl,by simp [left,hr]⟩)
    exact force _ _ _ _ (row 1 2 (by decide)) (row 0 1 (by decide))
      (row 0 2 (by decide)) (col 1 (by decide)) (col 2 (by decide))
  have same (v : Fin n) (i : Fin 4) : c (E v 0 0) = c (E v i 0) := by
    fin_cases i
    · rfl
    · exact step v 0
    · exact (step v 0).trans (step v 1)
    · exact (step v 3).symm
  refine ⟨fun v => c (E v 0 0), ?_⟩
  intro v w hv i j hij
  change c (E v 0 0) ≠ c (E w 0 0)
  rw [same v i, same w j]
  exact hc _ _ (by simp [E,hv]) ⟨2,by omega⟩
    ((otherEq a v w (i,0) (j,0) _ le_rfl).mpr (.inl ⟨rfl,rfl,hij⟩))

end Reduction

open Reduction in
theorem OMA.solution : type_of% @OMA.S_mo_238448_c2.main := by
  intro k hk
  refine ⟨12,12,table k,?_⟩
  intro n m a ha
  exact ⟨inj a hk, forward a ha, backward a hk⟩
