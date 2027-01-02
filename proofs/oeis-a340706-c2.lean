import OMAStatements.S_oeis_a340706_c2
import Mathlib.Init

open OMA.S_oeis_a340706_c2

private abbrev high (x : Nat) :=
  x = 8 ∨ x = 16 ∨ x = 27 ∨ x = 32 ∨ x = 64 ∨ x = 81 ∨ x = 125 ∨ x = 128

private abbrev squareOnly (x : Nat) :=
  x = 4 ∨ x = 9 ∨ x = 25 ∨ x = 36 ∨ x = 49 ∨ x = 100 ∨ x = 121

private theorem small (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a^b ≤ 128) :
    high (a^b) ∨ (b = 2 ∧ squareOnly (a^b)) := by
  have ha' : a < 12 := by
    apply Nat.lt_of_not_ge
    intro ht
    have hu := Nat.le_trans (Nat.pow_le_pow_left ht 2)
      (Nat.pow_le_pow_right (show 0 < a by omega) hb)
    omega
  have hb' : b < 8 := by
    apply Nat.lt_of_not_ge
    intro ht
    have hu := Nat.le_trans (Nat.pow_le_pow_left ha 8)
      (Nat.pow_le_pow_right (show 0 < a by omega) ht)
    omega
  have check : ∀ i : Fin 12, ∀ j : Fin 8, 2 ≤ i.val → 2 ≤ j.val →
      i.val^j.val ≤ 128 → high (i.val^j.val) ∨ (j.val = 2 ∧ squareOnly (i.val^j.val)) := by
    decide +kernel
  exact check ⟨a,ha'⟩ ⟨b,hb'⟩ ha hb h

private theorem largeExponent (x : Nat) (h : x ≤ 128) (hp : power 3 x) : high x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hp
  exact (small a b ha (by omega) h).resolve_right (fun h => by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a340706_c2.main := by
  intro x y hy
  constructor
  · rintro ⟨hlt,hx',hy',hgap⟩
    have h₁ := largeExponent x (by omega) hx'
    have h₂ := largeExponent y hy hy'
    have h₃ := hgap 9 ⟨3,2,by decide,by decide,rfl⟩
    have h₄ := hgap 25 ⟨5,2,by decide,by decide,rfl⟩
    have h₅ := hgap 36 ⟨6,2,by decide,by decide,rfl⟩
    have h₆ := hgap 100 ⟨10,2,by decide,by decide,rfl⟩
    unfold high at h₁ h₂
    omega
  · intro e
    have gap : ∀ z, power 2 z → ¬ (x < z ∧ z < y) := by
      rintro z ⟨a,b,ha,hb,rfl⟩ hz
      have h := small a b ha hb (by omega)
      unfold high squareOnly at h
      omega
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨by decide, ⟨3,3,by decide,by decide,rfl⟩, ⟨2,5,by decide,by decide,rfl⟩, gap⟩
    · exact ⟨by decide, ⟨4,3,by decide,by decide,rfl⟩, ⟨3,4,by decide,by decide,rfl⟩, gap⟩
    · exact ⟨by decide, ⟨5,3,by decide,by decide,rfl⟩, ⟨2,7,by decide,by decide,rfl⟩, gap⟩
