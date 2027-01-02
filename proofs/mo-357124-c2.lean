import OMAStatements.S_mo_357124_c2
import Mathlib.Algebra.Order.Monoid.Defs

open OMA.S_mo_357124_c2

theorem OMA.solution : type_of% @OMA.S_mo_357124_c2.main := by
  intro X R inst₁ inst₂ inst₃ d symmD tri
  have oneWay (A B : X → Prop) (T U : X → X) (a b r : R)
      (ht : ∀ x y, d (T x) (T y) = d x y)
      (hu : ∀ x y, d (U x) (U y) = d x y)
      (ha : diameter d A a) (hb : diameter d B b)
      (hc : covered d A B T U r) : a ≤ b + (r+r) := by
    obtain ⟨x,y,hx,hy,he⟩ := ha.2
    obtain ⟨u,huB,hxu⟩ := hc x hx
    obtain ⟨v,hvB,hyv⟩ := hc y hy
    have hvy : d (U v) (T y) ≤ r := by
      rw [symmD]
      exact hyv
    have huv : d (U u) (U v) ≤ b := by
      rw [hu]
      exact hb.1 u v huB hvB
    calc
      a = d (T x) (T y) := (ht x y |>.trans he).symm
      _ ≤ d (T x) (U u) + d (U u) (T y) := tri _ _ _
      _ ≤ r + (b + r) := add_le_add hxu ((tri _ (U v) _).trans (add_le_add huv hvy))
      _ = b + (r+r) := add_left_comm _ _ _
  intro A B T U a b r ht hu ha hb hab hba
  exact ⟨oneWay A B T U a b r ht hu ha hb hab, oneWay B A U T b a r hu ht hb ha hba⟩
