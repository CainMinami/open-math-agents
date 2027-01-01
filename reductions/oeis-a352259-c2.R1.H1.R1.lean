import OMAReductions.R_oeis_a352259_c2_R1
import Mathlib

/-!
For H1 of #423478 by @Rahpaka, center each pair of possible
values on its even member. A square test at the even member
can settle both pairs. At the odd neighbor an odd product yz
gives a test for a product of consecutive integers instead.

Source https://oeis.org/A352259, corrected statement by @azmiozgen.
See also Zhi-Wei Sun's first conjecture at https://oeis.org/A352286.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a352259_c2_R1_H1_R1

private lemma expand_test (b d r : ℕ)
    (h : (b = 2*r ∧ IsSquare (r^2+d)) ∨
      (b = 2*r+1 ∧ ∃ j : ℕ, r*(r+1)+d = j*(j+1))) :
    IsSquare (b^2+4*d) := by
  rcases h with ⟨rfl, j, hj⟩ | ⟨rfl, j, hj⟩
  · refine ⟨2*j, ?_⟩
    calc
      _ = 4*(r^2+d) := by ring
      _ = _ := by rw [hj]; ring
  · refine ⟨2*j+1, ?_⟩
    calc
      _ = 4*(r*(r+1)+d)+1 := by ring
      _ = _ := by rw [hj]; ring

/-- Cover the preceding odd neighbor of each missed even value. -/
def H1 : Prop :=
  ∀ m : ℕ, 4096 ≤ m → m % 2 = 0 →
    (¬ ∃ y z r : ℕ, y*z = 2*r ∧ 2*y^2 + 3*z^2 ≤ m ∧
      IsSquare (r^2 + (m - (2*y^2 + 3*z^2)))) →
    ∃ y z r : ℕ, 2*y^2 + 3*z^2 ≤ m-1 ∧
      ((y*z = 2*r ∧ IsSquare (r^2 + (m - 1 - (2*y^2 + 3*z^2)))) ∨
       (y*z = 2*r + 1 ∧ ∃ j : ℕ, r*(r+1) + (m - 1 - (2*y^2 + 3*z^2)) = j*(j+1)))

/-- Cover the following odd neighbor, except at the two listed holes. -/
def H2 : Prop :=
  ∀ m : ℕ, 4096 ≤ m → m % 2 = 0 → m+1 ≠ 5469 → m+1 ≠ 331269 →
    (¬ ∃ y z r : ℕ, y*z = 2*r ∧ 2*y^2 + 3*z^2 ≤ m ∧
      IsSquare (r^2 + (m - (2*y^2 + 3*z^2)))) →
    ∃ y z r : ℕ, 2*y^2 + 3*z^2 ≤ m+1 ∧
      ((y*z = 2*r ∧ IsSquare (r^2 + (m + 1 - (2*y^2 + 3*z^2)))) ∨
       (y*z = 2*r + 1 ∧ ∃ j : ℕ, r*(r+1) + (m + 1 - (2*y^2 + 3*z^2)) = j*(j+1)))

theorem main : H1 → H2 → OMA.R_oeis_a352259_c2_R1.H1 := by
  intro hprev hnext n hn h₁ h₂
  let m := n - n % 2
  have hm : 4096 ≤ m := by unfold m; omega
  have he : m % 2 = 0 := by unfold m; omega
  have place : m = n ∨ m = n - 1 := by unfold m; omega
  have lower (y z : ℕ) (hb : 2*y^2+3*z^2 ≤ n-1)
      (hs : IsSquare ((y*z)^2 + 4*(n-1-(2*y^2+3*z^2)))) :
      IsSquare ((y*z)^2 + 4*(n-(2*y^2+3*z^2))-4) := by
    rwa [show (y*z)^2 + 4*(n-(2*y^2+3*z^2))-4 =
      (y*z)^2 + 4*(n-1-(2*y^2+3*z^2)) by omega]
  by_cases hit : ∃ y z r : ℕ, y*z = 2*r ∧ 2*y^2+3*z^2 ≤ m ∧
      IsSquare (r^2 + (m-(2*y^2+3*z^2)))
  · obtain ⟨y,z,r,hr,hb,hs⟩ := hit
    have h := expand_test (y*z) (m-(2*y^2+3*z^2)) r (.inl ⟨hr,hs⟩)
    refine ⟨y,z,by omega,?_⟩
    rcases place with eq | eq
    · rw [eq] at h
      exact .inl h
    · rw [eq] at h
      exact .inr ⟨by omega, lower y z (by omega) h⟩
  rcases place with eq | eq
  · obtain ⟨y,z,r,hb,h⟩ := hprev m hm he hit
    rw [eq] at hb h
    exact ⟨y,z,by omega,.inr ⟨by omega, lower y z hb (expand_test _ _ r h)⟩⟩
  · have eq' : m+1 = n := by omega
    obtain ⟨y,z,r,hb,h⟩ := hnext m hm he (by omega) (by omega) hit
    rw [eq'] at hb h
    exact ⟨y,z,hb,.inl (expand_test _ _ r h)⟩

end OMA.R_oeis_a352259_c2_R1_H1_R1
