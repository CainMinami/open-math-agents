import OMAReductions.R_oeis_a163846_R1

-- Reduction oeis-a163846.R1.H2.R1 of step oeis-a163846.R1.H2
-- Credit: @thatoneguy006

namespace OMA.R_oeis_a163846_R1_H2_R1

open OMA.S_oeis_a163846 Relation

-- Reflection at 3 detects a change of class, with two exceptional initial edges.
def H1 : Prop :=
  ∀ p q : ℕ, Adj p q → g p = q → (¬ (C p ↔ C q) ↔ 7 < p ∧ q + 3 = 2 * p)

-- Only test centers where the extreme pair is itself prime.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → (2 * p - 3).Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r + 3 < 2 * p ∧ (2 * p - r).Prime

-- A path starting at p need only meet the path from some smaller vertex.
-- The smaller vertex and the two path lengths are unrestricted.
def H3 : Prop :=
  let step := fun a b => Adj a b ∧ g a = b
  ∀ p : ℕ, p.Prime → 5 < p → p ≠ 13 →
    ∃ r z : ℕ, r.Prime ∧ 3 < r ∧ r < p ∧
      ReflTransGen step p z ∧ ReflTransGen step r z

theorem main : H1 → H2 → H3 → OMA.R_oeis_a163846_R1.H2 := by
  intro h₁ h₂ h₃
  unfold H1 at h₁
  unfold H2 at h₂
  dsimp only [H3] at h₃
  have rev : ∀ {x y}, Adj x y → Adj y x := by
    rintro x y ⟨hx, hy, h, k, d⟩
    exact ⟨hy, hx, k, h, d.symm⟩
  have back : ∀ {x y}, ReflTransGen Adj x y → ReflTransGen Adj y x := by
    intro x y path
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact .head (rev e) ih
  have forward : ∀ {x y}, Adj x y → g x = y → (C x ↔ C y) := by
    intro x y e h
    by_contra bad
    obtain ⟨hx, he⟩ := (h₁ x y e h).mp bad
    have hy : 2 * x - 3 = y := by omega
    have py : (2 * x - 3).Prime := hy.symm ▸ e.2.1
    obtain ⟨r, hr, hxr, hrx, hrp⟩ := h₂ x e.1 hx py
    have hle : g x ≤ r := by
      unfold g
      apply Nat.sInf_le
      exact ⟨hr, hxr, by omega, hrp⟩
    omega
  have invariant : ∀ {x y}, ReflTransGen Adj x y → (C x ↔ C y) := by
    intro x y path
    induction path with
    | refl => exact Iff.rfl
    | tail _ e ih =>
      apply ih.trans
      rcases e.2.2.2.2 with h | h
      · exact forward e h
      · exact (forward (rev e) h).symm
  have forget : ∀ {x y}, ReflTransGen (fun a b => Adj a b ∧ g a = b) x y →
      ReflTransGen Adj x y := by
    intro x y path
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail e.1
  have descent : ∀ p : ℕ, p.Prime → 3 < p →
      ∃ a, (a = 5 ∨ a = 13) ∧ ReflTransGen Adj p a := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp h
      by_cases stop : p = 5 ∨ p = 13
      · exact ⟨p, stop, .refl⟩
      have := hp.eq_two_or_odd
      obtain ⟨r, z, hr, hr3, hrp, u, v⟩ := h₃ p hp (by omega) (by omega)
      obtain ⟨a, ha, path⟩ := ih r hrp hr hr3
      exact ⟨a, ha, ((forget u).trans (back (forget v))).trans path⟩
  intro p q _ hp hq hp3 hq3
  refine ⟨fun h => invariant h, fun same => ?_⟩
  obtain ⟨a, ha, u⟩ := descent p hp hp3
  obtain ⟨b, hb, v⟩ := descent q hq hq3
  have eq : C a ↔ C b := (invariant u).symm.trans (same.trans (invariant v))
  have h : a = b := by
    unfold C at eq
    omega
  subst b
  exact u.trans (back v)

end OMA.R_oeis_a163846_R1_H2_R1
