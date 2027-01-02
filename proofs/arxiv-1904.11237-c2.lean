import OMAStatements.S_arxiv_1904_11237_c2
import Mathlib

namespace OMA.P_arxiv_1904_11237_c2

open OMA.S_arxiv_1904_11237_c2

lemma prod_bound {G : Type} [Group G] (S : Set G) (φ : G → ℝ) (D C : ℝ)
    (hq : ∀ a b : G, |φ (a * b) - φ a - φ b| ≤ D) (hS : ∀ s ∈ S, |φ s| ≤ C) :
    ∀ xs : List G, (∀ s ∈ xs, s ∈ S) →
      |φ xs.prod| ≤ |φ 1| + xs.length * (max C 0 + D) := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hx
    have hxS : x ∈ S := hx x (by simp)
    have hrest : ∀ s ∈ xs, s ∈ S := fun s hs => hx s (by simp [hs])
    have h1 := ih hrest
    have h2 := hq x xs.prod
    have h3 := hS x hxS
    have hC : C ≤ max C 0 := le_max_left C 0
    rw [List.prod_cons, List.length_cons]
    push_cast
    have h4 : |φ (x * xs.prod)| ≤ |φ (x * xs.prod) - φ x - φ xs.prod| + |φ x| + |φ xs.prod| := by
      have e : φ (x * xs.prod) = (φ (x * xs.prod) - φ x - φ xs.prod) + φ x + φ xs.prod := by ring
      calc |φ (x * xs.prod)| = |(φ (x * xs.prod) - φ x - φ xs.prod) + φ x + φ xs.prod| := by
            rw [← e]
        _ ≤ |(φ (x * xs.prod) - φ x - φ xs.prod) + φ x| + |φ xs.prod| := abs_add_le _ _
        _ ≤ |φ (x * xs.prod) - φ x - φ xs.prod| + |φ x| + |φ xs.prod| := by
            gcongr; exact abs_add_le _ _
    nlinarith

end OMA.P_arxiv_1904_11237_c2

open OMA.S_arxiv_1904_11237_c2 OMA.P_arxiv_1904_11237_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_11237_c2.main := by
  intro G _ S φ D C hq hS hunb k
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hq 1 1)
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  obtain ⟨g, hg⟩ := hunb (|φ 1| + k * (max C 0 + D))
  refine ⟨g, ?_⟩
  rintro ⟨xs, hprod, hxs, hlen⟩
  have hb := prod_bound S φ D C hq hS xs hxs
  rw [hprod] at hb
  have hlen' : (xs.length : ℝ) ≤ k := by exact_mod_cast hlen
  have hm : (xs.length : ℝ) * (max C 0 + D) ≤ k * (max C 0 + D) :=
    mul_le_mul_of_nonneg_right hlen' (by linarith)
  linarith
