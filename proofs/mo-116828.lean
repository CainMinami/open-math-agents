import OMAStatements.S_mo_116828
import Mathlib

namespace OMA_mo_116828

/-- The tripod: three rays from the origin in the sup-normed plane. -/
abbrev T : Set (ℝ × ℝ) := {p | |p.1| = |p.2| ∧ p.1 + p.2 ≤ 0}

/-- The line through the rays `(1, -1)` and `(-1, -1)`. -/
def A (u : ℝ) : T := ⟨(u, -|u|), by simp, by linarith [le_abs_self u]⟩

/-- The line through the rays `(1, -1)` and `(-1, 1)`. -/
def B (u : ℝ) : T := ⟨(u, -u), by simp, by simp⟩

/-- The reflection exchanging the two coordinates. -/
def S (p : T) : T := ⟨p.1.swap, p.2.1.symm, (add_comm _ _).trans_le p.2.2⟩

lemma hd (x y : T) : dist x y = max |x.1.1 - y.1.1| |x.1.2 - y.1.2| := rfl

lemma hS (z w : T) : dist z (S w) = dist (S z) w := by
  simp [hd, S, max_comm]

lemma hA (u v : ℝ) : dist (A u) (A v) = |u - v| := by
  grind [hd, A, abs_abs_sub_abs_le_abs_sub]

lemma hB (u v : ℝ) : dist (B u) (B v) = |u - v| := by
  grind [hd, B]

/-- Seen from a point `z`, the distance along the line `A` is a maximum of two distances on `ℝ`. -/
lemma zA (z : T) : ∃ p q : ℝ, ∀ u, dist z (A u) = max |p - u| |q - u| := by
  obtain ⟨⟨c, d⟩, h, h'⟩ := z
  rcases le_total 0 d with k | k
  exacts [⟨d, -d, fun u => by grind [hd, A]⟩, ⟨c, c, fun u => by grind [hd, A]⟩]

/-- The comparison inequality for one coordinate on `ℝ`. -/
lemma K {r a b t X Y : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : |r - a| ≤ X) (h' : |r - b| ≤ Y) :
    |r - ((1 - t) * a + t * b)| ^ 2 ≤ (1 - t) * X ^ 2 + t * Y ^ 2 - t * (1 - t) * |a - b| ^ 2 := by
  rw [abs_le] at h h'
  simp only [sq_abs]
  nlinarith [ht.1, ht.2, sq_le_sq' h.1 h.2, sq_le_sq' h'.1 h'.2]

lemma had : OMA.S_mo_116828.IsHadamardSpace T := by
  refine ⟨IsClosed.completeSpace_coe (hs := (isClosed_eq continuous_fst.abs continuous_snd.abs).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)), fun x y => ?_⟩
  obtain ⟨L, a, b, rfl, rfl, hL, hz⟩ : ∃ L : ℝ → T, ∃ a b, L a = x ∧ L b = y ∧
      (∀ u v, dist (L u) (L v) = |u - v|) ∧
      ∀ z : T, ∃ p q : ℝ, ∀ u, dist z (L u) = max |p - u| |q - u| := by
    have key : (A x.1.1 = x ∧ A y.1.1 = y) ∨ (S (A x.1.2) = x ∧ S (A y.1.2) = y) ∨
        (B x.1.1 = x ∧ B y.1.1 = y) := by
      have := x.2
      have := y.2
      grind [A, B, S]
    rcases key with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
    · exact ⟨A, _, _, h, k, hA, zA⟩
    · refine ⟨fun u => S (A u), _, _, h, k, fun u v => (hS _ _).trans (hA u v), fun z => ?_⟩
      obtain ⟨p, q, e⟩ := zA (S z)
      exact ⟨p, q, fun u => (hS _ _).trans (e u)⟩
    · exact ⟨B, _, _, h, k, hB, fun z => ⟨z.1.1, -z.1.2, fun u => by grind [hd, B]⟩⟩
  refine ⟨fun t => L ((1 - t) * a + t * b), by simp, by simp, fun s _ t _ => ?_, fun z t ht => ?_⟩
  · rw [hL, hL, ← abs_mul, ← abs_neg]
    ring_nf
  obtain ⟨p, q, e⟩ := hz z
  simp only [e, hL]
  exact max_rec' (· ^ 2 ≤ _) (K ht (le_max_left _ _) (le_max_left _ _))
    (K ht (le_max_right _ _) (le_max_right _ _))

lemma mid (L : ℝ → T) (hL : ∀ u v, dist (L u) (L v) = |u - v|) :
    OMA.S_mo_116828.IsMidpoint (L 1) (L (-1)) (L 0) := by
  constructor <;> norm_num [hL]

end OMA_mo_116828

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116828.main) := by
  intro h
  obtain ⟨f, hf, hne⟩ := h _ OMA_mo_116828.had (OMA_mo_116828.B 0)
    (OMA_mo_116828.B 1) (by simp [OMA_mo_116828.B, Subtype.ext_iff])
  have h1 := hf _ _ _ (OMA_mo_116828.mid OMA_mo_116828.B OMA_mo_116828.hB)
  have h2 := hf _ _ _ (OMA_mo_116828.mid OMA_mo_116828.A OMA_mo_116828.hA)
  have h3 := hf _ _ _ (OMA_mo_116828.mid (fun u => OMA_mo_116828.S (OMA_mo_116828.A u)) fun u v =>
    (OMA_mo_116828.hS _ _).trans (OMA_mo_116828.hA u v))
  simp [OMA_mo_116828.A, OMA_mo_116828.B, OMA_mo_116828.S] at *
  exact hne (by linarith)
