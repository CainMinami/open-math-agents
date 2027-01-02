import OMAStatements.S_mo_331760_c2

open OMA.S_mo_331760_c2

namespace MO331760

def tri (x : ℝ) : Triangle := ⟨(0,0), (1,0), (x,1), by norm_num⟩

lemma independent {x y : ℝ} (h : Similar (tri x) (tri y)) : x = y := by
  rcases h with ⟨s, _, hab, hac, hbc⟩
  norm_num [tri, sqDist] at hab hac hbc
  subst s
  linarith

lemma first (x : ℝ) : Output .first (tri x) (1,0) := by
  refine ⟨1, ⟨?_, ?_⟩, ⟨-1, ?_, by norm_num⟩, ?_⟩
  · norm_num [hits, tri, linePoint, sqDist]
  · intro t ht
    norm_num [hits, tri, linePoint, sqDist] at ht
    rcases ht with h | h <;> linarith
  · norm_num [hits, tri, linePoint, sqDist]
  · norm_num [tri, linePoint]

lemma roots (x t : ℝ) : t ∈ hits .third (tri x) ↔ t = 1 ∨ t = 2*x-1 := by
  simp [hits, tri, linePoint, sqDist]
  constructor
  · intro h
    have hz : (t-1)*(t-(2*x-1)) = 0 := by linarith
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · rintro (rfl | rfl) <;> ring

lemma third (x : ℝ) (hx : x < 1) : Output .third (tri x) (1,0) := by
  refine ⟨1, ⟨(roots x 1).2 (.inl rfl), ?_⟩,
    ⟨2*x-1, (roots x _).2 (.inr rfl), by linarith⟩, by norm_num [linePoint, tri]⟩
  intro t ht
  rcases (roots x t).1 ht with h | h <;> linarith

lemma different : Output .third (tri 2) (3,0) := by
  refine ⟨3, ⟨(roots 2 3).2 (.inr (by norm_num)), ?_⟩,
    ⟨1, (roots 2 1).2 (.inl rfl), by norm_num⟩, by norm_num [linePoint, tri]⟩
  intro t ht
  rcases (roots 2 t).1 ht with h | h <;> linarith

end MO331760

open MO331760

theorem OMA.solution : type_of% @OMA.S_mo_331760_c2.main := by
  rintro ⟨m, h⟩
  have bad := h .first .third (fun i => tri (-(i.val : ℝ)))
  have eq := bad (by
    intro i j hij hs
    apply hij
    apply Fin.ext
    have he := neg_injective (independent hs)
    exact_mod_cast he) (fun i => ⟨_, first _, third _ (by
      have : (0 : ℝ) ≤ i.val := by positivity
      linarith)⟩) _ _ _ (first 2) different
  norm_num at eq
