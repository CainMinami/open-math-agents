import OMAStatements.S_arxiv_2112_00357_c2
import Mathlib

namespace KentC2112

open OMA.S_arxiv_2112_00357_c2

def bound {C : Type} : Fm C → ℕ
  | .var n => n + 1
  | .falsum _ => 0
  | .neg a => bound a
  | .conj a b => max (bound a) (bound b)
  | .disj a b => max (bound a) (bound b)

lemma val_both (v : ℕ → Fin 3) (a : Fm Empty) (h : ∀ n < bound a, v n = 1) : val v a = 1 := by
  induction a with
  | var n => exact h n (by simp [bound])
  | falsum e => exact e.elim
  | neg a ih => simp only [val, ih h]; decide
  | conj a b iha ihb =>
    simp only [val, iha fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _)),
      ihb fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _))]; decide
  | disj a b iha ihb =>
    simp only [val, iha fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _)),
      ihb fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _))]; decide

lemma lp_finite (Γ : Set (Fm Empty)) (hΓ : Γ.Finite) : ¬ ∀ c, LP Empty Γ c := by
  intro h
  obtain ⟨N, hN⟩ := (hΓ.image bound).bddAbove
  have := h (.var N) (fun n => if n < N then 1 else 0) (fun a ha => by
    rw [val_both _ a fun n hn => by
      simp [lt_of_lt_of_le hn (hN (Set.mem_image_of_mem _ ha))]]
    decide)
  simp [val] at this

lemma classical_val {C : Type} (v : ℕ → Fin 3) (h : ∀ n, v n = 0 ∨ v n = 2) (a : Fm C) :
    val v a = 0 ∨ val v a = 2 := by
  induction a with
  | var n => exact h n
  | falsum e => exact Or.inl rfl
  | neg a ih => rcases ih with h | h <;> simp only [val, h] <;> decide
  | conj a b iha ihb => rcases iha with h | h <;> rcases ihb with h' | h' <;> simp only [val, h, h'] <;> decide
  | disj a b iha ihb => rcases iha with h | h <;> rcases ihb with h' | h' <;> simp only [val, h, h'] <;> decide

end KentC2112

open OMA.S_arxiv_2112_00357_c2 KentC2112 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_00357_c2.main := by
  refine ⟨fun L d => ⟨?_, ?_⟩, ⟨⟨.var 0, fun b => lp_finite _ (Set.toFinite _)⟩, lp_finite⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩ neg
    exact ⟨a, ha (neg a)⟩
  · intro h
    by_contra hn
    unfold NF at hn
    push Not at hn
    choose neg hneg using hn
    obtain ⟨a, ha⟩ := h neg
    exact ha (hneg a)
  · refine ⟨.var 0, fun h => ?_⟩
    have := h (.falsum ()) (fun _ => 1) (by
      intro a ha
      rcases ha with rfl | rfl <;> simp only [val] <;> decide)
    exact this rfl
  · rintro ⟨a, ha⟩
    exact ha (.falsum ()) fun c v hv => absurd rfl (hv (.falsum ()) (by simp))
  · rintro C ⟨a, ha⟩
    refine ha (.neg a) fun c v hv hΓ => ?_
    have h1 := hΓ a (by simp)
    have h2 := hΓ (.neg a) (by simp)
    simp only [val, h1] at h2
    exact absurd h2 (by decide)
