import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R4
import Mathlib

/- Every graph on `Fin (n + 1)` with a path dominating all vertices has a graceful labeling with `0`
at the start of the path. Induction: delete an off-path neighbour `w` of `p 0` and label it `n`;
if there is none, delete `p 0`, label it `n` and complement. -/

private lemma grace (n : ℕ) :
    ∀ (T : SimpleGraph (Fin (n + 1))) (m : ℕ) (p : Fin (m + 1) → Fin (n + 1)), p.Injective →
      (∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ)) →
      (∀ v, (∃ i, v = p i) ∨ ∃ i, T.Adj v (p i)) →
      ∃ l : Fin (n + 1) ≃ Fin (n + 1), l (p 0) = 0 ∧
        ∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ u v, T.Adj u v ∧ (l u).val + d = (l v).val := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ => ⟨Equiv.refl _, Subsingleton.elim (α := Fin 1) _ _, by omega⟩
  | succ k ih =>
    intro T m p hp hadj hcov
    have key : ∀ u m (q : Fin (m + 1) → Fin (k + 2)), q.Injective → (∀ i, q i ≠ u) →
        (∀ i : Fin m, T.Adj (q i.castSucc) (q i.succ)) →
        (∀ v ≠ u, (∃ i, v = q i) ∨ ∃ i, T.Adj v (q i)) → T.Adj (q 0) u →
        ∃ l : Fin (k + 2) ≃ Fin (k + 2), l (q 0) = 0 ∧ l u = Fin.last _ ∧
          ∀ d : ℕ, 1 ≤ d → d ≤ k + 1 → ∃ x y, T.Adj x y ∧ (l x).val + d = (l y).val := by
      intro u m q hq hu hqadj hqcov h
      choose r hr using fun i => Fin.exists_succAbove_eq (hu i)
      obtain ⟨s, h0, hd⟩ := ih (T.comap u.succAbove) m r
        (fun i j e => hq (by rw [← hr, ← hr, e])) (fun i => by simpa [hr] using hqadj i)
        (fun v => (hqcov _ (u.succAbove_ne v)).imp
          (fun ⟨i, e⟩ => ⟨i, u.succAbove_right_injective (e.trans (hr i).symm)⟩)
          fun ⟨i, e⟩ => ⟨i, by simpa [hr]⟩)
      let l := (finSuccEquiv' u).trans (s.optionCongr.trans finSuccEquivLast.symm)
      have hl : ∀ x, l (u.succAbove x) = (s x).castSucc := by simp [l]
      have hlu : l u = Fin.last _ := by simp [l]
      have hq0 : l (q 0) = 0 := by rw [← hr, hl, h0, Fin.castSucc_zero]
      refine ⟨l, hq0, hlu, fun d h1 h2 => ?_⟩
      obtain rfl | h2 := h2.eq_or_lt
      · exact ⟨_, _, h, by simp [hq0, hlu]⟩
      · obtain ⟨x, y, hxy, e⟩ := hd d h1 (by omega)
        exact ⟨_, _, hxy, by simpa [hl]⟩
    by_cases hleaf : ∃ w, (∀ i, w ≠ p i) ∧ T.Adj (p 0) w
    · obtain ⟨w, hw, h0w⟩ := hleaf
      obtain ⟨l, h0, -, hd⟩ := key w m p hp (fun i => (hw i).symm) hadj (fun v _ => hcov v) h0w
      exact ⟨l, h0, hd⟩
    · push Not at hleaf
      cases m with
      | zero =>
        obtain ⟨v, hv⟩ := exists_ne (p 0)
        have h : ∀ i : Fin 1, v ≠ p i := Fin.forall_fin_one.2 hv
        exact (hleaf v h (Fin.exists_fin_one.1
          ((hcov v).resolve_left fun ⟨i, e⟩ => h i e)).symm).elim
      | succ m =>
        obtain ⟨l, -, h0, hd⟩ := key (p 0) m (p ∘ Fin.succ) (hp.comp (Fin.succ_injective _))
          (fun i => hp.ne i.succ_ne_zero) (fun i => hadj i.succ) (fun v hv => by
            have h1 : ∀ i, v = p i → ∃ j : Fin (m + 1), v = p j.succ :=
              Fin.cases (fun e => (hv e).elim) fun j e => ⟨j, e⟩
            obtain ⟨i, e⟩ | ⟨i, e⟩ := hcov v
            · exact .inl (h1 i e)
            · cases i using Fin.cases with
              | zero => exact .inl (by_contra fun h2 => hleaf v (fun i e => h2 (h1 i e)) e.symm)
              | succ i => exact .inr ⟨i, e⟩) (hadj 0).symm
        refine ⟨l.trans Fin.revPerm, by simp [h0], fun d h1 h2 => ?_⟩
        obtain ⟨x, y, hxy, e⟩ := hd d h1 h2
        exact ⟨y, x, hxy.symm, by simp; omega⟩

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R4.H1 := by
  intro n T _ ⟨m, p, hm, hp, hadj, hcov⟩
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨l, -, hd⟩ := grace n T m p hp (fun i => hadj i.castSucc (Nat.succ_lt_succ i.2)) hcov
  refine ⟨l.toEmbedding.trans (Fin.castLEEmb (by omega)), fun d h1 h2 => ?_⟩
  obtain ⟨u, v, huv, h⟩ := hd d h1 h2
  refine ⟨u, v, huv, ?_⟩
  change ((l u).val + d) % (2 * n + 1) = (l v).val
  rw [h, Nat.mod_eq_of_lt (by omega)]
