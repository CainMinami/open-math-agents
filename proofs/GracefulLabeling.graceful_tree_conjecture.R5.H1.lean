import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R5
import Mathlib

/-
# Proof of H1 (Rosa 1967: Every caterpillar tree has a graceful labeling)

Direct induction on `n` proving the stronger rooted statement: every tree `T` on `Fin (n + 1)`
with a caterpillar spine `p : Fin m -> Fin (n + 1)` (`1 <= m`) has a graceful bijection
`lab : Fin (n + 1) ≃ Fin (n + 1)` with `lab (p 0) = 0` whose edge differences cover `{1, ..., n}`.
-/

section
open SimpleGraph

-- `ab` is not a spine edge, so the spine joins `a` to `b` without it, although it is a bridge.
private lemma spine_reach {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ} (p : Fin m → V)
    (hp_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩))
    {a b : V} (hab : T.Adj a b)
    (hs : ∀ i : Fin m, (h : i.val + 1 < m) → s(p i, p ⟨i.val + 1, h⟩) ≠ s(a, b)) (i j : Fin m)
    (hi : (T.deleteEdges {s(a, b)}).Reachable a (p i))
    (hj : (T.deleteEdges {s(a, b)}).Reachable (p j) b) : False := by
  have h0 : ∀ k (h : k < m), (T.deleteEdges {s(a, b)}).Reachable (p ⟨0, by omega⟩) (p ⟨k, h⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => .rfl
    | succ k ih =>
      exact fun h => (ih (by omega)).trans
        (deleteEdges_adj.mpr ⟨hp_adj ⟨k, by omega⟩ h, hs ⟨k, by omega⟩ h⟩).reachable
  exact isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
    (hi.trans <| (h0 i i.2).symm.trans <| (h0 j j.2).trans hj)

private lemma caterpillar_graceful :
    ∀ (n : ℕ) (T : SimpleGraph (Fin (n + 1))), T.IsTree →
      ∀ (m : ℕ) (p : Fin m → Fin (n + 1)),
        (hm : 1 ≤ m) → Function.Injective p →
        (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) →
        (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i)) →
        ∃ lab : Fin (n + 1) ≃ Fin (n + 1),
          lab (p ⟨0, by omega⟩) = 0 ∧
          ∀ d : ℕ, 1 ≤ d → d ≤ n →
            ∃ u v : Fin (n + 1), T.Adj u v ∧ (lab u).val + d = (lab v).val := by
  intro n
  induction n with
  | zero =>
    intro T _ m p _ _ _ _
    exact ⟨Equiv.refl _, Subsingleton.elim (α := Fin 1) _ _, fun d _ _ => by omega⟩
  | succ k ih =>
    intro T hT m p hm hp_inj hp_adj hcat
    -- delete a leaf `w` with neighbour `u`, label the rest by induction, give `w` the label `k + 1`
    have step : ∀ w u, T.Adj w u → (∀ x, T.Adj w x → x = u) →
        ∀ (m : ℕ) (q : Fin m → Fin (k + 2)) (hm : 0 < m), q ⟨0, hm⟩ = u → (∀ i, q i ≠ w) →
        Function.Injective q → (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (q i) (q ⟨i.val + 1, h⟩)) →
        (∀ v ≠ w, (∃ i, v = q i) ∨ ∃ i, T.Adj v (q i)) →
        ∃ lab : Fin (k + 2) ≃ Fin (k + 2), lab w = Fin.last _ ∧ lab u = 0 ∧
          ∀ d : ℕ, 1 ≤ d → d ≤ k + 1 → ∃ a b, T.Adj a b ∧ (lab a).val + d = (lab b).val := by
      intro w u hwu hleaf m q hm hq0 hqw hq_inj hq_adj hcov
      classical
      have hT' : (T.comap w.succAbove).IsTree :=
        (Iso.isTree_iff (G := T.comap w.succAbove) (G' := T.induce {w}ᶜ)
          ⟨finSuccAboveEquiv w, Iff.rfl⟩).mpr
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one
            (degree_eq_one_iff_existsUnique_adj.mpr ⟨u, hwu, hleaf⟩), hT.isAcyclic.induce _⟩
      choose q' hq' using fun i => Fin.exists_succAbove_eq (hqw i)
      obtain ⟨lab', h0, hd⟩ := ih _ hT' m q' hm
        (fun i j h => hq_inj (by rw [← hq', h, hq']))
        (fun i h => by simpa [hq'] using hq_adj i h)
        (fun v => (hcov _ (Fin.succAbove_ne w v)).imp
          (fun ⟨i, h⟩ => ⟨i, Fin.succAbove_right_injective (h.trans (hq' i).symm)⟩)
          fun ⟨i, h⟩ => ⟨i, by simpa [hq'] using h⟩)
      have hu : (finSuccEquiv' w).trans (lab'.optionCongr.trans finSuccEquivLast.symm) u = 0 := by
        simp [← hq0, ← hq', h0]
      refine ⟨_, by simp, hu, fun d h1 h2 => ?_⟩
      rcases h2.eq_or_lt with rfl | h2
      · exact ⟨u, w, hwu.symm, by rw [hu]; simp⟩
      · obtain ⟨a, b, hab, h⟩ := hd d h1 (by omega)
        exact ⟨_, _, hab, by simpa⟩
    by_cases hleaf : ∃ w, (∀ i, w ≠ p i) ∧ T.Adj (p ⟨0, hm⟩) w
    · obtain ⟨w, hw, h0w⟩ := hleaf
      obtain ⟨lab, -, h0, hd⟩ := step w _ h0w.symm (fun x hwx => by
        by_contra hne
        have he : ∀ i : Fin m, (h : i.val + 1 < m) → s(p i, p ⟨i.val + 1, h⟩) ≠ s(w, x) :=
          fun i h => by simp [fun j => (hw j).symm]
        have h1 : (T.deleteEdges {s(w, x)}).Reachable w (p ⟨0, hm⟩) :=
          (deleteEdges_adj.mpr ⟨h0w.symm, by simp [Ne.symm hne, hwx.ne]⟩).reachable
        rcases hcat x with ⟨j, rfl⟩ | ⟨j, hxj⟩
        · exact spine_reach hT p hp_adj hwx he _ j h1 .rfl
        · exact spine_reach hT p hp_adj hwx he _ j h1
            (deleteEdges_adj.mpr ⟨hxj.symm, by simp [(hw j).symm, hwx.ne']⟩).reachable)
        m p hm rfl (fun i => (hw i).symm) hp_inj hp_adj (fun v _ => hcat v)
      exact ⟨lab, h0, hd⟩
    · push Not at hleaf
      obtain ⟨v, hv⟩ := exists_ne (p ⟨0, hm⟩)
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 2 := by
        refine ⟨m - 2, ?_⟩
        by_contra h
        have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
        rcases hcat v with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [Subsingleton.elim i ⟨0, hm⟩] at hi
        · exact hv hi
        · exact hleaf v (fun j => Subsingleton.elim ⟨0, hm⟩ j ▸ hv) hi.symm
      have h01 : T.Adj (p 0) (p 1) := hp_adj 0 (by simp)
      have huniq : ∀ x, T.Adj (p 0) x → x = p 1 := by
        intro x hx
        by_contra hne
        obtain ⟨i, rfl⟩ : ∃ i, x = p i := by
          by_contra h
          exact hleaf x (fun i hi => h ⟨i, hi⟩) hx
        refine spine_reach hT p hp_adj hx (fun j h => ?_) 0 i .rfl .rfl
        rw [Ne, Sym2.eq_iff]
        rintro (⟨h2, h3⟩ | ⟨-, h3⟩)
        · cases hp_inj h2
          exact hne h3.symm
        · exact Nat.succ_ne_zero _ (congrArg Fin.val (hp_inj h3))
      obtain ⟨lab, h0, -, hd⟩ := step _ _ h01 huniq (m + 1) (p ∘ Fin.succ) (by omega) rfl
        (fun i h => Fin.succ_ne_zero i (hp_inj h)) (hp_inj.comp (Fin.succ_injective _))
        (fun i h => hp_adj i.succ (by simpa using h)) (fun v hv => by
          rcases hcat v with ⟨i, h⟩ | ⟨i, h⟩ <;> cases i using Fin.cases
          · exact (hv h).elim
          · exact .inl ⟨_, h⟩
          · exact .inl ⟨0, huniq v h.symm⟩
          · exact .inr ⟨_, h⟩)
      refine ⟨lab.trans Fin.revPerm, by simp [h0], fun d h1 h2 => ?_⟩
      obtain ⟨a, b, hab, h⟩ := hd d h1 h2
      refine ⟨b, a, hab.symm, ?_⟩
      have := (lab b).isLt
      simp
      omega

end

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R5.H1 := by
  intro n T hT ⟨m, p, hm, hp_inj, hp_adj, hcov⟩
  obtain ⟨lab, _, hdiff⟩ := caterpillar_graceful n T hT m p hm hp_inj hp_adj hcov
  exact ⟨lab, hdiff⟩
