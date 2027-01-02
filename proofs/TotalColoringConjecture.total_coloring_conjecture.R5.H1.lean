import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R5
import Mathlib

/-
Behzad–Chartrand–Cooper (1967) / König (1916): Total Colouring of Bipartite Graphs

Proves `TotalColoringConjecture.total_coloring_conjecture.R5.H1`.

1. `konig` (König 1916): a bipartite graph of maximum degree at most `Δ` has a proper edge
   `Δ`-colouring. Induction on the graph: delete an edge `u₀v₀`, take a colour `α` missing at `u₀`
   and `β` missing at `v₀`, and swap `α, β` on the set `S` reached from `v₀` by walks that leave
   `v₀`'s side along `α` and the other side along `β`. `S` is closed under edges coloured `α` or `β`
   and does not contain `u₀`, so after the swap `α` is free at both ends.
2. Behzad–Chartrand–Cooper: add two vertex colours according to the bipartition.
-/

section
open SimpleGraph Finset Relation

/-- König's edge-colouring theorem, for every subgraph `H` of the bipartite graph `G`. -/
private lemma konig {n Δ : ℕ} (f : Fin n → Bool) (hΔ : 0 < Δ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hbip : ∀ u v, G.Adj u v → f u ≠ f v) (hdeg : ∀ v, G.degree v ≤ Δ)
    (H : SimpleGraph (Fin n)) : H ≤ G → ∃ c : Sym2 (Fin n) → Fin Δ,
      ∀ u v w, H.Adj u v → H.Adj u w → c s(u, v) = c s(u, w) → v = w := by
  classical
  induction H using WellFoundedLT.induction with
  | _ H ih =>
  intro hH
  by_cases h0 : H = ⊥
  · exact ⟨fun _ => ⟨0, hΔ⟩, by simp [h0]⟩
  obtain ⟨u₀, v₀, huv₀⟩ := ne_bot_iff_exists_adj.mp h0
  let H' := H.deleteEdges {s(u₀, v₀)}
  have hle : H' ≤ H := deleteEdges_le _
  obtain ⟨c, hc⟩ := ih H' (hle.lt_of_ne fun h => by rw [← h] at huv₀; simp [H'] at huv₀) (hle.trans hH)
  have miss : ∀ u v, H.Adj u v → s(u, v) = s(u₀, v₀) → ∃ a, ∀ w, H'.Adj u w → c s(u, w) ≠ a := by
    intro u v huv e
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
      (s := ((G.neighborFinset u).erase v).image fun w => c s(u, w))
      (card_image_le.trans_lt <| (card_erase_lt_of_mem (by simpa using hH huv)).trans_le <|
        (hdeg u).trans_eq (by simp))
    exact ⟨a, fun w hw h => ha <| mem_image.mpr
      ⟨w, mem_erase.mpr ⟨fun hwv => hw.2 ⟨hwv ▸ e, hw.ne⟩, by simpa using hH hw.1⟩, h⟩⟩
  obtain ⟨α, hα⟩ := miss u₀ v₀ huv₀ rfl
  obtain ⟨β, hβ⟩ := miss v₀ u₀ huv₀.symm Sym2.eq_swap
  have hb : ∀ a b : Bool, a ≠ b → ∀ c, (a = c ↔ ¬b = c) := by decide
  let R x y := H'.Adj x y ∧ c s(x, y) = if f x = f v₀ then α else β
  let S := ReflTransGen R v₀
  have step : ∀ x y, S x → H'.Adj x y → c s(x, y) = α ∨ c s(x, y) = β → S y := by
    intro x y hx hxy h
    by_cases hR : R x y
    · exact hx.tail hR
    obtain e | ⟨z, hz, hzx, e⟩ := hx.cases_tail
    · subst e
      exact (hR ⟨hxy, by simpa using h.resolve_right (hβ y hxy)⟩).elim
    · simp only [hb _ _ (hbip _ _ (hH (hle hzx))) (f v₀), ite_not] at e
      rw [Sym2.eq_swap] at e
      refine hc x y z hxy hzx.symm ?_ ▸ hz
      simp only [R, hxy, true_and] at hR
      rw [e]
      split_ifs at hR ⊢
      exacts [h.resolve_left hR, h.resolve_right hR]
  let c₁ e := if ∃ x ∈ e, S x then Equiv.swap α β (c e) else c e
  have key : ∀ u w, H'.Adj u w → c₁ s(u, w) = (if S u then Equiv.swap α β else 1) (c s(u, w)) := by
    intro u w h
    have : S w → c s(u, w) = α ∨ c s(u, w) = β → S u := fun hw hc =>
      step w u hw h.symm (by rwa [Sym2.eq_swap])
    by_cases hu : S u <;> simp [c₁, hu]
    exact fun hw => Equiv.swap_apply_of_ne_of_ne (fun e => hu (this hw (.inl e)))
      fun e => hu (this hw (.inr e))
  have hu₀ : ¬S u₀ := fun h => by
    obtain e | ⟨z, -, hzu, e⟩ := h.cases_tail
    · exact huv₀.ne e
    · rw [if_pos ((hb _ _ (hbip _ _ (hH (hle hzu))) _).mpr (hbip _ _ (hH huv₀))), Sym2.eq_swap] at e
      exact hα z hzu.symm e
  have hmiss : ∀ x y w, s(x, y) = s(u₀, v₀) → H'.Adj x w → c₁ s(x, w) ≠ α := by
    intro x y w e h
    rw [key x w h]
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := Sym2.eq_iff.mp e
    · rw [if_neg hu₀]; exact hα w h
    · rw [if_pos (show S _ from .refl), Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      exact hβ w h
  refine ⟨fun e => if e = s(u₀, v₀) then α else c₁ e, fun u v w hv hw e => ?_⟩
  have h' : ∀ y, H.Adj u y → s(u, y) ≠ s(u₀, v₀) → H'.Adj u y := fun y a b => ⟨a, fun h => b h.1⟩
  dsimp only at e
  split_ifs at e with h1 h2 h2
  · exact Sym2.congr_right.mp (h1.trans h2.symm)
  · exact (hmiss u v w h1 (h' w hw h2) e.symm).elim
  · exact (hmiss u w v h2 (h' v hv h1) e).elim
  · rw [key u v (h' v hv h1), key u w (h' w hw h2)] at e
    exact hc u v w (h' v hv h1) (h' w hw h2) (Equiv.injective _ e)

end

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R5.H1 := by
  intro n G _ _ h3 ⟨f, hf⟩
  obtain ⟨c, hc⟩ := konig f (show 0 < G.maxDegree by omega) G hf G.degree_le_maxDegree G le_rfl
  refine Nat.sInf_le ⟨Sum.elim (fun v => Fin.natAdd _ (finTwoEquiv.symm (f v))) fun e => (c e.1).castAdd 2,
    fun u v h e => hf u v h (finTwoEquiv.symm.injective (Fin.natAdd_injective _ _ e)), ?_, fun v e _ h =>
      ((Fin.castAdd_lt _ _).trans_le (Fin.le_coe_natAdd _ _)).ne' (congrArg Fin.val h)⟩
  rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hne ⟨w, hw₁, hw₂⟩ e
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hw₁
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hw₂
  obtain rfl := hc w x y h₁ h₂ (Fin.castAdd_injective _ _ e)
  exact hne rfl
