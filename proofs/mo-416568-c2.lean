import OMAStatements.S_mo_416568_c2

open OMA.S_mo_416568_c2

namespace MO416568

variable {m n : ℕ}

private theorem expanded (t : Tri m) : Encodes (run (expand m) t) (graph t) := by
  intro i j
  change _ ↔ (∃ h : i < j, t ⟨(i,j), h⟩ = true) ∨
    (∃ h : j < i, t ⟨(j,i), h⟩ = true)
  rcases lt_trichotomy i j with h | h | h
  · simp [run, expand, h, not_lt_of_ge h.le]
  · subst j
    simp [run, expand]
  · simp [run, expand, h, not_lt_of_ge h.le]

private theorem restore {w : Word m} {H : Graph m} (hw : Encodes w H) :
    run (expand m) (run (pack m) w) = w := by
  funext p
  obtain ⟨i,j⟩ := p
  apply Bool.eq_iff_iff.mpr
  rcases lt_trichotomy i j with h | h | h
  · simp [run, expand, pack, h]
  · subst j
    rw [hw i i]
    simp [run, expand]
  · rw [hw i j]
    simp only [run, expand, pack, dif_neg (not_lt_of_ge h.le), dif_pos h]
    exact (hw j i).trans (SimpleGraph.adj_comm H j i)

private theorem answer (G : Graph m) (t : Tri m) :
    Reconstructed G t ↔ Decoded G (run (expand m) t) := by
  refine ⟨fun ht => ⟨graph t, expanded t, ht⟩, ?_⟩
  rintro ⟨H, h, iso⟩
  have e : graph t = H := by
    ext i j
    exact ((expanded t) i j).symm.trans (h i j)
  unfold Reconstructed
  rwa [e]

private theorem cards (G : Graph (n+1)) (D : Fin (n+1) → Tri n) :
    Deck G D ↔ Channel G (run (expand n) ∘ D) := by
  constructor
  · rintro ⟨σ, hs⟩
    refine ⟨σ, fun k => ?_⟩
    obtain ⟨e⟩ := hs k
    exact ⟨e.toEquiv, fun i j => (expanded (D k) i j).trans (e.map_rel_iff).symm⟩
  · rintro ⟨σ, hs⟩
    refine ⟨σ, fun k => ?_⟩
    obtain ⟨π, hp⟩ := hs k
    exact ⟨{ toEquiv := π
             map_rel_iff' := by
               intro i j
               exact (hp i j).symm.trans (expanded (D k) i j) }⟩

private theorem input {G : Graph (n+1)} {W : Fin (n+1) → Word n}
    (h : Channel G W) (H : Graph (n+1)) :
    Channel H W ↔ Deck H (run (pack n) ∘ W) := by
  obtain ⟨σ, hs⟩ := h
  have he : run (expand n) ∘ (run (pack n) ∘ W) = W := by
    funext k
    obtain ⟨π, hp⟩ := hs k
    exact restore (H := (card G (σ k)).comap π) hp
  rw [cards, he]

private theorem output {G : Graph m} {w : Word m} (h : Decoded G w) :
    Reconstructed G (run (pack m) w) := by
  rw [answer]
  obtain ⟨H, hw, iso⟩ := h
  rw [restore hw]
  exact ⟨H, hw, iso⟩

private theorem packBound (m : ℕ) : steps (pack m) ≤ m^2 := by
  have h : Fintype.card (Upper m) ≤ Fintype.card (Pos m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa [steps, Pos, sq] using h

private theorem expandCost (m : ℕ) : steps (expand m) = m^2 := by
  simp [steps, Pos, sq]

end MO416568

open MO416568

theorem OMA.solution : type_of% @OMA.S_mo_416568_c2.main := by
  intro n _
  have bound : (n+1) * n^2 + (n+1)^2 ≤ 2 * (n+1)^3 := by
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2)]
  refine ⟨?_, ?_, ?_, ?_, fun G =>
    ⟨fun _ h => input h, answer G, cards G, fun _ h => output h⟩⟩
  · rw [expandCost]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (packBound n)) _) bound
  · rw [expandCost]
    exact le_trans (Nat.add_le_add_left (packBound (n+1)) _) bound
  · intro rc G W h solve
    exact (answer G _).mp (solve _ ((input h G).mp h))
  · intro dec G D h solve
    exact output (solve _ ((cards G D).mp h))
