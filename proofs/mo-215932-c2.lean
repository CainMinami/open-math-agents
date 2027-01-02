import OMAStatements.S_mo_215932_c2
import Mathlib

open OMA.S_mo_215932_c2

namespace W6Nielsen

variable {G : Type} [Group G]

lemma map_conj (g x : G) :
    (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (g * x * g⁻¹) := by
  rw [MonoidHom.map_zpowers]; rfl

/-- The invariant relation. -/
def Inv (p q : G × G) : Prop :=
  Subgroup.closure {p.1, p.2} = Subgroup.closure {q.1, q.2} ∧
    ∃ g : G, Subgroup.zpowers (g * bracket p.1 p.2 * g⁻¹) = Subgroup.zpowers (bracket q.1 q.2)

lemma inv_symm {p q : G × G} (h : Inv p q) : Inv q p := by
  obtain ⟨h1, g, h2⟩ := h
  refine ⟨h1.symm, g⁻¹, ?_⟩
  have := congrArg (fun H : Subgroup G => H.map (MulAut.conj g⁻¹).toMonoidHom) h2
  simp only [map_conj] at this
  rw [← this]; congr 1; group

lemma inv_trans {p q r : G × G} (h : Inv p q) (h' : Inv q r) : Inv p r := by
  obtain ⟨h1, g, h2⟩ := h
  obtain ⟨h1', g', h2'⟩ := h'
  refine ⟨h1.trans h1', g' * g, ?_⟩
  have := congrArg (fun H : Subgroup G => H.map (MulAut.conj g').toMonoidHom) h2
  simp only [map_conj] at this
  rw [← h2', ← this]; congr 1; group

lemma closure_inv (a b : G) : Subgroup.closure {a, b} = Subgroup.closure {a⁻¹, b} := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · simpa using (Subgroup.closure {x⁻¹, b}).inv_mem
        (Subgroup.subset_closure (show x⁻¹ ∈ ({x⁻¹, b} : Set G) by simp))
    · exact Subgroup.subset_closure (by simp)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact (Subgroup.closure {a, b}).inv_mem (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)

lemma closure_mul (a b : G) : Subgroup.closure {a, b} = Subgroup.closure {a * b, b} := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · have h1 : x * b ∈ Subgroup.closure {x * b, b} := Subgroup.subset_closure (by simp)
      have h2 : b ∈ Subgroup.closure {x * b, b} := Subgroup.subset_closure (by simp)
      simpa using (Subgroup.closure {x * b, b}).mul_mem h1 ((Subgroup.closure {x * b, b}).inv_mem h2)
    · exact Subgroup.subset_closure (by simp)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact (Subgroup.closure {a, b}).mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)

lemma move_inv {p q : G × G} (h : NielsenMove p q) : Inv p q := by
  cases h with
  | swap a b =>
    refine ⟨by simp [Set.pair_comm], 1, ?_⟩
    have : bracket b a = (bracket a b)⁻¹ := by simp only [bracket]; group
    simp [this]
  | inv a b =>
    refine ⟨closure_inv a b, a⁻¹, ?_⟩
    have : bracket a⁻¹ b = a⁻¹ * (bracket a b)⁻¹ * a⁻¹⁻¹ := by simp only [bracket]; group
    rw [this, ← map_conj, ← map_conj, Subgroup.zpowers_inv]
  | mul a b =>
    refine ⟨closure_mul a b, 1, ?_⟩
    have : bracket (a * b) b = bracket a b := by simp only [bracket]; group
    simp [this]

lemma equiv_inv {p q : G × G} (h : NielsenEquiv p q) : Inv p q := by
  induction h with
  | rel _ _ h => exact move_inv h
  | refl p => exact ⟨rfl, 1, by simp⟩
  | symm _ _ _ ih => exact inv_symm ih
  | trans _ _ _ _ _ ih ih' => exact inv_trans ih ih'

end W6Nielsen

theorem OMA.solution : type_of% @OMA.S_mo_215932_c2.main := by
  intro G _ p q h
  obtain ⟨h1, g, h2⟩ := W6Nielsen.equiv_inv h
  have h3 : (Subgroup.zpowers (bracket p.1 p.2)).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (bracket q.1 q.2) := by rw [W6Nielsen.map_conj, h2]
  refine ⟨h1, ⟨g, h3⟩, ?_⟩
  have e := congrArg (fun K : Subgroup G => Nat.card K) h3
  rwa [Subgroup.card_map_of_injective (MulAut.conj g).injective, Nat.card_zpowers, Nat.card_zpowers] at e
