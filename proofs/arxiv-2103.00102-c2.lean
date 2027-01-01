import OMAStatements.S_arxiv_2103_00102_c2
import Mathlib

namespace C2Proof_2103_00102

open OMA.S_arxiv_2103_00102_c2 Set Topology

/-- A point of `Ec` other than `0`. -/
noncomputable def one : Ec := ⟨lp.single 2 0 (1 : ℝ), fun n => by
  by_cases h : n = 0
  · right; refine ⟨0, ?_⟩; subst h; rw [lp.single_apply_self]; norm_num
  · left; rw [lp.single_apply_ne _ _ _ h]⟩

theorem one_ne : one ≠ Ec.zero := by
  intro h
  have := congrArg (fun x : Ec => (x.1 : ℕ → ℝ) 0) h
  simp only [one, Ec.zero, lp.single_apply_self] at this
  norm_num at this

def F (N : ℕ) : Set SigmaEc := {x | ∀ n, N ≤ n → x.1 n = Ec.zero}

theorem F_closed (N : ℕ) : IsClosed (F N) := by
  have : F N = ⋂ n ∈ {n | N ≤ n}, {x : SigmaEc | x.1 n = Ec.zero} := by
    ext x; simp [F]
  rw [this]
  refine isClosed_biInter fun n _ => ?_
  exact isClosed_eq ((continuous_apply n).comp continuous_subtype_val) continuous_const

theorem F_interior (N : ℕ) : interior (F N) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_interior.1 hx
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
  obtain ⟨I, u, hu, hIV⟩ := isOpen_pi_iff.1 hVo x.1 hxU
  obtain ⟨K, hK⟩ := x.2
  let M := N + K + I.sup id + 1
  have hMI : M ∉ I := by
    intro h
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  let y : SigmaEc := ⟨Function.update x.1 M one, ⟨M + 1 + K, fun n hn => by
    rw [Function.update_of_ne (by omega)]; exact hK n (by omega)⟩⟩
  have hyV : y.1 ∈ V := by
    apply hIV
    intro a ha
    have : a ≠ M := fun h => hMI (h ▸ ha)
    simp only [y, Function.update_of_ne this]
    exact (hu a ha).2
  have hyF := hUsub hyV
  have := hyF M (by omega)
  simp only [y, Function.update_self] at this
  exact one_ne this

theorem not_baire_sigma : ¬ BaireSpace SigmaEc := by
  intro hB
  have hU : ⋃ N, F N = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := x.2; exact ⟨N, hN⟩
  have hd := dense_iUnion_interior_of_closed F_closed hU
  simp only [F_interior, iUnion_empty] at hd
  have x0 : SigmaEc := ⟨fun _ => Ec.zero, ⟨0, fun _ _ => rfl⟩⟩
  have := hd.nonempty_iff.2 ⟨x0⟩
  exact this.ne_empty rfl

theorem not_baire_prod : ¬ BaireSpace (ℚ × Ec) := by
  intro hB
  let G : ℚ → Set (ℚ × Ec) := fun q => {q} ×ˢ univ
  have hc : ∀ q, IsClosed (G q) := fun q => isClosed_singleton.prod isClosed_univ
  have hU : ⋃ q, G q = univ := by
    ext x; simp [G]
  have hd := dense_iUnion_interior_of_closed hc hU
  have hi : ∀ q, interior (G q) = ∅ := by
    intro q
    simp only [G, interior_prod_eq, interior_singleton, empty_prod]
  simp only [hi, iUnion_empty] at hd
  have := hd.nonempty_iff.2 ⟨((0 : ℚ), Ec.zero)⟩
  exact this.ne_empty rfl

end C2Proof_2103_00102

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102_c2.main :=
  ⟨C2Proof_2103_00102.not_baire_sigma, C2Proof_2103_00102.not_baire_prod⟩
