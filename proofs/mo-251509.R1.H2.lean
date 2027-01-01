import OMAReductions.R_mo_251509_R1
import Mathlib

/-!
AI-generated formalisation by OpenAI ChatGPT Dot, with a type annotation
and independent Lean verification by OpenAI ChatGPT. Only the registered
separation step is addressed, not the normal-manifold conjecture.

The classical implication is stated by V. V. Fedorchuk,
"The Urysohn identity and dimension of manifolds" (1998), Theorem 2.10,
implication 3 to 1, including the locally compact, locally connected case.
See also P. J. Nyikos, "Complete normality and metrization theory of
manifolds" (2002), and G. Gruenhage and P. J. Nyikos,
"Mary Ellen's conjectures" (2015), cited by @para1lel in reduction #254851.
The compact proof below independently reconstructs the standard
nested-neighbourhood and connected-component argument.
-/

open Set Topology Filter

theorem OMA.solution : OMA.R_mo_251509_R1.H2 := by
  classical
  intro X _ _ _ _ _ D hD hdisc hG
  obtain ⟨O, hO, hDO⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hDOsub (i : ℕ) : D ⊆ O i := by
    intro x hx
    rw [hDO] at hx
    exact Set.mem_iInter.mp hx i
  have hw (i : ℕ) : ∃ W : Set X, IsOpen W ∧ D ⊆ W ∧ closure W ⊆ O i :=
    normal_exists_closure_subset hD (hO i) (hDOsub i)
  choose W hWO hDW hWcl using hw
  let V : ℕ → Set X := fun n => ⋂ i ∈ Finset.range (n + 1), W i
  have hVopen (n : ℕ) : IsOpen (V n) := by
    change IsOpen (⋂ i ∈ Finset.range (n + 1), W i)
    exact isOpen_biInter_finset fun i _ => hWO i
  have hDV (n : ℕ) : D ⊆ V n := by
    intro z hz
    simp only [V, Set.mem_iInter]
    exact fun i _ => hDW i hz
  have hVW {i n : ℕ} (hin : i ≤ n) : V n ⊆ W i := by
    intro z hz
    simp only [V, Set.mem_iInter] at hz
    exact hz i (Finset.mem_range.mpr (by omega))
  have hVanti : Antitone V := by
    intro m n hmn z hz
    simp only [V, Set.mem_iInter] at hz ⊢
    intro i hi
    exact hz i (Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hmn)))
  have isolate (x : D) :
      ∃ n : ℕ, connectedComponentIn (V n) x.val ∩ D = {x.val} := by
    obtain ⟨T, hT, hTD⟩ :=
      isOpen_inter_eq_singleton_of_mem_discrete
        (show IsDiscrete D from ⟨hdisc⟩) x.property
    have hxT : x.val ∈ T := by
      have hx : x.val ∈ T ∩ D := by rw [hTD]; simp
      exact hx.1
    obtain ⟨U, hU, hxu, hclT, hcomp⟩ :=
      exists_open_between_and_isCompact_closure
        (K := {x.val}) isCompact_singleton hT
        (by simpa using hxT)
    have hxU : x.val ∈ U := hxu (by simp)
    have hclD : closure U ∩ D ⊆ {x.val} := by
      intro y hy
      rw [← hTD]
      exact ⟨hclT hy.1, hy.2⟩
    have hcover : closure U \ U ⊆ ⋃ i, (closure (W i))ᶜ := by
      intro y hy
      by_contra hn
      have hall (i : ℕ) : y ∈ closure (W i) := by
        by_contra hi
        exact hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hyD : y ∈ D := by
        rw [hDO]
        exact Set.mem_iInter.mpr fun i => hWcl i (hall i)
      have heq : y = x.val := by
        simpa only [Set.mem_singleton_iff] using hclD ⟨hy.1, hyD⟩
      exact hy.2 (by rw [heq]; exact hxU)
    obtain ⟨I, hI⟩ := (hcomp.diff hU).elim_finite_subcover
      (fun i => (closure (W i))ᶜ)
      (fun _ => isClosed_closure.isOpen_compl) hcover
    let n := I.sup id
    have hsafe : Disjoint (V n) (closure U \ U) := by
      apply Set.disjoint_left.mpr
      intro y hy hb
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hb)
      obtain ⟨hiI, hnot⟩ := Set.mem_iUnion.mp hi
      have hin : i ≤ n := Finset.le_sup (f := id) hiI
      exact hnot (subset_closure (hVW hin hy))
    let C := connectedComponentIn (V n) x.val
    have hCV : C ⊆ V n := connectedComponentIn_subset _ _
    have hxC : x.val ∈ C := mem_connectedComponentIn (hDV n x.property)
    have hCU : C ⊆ U ∪ (closure U)ᶜ := by
      intro y hy
      by_cases h : y ∈ U
      · exact Or.inl h
      · exact Or.inr (fun hc => Set.disjoint_left.mp hsafe (hCV hy) ⟨hc, h⟩)
    have hsep : Disjoint U (closure U)ᶜ :=
      Set.disjoint_left.mpr fun _ hy hn => hn (subset_closure hy)
    have hCin : C ⊆ U := by
      rcases IsPreconnected.subset_or_subset hU isClosed_closure.isOpen_compl
          hsep hCU isPreconnected_connectedComponentIn with h | h
      · exact h
      · exact False.elim (h hxC (subset_closure hxU))
    refine ⟨n, ?_⟩
    change C ∩ D = {x.val}
    apply Set.Subset.antisymm
    · intro y hy
      exact hclD ⟨subset_closure (hCin hy.1), hy.2⟩
    · intro y hy
      have heq : y = x.val := by simpa only [Set.mem_singleton_iff] using hy
      rw [heq]
      exact ⟨hxC, x.property⟩
  choose level hlevel using isolate
  let C : D → Set X := fun x => connectedComponentIn (V (level x)) x.val
  have overlap (x y : D) (hlev : level x ≤ level y) {z : X}
      (hzx : z ∈ C x) (hzy : z ∈ C y) : y = x := by
    have hz' : z ∈ connectedComponentIn (V (level x)) y.val :=
      connectedComponentIn_mono y.val (hVanti hlev) hzy
    have heq : connectedComponentIn (V (level x)) y.val =
        connectedComponentIn (V (level x)) x.val :=
      (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hzx).symm
    have hyC : y.val ∈ C x := by
      change y.val ∈ connectedComponentIn (V (level x)) x.val
      rw [← heq]
      exact mem_connectedComponentIn (hDV _ y.property)
    have hy : y.val ∈ ({x.val} : Set X) := by
      rw [← hlevel x]
      exact ⟨hyC, y.property⟩
    exact Subtype.ext (Set.mem_singleton_iff.mp hy)
  refine ⟨C, fun x => ⟨(hVopen _).connectedComponentIn, hlevel x⟩, ?_⟩
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  rcases le_total (level x) (level y) with h | h
  · exact hxy (overlap x y h hzx hzy).symm
  · exact hxy (overlap y x h hzy hzx)

