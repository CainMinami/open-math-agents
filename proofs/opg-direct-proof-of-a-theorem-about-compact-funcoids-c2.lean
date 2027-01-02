import OMAStatements.S_opg_direct_proof_of_a_theorem_about_compact_funcoids_c2

open OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids_c2
open Filter Set

namespace CompactFuncoidProof

variable {A : Type} {δ : Set A → Set A → Prop} {g : Filter (A × A)}

lemma liftDiag (e : fcdOfRld g = δ) (r : FcdReflexive δ) : DiagonalLift δ g := by
  intro b hb
  refine ⟨Ultrafilter.mem_map.mpr (mem_of_superset univ_mem fun _ _ => rfl), ?_⟩
  intro i hi X hX Y hY
  rcases hi with h | h
  · subst i
    have hx : Prod.fst ⁻¹' X ∈ (b : Filter (A × A)) := hX
    have hy : Prod.fst ⁻¹' Y ∈ (b : Filter (A × A)) := hY
    obtain ⟨p, hp, hq⟩ := Filter.nonempty_of_mem (inter_mem hx hy)
    exact r X Y ⟨p.1, hp, hq⟩
  · change i = Prod.snd at h
    subst i
    rw [← e]
    intro V hV
    have hx : Prod.fst ⁻¹' X ∈ (b : Filter (A × A)) := hX
    have hy : Prod.snd ⁻¹' Y ∈ (b : Filter (A × A)) := hY
    obtain ⟨p, hp, hq⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem hx hy) (hb hV))
    exact ⟨p, hp, hq⟩

lemma shrink (h : rldComp g (rldInv g) ≤ g) : Shrinks g := by
  intro U hU
  have hu : GenerateSets {K | ∃ F ∈ rldInv g, ∃ G ∈ g, K = relComp G F} U := h hU
  clear hU
  induction hu with
  | basic ht =>
    obtain ⟨F, hf, G, hg, rfl⟩ := ht
    exact ⟨Prod.swap ⁻¹' F ∩ G, inter_mem (mem_map.mp hf) hg,
      fun x _ _ hy hz => ⟨x, hy.1, hz.2⟩⟩
  | univ => exact ⟨univ, univ_mem, fun _ _ _ _ _ => trivial⟩
  | superset _ hs ih =>
    obtain ⟨V, hv, hv'⟩ := ih
    exact ⟨V, hv, fun x y z hy hz => hs (hv' x y z hy hz)⟩
  | inter _ _ ih ik =>
    obtain ⟨V, hv, hv'⟩ := ih
    obtain ⟨W, hw, hw'⟩ := ik
    exact ⟨V ∩ W, inter_mem hv hw, fun x y z hy hz =>
      ⟨hv' x y z hy.1 hz.1, hw' x y z hy.2 hz.2⟩⟩

lemma transfer (e : fcdOfRld g = δ) (r : FcdReflexive δ)
    (c : DirectlyCompact δ) (s : Shrinks g) : CoreTransfer δ g := by
  intro u
  have le : (u : Filter A) ≤ fcdApp δ u := by
    apply le_generate_iff.mpr
    rintro T ⟨X, hx, hn⟩
    exact mem_of_superset hx fun y hy => by
      by_contra h
      exact hn (r _ _ ⟨y, hy, h⟩)
  have hn := c u (ne_bot_of_le_ne_bot u.neBot.ne le)
  unfold cor at hn
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (mt principal_eq_bot_iff.mpr hn)
  refine ⟨x, hx, ?_⟩
  intro v hrel U hu
  obtain ⟨V, hv, square⟩ := s U hu
  have near : {z | (z,x) ∈ V} ∈ u := by
    by_contra h
    have hm : ({x} : Set A)ᶜ ∈ fcdApp δ u := by
      apply mem_generate_of_mem
      refine ⟨_, Ultrafilter.compl_mem_iff_notMem.mpr h, ?_⟩
      rw [compl_compl, ← e]
      intro hh
      obtain ⟨⟨z,y⟩, ⟨hz,hy⟩, hzy⟩ := hh V hv
      change y = x at hy
      subst y
      exact hz hzy
    exact mem_ker.mp hx _ hm rfl
  by_contra h
  have hh := hrel _ near _ (Ultrafilter.compl_mem_iff_notMem.mpr h)
  rw [← e] at hh
  obtain ⟨⟨z,y⟩, ⟨hz,hy⟩, hzy⟩ := hh V hv
  exact hy (square z x y hz hzy)

lemma assemble (l : DiagonalLift δ g) (s : Shrinks g) (c : CoreTransfer δ g) :
    g = diagImage δ := by
  apply le_antisymm
  · apply Filter.le_iff_ultrafilter.mpr
    intro b hb
    obtain ⟨ha, hr⟩ := l b hb
    apply le_generate_iff.mpr
    intro T ht
    by_contra hn
    exact ht ⟨_, b, ha, Ultrafilter.compl_mem_iff_notMem.mpr hn,
      hr Prod.fst (by simp), hr Prod.snd (by simp)⟩
  · intro U hu
    apply mem_generate_of_mem
    rintro ⟨a,b,ha,hb,h₁,h₂⟩
    obtain ⟨V,hv,sq⟩ := s U hu
    obtain ⟨x,_,h⟩ := c (a.map Prod.fst)
    have h₂' : FilterRel δ (a.map Prod.fst) (b.map Prod.snd) := by
      intro X hx Y hy
      apply h₂ X _ Y hy
      have hx' : Prod.fst ⁻¹' X ∈ (a : Filter (A × A)) := hx
      have ha' : diag A ∈ (a : Filter (A × A)) := ha
      apply mem_map.mpr
      refine mem_of_superset (inter_mem ha' hx') ?_
      rintro ⟨y,z⟩ ⟨he,hm⟩
      change y = z at he
      subst z
      exact hm
    have hf : {p : A × A | (x,p.1) ∈ V} ∈ (b : Filter (A × A)) :=
      h (b.map Prod.fst) h₁ V hv
    have hs : {p : A × A | (x,p.2) ∈ V} ∈ (b : Filter (A × A)) :=
      h (b.map Prod.snd) h₂' V hv
    apply Ultrafilter.compl_mem_iff_notMem.mp hb
    exact mem_of_superset (inter_mem hf hs) fun p hp => sq x p.1 p.2 hp.1 hp.2

lemma direct (e : fcdOfRld g = δ) (r : FcdReflexive δ) (c : Compact δ)
    (h : rldComp g (rldInv g) ≤ g) : g = diagImage δ :=
  assemble (liftDiag e r) (shrink h) (transfer e r c.1 (shrink h))

end CompactFuncoidProof

open CompactFuncoidProof

theorem OMA.solution : type_of% @OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids_c2.main := by
  refine ⟨fun _ _ _ => liftDiag, fun _ _ => shrink, fun _ _ _ => transfer,
    fun _ _ _ => assemble, ?_, ?_⟩
  · intro A δ g _ _ c d sym tr e
    apply direct e _ c (by rw [sym]; exact tr)
    rw [← e]
    rintro X Y ⟨x,hx,hy⟩ V hv
    exact ⟨(x,x), ⟨hx,hy⟩, mem_principal.mp (d hv) (show (x,x) ∈ diag A from rfl)⟩
  · intro A δ g _ _ c r _ e h
    exact direct e r c h
