import OMAReductions.R_arxiv_2208_08809_R2_H2_R1

/-!
# Routing split parities on even-order doubled graphs

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2208.08809 (Conjecture 9)
-- Source: @PythonProgrammer77, arxiv-2208.08809.R2.H2.R1
-- Credit: @PythonProgrammer77 (vertex deficit formulation)
-- Source: @MattGaiser's deficit formulation in arxiv-2208.08809.R2.

A walk toggles precisely its endpoint parities. Route a prescribed
shore to a common root. An even shore leaves no exceptional vertex.
With a pendant edge, take the leaf as root and prescribe its neighbor
even. Even if the root changes parity, the exceptional edge then pays
for itself as a solid column because the endpoint degrees differ.
-/

namespace OMA.R_arxiv_2208_08809_R2_H2_R1_H2_R1

open Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem incidence :
    let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
    ∀ a b, G.Adj a b → ∀ v, s(a,b) ∈ A v ↔ a = v ∨ b = v := by
  intro A a b h v
  constructor
  · intro hm
    obtain ⟨w,_,e⟩ := mem_image.mp hm
    rcases Sym2.eq_iff.mp e.symm with h|h
    · exact Or.inl h.1
    · exact Or.inr h.2
  · rintro (rfl | rfl)
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h.symm⟩,Sym2.eq_swap⟩

section Routing
private theorem flip_edge (A : Fin n → Finset (Sym2 (Fin n)))
    (inc : ∀ a b, G.Adj a b → ∀ v, s(a,b) ∈ A v ↔ a = v ∨ b = v)
    {a b : Fin n} (h : G.Adj a b) (M : Finset (Sym2 (Fin n))) :
    ∃ L : Finset (Sym2 (Fin n)), ∀ v,
    (A v ∩ L).card % 2 =
      ((A v ∩ M).card + (if a = v then 1 else 0) + (if b = v then 1 else 0)) % 2 := by
  let e := s(a,b)
  have hits (v : Fin n) : (if a = v then 1 else 0) + (if b = v then 1 else 0) =
      (if e ∈ A v then 1 else 0 : ℕ) := by
    unfold e
    simp only [inc a b h]
    have := h.ne
    split_ifs <;> first | rfl | grind
  by_cases hm : e ∈ M
  · refine ⟨M.erase e,fun v => ?_⟩
    rw [Nat.add_assoc,hits,inter_erase]
    by_cases hv : e ∈ A v
    · have he := mem_inter.mpr ⟨hv,hm⟩
      have := card_pos.mpr (show (A v ∩ M).Nonempty from ⟨e,he⟩)
      rw [if_pos hv,card_erase_of_mem he]
      omega
    · rw [if_neg hv,erase_eq_of_notMem (fun he => hv (mem_inter.mp he).1),Nat.add_zero]
  · refine ⟨insert e M,fun v => ?_⟩
    rw [Nat.add_assoc,hits]
    by_cases hv : e ∈ A v
    · rw [if_pos hv,inter_insert_of_mem hv,card_insert_of_notMem (fun he => hm (mem_inter.mp he).2)]
    · rw [if_neg hv,inter_insert_of_notMem hv,Nat.add_zero]

theorem flip_walk (A : Fin n → Finset (Sym2 (Fin n)))
    (inc : ∀ a b, G.Adj a b → ∀ v, s(a,b) ∈ A v ↔ a = v ∨ b = v)
    {a b : Fin n} (p : G.Walk a b) (M : Finset (Sym2 (Fin n))) :
    ∃ L : Finset (Sym2 (Fin n)), ∀ v,
    (A v ∩ L).card % 2 =
      ((A v ∩ M).card + (if a = v then 1 else 0) + (if b = v then 1 else 0)) % 2 := by
  induction p with
  | nil =>
    refine ⟨M,fun v => ?_⟩
    omega
  | cons h _ ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨K,hK⟩ := flip_edge A inc h L
    refine ⟨K,fun v => ?_⟩
    rw [hK]
    have := hL v
    omega

theorem route (A : Fin n → Finset (Sym2 (Fin n)))
    (inc : ∀ a b, G.Adj a b → ∀ v, s(a,b) ∈ A v ↔ a = v ∨ b = v)
    (hg : G.Connected) (S : Finset (Fin n)) (r : Fin n) :
    ∃ M : Finset (Sym2 (Fin n)), ∀ v,
      (A v ∩ M).card % 2 =
        ((if v ∈ S then 1 else 0) + (if r = v then S.card else 0)) % 2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨p⟩ := hg.preconnected a r
    obtain ⟨L,hL⟩ := flip_walk A inc p M
    refine ⟨L,fun v => ?_⟩
    rw [hL,card_insert_of_notMem ha]
    have eq := hM v
    by_cases e : a = v
    · subst v
      simp only [mem_insert_self,if_true,if_neg ha] at eq ⊢
      split_ifs at * <;> omega
    · simp only [mem_insert,Ne.symm e,false_or,if_neg e]
      by_cases hr : r = v
      · simp only [if_pos hr] at eq ⊢
        omega
      · simp only [if_neg hr] at eq ⊢
        omega
end Routing

private theorem small_rows {I J : Type} [DecidableEq J] (R : Finset I)
    (w : I → ℤ) (N : I → Finset J)
    (uniq : ∀ a ∈ R, ∀ b ∈ R, a = b)
    (ok : ∀ a ∈ R, w a = 2 ∧ (N a).Nonempty) (T : Finset I) (sub : T ⊆ R) :
    (∑ e ∈ T, w e) - ((T.biUnion N).card : ℤ) ≤ 1 := by
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp
  have hc : T.card ≤ 1 := card_le_one.mpr (fun a ha b hb => uniq a (sub ha) b (sub hb))
  obtain ⟨a,rfl⟩ := card_eq_one.mp (Nat.le_antisymm hc (card_pos.mpr hne))
  obtain ⟨he,hp⟩ := ok a (sub (mem_singleton_self _))
  have := card_pos.mpr hp
  rw [sum_singleton,singleton_biUnion,he]
  omega

theorem shore (hg : G.Connected) (S : Finset (Fin n)) (r : Fin n)
    (cut : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S))
    (root : let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      Even S.card ∨ ∃ z, G.Adj r z ∧ z ∉ S ∧ A r = {s(r,z)} ∧ (A z).card ≠ 1) :
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1) := by
  let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
  have inc : ∀ a b, G.Adj a b → ∀ v, s(a,b) ∈ A v ↔ a = v ∨ b = v :=
    incidence (G := G)
  obtain ⟨M,hM⟩ := route A inc hg S r
  refine ⟨M,?_⟩
  intro _ W P R cost cols δ C
  have locate (u v : Fin n) (h : G.Adj u v) (eq : P u = P v) :
      ∃ z, (u = r ∧ v = z ∨ u = z ∧ v = r) ∧ A r = {s(r,z)} ∧
        (A z).card ≠ 1 ∧ s(r,z) ∉ M := by
    change (A u ∩ M).card % 2 = (A v ∩ M).card % 2 at eq
    have differ : (if u ∈ S then 1 else 0 : ℕ) ≠ (if v ∈ S then 1 else 0) := by
      have := cut u v h
      split_ifs <;> first | decide | tauto
    have alt := eq
    rw [hM,hM] at alt
    have touches : u = r ∨ v = r := by
      by_contra! hh
      rw [if_neg (Ne.symm hh.1),if_neg (Ne.symm hh.2)] at alt
      split_ifs at * <;> omega
    rcases root with even|⟨z,hz,hout,leaf,hdeg⟩
    · have := Nat.even_iff.mp even
      split_ifs at alt differ <;> omega
    change A r = {s(r,z)} at leaf
    have unique (w : Fin n) (hw : G.Adj r w) : w = z := by
      have e := (inc r w hw r).mpr (Or.inl rfl)
      rw [leaf,mem_singleton] at e
      rcases Sym2.eq_iff.mp e with f|f
      · exact f.2
      · exact (hz.ne f.1).elim
    have side : (u = r ∧ v = z ∨ u = z ∧ v = r) := by
      rcases touches with e|e
      · subst u; exact Or.inl ⟨rfl,unique _ h⟩
      · subst v; exact Or.inr ⟨unique _ h.symm,rfl⟩
    refine ⟨z,side,leaf,hdeg,?_⟩
    have zero : (A z ∩ M).card % 2 = 0 := by
      rw [hM,if_neg hz.ne,if_neg hout]
    have er : (A r ∩ M).card % 2 = 0 := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eq.trans zero
      · exact eq.symm.trans zero
    intro he
    rw [leaf,inter_eq_left.mpr (singleton_subset_iff.mpr he),card_singleton] at er
    contradiction
  have uniq : ∀ a ∈ R, ∀ b ∈ R, a = b := by
    rintro ⟨u,v⟩ ha ⟨i,j⟩ hb
    obtain ⟨huv,h₁,h₂⟩ := (mem_filter.mp ha).2
    obtain ⟨hij,h₃,h₄⟩ := (mem_filter.mp hb).2
    obtain ⟨z,hz,ez,_⟩ := locate u v h₁ h₂
    obtain ⟨w,hw,ew,_⟩ := locate i j h₃ h₄
    have e : s(r,z) = s(r,w) := singleton_inj.mp (ez.symm.trans ew)
    rcases Sym2.eq_iff.mp e with h|h <;> rcases hz with h'|h' <;>
      rcases hw with h''|h'' <;> apply Prod.ext <;> simp only <;> omega
  have ok : ∀ e ∈ R, cost e = 2 ∧ (cols e).Nonempty := by
    rintro ⟨u,v⟩ he
    obtain ⟨_,h,eq⟩ := (mem_filter.mp he).2
    obtain ⟨z,side,leaf,deg,solid⟩ := locate u v h eq
    have good : s(u,v) ∉ M ∧ (A u).card ≠ (A v).card := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨solid,by rw [leaf,card_singleton]; exact Ne.symm deg⟩
      · exact ⟨by rwa [Sym2.eq_swap],by rw [leaf,card_singleton]; exact deg⟩
    refine ⟨if_neg (fun bad => good.1 bad.1),s(u,v),?_⟩
    exact mem_filter.mpr ⟨mem_union_left _
      (mem_sdiff.mpr ⟨(inc u v h u).mpr (.inl rfl),good.1⟩),.inr good.2⟩
  intro X hx
  refine ⟨∅,empty_ssubset.mpr hx,?_⟩
  have e : C ∅ = ∅ := by simp [C]
  have zero : δ (C ∅) = 0 := by rw [e]; simp [δ]
  rw [zero,zero_add]
  exact small_rows R cost cols uniq ok (C X) (filter_subset _ _)

/-- Nonbipartite residual case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Even n → G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    (¬ ∃ S : Finset (Fin n), ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)) →
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1)

/-- Bipartite residual case: odd shores and no pendant edge of unequal degrees. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Even n → G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    (∃ S : Finset (Fin n), ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)) →
    (∀ S : Finset (Fin n), (∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)) → ¬ Even S.card) →
    (let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
     ∀ r z, G.Adj r z → A r = {s(r,z)} → (A z).card = 1) →
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1)

theorem main : H1 → H2 → OMA.R_arxiv_2208_08809_R2_H2_R1.H2 := by
  intro general bip n G he hg hk
  let cut := fun S : Finset (Fin n) => ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)
  let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
  suffices done :
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1) by
    obtain ⟨M,h⟩ := done
    exact ⟨M,.inl h⟩
  by_cases hc : ∃ S, cut S
  · by_cases hev : ∃ S, cut S ∧ Even S.card
    · obtain ⟨S,hS,even⟩ := hev
      obtain ⟨r⟩ := hg.nonempty
      exact shore hg S r hS (.inl even)
    by_cases leaf : ∃ r z, G.Adj r z ∧ A r = {s(r,z)} ∧ (A z).card ≠ 1
    · obtain ⟨r,z,hz,eq,deg⟩ := leaf
      obtain ⟨S,hS⟩ := hc
      by_cases h : z ∈ S
      · have comp : cut Sᶜ := by
          intro u v huv
          simp only [mem_compl]
          exact not_congr (hS u v huv)
        exact shore hg Sᶜ r comp (.inr ⟨z,hz,by simpa using h,eq,deg⟩)
      · exact shore hg S r hS (.inr ⟨z,hz,h,eq,deg⟩)
    · apply bip n G he hg hk hc
      · exact fun S hS heven => hev ⟨S,hS,heven⟩
      · intro _ r z hz eq
        exact Classical.byContradiction (fun bad => leaf ⟨r,z,hz,eq,bad⟩)
  · exact general n G he hg hk hc

end OMA.R_arxiv_2208_08809_R2_H2_R1_H2_R1
