import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Third matching in an abelian normal subgroup

Source credit (Apache License 2.0): Copyright 2026 Guillaume Baud and the
Left to Solve contributors. The two-layer cycles adapt the finite stencils
of `HaarOddRectangle` from the imported Apache-2.0 reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.
For the point-action separation argument compare the earlier generator case
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.lean

Writing a = p⁻¹ q and b = p⁻¹, we use the matchings id, a, b after
relabeling the true part by p. On the N-orbit of x we can move by a,
and on its b-translate this move pulls back to c = b⁻¹ a b. The construction
uses distinct points in these two orbits and does not require a free action.
-/

namespace AbelianThirdMatching
open SimpleGraph

variable {O : Type} (p q : Equiv.Perm O)

private def graph := SimpleGraph.fromRel (fun u v : Bool × O =>
  u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

/-- The first bit is the bipartite color. The second chooses the layer.
Within either layer use the p-matching for identity and the q-matching
for a move. Between the layers use the original identity matching. -/
private lemma draw {T : Type} (v : T → O) (inj : Function.Injective v)
    (sep : ∀ i j, p⁻¹ (v i) ≠ v j)
    (L U : T → T → Prop)
    (low : ∀ i j, L i j → v j = p⁻¹ (q (v i)))
    (high : ∀ i j, U i j → v j = q (p⁻¹ (v i)))
    {n : ℕ} (w : Fin n → Bool × Bool × T) (distinct : Function.Injective w) :
    let edge (s t : Bool × Bool × T) : Prop :=
      s.1 = false ∧ t.1 = true ∧
        (s.2 = t.2 ∨ (s.2.1 = false ∧ t.2.1 = true ∧ s.2.2 = t.2.2) ∨
          (s.2.1 = false ∧ t.2.1 = false ∧ L s.2.2 t.2.2) ∨
          (s.2.1 = true ∧ t.2.1 = true ∧ U s.2.2 t.2.2))
    (∀ i j, (cycleGraph n).Adj i j → edge (w i) (w j) ∨ edge (w j) (w i)) →
    cycleGraph n ⊑ graph p q := by
  intro edge walk
  let g (z : Bool × T) := if z.1 then p⁻¹ (v z.2) else v z.2
  have hg : Function.Injective g := by
    rintro ⟨s,i⟩ ⟨t,j⟩ h
    cases s <;> cases t
    · exact Prod.ext rfl (inj h)
    · exact (sep j i h.symm).elim
    · exact (sep i j h).elim
    · exact Prod.ext rfl (inj (p.symm.injective h))
  let f (z : Bool × Bool × T) := (z.1, if z.1 then p (g z.2) else g z.2)
  have hf : Function.Injective f := by
    rintro ⟨s,i⟩ ⟨t,j⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    cases s
    · exact Prod.ext rfl (hg e)
    · exact Prod.ext rfl (hg (p.injective e))
  have adj (s t : Bool × Bool × T) (h : edge s t) : (graph p q).Adj (f s) (f t) := by
    obtain ⟨s,u,i⟩ := s
    obtain ⟨t,v',j⟩ := t
    obtain ⟨rfl,rfl,h⟩ := h
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp [f], .inl ⟨rfl,rfl,?_⟩⟩
    change p (g (v',j)) = g (u,i) ∨ p (g (v',j)) = p (g (u,i)) ∨
      p (g (v',j)) = q (g (u,i))
    rcases h with e | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩
    · change (u,i) = (v',j) at e
      exact .inr (.inl (congrArg (fun z => p (g z)) e.symm))
    · exact .inl (p.apply_symm_apply _)
    · exact .inr (.inr ((congrArg p (low _ _ e)).trans (p.apply_symm_apply _)))
    · exact .inr (.inr ((p.apply_symm_apply _).trans (high _ _ e)))
  let hom : cycleGraph n →g graph p q :=
    ⟨fun i => f (w i), fun {i j} h =>
      (walk i j h).elim (adj _ _) (fun e => (adj _ _ e).symm)⟩
  exact ⟨hom.toCopy (hf.comp distinct)⟩


private lemma rectangle (x : O) (S : O → Prop)
    (sep : ∀ u, S u → ∀ v, S v → p⁻¹ u ≠ v)
    (a c : Equiv.Perm O) (ha : ∀ y, a y = p⁻¹ (q y)) (hc : ∀ y, c y = q (p⁻¹ y))
    (ac : ∀ y, a (c y) = c (a y))
    (hs : S x) (sa : ∀ y, S y → S (a y)) (sc : ∀ y, S y → S (c y))
    (fixed : a x ≠ x) (single : a x ≠ c x) (back : a (c x) ≠ x)
    (nc : c x ≠ x) (nc₂ : c (c x) ≠ x) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ graph p q := by
  let t : Fin 3 → O := ![x,c x,c (c x)]
  have ti : Function.Injective t := by
    have d := c.injective.ne nc
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (nc e.symm).elim
    · exact (nc₂ e.symm).elim
    · exact (nc e).elim
    · rfl
    · exact (d e.symm).elim
    · exact (nc₂ e).elim
    · exact (d e).elim
    · rfl
  have ts (i : Fin 3) : S (t i) := by
    fin_cases i
    · exact hs
    · exact sc _ hs
    · exact sc _ (sc _ hs)
  let step (i j : Fin 3) := (i=0 ∧ j=1) ∨ (i=1 ∧ j=2)
  have move (i j : Fin 3) (e : step i j) : t j = c (t i) := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  have high (i j : Fin 3) (e : step i j) : t j = q (p⁻¹ (t i)) :=
    (move i j e).trans (hc _)
  -- Either orientation of a double step gives the shorter cycle.
  by_cases pos : a x = c (c x)
  · let w : Fin 8 → Bool × Bool × Fin 3 := ![
      (false,false,0),(true,false,2),(false,false,2),(true,true,2),
      (false,true,1),(true,true,1),(false,true,0),(true,true,0)]
    refine ⟨3, by decide, draw p q t ti (fun i j => sep _ (ts i) _ (ts j))
      (fun i j => i=0 ∧ j=2) step ?_ high w (by decide) ?_⟩
    · rintro i j ⟨rfl,rfl⟩
      exact pos.symm.trans (ha _)
    · dsimp only [w,step]
      decide
  by_cases neg : a (c (c x)) = x
  · let w : Fin 8 → Bool × Bool × Fin 3 := ![
      (false,false,2),(true,false,0),(false,false,0),(true,true,0),
      (false,true,0),(true,true,1),(false,true,1),(true,true,2)]
    refine ⟨3, by decide, draw p q t ti (fun i j => sep _ (ts i) _ (ts j))
      (fun i j => i=2 ∧ j=0) step ?_ high w (by decide) ?_⟩
    · rintro i j ⟨rfl,rfl⟩
      exact neg.symm.trans (ha _)
    · dsimp only [w,step]
      decide
  -- All six points of the rectangle are distinct.
  have apart (i j : Fin 3) : a (t i) ≠ t j := by
    fin_cases i <;> fin_cases j
    · exact fixed
    · exact single
    · exact pos
    · exact back
    · exact (ac x) ▸ c.injective.ne fixed
    · exact (ac x) ▸ c.injective.ne single
    · exact neg
    · exact (ac (c x)) ▸ c.injective.ne back
    · exact (ac (c x)) ▸ c.injective.ne ((ac x) ▸ c.injective.ne fixed)
  let v (z : Bool × Fin 3) := if z.1 then a (t z.2) else t z.2
  have vi : Function.Injective v := by
    rintro ⟨r,i⟩ ⟨s,j⟩ e
    cases r <;> cases s
    · exact Prod.ext rfl (ti e)
    · exact (apart _ _ e.symm).elim
    · exact (apart _ _ e).elim
    · exact Prod.ext rfl (ti (a.injective e))
  have vs (z : Bool × Fin 3) : S (v z) := by
    obtain ⟨r,i⟩ := z
    cases r
    · exact ts i
    · exact sa _ (ts i)
  let L (u w : Bool × Fin 3) := u.1=false ∧ w.1=true ∧ u.2=w.2
  let U (u w : Bool × Fin 3) := u.1=w.1 ∧ step u.2 w.2
  have low' (i j : Bool × Fin 3) (e : L i j) : v j = p⁻¹ (q (v i)) := by
    obtain ⟨r,k⟩ := i
    obtain ⟨s,l⟩ := j
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ha _
  have high' (i j : Bool × Fin 3) (e : U i j) : v j = q (p⁻¹ (v i)) := by
    obtain ⟨r,k⟩ := i
    obtain ⟨s,l⟩ := j
    obtain ⟨rfl,h⟩ := e
    rw [← hc]
    cases r
    · exact move _ _ h
    · exact (congrArg a (move k l h)).trans (ac _)
  let w : Fin 16 → Bool × Bool × Bool × Fin 3 := ![
    (false,false,false,0),(true,false,true,0),(false,false,true,0),(true,true,true,0),
    (false,true,true,0),(true,true,true,1),(false,true,true,1),(true,true,true,2),
    (false,false,true,2),(true,false,true,2),(false,false,false,2),(true,true,false,2),
    (false,true,false,1),(true,true,false,1),(false,true,false,0),(true,true,false,0)]
  refine ⟨4, by decide, draw p q v vi (fun i j => sep _ (vs i) _ (vs j)) L U low' high'
    w (by decide) ?_⟩
  dsimp only [w,L,U,step]
  decide

end AbelianThirdMatching


open AbelianThirdMatching

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro O _ _ p q
  dsimp only
  rintro hnc hfpf htr hodd ⟨N, normal, abel, ⟨x₀, stab⟩, mem, x, h₁, h₂⟩
  let G := Subgroup.closure ({p,q} : Set (Equiv.Perm O))
  let P : G := ⟨p, Subgroup.subset_closure (by simp)⟩
  let Q : G := ⟨q, Subgroup.subset_closure (by simp)⟩
  let A : G := P⁻¹ * Q
  let C : G := Q * P⁻¹
  have hA : A ∈ N := mem
  have hC : C ∈ N := by
    simpa [A,C,mul_assoc] using normal.conj_mem A hA P
  have outside : P⁻¹ ∉ N := by
    intro e
    have hp : P ∈ N := by simpa using N.inv_mem e
    have hq : Q ∈ N := by simpa [A] using N.mul_mem hp hA
    exact hnc (congrArg Subtype.val (abel P hp Q hq))
  -- Normality transports the stabilizer hypothesis from x₀ to x.
  have stabX (g : G) (fix : g.1 x = x) : g ∈ N := by
    obtain ⟨d,hd⟩ : ∃ d : G, d.1 x₀ = x := htr.exists_smul_eq x₀ x
    have e : (d⁻¹ * g * d).1 x₀ = x₀ := by
      change d.1.symm (g.1 (d.1 x₀)) = x₀
      rw [hd,fix,← hd,Equiv.symm_apply_apply]
    simpa [mul_assoc] using normal.conj_mem _ (stab _ e) d
  let S (y : O) := ∃ g ∈ N, g.1 x = y
  have sep : ∀ u, S u → ∀ v, S v → p⁻¹ u ≠ v := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ e
    have fix : (h⁻¹ * P⁻¹ * g).1 x = x := by
      change h.1.symm (p⁻¹ (g.1 x)) = x
      rw [e,Equiv.symm_apply_apply]
    apply outside
    simpa [mul_assoc] using N.mul_mem (N.mul_mem hh (stabX _ fix)) (N.inv_mem hg)
  have stable (d : G) (hd : d ∈ N) (y : O) (hy : S y) : S (d.1 y) := by
    obtain ⟨g,hg,rfl⟩ := hy
    exact ⟨d*g, N.mul_mem hd hg, rfl⟩
  have ac (y : O) : A.1 (C.1 y) = C.1 (A.1 y) :=
    congrArg (fun g : G => g.1 y) (abel A hA C hC)
  have af (y : O) : A.1 y ≠ y := by
    intro e
    have eq := congrArg p e
    change p (p.symm (q y)) = p y at eq
    exact (hfpf y).2.2 (eq.symm.trans (p.apply_symm_apply _))
  have cf (y : O) : C.1 y ≠ y := by
    intro e
    have h : A.1 (p⁻¹ y) = p⁻¹ y := congrArg p.symm e
    exact af _ h
  have cf₂ : C.1 (C.1 x) ≠ x := by
    intro e
    obtain ⟨m,hm⟩ := HaarOddRectangle.odd_square hodd C
    have h (n : ℕ) : ((C^2)^n).1 x = x := by
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ',sq]
        change C.1 (C.1 (((C*C)^n).1 x)) = x
        rw [sq] at ih
        rw [ih,e]
    exact cf x (hm ▸ h m)
  have ci : C.1 (p (q⁻¹ x)) = x := by
    change q (p.symm (p (q.symm x))) = x
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  have single : A.1 x ≠ C.1 x := by
    intro e
    apply h₁
    apply C.1.injective
    apply A.1.injective
    rw [ci, ac, e]
    have ai : A.1 (q⁻¹ (p x)) = x := by
      change p.symm (q (q.symm (p x))) = x
      simp
    rw [ai]
  have back : A.1 (C.1 x) ≠ x := by
    intro e
    apply h₂
    apply C.1.injective
    exact ci.trans ((ac x).symm.trans e).symm
  exact rectangle p q x S sep A.1 C.1 (fun _ => rfl) (fun _ => rfl) ac
    ⟨1,N.one_mem,rfl⟩ (stable A hA) (stable C hC) (af _) single back (cf _) cf₂
