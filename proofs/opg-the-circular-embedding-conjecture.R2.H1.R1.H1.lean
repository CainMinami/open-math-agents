import OMAReductions.R_opg_the_circular_embedding_conjecture_R2_H1_R1

-- Credit: @Qwert-ly

/-!
# Contracting a shore of a three-edge cut

If two exterior ends coincide, deleting the exterior ends isolates the
shore. The only possible remaining exterior has too few neighbors at
the other end for the graph to be cubic.

When the representative is deleted, give the whole shore the truth value
shared by two exterior ends. Deleting the third interior end then makes
this extension invariant while preserving both exterior test vertices.
-/

namespace OMA

open SimpleGraph Set

private theorem agreeExceptOne {V : Type} {D : Set V} (hD : D.ncard = 3) (R : V → Prop) :
    ∃ r ∈ D, ∃ C : Prop, ∀ u ∈ D, u ≠ r → (C ↔ R u) := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := ncard_eq_three.mp hD
  have pair : (R i ↔ R j) ∨ (R i ↔ R k) ∨ (R j ↔ R k) := by
    by_cases hi : R i <;> by_cases hj : R j <;> by_cases hk : R k <;> simp_all
  rcases pair with hij | hik | hjk
  · refine ⟨k, by simp, R i, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro u (rfl | rfl | rfl) hn
    · exact Iff.rfl
    · exact hij
    · exact (hn rfl).elim
  · refine ⟨j, by simp, R i, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro u (rfl | rfl | rfl) hn
    · exact Iff.rfl
    · exact (hn rfl).elim
    · exact hik
  · refine ⟨i, by simp, R j, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro u (rfl | rfl | rfl) hn
    · exact (hn rfl).elim
    · exact Iff.rfl
    · exact hjk

private theorem solution_aux : OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1.H1 := by
  classical
  intro V _ S G sup strong cubic A D a f hAS ha hDA hD size out cut
  have apart (v : V) (hv : v ∉ A) (u : V) (hu : u ∈ A) : v ≠ u := by
    rintro rfl
    exact hv hu
  constructor
  · intro u hu v hv he
    by_contra huv
    obtain ⟨t,ht,htu,htv⟩ := R_opg_the_circular_embedding_conjecture_R2_H1_R1.spare hD u v
    have triple : D = {u,v,t} := by
      symm
      refine eq_of_subset_of_ncard_le
        (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr ht))) ?_
      exact (hD.trans (ncard_eq_three.mpr
        ⟨u,v,t,huv,Ne.symm htu,Ne.symm htv,rfl⟩).symm).le
    have onlyThird (x : V) (hx : x ∈ D) (hn : f x ≠ f u) : x = t := by
      rw [triple, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | h
      · exact (hn rfl).elim
      · exact (hn (Eq.symm he)).elim
      · exact h
    have stay (x y : V) (e : G.Adj x y) (hyu : y ≠ f u) (hyt : y ≠ f t)
        (hx : x ∈ A) : y ∈ A := by
      by_contra hy
      obtain ⟨hd,ey⟩ := (cut x hx y hy).mp e
      have xt := onlyThird x hd (fun h => hyu (ey.trans h))
      exact hyt (ey.trans (congrArg f xt))
    have cover (b : V) (hb : b ∈ S \ A) (hbu : b ≠ f u) : b = f t := by
      by_contra hbt
      have inv := strong (f u) (f t) (fun x => x ∈ A)
        (fun x y e hxu hxt hyu hyt => ⟨stay x y e hyu hyt, stay y x e.symm hxu hxt⟩)
        a (hAS ha) b hb.1 (Ne.symm (apart _ (out u hu) a ha))
        (Ne.symm (apart _ (out t ht) a ha)) hbu hbt
      exact hb.2 (inv.mp ha)
    have distinct : f t ≠ f u := by
      intro eq
      have sub : S \ A ⊆ {f u} := by
        intro b hb
        apply mem_singleton_iff.mpr
        by_contra hn
        exact hn ((cover b hb hn).trans eq)
      have le := ncard_le_ncard sub
      rw [ncard_singleton] at le
      omega
    have et : G.Adj t (f t) := (cut t (hDA ht) (f t) (out t ht)).mpr ⟨ht,rfl⟩
    obtain ⟨r,hr,hru,hrt⟩ := R_opg_the_circular_embedding_conjecture_R2_H1_R1.spare
      (cubic (f t) (sup _ _ et.symm)) (f u) t
    change G.Adj (f t) r at hr
    have hrA : r ∈ A := by
      by_contra hn
      exact hr.ne (Eq.symm (cover r ⟨sup _ _ hr.symm,hn⟩ hru))
    obtain ⟨hrD,er⟩ := (cut r hrA (f t) (out t ht)).mp hr.symm
    exact hrt (onlyThird r hrD (fun h => distinct (er.trans h)))
  intro p q P inv x hx y hy hxp hxq hyp hyq
  let Q (C : Prop) (v : V) := if v ∈ A then C else P v
  -- Extend the predicate across A for any two deletions that preserve
  -- its exterior edges and make the surviving cut edges agree with C.
  have liftP (r s : V) (C : Prop)
      (exterior : ∀ u v, u ∉ A → v ∉ A → G.Adj u v →
        u ≠ r → u ≠ s → v ≠ r → v ≠ s → (P u ↔ P v))
      (boundary : ∀ u ∈ D, u ≠ r → u ≠ s → f u ≠ r → f u ≠ s → (C ↔ P (f u))) :
      ∀ u ∈ S, ∀ v ∈ S, u ≠ r → u ≠ s → v ≠ r → v ≠ s → (Q C u ↔ Q C v) := by
    have cross (u v : V) (hu : u ∈ A) (hv : v ∉ A) (e : G.Adj u v)
        (hur : u ≠ r) (hus : u ≠ s) (hvr : v ≠ r) (hvs : v ≠ s) : C ↔ P v := by
      obtain ⟨hd,rfl⟩ := (cut u hu v hv).mp e
      exact boundary u hd hur hus hvr hvs
    refine strong r s (Q C) ?_
    intro u v e hur hus hvr hvs
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · simp [Q, hu, hv]
      · simpa only [Q, if_pos hu, if_neg hv] using cross u v hu hv e hur hus hvr hvs
    · by_cases hv : v ∈ A
      · simpa only [Q, if_neg hu, if_pos hv] using (cross v u hv hu e.symm hvr hvs hur hus).symm
      · simpa only [Q, if_neg hu, if_neg hv] using exterior u v hu hv e hur hus hvr hvs
  by_cases live : a ≠ p ∧ a ≠ q
  · have project (v : V) (hv : v ∈ insert a (S \ A)) : v ∈ S ∧ (Q (P a) v ↔ P v) := by
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact ⟨hAS ha, by simp [Q]⟩
      · exact ⟨hv.1, by simp [Q, hv.2]⟩
    obtain ⟨xs,px⟩ := project x hx
    obtain ⟨ys,py⟩ := project y hy
    refine px.symm.trans ((liftP p q (P a) ?_ ?_ x xs y ys hxp hxq hyp hyq).trans py)
    · exact fun u v hu hv e => inv u v (.inl ⟨hu,hv,e⟩)
    · intro u hu _ _ hfp hfq
      exact inv a (f u) (.inr (.inl ⟨rfl,out u hu,⟨u,hu,rfl⟩,apart _ (out u hu) a ha⟩))
        live.1 live.2 hfp hfq
  have hx' := (mem_insert_iff.mp hx).resolve_left
    (fun e => live ⟨e ▸ hxp, e ▸ hxq⟩)
  have hy' := (mem_insert_iff.mp hy).resolve_left
    (fun e => live ⟨e ▸ hyp, e ▸ hyq⟩)
  obtain ⟨b,hxb,hyb,avoid⟩ : ∃ b : V, x ≠ b ∧ y ≠ b ∧
      ∀ v ∉ A, v ≠ b → v ≠ p ∧ v ≠ q := by
    by_cases hp : a = p
    · subst p
      exact ⟨q,hxq,hyq,fun v hv hn => ⟨apart v hv a ha,hn⟩⟩
    · have hq : a = q := by
        by_contra hn
        exact live ⟨hp,hn⟩
      subst q
      exact ⟨p,hxp,hyp,fun v hv hn => ⟨hn,apart v hv a ha⟩⟩
  obtain ⟨r,hr,C,hC⟩ := agreeExceptOne hD (fun u => P (f u))
  have extInv (u v : V) (hu : u ∉ A) (hv : v ∉ A) (e : G.Adj u v)
      (_ : u ≠ r) (hub : u ≠ b) (_ : v ≠ r) (hvb : v ≠ b) : P u ↔ P v :=
    inv u v (.inl ⟨hu,hv,e⟩) (avoid u hu hub).1 (avoid u hu hub).2
      (avoid v hv hvb).1 (avoid v hv hvb).2
  have result := liftP r b C extInv (fun u hu hn _ _ _ => hC u hu hn)
    x hx'.1 y hy'.1 (apart x hx'.2 r (hDA hr)) hxb (apart y hy'.2 r (hDA hr)) hyb
  simpa only [Q, if_neg hx'.2, if_neg hy'.2] using result

end OMA

theorem OMA.solution : OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1.H1 := OMA.solution_aux
