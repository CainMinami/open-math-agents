import OMAStatements.S_erdos_778

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/778

namespace OMA.R_erdos_778_R2

open OMA.S_erdos_778 Finset

/-
A simultaneous two-opening obstruction. If Alice can win, she can open
with 01. Against 02 she must have a winning second edge in the first
list below. Against 23 she must have one in the second list as well.
After that there is no restriction on either player's strategy.
The lists are orbit representatives under the color-preserving
stabilizers of the two openings.
-/

/-- The known small orders, in the exact recursive game. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 9 → ¬ AliceForces (edges n).card (∅ : Finset (Sym2 (Fin n))) ∅

/-- Only nine labeled positions and their unrestricted continuations.
It suffices to refute all positions in either one of the two families.
The family used for the defense may depend on the order. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∃ q : Fin 6 ↪ Fin n,
    let m := (edges n).card - 3
    let r := s(q 0, q 1)
    ¬ ((∃ e ∈ ({s(q 1,q 2), s(q 0,q 3), s(q 1,q 3), s(q 2,q 3), s(q 3,q 4)} :
          Finset (Sym2 (Fin n))), AliceForces m {e,r} {s(q 0,q 2)}) ∧
       (∃ e ∈ ({s(q 0,q 2), s(q 0,q 4), s(q 2,q 4), s(q 4,q 5)} :
          Finset (Sym2 (Fin n))), AliceForces m {e,r} {s(q 2,q 3)}))

variable {n : ℕ}

theorem clique_le (σ : Equiv.Perm (Fin n)) (R : Finset (Sym2 (Fin n))) :
    cliqueSize R ≤ cliqueSize (R.image (Sym2.map σ)) := by
  refine Finset.sup_le fun S hS => ?_
  have h := (mem_filter.mp hS).2
  rw [← card_image_of_injective S σ.injective]
  refine Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩)
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem (Sym2.map σ) (h a ha b hb (fun e => hxy (congrArg σ e)))

theorem clique_eq (σ : Equiv.Perm (Fin n)) (R : Finset (Sym2 (Fin n))) :
    cliqueSize (R.image (Sym2.map σ)) = cliqueSize R := by
  have h := clique_le σ.symm (R.image (Sym2.map σ))
  have hi : Sym2.map σ.symm ∘ Sym2.map σ = id := by
    funext e
    induction e using Sym2.ind with
    | _ a b => simp
  rw [image_image,hi,image_id] at h
  exact le_antisymm h (clique_le σ R)

theorem free (σ : Equiv.Perm (Fin n)) (R B : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    Sym2.map σ e ∈ edges n \ (R.image (Sym2.map σ) ∪ B.image (Sym2.map σ)) ↔
      e ∈ edges n \ (R ∪ B) := by
  simp only [mem_sdiff,mem_union,edges,mem_filter,mem_univ,true_and,
    Sym2.isDiag_map σ.injective,mem_image, (Sym2.map.injective σ.injective).eq_iff,
    exists_eq_right]

/-- Equivariance at every depth, including Bob's universal move. -/
theorem relabel (σ : Equiv.Perm (Fin n)) (m : ℕ) (R B : Finset (Sym2 (Fin n)))
    (hw : AliceForces m R B) :
    AliceForces m (R.image (Sym2.map σ)) (B.image (Sym2.map σ)) := by
  induction m generalizing R B with
  | zero => simpa only [AliceForces,clique_eq] using hw
  | succ m ih =>
    rw [AliceForces] at hw ⊢
    rw [card_image_of_injective _ (Sym2.map.injective σ.injective),
      card_image_of_injective _ (Sym2.map.injective σ.injective)]
    by_cases h : R.card = B.card
    · rw [if_pos h] at hw ⊢
      obtain ⟨e,he,hwin⟩ := hw
      refine ⟨_,(free σ R B e).mpr he,?_⟩
      rw [← image_insert]
      exact ih _ _ hwin
    · rw [if_neg h] at hw ⊢
      intro e he
      have sur : Function.Surjective (Sym2.map σ) := by
        intro z
        refine ⟨Sym2.map σ.symm z,?_⟩
        induction z using Sym2.ind with
        | _ a b => simp
      obtain ⟨x,rfl⟩ := sur e
      rw [← image_insert]
      exact ih _ _ (hw x ((free σ R B x).mp he))

theorem swap_fix (x y : Fin n) (r : Sym2 (Fin n)) (h : x ∈ r ↔ y ∈ r) :
    Sym2.map (Equiv.swap x y) r = r := by
  induction r using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at h
    simp only [Sym2.map_mk,Equiv.swap_apply_def,Sym2.eq_iff]
    split_ifs <;> grind

theorem send_pair {x y u v : Fin n} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm (Fin n), σ x = u ∧ σ y = v ∧
      ∀ r : Sym2 (Fin n), (x ∈ r ↔ u ∈ r) → (y ∈ r ↔ v ∈ r) → Sym2.map σ r = r := by
  let τ := Equiv.swap x u
  let ρ := Equiv.swap (τ y) v
  have ht : τ x = u := Equiv.swap_apply_left _ _
  have hy : u ≠ τ y := ht ▸ τ.injective.ne hxy
  refine ⟨τ.trans ρ,?_,Equiv.swap_apply_left _ _,?_⟩
  · change ρ (τ x) = u
    rw [ht]
    exact Equiv.swap_apply_of_ne_of_ne hy huv
  · intro r hr hs
    have hτ : Sym2.map τ r = r := swap_fix x u r hr
    have hρ : Sym2.map ρ r = r := by
      apply swap_fix
      have hh : τ y ∈ Sym2.map τ r ↔ y ∈ r := by
        simp only [Sym2.mem_map,τ.injective.eq_iff,exists_eq_right]
      rwa [hτ,hs] at hh
    change Sym2.map (ρ ∘ τ) r = r
    rw [← Sym2.map_map,hτ,hρ]

theorem reduce_pair {m : ℕ} {r b : Sym2 (Fin n)} {x y u v : Fin n}
    (hxy : x ≠ y) (hw : AliceForces m {s(x,y),r} {b})
    (huv : u ≠ v) (hx : x ∈ r ↔ u ∈ r) (hy : y ∈ r ↔ v ∈ r)
    (hx' : x ∈ b ↔ u ∈ b) (hy' : y ∈ b ↔ v ∈ b) :
    AliceForces m {s(u,v),r} {b} := by
  obtain ⟨σ,hu,hv,hs⟩ := send_pair hxy huv
  have h := relabel σ _ _ _ hw
  simp only [image_insert,image_singleton,hs r hx hy,hs b hx' hy',
    Sym2.map_mk,hu,hv] at h
  exact h

/-- Extract the next red edge after prescribing the first blue edge. -/
theorem continuation {m : ℕ} {a b : Fin n} (hab : a ≠ b)
    (hw : AliceForces (m+3) (∅ : Finset (Sym2 (Fin n))) ∅)
    (z : Sym2 (Fin n)) (hz : ¬z.IsDiag) (hne : z ≠ s(a,b)) :
    ∃ x y : Fin n, x ≠ y ∧ s(x,y) ≠ s(a,b) ∧ s(x,y) ≠ z ∧
      AliceForces m {s(x,y),s(a,b)} {z} := by
  rw [AliceForces,if_pos rfl,Sym2.exists] at hw
  obtain ⟨i,j,hij,hw⟩ := hw
  have hn : i ≠ j := by simpa [edges] using hij
  obtain ⟨σ,hi,hj,_⟩ := send_pair hn hab
  have hw' : AliceForces (m+2) {s(a,b)} ∅ := by
    simpa [hi,hj] using relabel σ _ _ _ hw
  rw [AliceForces,if_neg (by simp)] at hw'
  have hu := hw' z (by simp [edges,hz,hne])
  rw [AliceForces,if_pos (by simp),Sym2.exists] at hu
  obtain ⟨x,y,hfree,hwin⟩ := hu
  refine ⟨x,y,?_,?_,?_,hwin⟩ <;> simp [edges] at hfree ⊢ <;> tauto

set_option maxHeartbeats 800000 in
theorem adjacent_reply {m : ℕ} (a b c d e : Fin n)
    (hd : [a,b,c,d,e].Nodup)
    (hw : AliceForces (m+3) (∅ : Finset (Sym2 (Fin n))) ∅) :
    ∃ t ∈ ({s(b,c),s(a,d),s(b,d),s(c,d),s(d,e)} : Finset (Sym2 (Fin n))),
      AliceForces m {t,s(a,b)} {s(a,c)} := by
  simp at hd
  obtain ⟨x,y,hxy,hr,hb,hw'⟩ :=
    continuation (a := a) (b := b) (by grind) hw s(a,c)
      (by rw [Sym2.mk_isDiag_iff]; grind) (by rw [ne_eq,Sym2.eq_iff]; grind)
  have cases' (x : Fin n) : x = a ∨ x = b ∨ x = c ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by grind
  suffices ∃ u v : Fin n, s(u,v) ∈ ({s(b,c),s(a,d),s(b,d),s(c,d),s(d,e)} : Finset (Sym2 (Fin n))) ∧
      u ≠ v ∧ (x ∈ s(a,b) ↔ u ∈ s(a,b)) ∧ (y ∈ s(a,b) ↔ v ∈ s(a,b)) ∧
      (x ∈ s(a,c) ↔ u ∈ s(a,c)) ∧ (y ∈ s(a,c) ↔ v ∈ s(a,c)) by
    obtain ⟨u,v,ht,huv,h1,h2,h3,h4⟩ := this
    exact ⟨_,ht,reduce_pair hxy hw' huv h1 h2 h3 h4⟩
  simp only [mem_insert,mem_singleton,Sym2.eq_iff,Sym2.mem_iff] at hr hb ⊢
  rcases cases' x with hx|hx|hx|hx <;> rcases cases' y with hy|hy|hy|hy
  · grind
  · grind
  · grind
  · exact ⟨a,d,by grind⟩
  · grind
  · grind
  · exact ⟨b,c,by grind⟩
  · exact ⟨b,d,by grind⟩
  · grind
  · exact ⟨c,b,by grind⟩
  · grind
  · exact ⟨c,d,by grind⟩
  · exact ⟨d,a,by grind⟩
  · exact ⟨d,b,by grind⟩
  · exact ⟨d,c,by grind⟩
  · exact ⟨d,e,by grind⟩

set_option maxHeartbeats 800000 in
theorem disjoint_reply {m : ℕ} (a b c d e f : Fin n)
    (hd : [a,b,c,d,e,f].Nodup)
    (hw : AliceForces (m+3) (∅ : Finset (Sym2 (Fin n))) ∅) :
    ∃ t ∈ ({s(a,c),s(a,e),s(c,e),s(e,f)} : Finset (Sym2 (Fin n))),
      AliceForces m {t,s(a,b)} {s(c,d)} := by
  simp at hd
  obtain ⟨x,y,hxy,hr,hb,hw'⟩ :=
    continuation (a := a) (b := b) (by grind) hw s(c,d)
      (by rw [Sym2.mk_isDiag_iff]; grind) (by rw [ne_eq,Sym2.eq_iff]; grind)
  have cases' (x : Fin n) : (x = a ∨ x = b) ∨ (x = c ∨ x = d) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by grind
  suffices ∃ u v : Fin n, s(u,v) ∈ ({s(a,c),s(a,e),s(c,e),s(e,f)} : Finset (Sym2 (Fin n))) ∧
      u ≠ v ∧ (x ∈ s(a,b) ↔ u ∈ s(a,b)) ∧ (y ∈ s(a,b) ↔ v ∈ s(a,b)) ∧
      (x ∈ s(c,d) ↔ u ∈ s(c,d)) ∧ (y ∈ s(c,d) ↔ v ∈ s(c,d)) by
    obtain ⟨u,v,ht,huv,h1,h2,h3,h4⟩ := this
    exact ⟨_,ht,reduce_pair hxy hw' huv h1 h2 h3 h4⟩
  simp only [mem_insert,mem_singleton,Sym2.eq_iff,Sym2.mem_iff] at hr hb ⊢
  rcases cases' x with hx|hx|hx <;> rcases cases' y with hy|hy|hy
  · grind
  · exact ⟨a,c,by grind⟩
  · exact ⟨a,e,by grind⟩
  · exact ⟨c,a,by grind⟩
  · grind
  · exact ⟨c,e,by grind⟩
  · exact ⟨e,a,by grind⟩
  · exact ⟨e,c,by grind⟩
  · exact ⟨e,f,by grind⟩

set_option maxHeartbeats 1500000 in
theorem order3 : ¬ AliceForces (edges 3).card (∅ : Finset (Sym2 (Fin 3))) ∅ := by
  intro hw
  rw [show (edges 3).card = 0 + 3 by decide] at hw
  obtain ⟨x,y,hxy,hr,hb,hw'⟩ :=
    continuation (a := 0) (b := 1) (by decide) hw s(0,2) (by decide) (by decide)
  have check : ∀ i j : Fin 3, i ≠ j → s(i,j) ≠ s(0,1) → s(i,j) ≠ s(0,2) →
      ¬ AliceForces 0 {s(i,j),s(0,1)} {s(0,2)} := by
    simp only [AliceForces]
    decide +kernel
  exact check x y hxy hr hb hw'

set_option synthInstance.maxSize 3000 in
set_option maxHeartbeats 1500000 in
theorem order4 : ¬ AliceForces (edges 4).card (∅ : Finset (Sym2 (Fin 4))) ∅ := by
  intro hw
  rw [show (edges 4).card = 3 + 3 by decide] at hw
  obtain ⟨x,y,hxy,hr,hb,hw'⟩ :=
    continuation (a := 0) (b := 1) (by decide) hw s(0,2) (by decide) (by decide)
  have check : ∀ i j : Fin 4, i ≠ j → s(i,j) ≠ s(0,1) → s(i,j) ≠ s(0,2) →
      ¬ AliceForces 3 {s(i,j),s(0,1)} {s(0,2)} := by
    simp only [AliceForces,ite_prop_iff_or]
    decide +kernel
  exact check x y hxy hr hb hw'

theorem main : H1 → H2 → type_of% @OMA.S_erdos_778.main := by
  intro small obstruction n hn hw
  by_cases h : n ≤ 9
  · rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl|rfl|hn'
    · exact order3 hw
    · exact order4 hw
    · exact small n hn' h hw
  obtain ⟨q,hq⟩ := obstruction n (by omega)
  have hc : 3 ≤ (edges n).card := by
    let S : Finset (Sym2 (Fin n)) := {s(q 0,q 1),s(q 0,q 2),s(q 2,q 3)}
    have hs : S ⊆ edges n := by
      intro t ht
      simp only [S,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp [edges,q.injective.eq_iff]
    have he : S.card = 3 := by
      unfold S
      rw [card_insert_of_notMem,card_pair] <;> simp [q.injective.eq_iff]
    exact he ▸ card_le_card hs
  have hw' : AliceForces ((edges n).card - 3 + 3) (∅ : Finset (Sym2 (Fin n))) ∅ := by
    rwa [Nat.sub_add_cancel hc]
  apply hq
  exact ⟨adjacent_reply (q 0) (q 1) (q 2) (q 3) (q 4)
      (by simp [q.injective.eq_iff]) hw',
    disjoint_reply (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)
      (by simp [q.injective.eq_iff]) hw'⟩

end OMA.R_erdos_778_R2
