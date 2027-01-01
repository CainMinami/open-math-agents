import OMAStatements.S_mo_211181_c2

namespace OMA.S_mo_211181_c2
open Finset

/- First thin the vertices so the color of an increasing edge depends
only on its first vertex. Then pigeonhole these vertex colors. -/
private theorem thin (C : Type) [Fintype C] (n : ℕ) :
    ∃ N : ℕ, ∀ {A : Type} [LinearOrder A] (s : Finset A) (c : A → A → C),
      N ≤ s.card → ∃ t ⊆ s, n ≤ t.card ∧
        ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, i < j → i < k → c i j = c i k := by
  classical
  induction n with
  | zero => exact ⟨0, fun s _ _ => ⟨∅, empty_subset s, le_rfl, by simp⟩⟩
  | succ n ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨Fintype.card C * N + 2, ?_⟩
    intro A _ s c hs
    have hn : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' hn
    have ha : a ∈ s := min'_mem s hn
    obtain ⟨d, -, hd⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := s.erase a) (f := c a) (t := univ) (n := N) (fun _ _ => mem_univ _)
      (by rw [card_univ, card_erase_of_mem ha]; omega)
    obtain ⟨t, ht, hsize, h⟩ := ih _ c hd.le
    have good : ∀ i ∈ t, (i ∈ s ∧ a < i) ∧ c a i = d := by
      intro i hi
      obtain ⟨he, hc⟩ := mem_filter.mp (ht hi)
      obtain ⟨hne, hm⟩ := mem_erase.mp he
      exact ⟨⟨hm, lt_of_le_of_ne (min'_le s i hm) (Ne.symm hne)⟩, hc⟩
    have hnot : a ∉ t := fun ha' => (lt_irrefl a) (good a ha').1.2
    refine ⟨insert a t, insert_subset ha (fun i hi => (good i hi).1.1),
      by rw [card_insert_of_notMem hnot]; omega, ?_⟩
    intro i hi j hj k hk hij hik
    have aux : ∀ z ∈ insert a t, i < z → z ∈ t := by
      intro z hz hiz
      rcases mem_insert.mp hz with rfl | hzt
      · rcases mem_insert.mp hi with rfl | hit
        · exact (lt_irrefl _ hiz).elim
        · exact (lt_asymm hiz (good i hit).1.2).elim
      · exact hzt
    have hj' := aux j hj hij
    have hk' := aux k hk hik
    rcases mem_insert.mp hi with rfl | hit
    · exact (good j hj').2.trans (good k hk').2.symm
    · exact h i hit j hj' k hk' hij hik

private theorem four (C : Type) [Fintype C] :
    ∃ N : ℕ, ∀ c : Fin N → Fin N → C,
      ∃ i j k l, i < j ∧ j < k ∧ k < l ∧
        c i j = c i k ∧ c i k = c j k ∧ c j k = c j l ∧ c j l = c k l := by
  classical
  obtain ⟨N, h⟩ := thin C (Fintype.card C * 3 + 1)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨t, -, ht, ht'⟩ := h (univ : Finset (Fin N)) c (by simp)
  have hn : t.Nonempty := card_pos.mp (by omega)
  let m := t.max' hn
  obtain ⟨d, -, hd⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := t) (f := fun i => c i m) (t := univ) (n := 3) (fun _ _ => mem_univ _)
    (by rw [card_univ]; omega)
  let u := t.filter (fun i => c i m = d)
  have hu : 3 < u.card := hd
  let e := u.orderEmbOfFin rfl
  have he (i : Fin u.card) := mem_filter.mp (u.orderEmbOfFin_mem rfl i)
  let i := e ⟨0, by omega⟩
  let j := e ⟨1, by omega⟩
  let k := e ⟨2, by omega⟩
  let l := e ⟨3, hu⟩
  have hij : i < j := e.strictMono (by exact Nat.lt_succ_self _)
  have hjk : j < k := e.strictMono (by exact Nat.lt_succ_self _)
  have hkl : k < l := e.strictMono (by exact Nat.lt_succ_self _)
  have hi : i ∈ t := (he ⟨0, by omega⟩).1
  have hj : j ∈ t ∧ c j m = d := he ⟨1, by omega⟩
  have hk : k ∈ t ∧ c k m = d := he ⟨2, by omega⟩
  have hl : l ∈ t := (he ⟨3, hu⟩).1
  have hm : m ∈ t := max'_mem t hn
  have hkm : k < m := hkl.trans_le (le_max' t l hl)
  refine ⟨i,j,k,l,hij,hjk,hkl,ht' i hi j hj.1 k hk.1 hij (hij.trans hjk),
    ?_, ht' j hj.1 k hk.1 l hl hjk (hjk.trans hkl), ?_⟩
  · rw [ht' i hi k hk.1 m hm (hij.trans hjk) ((hij.trans hjk).trans hkm),
      ht' j hj.1 k hk.1 m hm hjk (hjk.trans hkm), (show c i m = d from (he ⟨0, by omega⟩).2), hj.2]
  rw [ht' j hj.1 l hl m hm (hjk.trans hkl) (hjk.trans hkm),
    ht' k hk.1 l hl m hm hkl hkm, hj.2, hk.2]

private theorem matchPerm {A : Type} [Fintype A] (f g : A → ℕ)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ σ : Equiv.Perm ℕ, ∀ i, σ (f i) = g i := by
  classical
  suffices ∀ s : Finset A, ∃ σ : Equiv.Perm ℕ, ∀ i ∈ s, σ (f i) = g i by
    obtain ⟨σ, hσ⟩ := this univ
    exact ⟨σ, fun i => hσ i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ (f a)) (g a)), ?_⟩
    intro i hi
    simp only [Equiv.trans_apply]
    by_cases he : f i = f a
    · rw [he, Equiv.swap_apply_left, (h i a).mp he]
    have his := (mem_insert.mp hi).resolve_left (fun e => he (congrArg f e))
    rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne he)
      (by rw [hσ i his]; exact mt (h i a).mpr he), hσ i his]

private theorem exchange (A : Type) [Fintype A] :
    ∃ N : ℕ, ∀ f : Fin N → A → ℕ, ∃ j k, j < k ∧
      (∀ u v, f j u = f j v ↔ f k u = f k v) ∧
      (∀ u v, f j u = f k v ↔ f k u = f j v) := by
  classical
  obtain ⟨N, h⟩ := four (A → A → Bool × Bool)
  refine ⟨N, fun f => ?_⟩
  let c := fun (i j : Fin N) (u v : A) =>
    (decide (f i u = f i v), decide (f i u = f j v))
  obtain ⟨i,j,k,l,_,hjk,_,h₁,h₂,h₃,h₄⟩ := h c
  have cross (a b d e : Fin N) (he : c a b = c d e) (u v : A) :
      f a u = f b v ↔ f d u = f e v := by
    simpa [c] using congrArg Prod.snd (congrFun (congrFun he u) v)
  have flip (u v : A) (hu : f j u = f k v) : f k u = f j v := by
    have a := (cross _ _ _ _ h₂ u v).mpr hu
    have b := (cross _ _ _ _ h₁ u v).mpr a
    have d := (cross _ _ _ _ h₃ u v).mp hu
    have e := (cross _ _ _ _ h₄ u v).mp d
    exact e.trans (d.symm.trans (hu.trans (a.symm.trans b)))
  refine ⟨j,k,hjk,?_,fun u v => ⟨flip u v, fun he => (flip v u he.symm).symm⟩⟩
  intro u v
  simpa [c] using congrArg Prod.fst (congrFun (congrFun h₄ u) v)

private theorem invariant {R : ℕ → Type} (I : ∀ n, R n → (Fin n → Point) → Prop)
    (e : Point ≃ Point)
    (he : ∀ n r v, I n r v ↔ I n r (e ∘ v))
    {n} (p : F R n) (v : Fin n → Point) : Sat I p v ↔ Sat I p (e ∘ v) := by
  induction p with
  | eq i j => simp [Sat]
  | rel r f => exact he _ r (v ∘ f)
  | neg p ih => exact not_congr (ih v)
  | conj p q ih jh => exact and_congr (ih v) (jh v)
  | ex p ih =>
    rw [Sat, Sat]
    have aux (x : Point) : Sat I p (Fin.cons x v) ↔
        Sat I p (Fin.cons (e x) (e ∘ v)) := by
      rw [ih]
      have h : e ∘ Fin.cons x v = Fin.cons (e x) (e ∘ v) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [h]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x, (aux x).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x, (aux x).mpr hy⟩

private def coord (p : Point) (b : Bool) : ℕ := if b then p.1 else p.2

private theorem stableOfSymmetry {R : ℕ → Type} (I : ∀ n, R n → (Fin n → Point) → Prop)
    (h : ∀ (σ : Equiv.Perm ℕ) n r v, I n r v ↔ I n r ((σ.prodCongr σ) ∘ v)) :
    Stable I := by
  intro a b p
  obtain ⟨N, hex⟩ := exchange (Fin (a+b) × Bool)
  refine ⟨N, ?_⟩
  rintro ⟨x,y,hl⟩
  let vec := fun (s t : Fin N) (u : Fin (a+b) × Bool) =>
    coord (Fin.append (x s) (y t) u.1) u.2
  obtain ⟨j,k,hjk,hs,hc⟩ := hex (fun i => vec i i)
  have pat : ∀ u v, vec j k u = vec j k v ↔ vec k j u = vec k j v := by
    rintro ⟨u,d⟩ ⟨v,e⟩
    cases u using Fin.addCases <;> cases v using Fin.addCases
    · rename_i u v
      simpa [vec] using hs (u.castAdd b,d) (v.castAdd b,e)
    · rename_i u v
      simpa [vec] using hc (u.castAdd b,d) (v.natAdd a,e)
    · rename_i u v
      simpa [vec, eq_comm] using hc (v.castAdd b,e) (u.natAdd a,d)
    · rename_i u v
      simpa [vec] using (hs (u.natAdd a,d) (v.natAdd a,e)).symm
  obtain ⟨σ,hσ⟩ := matchPerm _ _ pat
  have hv : (σ.prodCongr σ) ∘ Fin.append (x j) (y k) = Fin.append (x k) (y j) := by
    funext i
    exact Prod.ext (hσ (i,true)) (hσ (i,false))
  have H := (invariant I _ (h σ) p _).mp ((hl j k).mpr hjk)
  rw [hv] at H
  exact lt_asymm hjk ((hl k j).mp H)

private theorem gridSym (σ τ : Equiv.Perm ℕ) :
    ∀ n r v, grid n r v ↔ grid n r ((σ.prodCongr τ) ∘ v) := by
  intro n r v
  cases r <;> simp [grid]

private theorem constantOfDef {P : Point → Prop} (h : Definable P) (x y : Point) :
    P x ↔ P y := by
  obtain ⟨d,hd⟩ := h
  rw [hd, hd]
  let σ := Equiv.swap x.1 y.1
  let τ := Equiv.swap x.2 y.2
  have hv : (σ.prodCongr τ) ∘ (fun _ : Fin 1 => x) = (fun _ => y) := by
    funext i
    exact Prod.ext (Equiv.swap_apply_left x.1 y.1) (Equiv.swap_apply_left x.2 y.2)
  have H := invariant grid _ (gridSym σ τ) d (fun _ => x)
  rw [hv] at H
  exact H

/- The unique point in the row of x and column of y lies below
the diagonal precisely when the row number is less than the column number. -/
private def ladder : F (Plus Grid) 2 :=
  .ex (.conj (.rel (.old .row) ![0,1])
    (.conj (.rel (.old .col) ![0,2]) (.rel .pred ![0])))

private theorem unstable : ¬ Stable (expand grid below) := by
  intro h
  obtain ⟨k,hk⟩ := h 1 1 ladder
  apply hk
  refine ⟨fun i _ => (i.val,0), fun j _ => (0,j.val), ?_⟩
  intro i j
  change (∃ z : Point, z.1 = i.val ∧ z.2 = j.val ∧ z.1 < z.2) ↔ i.val < j.val
  constructor
  · rintro ⟨z,hi,hj,hz⟩
    exact hi ▸ hj ▸ hz
  · exact fun hij => ⟨(i.val,j.val), rfl, rfl, hij⟩

end OMA.S_mo_211181_c2

open OMA.S_mo_211181_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_211181_c2.main := by
  refine ⟨stableOfSymmetry grid (fun σ => gridSym σ σ), ⟨?_, ?_⟩, ⟨?_, unstable⟩⟩
  · intro h
    have he := constantOfDef h (0,0) (0,1)
    simp [diagonal] at he
  · apply stableOfSymmetry
    intro σ n r v
    cases r with
    | old r => exact gridSym σ σ _ r v
    | pred => simp [expand, diagonal]
  · intro h
    have he := constantOfDef h (0,0) (0,1)
    simp [below] at he
