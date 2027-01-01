import OMAStatements.S_arxiv_2511_16335_c2
import Mathlib
-- ID: arxiv-2511.16335-c2
-- UTC: 2027-01-01T18:44:16Z
-- SHA: d5c36e06075da3c5b942b6354791ad7c5233fa4e
-- Model: GPT-6

open OMA.S_arxiv_2511_16335_c2

set_option maxHeartbeats 8000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_16335_c2.main) := by
  intro h
  -- Rows of the symplectic graph on nonzero binary vectors of length four.
  let row : Fin 15 → ℕ := fun i => [26214, 21845, 13107, 32640, 6630, 10965, 19635, 30840, 7710, 11565, 19275, 2040, 24990, 21165, 13515][i.val]!
  let R := fun i j : Fin 15 => (row i).testBit j.val = true
  have sy : ∀ i j, R i j → R j i := by unfold R row; decide +kernel
  have ir : ∀ i, ¬ R i i := by unfold R row; decide +kernel
  have common : ∀ i j, ∃ k, R i k ∧ R j k := by unfold R row; decide +kernel
  have other : ∀ i j, ∃ k, ¬ R i k ∧ ¬ R j k := by unfold R row; decide +kernel
  have add : ∀ i j, i ≠ j → ∃ k, row k = row i ^^^ row j := by
    unfold row; decide +kernel
  let e := Fintype.equivFin (Fin 15 × Bool)
  let p := fun x => (e.symm x).1
  let G : SimpleGraph (Fin (Fintype.card (Fin 15 × Bool))) :=
    { Adj := fun x y => R (p x) (p y)
      symm := ⟨fun x y => sy (p x) (p y)⟩
      loopless := ⟨fun x => ir (p x)⟩ }
  have conn : G.Connected := by
    constructor
    intro x y
    obtain ⟨i,hi,hj⟩ := common (p x) (p y)
    have pi : p (e (i,false)) = i := by simp [p]
    exact (show G.Adj x (e (i,false)) from (by change R (p x) (p (e (i,false))); rw [pi]; exact hi)).reachable.trans
      (show G.Adj (e (i,false)) y from (by change R (p (e (i,false))) (p y); rw [pi]; exact sy _ _ hj)).reachable
  classical
  have one : ∀ B, IsStdForcingSet G B → stdBlueSet G B 1 = Set.univ := by
    rintro B ⟨n,hn⟩
    -- Every class has a blue representative, as two white twins stay white.
    have rep : ∀ i, ∃ u ∈ B, p u = i := by
      intro i
      by_contra! bad
      have white : ∀ k b, e (i,b) ∉ stdBlueSet G B k := by
        intro k
        induction k with
        | zero => intro b hb; exact bad _ hb (by simp [p])
        | succ k ih =>
          intro b hb
          rw [stdBlueSet] at hb
          rcases hb with hb | ⟨_,u,_,hu,uniq⟩
          · exact ih b hb
          have ha : G.Adj u (e (i,!b)) := by
            change R (p u) (p (e (i,b))) at hu
            change R (p u) (p (e (i,!b)))
            simpa [p] using hu
          have eq := e.injective (uniq _ ha (ih (!b)))
          cases b <;> simp at eq
      exact white n true (by rw [hn]; trivial)
    let iso := fun w i => R i (p w) ∧ ∀ x, x ∉ B → R i (p x) → x = w
    have isol : ∀ k w, w ∈ stdBlueSet G B k → w ∉ B → ∃ i, iso w i := by
      intro k
      induction k with
      | zero => exact fun _ hw h => (h hw).elim
      | succ k ih =>
        intro w hw wb
        rw [stdBlueSet] at hw
        rcases hw with hw | ⟨nw,u,_,hu,uniq⟩
        · exact ih w hw wb
        -- Eliminate unwanted entries by adding earlier isolating rows.
        have elim : ∀ S : Finset _, (∀ x ∈ S, x ∈ stdBlueSet G B k ∧ x ∉ B) →
            ∃ i, R i (p w) ∧ (∀ x ∈ S, ¬ R i (p x)) ∧
              ∀ x, x ∉ stdBlueSet G B k → R i (p x) → x = w := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact fun _ => ⟨p u,hu,by simp,fun x hx ha => uniq x ha hx⟩
          | @insert a S ha rec =>
            intro hs
            obtain ⟨ak,ab⟩ := hs a (by simp)
            have ss := fun x (hx : x ∈ S) => hs x (Finset.mem_insert_of_mem hx)
            obtain ⟨i,iw,si,ui⟩ := rec ss
            by_cases ia : R i (p a)
            · obtain ⟨j,ja,uj⟩ := ih a ak ab
              have off : ∀ x, x ∉ B → x ≠ a → ¬ R j (p x) :=
                fun x xb ne r => ne (uj x xb r)
              have jw := off w wb (by rintro rfl; contradiction)
              obtain ⟨l,hl⟩ := add i j (by rintro rfl; contradiction)
              have same (x) (hx : ¬ R j (p x)) : R l (p x) ↔ R i (p x) := by
                unfold R at *
                simp [hl, Bool.eq_false_iff.mpr hx]
              refine ⟨l,(same w jw).mpr iw,?_,?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · unfold R at ia ja ⊢
                  simp [hl,ia,ja]
                · rw [same x (off x (ss x hx).2 (by rintro rfl; contradiction))]
                  exact si x hx
              · intro x hx rx
                by_cases xb : x ∈ B
                · have sub : ∀ m, B ⊆ stdBlueSet G B m := by
                    intro m
                    induction m with
                    | zero => exact Set.Subset.rfl
                    | succ m hm => rw [stdBlueSet]; exact hm.trans Set.subset_union_left
                  exact (hx (sub k xb)).elim
                exact ui x hx ((same x (off x xb (by rintro rfl; contradiction))).mp rx)
            · exact ⟨i,iw,by simpa [ia] using si,ui⟩
        obtain ⟨i,iw,si,ui⟩ := elim (Finset.univ.filter fun x => x ∈ stdBlueSet G B k ∧ x ∉ B)
          (by simp)
        refine ⟨i,iw,fun x xb rx => ui x ?_ rx⟩
        exact fun hx => si x (by simp [hx,xb]) rx
    rw [Set.eq_univ_iff_forall]
    intro w
    rw [stdBlueSet,stdBlueSet]
    by_cases wb : w ∈ B
    · exact Or.inl wb
    obtain ⟨i,iw,ui⟩ := isol n w (by rw [hn]; trivial) wb
    obtain ⟨u,ub,pu⟩ := rep i
    subst i
    exact Or.inr ⟨wb,u,ub,iw,fun x hx xb => ui x xb hx⟩
  have proper : ∃ B, IsStdForcingSet G B ∧ B ⊂ Set.univ := by
    let x := e (0,false)
    obtain ⟨j,hj,_⟩ := common (p x) (p x)
    let y := e (j,false)
    have adj : G.Adj y x := by
      change R (p y) (p x)
      simpa [y,p] using sy _ _ hj
    refine ⟨{x}ᶜ,⟨1,?_⟩,Set.ssubset_univ_iff.mpr (by simp)⟩
    rw [Set.eq_univ_iff_forall]
    intro z
    rw [stdBlueSet,stdBlueSet]
    by_cases hz : z = x
    · subst z
      exact Or.inr ⟨by simp,y,adj.ne,adj,fun a _ ha => by simpa using ha⟩
    exact Or.inl hz
  have time (B) (hb : IsMinimalStdForcingSet G B) : stdPropTime G B hb.1 = 1 := by
    unfold stdPropTime
    apply Nat.le_antisymm (Nat.find_min' hb.1 (one B hb.1))
    by_contra! h0
    have eq := Nat.find_spec hb.1
    rw [show Nat.find hb.1 = 0 by omega, stdBlueSet] at eq
    obtain ⟨C,hc,cs⟩ := proper
    exact hb.2 C (eq.symm ▸ cs) hc
  have upper : upperStdPropTime G = 1 := by
    unfold upperStdPropTime
    suffices {t : ℕ | ∃ (B : Set _) (h : IsMinimalStdForcingSet G B), stdPropTime G B h.1 = t} = {1} by
      rw [this,csSup_singleton]
    ext t
    constructor
    · rintro ⟨B,hb,rfl⟩
      exact time B hb
    · rintro (rfl : t = 1)
      obtain ⟨C,hc,_⟩ := proper
      obtain ⟨B,hb,hm⟩ := (Set.toFinite {B | IsStdForcingSet G B}).exists_minimal ⟨C,hc⟩
      have m : IsMinimalStdForcingSet G B := ⟨hb,fun D hd hf => hd.2 (hm hf hd.1)⟩
      exact ⟨B,m,time B m⟩
  rcases (h.2 _ G conn upper).2 with top | ⟨t,ht,part,cross,parts⟩
  · have a : G.Adj (e (0,false)) (e (0,true)) := by rw [top]; simp
    change R (p (e (0,false))) (p (e (0,true))) at a
    simp [p,ir] at a
  · have constant (x y) : part x = part y := by
      obtain ⟨k,hx,hy⟩ := other (p x) (p y)
      let z := e (k,false)
      have pz : p z = k := by simp [z,p]
      rw [← pz] at hx hy
      exact (Classical.byContradiction fun ne => hx (cross x z ne) : part x = part z).trans
        (Classical.byContradiction fun ne => hy (cross y z ne)).symm
    have onto (i) : ∃ x, part x = i := by
      rcases parts i with ⟨⟨x,_,_,hx,_⟩,_⟩ | ⟨_,⟨x,_,_,hx,_⟩,_⟩ <;> exact ⟨x,hx⟩
    obtain ⟨x,hx⟩ := onto ⟨0,by omega⟩
    obtain ⟨y,hy⟩ := onto ⟨1,by omega⟩
    have eq := congrArg Fin.val (hx.symm.trans ((constant x y).trans hy))
    exact Nat.zero_ne_one eq
