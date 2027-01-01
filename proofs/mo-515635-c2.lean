import OMAStatements.S_mo_515635_c2

namespace OMA.S_mo_515635_c2
noncomputable section
variable {M X : Type} {k n : ℕ} {p : Sig} {L : FirstOrder.Language.{0,0}}

private theorem least_eq {A : Type} [CompleteLattice A] (F : A → A) (h : Monotone F) :
    solve .least F = sInf {s | F s = s} := by
  classical
  rw [solve, if_pos h]
  let b := sInf {s | F s ≤ s}
  have hb : F b ≤ b := by
    apply le_sInf
    intro s hs
    exact (h (sInf_le hs)).trans hs
  exact le_antisymm (le_sInf fun s hs => sInf_le (show F s ≤ s from le_of_eq hs))
    (sInf_le (show F b = b from le_antisymm hb (sInf_le (h hb))))

private theorem orbit_eq (F : State M k n → State M k n) :
    solve .orbit F = stable F := by
  classical
  have later (j : ℕ) (hj : F (F^[j] ⊥) = F^[j] ⊥) (m : ℕ) (hm : j ≤ m) :
      F^[m] ⊥ = F^[j] ⊥ := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [Function.iterate_succ_apply', ih, hj]
  rw [solve]
  split
  next h =>
    funext i a t
    apply propext
    constructor
    · exact fun ht => ⟨_, h.choose_spec, ht⟩
    · rintro ⟨j,hj,ht⟩
      rw [← later _ h.choose_spec (max h.choose j) (le_max_left _ _),
          later j hj _ (le_max_right _ _)]
      exact ht
  next h =>
    funext i a t
    exact propext ⟨False.elim, fun ⟨j,hj,_⟩ => h ⟨j,hj⟩⟩

private theorem rank_eq (r : M → ℕ) (B : State M k n → State M k n) :
    solve .unique (fun s i a t => B (cutAt r t s) i a t) = byRank r B := by
  classical
  let F : State M k n → State M k n := fun s i a t => B (cutAt r t s) i a t
  have agree (s w : State M k n) (t : M)
      (h : ∀ i a u, r u < r t → s i a u = w i a u) :
      cutAt r t s = cutAt r t w := by
    funext i a u
    unfold cutAt
    by_cases hu : r u < r t
    · rw [h i a u hu]
    · simp [hu]
  have approx (j : ℕ) (t : M) (ht : r t < j) (i : Fin k) (a : Fin n → M) :
      stages r B j i a t = byRank r B i a t := by
    induction j using Nat.strong_induction_on generalizing t i a with
    | h j ih =>
      cases j with
      | zero => omega
      | succ j =>
        unfold byRank
        simp only [stages]
        have hc := agree (stages r B j) (stages r B (r t)) t fun l b u hu =>
          (ih j (by omega) u (by omega) l b).trans (ih (r t) ht u hu l b).symm
        rw [hc]
  have fix : F (byRank r B) = byRank r B := by
    funext i a t
    change B (cutAt r t (byRank r B)) i a t = stages r B (r t + 1) i a t
    simp only [stages]
    rw [agree (stages r B (r t)) (byRank r B) t
      (fun l b u hu => approx (r t) u hu l b)]
  have uniq : ∃! s, F s = s := by
    refine ⟨_, fix, ?_⟩
    intro s hs
    have aux (j : ℕ) (i : Fin k) (a : Fin n → M) (t : M) (ht : r t < j) :
        s i a t = stages r B j i a t := by
      induction j generalizing i a t with
      | zero => omega
      | succ j ih =>
        have hc := agree s (stages r B j) t fun l b u hu => ih l b u (by omega)
        calc
          _ = B (cutAt r t s) i a t := by
            have he := congrArg (fun w : State M k n => w i a t) hs.symm
            exact he
          _ = _ := by rw [hc, stages]
    funext i a t
    exact aux (r t + 1) i a t (Nat.lt_succ_self _)
  change solve .unique F = _
  rw [solve, dif_pos uniq]
  exact uniq.unique uniq.exists.choose_spec fix

private def step (E : M → M → Prop) (s : State M 1 1) : State M 1 1 :=
  fun _ a t => E (a 0) t ∨ ∃ u, s 0 (fun _ => a 0) u ∧ E u t

private theorem tc_eq (E : M → M → Prop) :
    solve .least (step E) = fun _ a t => Relation.TransGen E (a 0) t := by
  classical
  have hm : Monotone (step E) := by
    intro s w h i a t
    exact Or.imp_right fun ⟨u,hu,he⟩ => ⟨u,h _ _ _ hu,he⟩
  rw [solve, if_pos hm]
  apply le_antisymm
  · apply sInf_le
    intro i a t h
    rcases h with he | ⟨u,hu,he⟩
    · exact .single he
    · exact .tail hu he
  · apply le_sInf
    intro s hs i a t h
    change step E s ≤ s at hs
    have aux {x y : M} (q : Relation.TransGen E x y) :
        ∀ (j : Fin 1) (b : Fin 1 → M), b 0 = x → s j b y := by
      induction q with
      | single he =>
        intro j b hb
        exact hs j b _ (Or.inl (hb.symm ▸ he))
      | tail _ he ih =>
        intro j b hb
        exact hs j b _ (Or.inr ⟨_, ih 0 (fun _ => b 0) hb, he⟩)
    exact aux h i a rfl

private def direct : Option (Option X) → Args 1 X
  | none => none
  | some none => some (.inl 0)
  | some (some x) => some (.inr x)

private def lastEdge : Option (Option X) → Option (Args 1 X)
  | none => some none
  | some none => none
  | some (some x) => some (some (.inr x))

private def path (f : Core L p (Option (Option X))) (x y : X) : Core L p X :=
  Core.block (k := 1) (n := 1) .least (fun _ =>
    .disj (.outer (.rename direct f))
      (.ex (.neg (.disj (.neg (.call 0 (fun _ => some (some (.inl 0))) none))
        (.neg (.outer (.rename lastEdge f)))))))
    (.call 0 (fun _ => x) y)

private def tr : {p : Sig} → {X : Type} → Src L p X → Core L p X
  | _, _, .base f => .base f
  | _, _, .neg f => .neg (tr f)
  | _, _, .disj f g => .disj (tr f) (tr g)
  | _, _, .ex f => .ex (tr f)
  | _, _, .call i a t => .call i a t
  | _, _, .outer f => .outer (tr f)
  | _, _, .tc f x y => path (tr f) x y
  | _, _, .lfp fs g => .block .least (fun i => tr (fs i)) (tr g)
  | _, _, .pfp fs g => .block .orbit (fun i => tr (fs i)) (tr g)
  | _, _, .rpr fs g => .block .unique (fun i => .cut none (tr (fs i))) (tr g)

variable [L.Structure M]

private theorem path_eval (r : M → ℕ) (e : Env M p) (v : X → M)
    (f : Core L p (Option (Option X))) (x y : X) :
    (path f x y).eval r e v ↔ Relation.TransGen (fun u w => f.eval r e
      (fun z => Option.elim z w (fun b => Option.elim b u v))) (v x) (v y) := by
  classical
  have hd (a : Fin 1 → M) (t : M) : bindArgs v a t ∘ direct =
      fun z => Option.elim z t (fun b => Option.elim b (a 0) v) := by
    funext z
    rcases z with _ | (_ | z) <;> rfl
  have hl (a : Fin 1 → M) (t u : M) :
      (fun z => Option.elim z u (bindArgs v a t)) ∘ lastEdge =
      fun z => Option.elim z t (fun b => Option.elim b u v) := by
    funext z
    rcases z with _ | (_ | z) <;> rfl
  simp only [path, Core.eval, not_or, not_not, hd, hl]
  exact Iff.of_eq (congrArg (fun s : State M 1 1 => s 0 (fun _ => v x) (v y))
    (tc_eq (fun u w => f.eval r e (fun z => Option.elim z w (fun b => Option.elim b u v)))))

private theorem correct (r : M → ℕ) (f : Src L p X) (e : Env M p) (v : X → M) :
    (tr f).eval r e v ↔ f.eval r e v := by
  classical
  induction f with
  | base | call => simp only [tr, Core.eval, Src.eval]
  | neg f ih | ex f ih | outer f ih => simp only [tr, Core.eval, Src.eval, ih]
  | disj f g ih ig => simp only [tr, Core.eval, Src.eval, ih, ig]
  | tc f x y ih => simp only [tr, path_eval, Src.eval, ih]
  | pfp fs g ih ig => simp only [tr, Core.eval, Src.eval, ih, ig, orbit_eq]
  | rpr fs g ih ig =>
    simp only [tr, Core.eval, Src.eval, ih, ig]
    rw [← rank_eq]
    rfl
  | lfp fs g ih ig =>
    simp only [tr, Core.eval, Src.eval, ih, ig]
    split
    next h => rw [least_eq _ h]
    next h => rw [solve, if_neg h]

end
end OMA.S_mo_515635_c2

open OMA.S_mo_515635_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_515635_c2.main := by
  refine ⟨@tr, ?_⟩
  intro L p X f M inst r e v
  exact correct r f e v
