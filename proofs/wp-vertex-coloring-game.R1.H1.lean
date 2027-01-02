import OMAReductions.R_wp_vertex_coloring_game_R1

-- Credit: @RiverMint78

section

open OMA.S_wp_vertex_coloring_game Relation Function

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private def PartialProper (G : SimpleGraph V) (colors : V → Option (Fin k)) : Prop :=
  ∀ u v c, G.Adj u v → colors u = some c → colors v ≠ some c

private def ProtectedBy (G : SimpleGraph V) (γ : V → Option (Fin 3)) (v : V) (c : Fin 3) : Prop :=
  ∀ w, G.Adj v w →
    (∃ d, d ≠ c ∧ γ w = some d) ∨ (γ w = none ∧ ∃ u, G.Adj w u ∧ γ u = some c)

private def Agree (G : SimpleGraph V) (γ₂ : V → Option (Fin 2)) (γ₃ : V → Option (Fin 3))
    (e : Equiv.Perm (Fin 3)) (v : V) : Prop :=
  ∀ u, ReflTransGen G.Adj v u → γ₃ u = (γ₂ u).map fun b => e b.castSucc

private lemma protectedBy_legal {γ : V → Option (Fin 3)} {v : V} {c : Fin 3}
    (hp : ProtectedBy G γ v c) (hv : γ v = none) : LegalMove G γ v c :=
  ⟨hv, fun w h _ => by have := hp w h; grind⟩

private lemma ready_of {γ₂ : V → Option (Fin 2)} {γ₃ : V → Option (Fin 3)} {e : Equiv.Perm (Fin 3)}
    (h : ∀ v, (∃ c, ProtectedBy G γ₃ v c) ∨ Agree G γ₂ γ₃ e v) : NoBlockedVertex G γ₃ := fun v hv => by
  rcases h v with ⟨c, hc⟩ | hm
  · exact ⟨c, protectedBy_legal hc hv⟩
  · exact ⟨e (Fin.last 2), hv, fun w hw => by simp [hm w (.single hw)]⟩

variable [DecidableEq V]

private lemma protectedBy_update {γ : V → Option (Fin 3)} {v x : V} {c d : Fin 3}
    (hp : ProtectedBy G γ v c) (hleg : LegalMove G γ x d) :
    ProtectedBy G (update γ x (some d)) v c := fun w hadj => by
  have := hp w hadj
  grind [LegalMove, update_apply]

private lemma partialProper_update {γ : V → Option (Fin k)} (hp : PartialProper G γ)
    {v : V} {c : Fin k} (hleg : LegalMove G γ v c) : PartialProper G (update γ v (some c)) := by
  intro x y d hxy hx hy
  rw [update_apply] at hx hy
  split_ifs at hx hy with h h' h'
  · exact hxy.ne (h.trans h'.symm)
  · exact hleg.2 y (h ▸ hxy) (hy.trans hx.symm)
  · exact hleg.2 x (h' ▸ hxy.symm) (hx.trans hy.symm)
  · exact hp x y d hxy hx hy

private lemma extends_coloring {turn : Player} {colors : V → Option (Fin k)}
    (hwin : AliceWinsFrom G k turn colors) (hp : PartialProper G colors) :
    ∃ g : V → Fin k, (∀ u v, G.Adj u v → g u ≠ g v) ∧ ∀ u c, colors u = some c → g u = c := by
  suffices ∃ f, PartialProper G f ∧ (∀ v, ∃ c, f v = some c) ∧ ∀ u c, colors u = some c → f u = some c by
    obtain ⟨f, hf, full, he⟩ := this
    choose g hg using full
    exact ⟨g, fun u v h e => hf u v _ h (hg u) (e ▸ hg v), fun u c hu =>
      Option.some.inj ((hg u).symm.trans (he u c hu))⟩
  induction hwin with
  | complete _ colors full => exact ⟨colors, hp, full, fun _ _ => id⟩
  | alice colors _ v c legal _ ih =>
    obtain ⟨f, hf, full, he⟩ := ih (partialProper_update hp legal)
    exact ⟨f, hf, full, fun u d hu => he u d (by grind [LegalMove, update_apply])⟩
  | bob colors ready _ ih =>
    by_cases full : ∃ v, colors v = none
    · obtain ⟨v, hv⟩ := full
      obtain ⟨c, hleg⟩ := ready v hv
      obtain ⟨f, hf, full, he⟩ := ih v c hleg (partialProper_update hp hleg)
      exact ⟨f, hf, full, fun u d hu => he u d (by grind [update_apply])⟩
    · exact ⟨colors, hp, fun v => Option.ne_none_iff_exists'.1 fun h => full ⟨v, h⟩, fun _ _ => id⟩

private lemma master_lemma {γ : V → Option (Fin 2)} {γ₃ : V → Option (Fin 3)} {e : Equiv.Perm (Fin 3)}
    (hp : PartialProper G γ) (hwin : AliceWinsFrom G 2 .bob γ) {x v : V} (hr : ReflTransGen G.Adj x v)
    (hx : γ x ≠ none) (hm : Agree G γ γ₃ e v) : ∃ c, ProtectedBy G γ₃ v c := by
  obtain ⟨g, hg, he⟩ := extends_coloring hwin hp
  refine ⟨e (g v).castSucc, fun w hadj => ?_⟩
  have hw' := hm w (.single hadj)
  cases hw : γ w with
  | some d =>
    exact .inl ⟨e d.castSucc, fun h => hg v w hadj ((by simpa using h : d = g v).symm.trans (he w d hw).symm),
      by simp [hw', hw]⟩
  | none =>
    obtain ⟨u, hwu, hu⟩ : ∃ u, G.Adj w u ∧ γ u = some (g v) := by
      by_contra hno
      push Not at hno
      cases hwin with
      | complete _ _ full => simpa [hw] using full w
      | bob _ _ hbob =>
        obtain ⟨g', hg', he'⟩ := extends_coloring (hbob w (g v) ⟨hw, hno⟩) (partialProper_update hp ⟨hw, hno⟩)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hx
        have key : ∀ y, ReflTransGen G.Adj x y → g' y = g y := fun y h => by
          induction h with
          | refl => rw [he x b hb, he' x b (by grind [update_apply])]
          | tail _ h ih => have := hg _ _ h; have := hg' _ _ h; omega
        exact hg v w hadj ((he' w _ (update_self ..)).symm.trans (key w (hr.tail hadj)))
    exact .inr ⟨by simp [hw', hw], u, hwu, by simp [hm u (.tail (.single hadj) hwu), hu]⟩

private lemma sim_both {turn : Player} {γ₂ : V → Option (Fin 2)} (hwin : AliceWinsFrom G 2 turn γ₂) :
    ∀ γ₃ : V → Option (Fin 3), PartialProper G γ₂ → (∀ v, γ₃ v = none ↔ γ₂ v = none) →
      (match turn with
       | .alice => ∃ e, ∀ v, (∃ c, ProtectedBy G γ₃ v c) ∨ Agree G γ₂ γ₃ e v
       | .bob => ∀ x v, ReflTransGen G.Adj x v → γ₂ x ≠ none → ∃ c, ProtectedBy G γ₃ v c) →
      AliceWinsFrom G 3 turn γ₃ := by
  induction hwin with
  | complete turn γ₂ full =>
    intro γ₃ _ hnone _
    refine .complete turn γ₃ fun v => Option.ne_none_iff_exists'.1 fun h => ?_
    simpa [(hnone v).1 h] using full v
  | alice γ₂ _ y₀ b₀ hleg2 hwin2_next ih =>
    intro γ₃ hp2 hnone ⟨e, h⟩
    have hy₀ := (hnone y₀).2 hleg2.1
    obtain ⟨d, hleg3, hd⟩ : ∃ d, LegalMove G γ₃ y₀ d ∧ (Agree G γ₂ γ₃ e y₀ → d = e b₀.castSucc) := by
      by_cases hm : Agree G γ₂ γ₃ e y₀
      · refine ⟨_, ⟨hy₀, fun w hw => ?_⟩, fun _ => rfl⟩
        rw [hm w (.single hw)]
        simpa using hleg2.2 w hw
      · obtain ⟨c, hc⟩ := (h y₀).resolve_right hm
        exact ⟨c, protectedBy_legal hc hy₀, (absurd · hm)⟩
    have hp2' := partialProper_update hp2 hleg2
    refine .alice γ₃ (ready_of h) y₀ d hleg3 (ih _ hp2' (fun v => ?_) fun x v hr hx => ?_)
    · by_cases hv : v = y₀ <;> simp [hv, hnone]
    · rcases h v with ⟨c, hc⟩ | hm
      · exact ⟨c, protectedBy_update hc hleg3⟩
      refine master_lemma (e := e) hp2' hwin2_next hr hx fun u hu => ?_
      by_cases huy : u = y₀
      · subst huy
        simp [hd fun w hw => hm w (hu.trans hw)]
      · simp [huy, hm u hu]
  | bob γ₂ ready2 _ ih =>
    intro γ₃ hp2 hnone hlock
    have := G.symm
    have split : ∀ e v, (∃ c, ProtectedBy G γ₃ v c) ∨ Agree G γ₂ γ₃ e v := fun e v =>
      or_iff_not_imp_left.2 fun h u hu => by
        have h2 : γ₂ u = none := by_contra fun hx => h (hlock u v (symm hu) hx)
        rw [h2, (hnone u).2 h2]; rfl
    refine .bob γ₃ (ready_of (split (.refl _))) fun v₀ c₃ hleg3 => ?_
    obtain ⟨b₀, hleg2⟩ := ready2 v₀ ((hnone v₀).1 hleg3.1)
    refine ih v₀ b₀ hleg2 _ (partialProper_update hp2 hleg2) (fun v => ?_)
      ⟨Equiv.swap b₀.castSucc c₃, fun v => ?_⟩
    · by_cases hv : v = v₀ <;> simp [hv, hnone]
    · refine (split (Equiv.swap b₀.castSucc c₃) v).imp (fun ⟨c, hc⟩ => ⟨c, protectedBy_update hc hleg3⟩) fun hm u hu => ?_
      by_cases huv : u = v₀
      · simp [huv]
      · simp [huv, hm u hu]

end

theorem OMA.solution : OMA.R_wp_vertex_coloring_game_R1.H1 := by
  intro n G _ _ _ _ hwin2
  exact sim_both hwin2 (fun _ => none) (fun _ _ _ _ => nofun) (fun _ => iff_of_true rfl rfl) ⟨.refl _, fun _ => .inr fun _ _ => rfl⟩
