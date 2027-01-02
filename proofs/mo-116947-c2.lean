import OMAStatements.S_mo_116947_c2
open Set OMA.S_mo_116947_c2

private theorem endpoints {S : Set ℝ} {l u : ℝ} (ne : S.Nonempty)
    (bounds : ∀ x ∈ S, l ≤ x ∧ x ≤ u)
    (hl : l ∈ closure S) (hu : u ∈ closure S) :
    sInf S + sSup S = l + u := by
  have lo := fun x hx => (bounds x hx).1
  have hi := fun x hx => (bounds x hx).2
  have h₁ : S ⊆ Ici (sInf S) := fun _ hx => csInf_le ⟨l, fun {_} hx => lo _ hx⟩ hx
  have h₂ : S ⊆ Iic (sSup S) := fun _ hx => le_csSup ⟨u, fun {_} hx => hi _ hx⟩ hx
  have e₁ : sInf S = l := le_antisymm (closure_minimal h₁ isClosed_Ici hl) (le_csInf ne lo)
  have e₂ : sSup S = u := le_antisymm (csSup_le ne hi) (closure_minimal h₂ isClosed_Iic hu)
  rw [e₁, e₂]

theorem OMA.solution : type_of% @OMA.S_mo_116947_c2.main := by
  refine ⟨fun E => (sInf E + sSup E) / 2, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · rintro E ⟨⟨x,hx⟩,hl,hu,_⟩
    have h := (csInf_le hl hx).trans (le_csSup hu hx)
    exact ⟨by linarith, by linarith⟩
  · rintro A B ⟨ha,al,au,_⟩ ⟨hb,bl,bu,_⟩ _
    dsimp only
    rw [csInf_union al ha bl hb, csSup_union au ha bu hb,
      mem_uIcc]
    have ord := le_total (sInf A + sSup A) (sInf B + sSup B)
    rw [show sInf A ⊓ sInf B = min (sInf A) (sInf B) from rfl,
      show sSup A ⊔ sSup B = max (sSup A) (sSup B) from rfl, min_def, max_def]
    rcases ord with h|h <;> split_ifs <;> first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  · rintro E ⟨he,el,eu,_⟩ a b
    dsimp only
    let f := fun x : ℝ => a*x+b
    have hm : MapsTo f E (f '' E) := fun x hx => ⟨x,hx,rfl⟩
    have hc := hm.closure (by unfold f; fun_prop)
    have hl := hc (csInf_mem_closure he el)
    have hu := hc (csSup_mem_closure he eu)
    rcases le_total 0 a with h | h
    · rw [endpoints (he.image f) ?_ hl hu]
      · unfold f; ring
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨add_le_add (mul_le_mul_of_nonneg_left (csInf_le el hx) h) le_rfl,
          add_le_add (mul_le_mul_of_nonneg_left (le_csSup eu hx) h) le_rfl⟩
    · rw [endpoints (he.image f) ?_ hu hl]
      · unfold f; ring
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨add_le_add (mul_le_mul_of_nonpos_left (le_csSup eu hx) h) le_rfl,
          add_le_add (mul_le_mul_of_nonpos_left (csInf_le el hx) h) le_rfl⟩
  · rintro A B ⟨ha,al,au,_⟩ ⟨hb,bl,bu,_⟩ _
    let S := image2 (· + ·) A B
    have sumcl {x y : ℝ} (hx : x ∈ closure A) (hy : y ∈ closure B) :
        x+y ∈ closure S := by
      have hm : MapsTo (fun z => z+y) A (closure S) := by
        intro z hz
        have hn : MapsTo (fun w => z+w) B S := fun w hw => ⟨z,hz,w,hw,rfl⟩
        exact hn.closure (by fun_prop) hy
      simpa only [closure_closure] using hm.closure (by fun_prop) hx
    have hl := sumcl (csInf_mem_closure ha al) (csInf_mem_closure hb bl)
    have hu := sumcl (csSup_mem_closure ha au) (csSup_mem_closure hb bu)
    have ne : S.Nonempty := by
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨_,x,hx,y,hy,rfl⟩
    dsimp only
    rw [endpoints ne ?_ hl hu]
    · ring
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      exact ⟨add_le_add (csInf_le al hx) (csInf_le bl hy),
        add_le_add (le_csSup au hx) (le_csSup bu hy)⟩
