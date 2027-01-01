import OMAStatements.S_mo_304405_c2

open CategoryTheory OMA.S_mo_304405_c2 unitInterval
namespace KnotMotion
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {a b c : FundamentalGroupoid (Emb X Y)}

noncomputable def splice {A : Type} (F G : I → A) (t : I) : A :=
  if h : (t : ℝ) ≤ 1 / 2 then F ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else G ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

private theorem paste {A : Type} (F G : I → A) (ev : A → Y → Y)
    (hf : Continuous (fun z : I × Y => ev (F z.1) z.2))
    (hg : Continuous (fun z : I × Y => ev (G z.1) z.2)) (h : G 0 = F 1) :
    Continuous (fun z : I × Y => ev (splice F G z.1) z.2) := by
  let p : ∀ y, Path (ev (F 0) y) (ev (F 1) y) := fun y =>
    ⟨⟨fun t => ev (F t) y, hf.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
  let q : ∀ y, Path (ev (F 1) y) (ev (G 1) y) := fun y =>
    ⟨⟨fun t => ev (G t) y, hg.comp (continuous_id.prodMk continuous_const)⟩,
      congrArg (fun m => ev m y) h, rfl⟩
  have hc := Path.trans_continuous_family p (hf.comp continuous_swap)
    q (hg.comp continuous_swap)
  apply (hc.comp continuous_swap).congr
  intro z
  change ((p z.2).trans (q z.2)) z.1 = _
  rw [Path.trans_apply]
  unfold splice
  split <;> rfl

private theorem backwards {u : a ⟶ b} (hu : Realized a b u) :
    Realized b a (Groupoid.inv u) := by
  obtain ⟨p, rfl, H, ⟨h0, hf, hg⟩, hp⟩ := hu
  let K := fun t : I => (H 1).symm.trans (H (σ t))
  refine ⟨p.symm, rfl, K, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [K]
  · exact hf.comp ((continuous_symm.comp continuous_fst).prodMk
      ((H 1).symm.continuous.comp continuous_snd))
  · exact (H 1).continuous.comp (hg.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd))
  · intro t x
    have hb := hp 1 x
    rw [p.target] at hb
    change (p (σ t)).val x = H (σ t) ((H 1).symm (b.as.val x))
    rw [hp, hb, Homeomorph.symm_apply_apply]

private theorem chain {u : a ⟶ b} {v : b ⟶ c} (hu : Realized a b u)
    (hv : Realized b c v) : Realized a c (u ≫ v) := by
  obtain ⟨p, rfl, H, ⟨h0, hf, hg⟩, hp⟩ := hu
  obtain ⟨q, rfl, K, ⟨k0, kf, kg⟩, hq⟩ := hv
  let L := fun t : I => (H 1).trans (K t)
  have join : L 0 = H 1 := by unfold L; rw [k0]; rfl
  refine ⟨p.trans q, rfl, splice H L, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [splice] using h0
  · exact paste H L (fun m y => m y) hf
      (kf.comp (continuous_fst.prodMk ((H 1).continuous.comp continuous_snd))) join
  · exact paste H L (fun m y => m.symm y) hg ((H 1).symm.continuous.comp kg) join
  · intro t x
    have hb := hp 1 x
    rw [p.target] at hb
    rw [Path.trans_apply]
    unfold splice
    split
    · exact hp _ _
    · rw [hq, hb]
      rfl

private theorem orbit (H : I → Y ≃ₜ Y) (hm : Motion H)
    (he : ∀ x, H 1 (a.as.val x) = b.as.val x) :
    ∃ u : a ⟶ b, Realized a b u := by
  let f : I → C(X, Y) := fun t =>
    ⟨fun x => H t (a.as.val x), (H t).continuous.comp a.as.val.continuous⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (hm.2.1.comp (continuous_fst.prodMk (a.as.val.continuous.comp continuous_snd)))
  let g : I → Emb X Y := fun t => ⟨f t, (H t).isEmbedding.comp a.as.property⟩
  have h0 : g 0 = a.as := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change H 0 (a.as.val x) = _
    rw [hm.1]
    rfl
  have h1 : g 1 = b.as := Subtype.ext (ContinuousMap.ext he)
  let p : Path a.as b.as := ⟨⟨g, hf.subtype_mk _⟩, h0, h1⟩
  exact ⟨_, p, rfl, H, hm, fun _ _ => rfl⟩
end KnotMotion

open KnotMotion in
theorem OMA.solution : type_of% @OMA.S_mo_304405_c2.main := by
  intro X Y _ _
  let S : Subgroupoid (FundamentalGroupoid (Emb X Y)) :=
    { arrows := fun a b => {u | Realized a b u}
      inv := fun h => backwards h
      mul := by intro a b c u h v k; exact chain h k }
  have w : ∀ a, a ∈ S.objs := fun a =>
    ⟨𝟙 a, Path.refl a.as, rfl, fun _ => Homeomorph.refl Y,
      ⟨rfl, continuous_snd, continuous_snd⟩, fun _ _ => rfl⟩
  refine ⟨S, fun _ _ _ => Iff.rfl, w, ?_⟩
  intro a b
  constructor
  · rintro ⟨i⟩
    obtain ⟨p, _, H, hm, hp⟩ : Realized a b i.hom.val := i.hom.property
    refine ⟨H, hm, fun x => ?_⟩
    rw [← hp, p.target]
  · rintro ⟨H, hm, he⟩
    obtain ⟨u, hu⟩ := orbit (a := a) (b := b) H hm he
    let f : (⟨a, w a⟩ : S.objs) ⟶ ⟨b, w b⟩ := ⟨u, hu⟩
    exact ⟨asIso f⟩
