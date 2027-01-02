import OMAStatements.S_mo_426532_c2

open CategoryTheory Limits OMA.S_mo_426532_c2

namespace OMA.S_mo_426532_c2

variable {C : Type*} {D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
  (a : L ⊣ R) {Z : C} {Y Y' : D}

private theorem probe_ext {p q : Probe L Z Y}
    (h : ∀ X g, p.app X g = q.app X g) : p = q := by
  cases p
  cases q
  congr
  exact funext fun X => funext (h X)

private def encode (m : R.obj Y ⟶ Z) : Probe L Z Y where
  app X g := a.homEquiv X Y g ≫ m
  natural f g := by rw [a.homEquiv_naturality_left, Category.assoc]

private def decode (p : Probe L Z Y) : R.obj Y ⟶ Z :=
  p.app _ (a.counit.app Y)

private theorem encode_decode (p : Probe L Z Y) : encode a (decode a p) = p := by
  apply probe_ext
  intro X g
  change a.homEquiv X Y g ≫ p.app _ (a.counit.app Y) = p.app X g
  rw [← p.natural, ← a.homEquiv_counit, Equiv.symm_apply_apply]

private theorem decode_encode (m : R.obj Y ⟶ Z) : decode a (encode a m) = m := by
  change a.homEquiv _ Y (a.counit.app Y) ≫ m = m
  have e := (a.homEquiv (R.obj Y) Y).apply_symm_apply (𝟙 _)
  rw [a.homEquiv_counit, L.map_id, Category.id_comp] at e
  rw [e, Category.id_comp]

private theorem pull_encode (f : Y' ⟶ Y) (m : R.obj Y ⟶ Z) :
    (encode a m).pull f = encode a (R.map f ≫ m) := by
  apply probe_ext
  intro X g
  change a.homEquiv X Y (g ≫ f) ≫ m = a.homEquiv X Y' g ≫ R.map f ≫ m
  rw [a.homEquiv_naturality_right, Category.assoc]

private theorem decode_pull (f : Y' ⟶ Y) (p : Probe L Z Y) :
    decode a (p.pull f) = R.map f ≫ decode a p := by
  rw [← encode_decode a p, pull_encode, decode_encode, decode_encode]

end OMA.S_mo_426532_c2

theorem OMA.solution : type_of% @OMA.S_mo_426532_c2.main := by
  intro Φ C _ D _ L R a
  constructor
  · intro h J inst hJ F c hc Z p hp
    have := h J hJ
    let t := isColimitOfPreserves R hc
    let s : Cocone (F ⋙ R) :=
      { pt := Z
        ι := { app := fun j => decode a (p j)
               naturality := by
                 intro i j f
                 change R.map (F.map f) ≫ decode a (p j) = decode a (p i) ≫ 𝟙 Z
                 rw [← decode_pull, hp f, Category.comp_id] } }
    refine ⟨encode a (t.desc s), ?_, ?_⟩
    · intro j
      have e : R.map (c.ι.app j) ≫ t.desc s = decode a (p j) := t.fac s j
      rw [pull_encode, e, encode_decode]
    · intro q hq
      have e : decode a q = t.desc s := by
        apply t.uniq s
        intro j
        change R.map (c.ι.app j) ≫ decode a q = decode a (p j)
        rw [← decode_pull, hq j]
      rw [← e, encode_decode]
  · intro h J inst hJ
    constructor
    intro F
    constructor
    intro c hc
    have ex (s : Cocone (F ⋙ R)) :
        ∃! q : Probe L s.pt c.pt, ∀ j, q.pull (c.ι.app j) = encode a (s.ι.app j) := by
      apply h J hJ F c hc s.pt (fun j => encode a (s.ι.app j))
      intro i j f
      have e : R.map (F.map f) ≫ s.ι.app j = s.ι.app i := s.w f
      rw [pull_encode, e]
    unfold ExistsUnique at ex
    choose q fac uniq using ex
    refine ⟨{ desc := fun s => decode a (q s), fac := ?_, uniq := ?_ }⟩
    · intro s j
      change R.map (c.ι.app j) ≫ decode a (q s) = s.ι.app j
      rw [← decode_pull, fac s j, decode_encode]
    · intro s m hm
      have e : encode a m = q s := by
        apply uniq s
        intro j
        have hj : R.map (c.ι.app j) ≫ m = s.ι.app j := hm j
        rw [pull_encode, hj]
      change m = decode a (q s)
      rw [← e, decode_encode]
