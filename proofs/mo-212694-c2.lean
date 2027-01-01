import OMAStatements.S_mo_212694_c2

namespace OMA.S_mo_212694_c2
variable {M : Type} [CommMonoid M] {P A B : Set M}

private theorem swapMem {x y : M} (h : x * y ∈ P) : y * x ∈ P := by
  rwa [mul_comm]

private theorem extens (P A : Set M) : A ⊆ perp P (perp P A) :=
  fun x hx y hy => swapMem (hy x hx)

private theorem rect : Clique P (block A B) ↔ B ⊆ perp P A := by
  constructor
  · intro h y hy x hx
    exact (h (true,y) hy (false,x) hx).resolve_left (by simp)
  · rintro h ⟨b,x⟩ hx ⟨c,y⟩ hy
    cases b <;> cases c
    · exact Or.inl rfl
    · exact Or.inr (swapMem (h hy x hx))
    · exact Or.inr (h hx y hy)
    · exact Or.inl rfl

private theorem unpack (K : Set (Bool × M)) : block (points K) (tests K) = K := by
  ext ⟨b,x⟩
  cases b <;> rfl

private theorem monoBlock {C D : Set M} (h : A ⊆ C) (g : B ⊆ D) :
    block A B ⊆ block C D := by
  rintro ⟨b,x⟩ hx
  cases b
  · exact h hx
  · exact g hx

private theorem sides {K : Set (Bool × M)} (h : Clique P K) :
    tests K ⊆ perp P (points K) ∧ points K ⊆ perp P (tests K) := by
  have t : tests K ⊆ perp P (points K) := rect.mp (by rwa [unpack])
  exact ⟨t, fun x hx y hy => swapMem (t hy x hx)⟩

private def encode (F : Fact P) : MaxClique P := by
  refine ⟨block F.val (perp P F.val), rect.mpr (Set.Subset.rfl), ?_⟩
  intro L inc cl
  have a : F.val ⊆ points L := fun x hx => @inc (false,x) hx
  have b : perp P F.val ⊆ tests L := fun x hx => @inc (true,x) hx
  have d : points L ⊆ perp P (perp P F.val) :=
    fun x hx y hy => (sides cl).2 hx y (b hy)
  rw [F.property] at d
  exact (unpack L) ▸ (show block (points L) (tests L) ⊆ block F.val (perp P F.val) from
    monoBlock d (fun y hy x hx => (sides cl).1 hy x (a hx)))

private theorem recover (K : MaxClique P) :
    tests K.val = perp P (points K.val) ∧ points K.val = perp P (tests K.val) := by
  obtain ⟨a,b⟩ := sides K.property.1
  have i : K.val ⊆ block (points K.val) (perp P (points K.val)) :=
    (unpack K.val).symm.subset.trans (monoBlock Set.Subset.rfl a)
  have j : K.val ⊆ block (perp P (tests K.val)) (tests K.val) :=
    (unpack K.val).symm.subset.trans (monoBlock b Set.Subset.rfl)
  exact ⟨Set.Subset.antisymm a (fun x hx =>
    K.property.2 _ i (rect.mpr Set.Subset.rfl) (show (true,x) ∈ block (points K.val) (perp P (points K.val)) from hx)),
    Set.Subset.antisymm b (fun x hx =>
    K.property.2 _ j (rect.mpr (extens P _)) (show (false,x) ∈ block (perp P (tests K.val)) (tests K.val) from hx))⟩

private def equivFacts (P : Set M) : Fact P ≃ MaxClique P where
  toFun := encode
  invFun K := ⟨points K.val, by rw [← (recover K).1, ← (recover K).2]⟩
  left_inv F := Subtype.ext rfl
  right_inv K := by
    apply Subtype.ext
    change block (points K.val) (perp P (points K.val)) = K.val
    rw [← (recover K).1, unpack]

end OMA.S_mo_212694_c2

open OMA.S_mo_212694_c2

theorem OMA.solution : type_of% @OMA.S_mo_212694_c2.main := by
  intro M inst P
  refine ⟨fun _ => Or.inl rfl, fun _ _ h => h.imp Eq.symm swapMem,
    equivFacts P, fun _ => rfl, ?_⟩
  intro A B C
  have closed : ∀ {x : M}, x ∈ perp P (perp P C.val) → x ∈ C.val :=
    fun {_} h => C.property ▸ h
  have raw : tensor P A.val B.val ⊆ C.val ↔ products A.val B.val ⊆ C.val := by
    constructor
    · exact fun h => (extens P _).trans h
    · exact fun h z hz => closed (fun t ht => hz t (fun w hw => ht w (h hw)))
  refine ⟨Set.Subset.antisymm ?_ (extens P _), raw.trans ?_, raw.trans ?_⟩
  · intro y hy x hx
    apply closed
    intro t ht
    have q : x * t ∈ perp P (lolli A.val C.val) := by
      intro z hz
      rw [show x * t * z = t * (x * z) by ac_rfl]
      exact ht _ (hz x hx)
    rw [show x * y * t = y * (x * t) by ac_rfl]
    exact hy _ q
  · change products A.val B.val ⊆ C.val ↔
      Clique P (block (products A.val B.val) (perp P C.val))
    rw [rect]
    exact ⟨fun h t ht z hz => ht z (h hz),
      fun h z hz => closed (fun t ht => swapMem (h ht z hz))⟩
  · constructor
    · exact fun h y hy x hx => h ⟨x,hx,y,hy,rfl⟩
    · rintro h _ ⟨x,hx,y,hy,rfl⟩
      exact h hy x hx
