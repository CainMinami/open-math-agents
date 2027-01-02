import OMAStatements.S_mo_281646_c2

namespace OMA.S_mo_281646_c2
variable {K : Type} [Field K] {m : ℕ}

private theorem brickIndec {A : Rep K m} (h : Brick A) : Indec A := by
  refine ⟨h.1, ?_⟩
  intro f g e hf hg
  obtain ⟨c, u, v⟩ := h.2 f g e
  by_cases hc : c = 0
  · left
    simp [u, v, hc]
  right
  constructor
  · intro x
    apply smul_right_injective _ hc
    dsimp only
    rw [← u, hf, u]
  · intro x
    apply smul_right_injective _ hc
    dsimp only
    rw [← v, hg, v]

private abbrev pencil (i : Fin m) (t : K) : Rep K m where
  V := K
  W := K
  a j := if j = i then LinearMap.id else t • LinearMap.id

private theorem pencilBrick (i : Fin m) (t : K) : Brick (pencil i t) := by
  simp only [Brick, pencil]
  refine ⟨Or.inl (inferInstanceAs (Nontrivial K)), ?_⟩
  intro f g e
  change K →ₗ[K] K at f g
  have h : g 1 = f 1 := by simpa using e i 1
  refine ⟨f 1, ?_, ?_⟩
  · intro x
    change f (x : K) = f 1 * x
    simpa [mul_comm] using f.map_smul (x : K) 1
  · intro x
    change g (x : K) = f 1 * x
    simpa [h, mul_comm] using g.map_smul (x : K) 1

private theorem parameter {i j : Fin m} (hne : j ≠ i) {t : K} {B : Rep K m}
    (h : Iso (pencil i t) B) :
    (∀ x, B.a j x = t • B.a i x) ∧ ∃ x, B.a i x ≠ 0 := by
  simp only [Iso, pencil] at h
  obtain ⟨p, q, e⟩ := h
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := p.surjective x
    rw [← e, ← e]
    simp [hne]
    exact q.map_smul t y
  · refine ⟨p 1, ?_⟩
    rw [← e, map_ne_zero_iff _ q.injective]
    simp

private theorem bound [Infinite K] (h : FinTypes (Brick (K := K) (m := m))) :
    m ≤ 1 := by
  by_contra! hm
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, hm⟩
  have hij : j ≠ i := by simp [i, j]
  obtain ⟨S, hs, H⟩ := h
  have hh (t : K) : ∃ B : S, Iso (pencil i t) B.val := by
    obtain ⟨B, hb, he⟩ := H _ (pencilBrick i t)
    exact ⟨⟨B, hb⟩, he⟩
  choose b hb using hh
  have inj : Function.Injective b := by
    intro t u htu
    have ht := hb t
    rw [htu] at ht
    obtain ⟨ht', x, hx⟩ := parameter hij ht
    exact smul_left_injective K hx ((ht' x).symm.trans ((parameter hij (hb u)).1 x))
  let := hs.fintype
  have := Finite.of_injective b inj
  exact not_finite K

variable {U : Type} [AddCommGroup U] [Module K U]

private theorem dualOne (x : U) (hx : x ≠ 0) :
    ∃ l : U →ₗ[K] K, l x = 1 := by
  let b := Module.Free.chooseBasis K U
  have h : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hn
    apply hx
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact hn i
  obtain ⟨i, hi⟩ := h
  exact ⟨(b.repr x i)⁻¹ • b.coord i, by
    change (b.repr x i)⁻¹ * b.repr x i = 1
    exact inv_mul_cancel₀ hi⟩

private def coordEquiv (l : U →ₗ[K] K) (x : U) (hx : l x = 1)
    (h : ∀ z, l z • x = z) : U ≃ₗ[K] K :=
  { l with
    invFun := fun c => c • x
    left_inv := h
    right_inv := by intro c; simp [hx] }

private abbrev Z (k : Type) := Fin 0 → k

private abbrev src (k : Type) [Field k] (r : ℕ) : Rep k r where
  V := k
  W := Z k
  a _ := 0

private abbrev tgt (k : Type) [Field k] (r : ℕ) : Rep k r where
  V := Z k
  W := k
  a _ := 0

private abbrev edge (k : Type) [Field k] (r : ℕ) : Rep k r where
  V := k
  W := k
  a _ := LinearMap.id

private theorem idem (l : U →ₗ[K] K) (x : U) (hx : l x = 1) :
    ∀ z, l.smulRight x (l.smulRight x z) = l.smulRight x z := by
  intro z
  simp [LinearMap.smulRight_apply, hx]

private theorem small (hm : m ≤ 1) : FinTypes (Indec (K := K) (m := m)) := by
  refine ⟨{src K m, tgt K m, edge K m}, by simp, ?_⟩
  intro A h
  by_cases ha : ∃ i x, A.a i x ≠ 0
  · obtain ⟨i, x, hx⟩ := ha
    obtain ⟨l, hl⟩ := dualOne (K := K) _ hx
    let u := l.comp (A.a i)
    have hu : u x = 1 := hl
    have comm : ∀ j z, l.smulRight (A.a i x) (A.a j z) = A.a j (u.smulRight x z) := by
      intro j z
      have hj : j = i := Fin.ext (by omega)
      subst j
      simp [u]
    rcases h.2 _ _ comm (idem u x hu) (idem l _ hl) with hz | hi
    · exact (hx (by simpa [hl] using hz.2 (A.a i x))).elim
    refine ⟨edge K m, by simp, coordEquiv u x hu hi.1,
      coordEquiv l _ hl hi.2, ?_⟩
    intro j z
    have hj : j = i := Fin.ext (by omega)
    subst j
    rfl
  push Not at ha
  rcases h.1 with hv | hw
  · obtain ⟨x, hx⟩ := exists_ne (0 : A.V)
    obtain ⟨l, hl⟩ := dualOne (K := K) _ hx
    rcases h.2 (l.smulRight x) 0 (by simp [ha]) (idem l x hl) (by simp) with hz | hi
    · exact (hx (by simpa [hl] using hz.1 x)).elim
    have : Subsingleton A.W := ⟨fun a b => (hi.2 a).symm.trans (hi.2 b)⟩
    refine ⟨src K m, by simp, coordEquiv l x hl hi.1,
      LinearEquiv.ofSubsingleton A.W (Z K), ?_⟩
    intro j z
    exact Subsingleton.elim (α := Z K) _ _
  · obtain ⟨y, hy⟩ := exists_ne (0 : A.W)
    obtain ⟨l, hl⟩ := dualOne (K := K) _ hy
    rcases h.2 0 (l.smulRight y) (by simp [ha]) (by simp) (idem l y hl) with hz | hi
    · exact (hy (by simpa [hl] using hz.2 y)).elim
    have : Subsingleton A.V := ⟨fun a b => (hi.1 a).symm.trans (hi.1 b)⟩
    refine ⟨tgt K m, by simp, LinearEquiv.ofSubsingleton A.V (Z K),
      coordEquiv l y hl hi.2, ?_⟩
    intro j z
    rw [ha, map_zero]
    rfl

end OMA.S_mo_281646_c2

open OMA.S_mo_281646_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_281646_c2.main := by
  intro k inst alg r
  have back : FinTypes (Indec (K := k) (m := r)) → FinTypes (Brick (K := k) (m := r)) := by
    rintro ⟨S, hs, H⟩
    exact ⟨S, hs, fun A h => H A (brickIndec h)⟩
  exact ⟨⟨fun h => small (bound h), back⟩, fun h => bound (back h), small⟩
