import OMAStatements.S_mo_389501_c2
open OMA.S_mo_389501_c2
namespace CD
variable {A : Type} [NonAssocRing A] [Module ℝ A] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A] [StarAddMonoid A]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem split (B : Model) (S : Set A) :
    Represents (double B) S → ∃ T u, Represents B T ∧ Step T S u := by
  rintro ⟨f, inj, ran, unit, mul, conj⟩
  change (B.V × B.V →ₗ[ℝ] A) at f
  change ∀ x y : B.V × B.V, f (B.m x.1 y.1 - B.m (B.c y.2) x.2,
    B.m y.2 x.1 + B.m x.2 (B.c y.1)) = f x * f y at mul
  change ∀ x : B.V × B.V, f (B.c x.1, -x.2) = star (f x) at conj
  let g := f.comp (LinearMap.inl ℝ B.V B.V)
  let u := f (0, B.e)
  have gu (x : B.V) : g x * u = f (0, x) := by
    change f (x, 0) * f (0, B.e) = _
    rw [← mul]
    simp [B.mz, B.zm, B.em]
  have dec (x y : B.V) : g x + g y * u = f (x,y) := by
    rw [gu]
    change f (x, 0) + _ = _
    rw [← map_add]
    simp
  have gm (x y : B.V) : g (B.m x y) = g x * g y := by
    change f (_, 0) = f (x, 0) * f (y, 0)
    rw [← mul]
    simp [B.mz, B.zm]
  have gc (x : B.V) : g (B.c x) = star (g x) := by
    simpa [g] using conj (x,0)
  refine ⟨Set.range g, u, ⟨g, ?_, rfl, unit, gm, gc⟩, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact congrArg Prod.fst (inj (show f (x,0) = f (y,0) from h))
  · intro z
    rw [← ran]
    constructor
    · rintro ⟨⟨x,y⟩, rfl⟩
      exact ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, dec x y⟩
    · rintro ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩
      exact ⟨(x,y), (dec x y).symm⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ h
    rw [dec, dec] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj h)
    exact ⟨rfl,rfl⟩
  · rintro _ ⟨x,rfl⟩
    rw [gu, ← conj, ← map_neg]
    simp [B.cz]
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← gc, ← gm, ← gm, ← gm]
    simp only [gu]
    change f (x,0) * _ = _ ∧ _ * f (y,0) = _ ∧ _ = -f (_,0)
    simp [← mul, ← map_neg, B.mz, B.zm, B.cz]

omit [SMulCommClass ℝ A A] in
theorem join (B : Model) (T S : Set A) (u : A)
    (h : Represents B T) (s : Step T S u) : Represents (double B) S := by
  obtain ⟨g, inj, rfl, unit, mul, conj⟩ := h
  obtain ⟨span, uniq, neg, laws⟩ := s
  let f : B.V × B.V →ₗ[ℝ] A := {
    toFun := fun x => g x.1 + g x.2 * u
    map_add' := by intros; simp [add_mul]; abel
    map_smul' := by intros; simp [smul_mul_assoc, smul_add] }
  have mem (x : B.V) : g x ∈ Set.range g := ⟨x,rfl⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨p,q⟩ := uniq _ (mem a) _ (mem b) _ (mem c) _ (mem d) e
    exact Prod.ext (inj p) (inj q)
  · ext z
    rw [span]
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨_,mem a,_,mem b,rfl⟩
    · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩
      exact ⟨(a,b),e⟩
  · change g B.e + g 0 * u = 1
    simp [unit]
  · rintro ⟨a,b⟩ ⟨c,d⟩
    change g (B.m a c - B.m (B.c d) b) + g (B.m d a + B.m b (B.c c)) * u =
      (g a + g b * u) * (g c + g d * u)
    simp only [map_sub, map_add, mul, conj, add_mul, mul_add]
    rw [(laws _ (mem a) _ (mem d)).1, (laws _ (mem b) _ (mem c)).2.1,
      (laws _ (mem b) _ (mem d)).2.2]
    abel
  · rintro ⟨a,b⟩
    change g (B.c a) + g (-b) * u = star (g a + g b * u)
    rw [star_add, neg _ (mem b), conj, map_neg, neg_mul]

theorem classify (n : ℕ) (S : Set A) : Represents (tower n) S ↔ CDFlag n S := by
  induction n generalizing S with
  | zero =>
    rw [tower, CDFlag]
    constructor
    · rintro ⟨f, inj, rfl, unit, _, conj⟩
      change ℝ →ₗ[ℝ] A at f
      change f 1 = 1 at unit
      have eq (r : ℝ) : f r = r • (1 : A) := by
        rw [← unit, ← map_smul, smul_eq_mul, mul_one]
      refine ⟨?_, congrArg Set.range (funext eq), ?_⟩
      · rw [← unit, ← map_zero f]
        exact fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (inj h)
      · intro r
        rw [← eq]
        exact (conj r).symm
    · rintro ⟨ne,rfl,st⟩
      let f : ℝ →ₗ[ℝ] A := {
        toFun := fun r => r • (1 : A)
        map_add' := by intros; rw [add_smul]
        map_smul' := by intros; simp [mul_smul] }
      refine ⟨f, smul_left_injective ℝ ne, rfl, one_smul ℝ (1 : A), ?_, fun r => (st r).symm⟩
      intro x y; change ℝ at x y
      change (x * y : ℝ) • (1 : A) = (x : ℝ) • (1 : A) * ((y : ℝ) • (1 : A))
      rw [smul_mul_assoc, one_mul, mul_smul]
  | succ n ih =>
    rw [tower, CDFlag]
    constructor
    · intro h
      obtain ⟨T,u,p,q⟩ := split _ _ h
      exact ⟨T,u,(ih T).mp p,q⟩
    · rintro ⟨T,u,p,q⟩
      exact join _ T S u ((ih T).mpr p) q
end CD

theorem OMA.solution : type_of% @OMA.S_mo_389501_c2.main := by
  intro R _ _ _ _ _ n
  exact CD.classify n Set.univ
