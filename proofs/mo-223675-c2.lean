import OMAStatements.S_mo_223675_c2

namespace SignedFour

abbrev I := Fin 4

-- Signs of determinants of representatives of the four projective points over F₃.
def edge (i j : I) : Bool :=
  decide (i ≠ 0 ∧ (j = 0 ∨ (i,j) ∈ [(1,3),(2,1),(3,2)]))

-- A signed permutation with a common determinant sign on all distinct pairs.
structure G where
  p : Equiv.Perm I
  f : I → Bool
  c : Bool
  law : ∀ i j, i ≠ j →
    (f i ^^ f j ^^ edge (p i) (p j)) = (c ^^ edge i j)

lemma G.same {g h : G} (hp : g.p = h.p) (hf : g.f = h.f) (hc : g.c = h.c) : g = h := by
  cases g; cases h; simp_all

instance : Finite G :=
  Finite.of_injective (fun g : G => (g.p, g.f, g.c)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact G.same h.1 h.2.1 h.2.2)

private lemma combine (a b c d e f x y z : Bool)
    (h : (a ^^ b ^^ x) = (c ^^ y)) (k : (d ^^ e ^^ y) = (f ^^ z)) :
    ((a ^^ d) ^^ (b ^^ e) ^^ x) = ((c ^^ f) ^^ z) := by
  revert a b c d e f x y z; decide

private lemma reverseLaw (a b c x y : Bool)
    (h : (a ^^ b ^^ x) = (c ^^ y)) : (a ^^ b ^^ y) = (c ^^ x) := by
  revert a b c x y; decide

instance : One G := ⟨⟨1, fun _ => false, false, by simp⟩⟩
instance : Mul G := ⟨fun g h =>
  ⟨g.p * h.p, fun i => g.f (h.p i) ^^ h.f i, g.c ^^ h.c, by
    intro i j hij
    exact combine _ _ _ _ _ _ _ _ _ (g.law _ _ (h.p.injective.ne hij)) (h.law i j hij)⟩⟩
instance : Inv G := ⟨fun g =>
  ⟨g.p⁻¹, fun i => g.f (g.p⁻¹ i), g.c, by
    intro i j hij
    have h := g.law _ _ ((g.p⁻¹).injective.ne hij)
    rw [show g.p (g.p⁻¹ i) = i from g.p.apply_symm_apply i,
      show g.p (g.p⁻¹ j) = j from g.p.apply_symm_apply j] at h
    exact reverseLaw _ _ _ _ _ h⟩⟩

@[simp] lemma one_p : (1 : G).p = 1 := rfl
@[simp] lemma one_f (i) : (1 : G).f i = false := rfl
@[simp] lemma one_c : (1 : G).c = false := rfl
@[simp] lemma mul_p (g h : G) : (g*h).p = g.p*h.p := rfl
@[simp] lemma mul_f (g h : G) (i) : (g*h).f i = (g.f (h.p i) ^^ h.f i) := rfl
@[simp] lemma mul_c (g h : G) : (g*h).c = (g.c ^^ h.c) := rfl
@[simp] lemma inv_p (g : G) : (g⁻¹).p = g.p⁻¹ := rfl
@[simp] lemma inv_f (g : G) (i) : (g⁻¹).f i = g.f (g.p⁻¹ i) := rfl
@[simp] lemma inv_c (g : G) : (g⁻¹).c = g.c := rfl

instance : Group G where
  mul_assoc a b c := by apply G.same <;> (try ext) <;> simp
  one_mul a := by apply G.same <;> (try ext) <;> simp
  mul_one a := by apply G.same <;> (try ext) <;> simp
  inv_mul_cancel a := by apply G.same <;> (try ext) <;> simp

def t : G := ⟨1, fun _ => true, false, by simp⟩

lemma cent (g : G) : g ∈ Subgroup.centralizer {t} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  apply G.same <;> (try ext) <;> simp [t]

lemma tsq : t * t = 1 := by apply G.same <;> (try ext) <;> simp [t]

def signs (a b i : I) : Bool :=
  if i = a then false else edge a i ^^ edge b (Equiv.swap a b i) ^^ true

set_option maxHeartbeats 800000 in
lemma swapLaw : ∀ a b : I, a ≠ b → ∀ i j : I, i ≠ j →
    (signs a b i ^^ signs a b j ^^ edge (Equiv.swap a b i) (Equiv.swap a b j)) =
      (true ^^ edge i j) := by decide

def proj : G →* Equiv.Perm I where
  toFun := G.p
  map_one' := rfl
  map_mul' _ _ := rfl

lemma onto : Function.Surjective proj := by
  intro p
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, rfl⟩
  | swap_mul p a b h ih =>
    obtain ⟨g, rfl⟩ := ih
    exact ⟨(⟨Equiv.swap a b, signs a b, true, swapLaw a b h⟩ : G) * g, rfl⟩

lemma kernel (g : G) (h : proj g = 1) : g = 1 ∨ g = t := by
  change g.p = 1 at h
  have pair (i j : I) (hij : i ≠ j) : (g.f i ^^ g.f j) = g.c := by
    have k := g.law i j hij
    rw [h, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at k
    exact (show ∀ a b x : Bool, (a ^^ x) = (b ^^ x) → a = b by decide) _ _ _ k
  have hc : g.c = false :=
    (show ∀ a b d c : Bool, (a ^^ b) = c → (a ^^ d) = c → (b ^^ d) = c →
      c = false by decide) _ _ _ _ (pair 0 1 (by decide)) (pair 0 2 (by decide))
        (pair 1 2 (by decide))
  have hf (i : I) : g.f i = g.f 0 := by
    by_cases hi : i = 0
    · rw [hi]
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _
      ((pair i 0 hi).trans hc)
  cases hx : g.f 0 with
  | false => exact Or.inl (G.same h (funext fun i => (hf i).trans hx) hc)
  | true => exact Or.inr (G.same h (funext fun i => (hf i).trans hx) hc)

lemma ker_eq : proj.ker = Subgroup.zpowers t := by
  apply le_antisymm
  · intro g hg
    rcases kernel g hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  · exact Subgroup.zpowers_le.mpr (show proj t = 1 from rfl)

-- Lift the point stabilizer uniquely by requiring a positive sign at the fixed point.
abbrev S := Equiv.Perm (Fin 3)
def e : Fin 1 ⊕ Fin 3 ≃ I := finSumFinEquiv
def base : I := e (.inl 0)
def emb : S →* Equiv.Perm I where
  toFun σ := e.permCongrHom (Equiv.Perm.sumCongr 1 σ)
  map_one' := by rw [← map_one e.permCongrHom]; apply congrArg; apply Equiv.ext; intro i; cases i <;> rfl
  map_mul' σ τ := by rw [← map_mul]; apply congrArg; apply Equiv.ext; intro i; cases i <;> rfl

lemma fixes (σ : S) : emb σ base = base := by
  change e.permCongr _ (e (.inl 0)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma inj : Function.Injective emb := by
  intro σ τ h
  have k : Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 1)) σ =
      Equiv.Perm.sumCongr 1 τ := e.permCongrHom.injective h
  apply Equiv.ext; intro i
  exact Sum.inr.inj (congrArg (fun p : Equiv.Perm (Fin 1 ⊕ Fin 3) => p (.inr i)) k)

lemma existsLift (σ : S) : ∃ g : G, proj g = emb σ ∧ g.f base = false := by
  obtain ⟨g, hg⟩ := onto (emb σ)
  cases h : g.f base with
  | false => exact ⟨g, hg, h⟩
  | true => exact ⟨g*t, by rw [map_mul, hg, show proj t = 1 from rfl, mul_one], by simp [t,h]⟩

lemma uniqueLift (g h : G) (hp : proj g = proj h)
    (hg : g.f base = false) (hh : h.f base = false) : g = h := by
  rcases kernel (h⁻¹*g) (by simp [hp]) with k | k
  · exact (inv_mul_eq_one.mp k).symm
  · change g.p = h.p at hp
    have bad := congrArg (fun x : G => x.f base) k
    simp [hp, hg, hh, t] at bad

noncomputable def liftS : S →* G where
  toFun σ := (existsLift σ).choose
  map_one' := uniqueLift _ _ ((existsLift 1).choose_spec.1.trans (map_one emb))
    (existsLift 1).choose_spec.2 rfl
  map_mul' σ τ := by
    have a := (existsLift σ).choose_spec
    have b := (existsLift τ).choose_spec
    have d := (existsLift (σ*τ)).choose_spec
    apply uniqueLift _ _ _ d.2
    · have bp : (existsLift τ).choose.p = emb τ := b.1
      simp [bp, fixes, a.2, b.2]
    · rw [d.1, map_mul, map_mul, a.1, b.1]

def u : G :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun i => decide (i = 1 ∨ i = 2), false, by decide⟩

lemma usq : u * u = t := by
  apply G.same
  · exact Equiv.ext (by decide)
  · exact funext (by decide)
  · rfl

end SignedFour

open SignedFour

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223675_c2.main) := by
  intro claim
  have ht : t ≠ 1 := fun h => (show true ≠ false by decide) (congrArg (fun x : G => x.f 0) h)
  have ho : orderOf t = 2 := orderOf_eq_prime (by rw [pow_two, tsq]) ht
  let C := Subgroup.centralizer {t}
  have q : ∃ φ : C →* Equiv.Perm I, Function.Surjective φ ∧
      φ.ker = (Subgroup.zpowers t).subgroupOf C := by
    refine ⟨proj.comp C.subtype, ?_, ?_⟩
    · intro p
      obtain ⟨g,h⟩ := onto p
      exact ⟨⟨g,cent g⟩, h⟩
    · rw [← ker_eq]
      rfl
  have s : ∃ ι : S →* C, Function.Injective ι := by
    refine ⟨liftS.codRestrict C (fun σ => cent _), ?_⟩
    intro σ τ h
    apply inj
    rw [← (existsLift σ).choose_spec.1, ← (existsLift τ).choose_spec.1]
    exact congrArg proj (congrArg Subtype.val h)
  obtain ⟨L, _, disj, product⟩ := claim 6 le_rfl G t ho q s
  obtain ⟨l, hl, z, hz, hu⟩ := product u (cent u)
  have sq : l * l = t := by
    rw [← ker_eq] at hz
    have H := usq
    rw [hu] at H
    rcases kernel z hz with rfl | rfl
    · simpa using H
    · have comm := Subgroup.mem_centralizer_singleton_iff.mp (cent l)
      rwa [mul_assoc, ← mul_assoc t l t, ← comm, mul_assoc l t t, tsq, mul_one] at H
  apply ht
  apply Subgroup.mem_bot.mp
  rw [← disj]
  exact ⟨sq ▸ L.mul_mem hl hl, Subgroup.mem_zpowers t⟩
