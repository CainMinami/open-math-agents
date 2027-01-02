import OMAStatements.S_mo_415917

/-!
# Proof for MathOverflow 415917

We take `G = D × D`, where `D = DihedralGroup 0` is the infinite dihedral group, and
`i (x, y) = (f y, x)`, where `f : D →* D` multiplies every rotation/reflection index by `3`.

* `G` is finitely presented: it is isomorphic to the group on four involutive generators, two for
  each factor, in which the generators of different factors commute.
* `i` is injective since `f` is injective.
* `i(G) = f(D) × D` contains the kernel of reduction mod `3` on the first factor, so it has finite
  index, and it is proper.
* `w = (sr 0, 1)` lies in `H₂`: for `g = i (x, y)`, `g w g⁻¹ = i (i (y (sr 0) y⁻¹, 1))`.
* `w ∉ H₁`, because conjugating `w` by `(r 1, 1)` gives `(sr (-2), 1) ∉ i(G)`.
-/

namespace OMA.P_mo_415917

open DihedralGroup

/-- The infinite dihedral group `D_∞`. -/
abbrev D : Type := DihedralGroup 0

/-- A pair of reflections; `s 1` generates `D_∞`. -/
def s {n : ℕ} (m : ZMod n) (t : Bool) : DihedralGroup n := sr (cond t m 0)

/-- The homomorphism from `D_∞` sending the two generating reflections to two involutions. -/
def hom {H : Type*} [Group H] (g : Bool → H) (hg : ∀ t, g t * g t = 1) : D →* H :=
  let a := g false
  let c := a * g true
  MonoidHom.mk' (fun | .r i => c ^ (show ℤ from i) | .sr i => a * c ^ (show ℤ from i)) fun x y => by
    have ha : a * a = 1 := hg _
    have h : SemiconjBy a c c⁻¹ := by
      show a * (a * g true) = (a * g true)⁻¹ * a
      rw [← mul_assoc, ha, one_mul, mul_inv_rev, inv_mul_cancel_right,
        inv_eq_of_mul_eq_one_right (hg _)]
    have k (i j : ℤ) : c ^ i * (a * c ^ j) = a * c ^ (j - i) := by
      rw [← mul_assoc, show c ^ i * a = a * c ^ (-i) by simpa using (h.zpow_right (-i)).eq.symm,
        mul_assoc, ← zpow_add, neg_add_eq_sub]
    rcases x with i | i <;> rcases y with j | j
    exacts [zpow_add c i j, (k i j).symm, (congrArg _ (zpow_add c i j)).trans (mul_assoc ..).symm,
      ((mul_assoc ..).trans ((congrArg _ (k i j)).trans (by rw [← mul_assoc, ha, one_mul]; rfl))).symm]

lemma hom_s {H : Type*} [Group H] (g : Bool → H) (hg) (t : Bool) : hom g hg (s 1 t) = g t := by
  cases t
  · exact (congrArg _ (zpow_zero _)).trans (mul_one _)
  · show g false * (g false * g true) ^ (1 : ℤ) = g true
    simp [← mul_assoc, hg]

lemma commute_hom {H : Type*} [Group H] {g : Bool → H} {hg} {x : H} (h : ∀ t, Commute (g t) x) :
    ∀ y, Commute (hom g hg y) x
  | .r _ => ((h _).mul_left (h _)).zpow_left _
  | .sr _ => (h _).mul_left (((h _).mul_left (h _)).zpow_left _)

lemma ext_s {K : Type*} [Group K] {φ ψ : D →* K} (h : ∀ t, φ (s 1 t) = ψ (s 1 t)) : φ = ψ := by
  have h1 (i : ZMod 0) : φ (r i) = ψ (r i) := by
    have e : (r i : D) = (s 1 false * s 1 true) ^ (show ℤ from i) := (r_one_zpow _).symm
    rw [e, map_zpow, map_zpow, map_mul, map_mul, h, h]
  ext (i | i)
  · exact h1 i
  · have e : (sr i : D) = s 1 false * r i := congrArg sr (zero_add i).symm
    rw [e, map_mul, map_mul, h, h1]

def f : D →* D where
  toFun
    | .r j => .r (3 * j)
    | .sr j => .sr (3 * j)
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> simp [mul_add, mul_sub]

abbrev emb : D × D →* D × D := (f.comp (.snd D D)).prod (.fst D D)

open scoped commutatorElement in
abbrev rels : Set (FreeGroup (Bool × Bool)) :=
  .range (fun p => FreeGroup.of p * FreeGroup.of p) ∪
    .range fun p : Bool × Bool => ⁅FreeGroup.of (false, p.1), FreeGroup.of (true, p.2)⁆

end OMA.P_mo_415917

open OMA.P_mo_415917 DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_415917.main := by
  let x : Bool × Bool → PresentedGroup rels := PresentedGroup.of
  have hx p : x p * x p = 1 := PresentedGroup.one_of_mem (Or.inl ⟨p, rfl⟩)
  have hc i j : Commute (x (false, i)) (x (true, j)) :=
    commutatorElement_eq_one_iff_commute.1 (PresentedGroup.one_of_mem (Or.inr ⟨(i, j), rfl⟩))
  let φ : PresentedGroup rels →* D × D :=
    PresentedGroup.toGroup (f := fun p => cond p.1 (1, s 1 p.2) (s 1 p.2, 1)) <| by
      rintro _ (⟨⟨_ | _, _⟩, rfl⟩ | ⟨_, rfl⟩) <;> simp [s, commutatorElement_def, ← Prod.one_eq_mk]
  let σ₁ := hom (x ∘ .mk false) fun _ => hx _
  let σ₂ := hom (x ∘ .mk true) fun _ => hx _
  let σ := σ₁.noncommCoprod σ₂ fun m n =>
    commute_hom (fun i => (commute_hom (fun j => (hc i j).symm) n).symm) m
  have h1 : σ.comp φ = .id _ := PresentedGroup.ext fun p => by
    rcases p with ⟨_ | _, t⟩ <;> simp [φ, σ, σ₁, σ₂, hom_s, x]
  have e₁ : φ.comp σ₁ = .inl D D := ext_s fun t => by simp [σ₁, φ, hom_s, x]
  have e₂ : φ.comp σ₂ = .inr D D := ext_s fun t => by simp [σ₂, φ, hom_s, x]
  have h2 : φ.comp σ = .id _ := by simp [σ, MonoidHom.comp_noncommCoprod, e₁, e₂]
  have h3 : ((hom (s (1 : ZMod 3)) fun _ => sr_mul_self _).comp (.fst D D)).ker ≤ emb.range := by
    rintro ⟨(j : ℤ) | (j : ℤ), y⟩ h
    · obtain ⟨k, hk⟩ : (3 : ℤ) ∣ j := by
        simpa [s] using orderOf_dvd_iff_zpow_eq_one.2 h
      exact ⟨(y, .r k), by rw [hk]; rfl⟩
    · simp [hom, s] at h
      cases h
  have := Subgroup.finiteIndex_of_le h3
  have hw : ((.sr 0, 1) : D × D) ∉ emb.range.normalCore := fun h => by
    obtain ⟨⟨a, b⟩, hab⟩ := h (.r 1, 1)
    have h1 : f b = .sr (-2) := congrArg Prod.fst hab
    rcases b with (k : ℤ) | (k : ℤ)
    · cases h1
    · have : (3 : ℤ) * k = -2 := sr.inj h1
      omega
  have hf : Function.Injective f := (injective_iff_map_eq_one f).2 fun
    | .r _, h => congrArg r (((mul_eq_zero (M₀ := ℤ)).1 (r.inj h)).resolve_left three_ne_zero)
    | .sr _, h => nomatch h
  refine ⟨D × D, inferInstance, .equiv (MonoidHom.toMulEquiv φ σ h1 h2), emb,
    fun _ _ h => Prod.ext (congrArg Prod.snd h) (hf (congrArg Prod.fst h)), this,
    Subgroup.one_lt_index_of_ne_top fun h => hw fun _ => h ▸ trivial,
    fun h => hw (h ⟨⟨_, (1, .sr 0), rfl⟩, ?_, rfl⟩)⟩
  rintro ⟨_, ⟨a, b⟩, rfl⟩
  exact ⟨(b * .sr 0 * b⁻¹, 1), by ext <;> simp [emb]⟩
