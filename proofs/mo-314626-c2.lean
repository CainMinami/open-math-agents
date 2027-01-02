import OMAStatements.S_mo_314626_c2

/-!
Proof sketch (mo-314626-c2).

Notation: for a cochain `c`, `d3 c g₁ g₂ g₃ g₄` is the left side of the cocycle identity.

1. Transfer (`transfer_cocycle`). Let `G` act on a finite set `X`, let `h : G × X → H` satisfy
   `h(ab, x) = h(a, bx) h(b, x)` with values in a set `P`, and let `β` satisfy the cocycle identity on
   `P`. Then `γ(g₁,g₂,g₃) = Σ_x β(h(g₁, g₂g₃x), h(g₂, g₃x), h(g₃, x))` is a 3-cocycle: in `d3 γ`
   re-index the last sum by `x ↦ g₄x`; the summand at `x` is then `d3 β` at
   `h(g₁,g₂g₃g₄x), h(g₂,g₃g₄x), h(g₃,g₄x), h(g₄,x)`.
2. Dihedral cocycle (`dihedral_core`, `dihedral_cocycle`). For dihedral `x`, write `A x = x 0` and
   `ε x = ±1`. Then `A(xy) = (A x + ε x A y) mod m` and `ε(xy) = ε x ε y`; these and the closure
   facts are checked by `decide` for `m = 3, 4` (`dihFacts3`, `dihFacts4`). With
   `F(x,y) = ⌊(A x + ε x A y)/m⌋` one gets `ε x F(y,z) - F(xy,z) + F(x,yz) - F(x,y) = 0` (multiply
   by `m` and expand), and then `d3 β (w,x,y,z) = m ε w ε x F(w,x) F(y,z)`, so `β` is a cocycle mod `m`.
3. Polygons (`polyNormal_mul_dih` and after). `polyNormal μ = μ d` for a dihedral `d`, and
   `polyNormal (μ d) = polyNormal μ` for dihedral `d` (two normalisations of one polygon differ by a
   dihedral map fixing corner `0`, that is `1` or `i ↦ -i`). So `σ ↦ polyNormal (σ l)` is an action
   on normal labellings, `polySymm` is a cocycle with dihedral values, and by step 1 `polyCocycle m`
   is a cocycle mod `m` on `S_m`. The rank `pattern` is a cocycle for the action of `S_n` on
   `m`-subsets (compare both sides after the order embedding of the image set), so by step 1 again
   `transferCochain n m (polyCocycle m)` is a cocycle mod `m` (`transferCochain_cocycle`). Hence
   `cocycle12 n = 4 C₃ + 3 C₄` is a cocycle mod 12.
4. Detecting the class (`invariant_coboundary`). If `g^m = 1`, the sum
   `Σ_{j<m} γ(g, g^j, g)` vanishes for every coboundary `γ` (the two halves telescope).
5. Computing the invariant (`invariant_value`). Take `g = (0 1 … m-1)` (`Fin.cycleRange`), which
   fixes every point `≥ m`. If an `m`-subset `t` is not `A = {0,…,m-1}`, its largest element is
   fixed by every power of `g` and stays the largest, so each pattern `pattern(g^i, g^k t)` fixes the
   last rank `m-1` (`pattern_last`). If `σ` fixes `m-1`, then every `polySymm σ l` sends corner `0`
   to corner `0`, so `a = 0` in the first argument of `β` and `polyCocycle m σ _ _ = 0`
   (`polyCocycle_fix`). Only `t = A` contributes: `g A = A`, `pattern(g, A)` is the rotation
   `i ↦ i + 1`, and the remaining finite sum `Σ_{j<m} polyCocycle m ρ ρ^j ρ` equals `1` mod `m`
   (`val3`, `val4`, by `decide`).
6. Conclusion. If `α c = df`, reduce modulo 3 and modulo 4 (the terms `3 C₄` resp. `4 C₃` vanish),
   apply steps 4 and 5 with `m = 3` and `m = 4`: `α ≡ 0 mod 3` and `3α ≡ 0 mod 4`, so `α = 0`.

Prior work: YCor's comment on the question (split into a `ℤ/3` part and a `ℤ/4` part), Marty's
comment (explicit dihedral 3-cocycles), the standard cup product and transfer constructions.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_314626_c2_aux
open Equiv OMA.S_mo_314626_c2

def d3 {G M : Type*} [Mul G] [AddCommGroup M] (c : G → G → G → M) (g₁ g₂ g₃ g₄ : G) : M :=
  c g₂ g₃ g₄ - c (g₁ * g₂) g₃ g₄ + c g₁ (g₂ * g₃) g₄ - c g₁ g₂ (g₃ * g₄) + c g₁ g₂ g₃

theorem transfer_cocycle {G : Type*} [Group G] {M : Type*} [AddCommGroup M]
    {X : Type*} [Fintype X] {H : Type*} [Mul H]
    (act : G → X → X) (act_mul : ∀ a b x, act (a * b) x = act a (act b x))
    (act_one : ∀ x, act 1 x = x)
    (h : G → X → H) (h_mul : ∀ a b x, h (a * b) x = h a (act b x) * h b x)
    (P : H → Prop) (hP : ∀ a x, P (h a x))
    (β : H → H → H → M)
    (hβ : ∀ k₁ k₂ k₃ k₄, P k₁ → P k₂ → P k₃ → P k₄ → d3 β k₁ k₂ k₃ k₄ = 0)
    (g₁ g₂ g₃ g₄ : G) :
    d3 (fun a b c => ∑ x, β (h a (act (b * c) x)) (h b (act c x)) (h c x)) g₁ g₂ g₃ g₄ = 0 := by
  let e : X ≃ X :=
    { toFun := act g₄
      invFun := act g₄⁻¹
      left_inv := fun x => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun x => by rw [← act_mul, mul_inv_cancel, act_one] }
  have hre : (∑ x, β (h g₁ (act (g₂ * g₃) x)) (h g₂ (act g₃ x)) (h g₃ x)) =
      ∑ y, β (h g₁ (act (g₂ * g₃) (act g₄ y))) (h g₂ (act g₃ (act g₄ y))) (h g₃ (act g₄ y)) :=
    (Equiv.sum_comp e (fun x => β (h g₁ (act (g₂ * g₃) x)) (h g₂ (act g₃ x)) (h g₃ x))).symm
  simp only [d3]
  rw [hre, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  simp only [act_mul, h_mul]
  have := hβ (h g₁ (act g₂ (act g₃ (act g₄ y)))) (h g₂ (act g₃ (act g₄ y))) (h g₃ (act g₄ y))
    (h g₄ y) (hP _ _) (hP _ _) (hP _ _) (hP _ _)
  simpa only [d3] using this

theorem invariant_coboundary {G M : Type*} [Monoid G] [AddCommGroup M] (f : G → G → M)
    (g : G) (m : ℕ) (hg : g ^ m = 1) :
    ∑ j ∈ Finset.range m, (f (g ^ j) g - f (g * g ^ j) g + f g (g ^ j * g) - f g (g ^ j)) = 0 := by
  have h1 : ∀ j, (f (g ^ j) g - f (g * g ^ j) g + f g (g ^ j * g) - f g (g ^ j)) =
      -(f (g ^ (j + 1)) g - f (g ^ j) g) + (f g (g ^ (j + 1)) - f g (g ^ j)) := by
    intro j; rw [← pow_succ', ← pow_succ]; abel
  simp only [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_range_sub (fun j => f (g ^ j) g), Finset.sum_range_sub (fun j => f g (g ^ j)), hg,
    pow_zero]
  abel


/-- The algebraic heart of the dihedral cocycle: an integer identity. -/
theorem dihedral_core {H : Type*} [Semigroup H] (m : ℤ) (hm : m ≠ 0) (A ε : H → ℤ)
    (w x y z : H)
    (hεw : ε w * ε w = 1)
    (hεwx : ε (w * x) = ε w * ε x) (hεxy : ε (x * y) = ε x * ε y)
    (hAwx : A (w * x) = (A w + ε w * A x) % m) (hAxy : A (x * y) = (A x + ε x * A y) % m)
    (hAyz : A (y * z) = (A y + ε y * A z) % m)
    (hAxy_z : A (x * y * z) = (A (x * y) + ε (x * y) * A z) % m)
    (hAx_yz : A (x * (y * z)) = (A x + ε x * A (y * z)) % m) :
    m ∣ (ε x * A x * ((A y + ε y * A z) / m) - ε (w * x) * A (w * x) * ((A y + ε y * A z) / m)
      + ε w * A w * ((A (x * y) + ε (x * y) * A z) / m)
      - ε w * A w * ((A x + ε x * A (y * z)) / m)
      + ε w * A w * ((A x + ε x * A y) / m)) := by
  have E1 := Int.mul_ediv_add_emod (A w + ε w * A x) m
  have E2 := Int.mul_ediv_add_emod (A x + ε x * A y) m
  have E3 := Int.mul_ediv_add_emod (A y + ε y * A z) m
  have E4 := Int.mul_ediv_add_emod (A (x * y) + ε (x * y) * A z) m
  have E5 := Int.mul_ediv_add_emod (A x + ε x * A (y * z)) m
  rw [← hAwx] at E1; rw [← hAxy] at E2; rw [← hAyz] at E3; rw [← hAxy_z, mul_assoc] at E4
  rw [← hAx_yz] at E5
  set F1 := (A w + ε w * A x) / m
  set F2 := (A x + ε x * A y) / m
  set F3 := (A y + ε y * A z) / m
  set F4 := (A (x * y) + ε (x * y) * A z) / m
  set F5 := (A x + ε x * A (y * z)) / m
  have hQ : F4 - F5 + F2 - ε x * F3 = 0 := by
    have : m * (F4 - F5 + F2 - ε x * F3) = 0 := by
      rw [hεxy] at E4
      linear_combination E4 - E5 + E2 - ε x * E3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hm
    · exact h
  refine ⟨ε w * ε x * F1 * F3, ?_⟩
  rw [hεwx]
  linear_combination (-(ε w * ε x) * F3) * E1 + (ε w * A w) * hQ - (ε x * A x * F3) * hεw


section dih
variable {m : ℕ} [NeZero m]

/-- the dihedral symmetries `i ↦ a + i` and `i ↦ a - i` of `Fin m` -/
def dih (a : Fin m) (b : Bool) : Perm (Fin m) :=
  if b then Equiv.addRight a * Equiv.neg (Fin m) else Equiv.addRight a

def IsDih (σ : Perm (Fin m)) : Prop := ∃ a b, σ = dih a b

structure DihFacts (m : ℕ) [NeZero m] : Prop where
  mul : ∀ a b c d, ∃ e f, (dih a b : Perm (Fin m)) * dih c d = dih e f
  inv : ∀ (a : Fin m) b, ∃ c d, (dih a b)⁻¹ = dih c d
  orient_mul : ∀ (a : Fin m) b c d, orient (dih a b * dih c d) = orient (dih a b) * orient (dih c d)
  val_mul : ∀ (a : Fin m) b c d, ((((dih a b * dih c d : Perm (Fin m)) 0 : Fin m) : ℕ) : ℤ) =
    (((dih a b 0 : ℕ) : ℤ) + orient (dih a b) * ((dih c d 0 : ℕ) : ℤ)) % (m : ℤ)
  stab : ∀ (a : Fin m) b, dih a b 0 = 0 → dih a b = 1 ∨ dih a b = Equiv.neg (Fin m)
  one_ne : (1 : Fin m) ≠ -1

theorem dihFacts3 : DihFacts 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem dihFacts4 : DihFacts 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩


theorem orient_sq (σ : Perm (Fin m)) : orient σ * orient σ = 1 := by
  unfold orient; split_ifs <;> norm_num

theorem IsDih.mul' (F : DihFacts m) {σ τ : Perm (Fin m)} (hσ : IsDih σ) (hτ : IsDih τ) :
    IsDih (σ * τ) := by
  obtain ⟨a, b, rfl⟩ := hσ; obtain ⟨c, d, rfl⟩ := hτ; exact F.mul a b c d

theorem IsDih.inv' (F : DihFacts m) {σ : Perm (Fin m)} (hσ : IsDih σ) : IsDih σ⁻¹ := by
  obtain ⟨a, b, rfl⟩ := hσ; exact F.inv a b

theorem isDih_addRight (a : Fin m) : IsDih (Equiv.addRight a) := ⟨a, false, by simp [dih]⟩

theorem isDih_addRight_neg (a : Fin m) : IsDih (Equiv.addRight a * Equiv.neg (Fin m)) :=
  ⟨a, true, by simp [dih]⟩

theorem orient_mul' (F : DihFacts m) {σ τ : Perm (Fin m)} (hσ : IsDih σ) (hτ : IsDih τ) :
    orient (σ * τ) = orient σ * orient τ := by
  obtain ⟨a, b, rfl⟩ := hσ; obtain ⟨c, d, rfl⟩ := hτ; exact F.orient_mul a b c d

theorem val_mul' (F : DihFacts m) {σ τ : Perm (Fin m)} (hσ : IsDih σ) (hτ : IsDih τ) :
    ((((σ * τ) 0 : Fin m) : ℕ) : ℤ) =
      (((σ 0 : ℕ) : ℤ) + orient σ * ((τ 0 : ℕ) : ℤ)) % (m : ℤ) := by
  obtain ⟨a, b, rfl⟩ := hσ; obtain ⟨c, d, rfl⟩ := hτ; exact F.val_mul a b c d

theorem dihedral_cocycle (F : DihFacts m) (k₁ k₂ k₃ k₄ : Perm (Fin m)) (h₁ : IsDih k₁)
    (h₂ : IsDih k₂) (h₃ : IsDih k₃) (h₄ : IsDih k₄) :
    (m : ℤ) ∣ d3 dihedral k₁ k₂ k₃ k₄ := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have := dihedral_core (m : ℤ) hm (fun σ : Perm (Fin m) => ((σ 0 : ℕ) : ℤ)) orient k₁ k₂ k₃ k₄
    (orient_sq k₁) (orient_mul' F h₁ h₂) (orient_mul' F h₂ h₃) (val_mul' F h₁ h₂)
    (val_mul' F h₂ h₃) (val_mul' F h₃ h₄) (val_mul' F (h₂.mul' F h₃) h₄)
    (val_mul' F h₂ (h₃.mul' F h₄))
  simpa only [d3, dihedral] using this

/-! ### polygons -/

def normStep (ν : Perm (Fin m)) : Perm (Fin m) :=
  if ν 1 < ν (-1) then ν else ν * Equiv.neg (Fin m)

theorem polyNormal_eq (μ : Perm (Fin m)) :
    polyNormal μ = normStep (μ * Equiv.addRight (μ⁻¹ (-1))) := rfl

theorem normStep_neg (F : DihFacts m) (ν : Perm (Fin m)) :
    normStep (ν * Equiv.neg (Fin m)) = normStep ν := by
  have hnn : Equiv.neg (Fin m) * Equiv.neg (Fin m) = 1 := by
    ext i; simp
  have h1 : (ν * Equiv.neg (Fin m)) 1 = ν (-1) := by simp
  have h2 : (ν * Equiv.neg (Fin m)) (-1) = ν 1 := by simp
  have hne : ν 1 ≠ ν (-1) := fun h => F.one_ne (ν.injective h)
  unfold normStep
  rw [h1, h2, mul_assoc, hnn, mul_one]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h]
  · rw [if_pos h, if_neg (not_lt.2 h.le)]

theorem normStep_eq (ν : Perm (Fin m)) : normStep ν = ν ∨ normStep ν = ν * Equiv.neg (Fin m) := by
  unfold normStep; split_ifs <;> simp

theorem polyNormal_exists (μ : Perm (Fin m)) : ∃ d, IsDih d ∧ polyNormal μ = μ * d := by
  rw [polyNormal_eq]
  rcases normStep_eq (μ * Equiv.addRight (μ⁻¹ (-1))) with h | h
  · exact ⟨_, isDih_addRight _, h⟩
  · exact ⟨_, isDih_addRight_neg _, by rw [h, mul_assoc]⟩

theorem polyNormal_zero (μ : Perm (Fin m)) : polyNormal μ 0 = -1 := by
  rw [polyNormal_eq]
  rcases normStep_eq (μ * Equiv.addRight (μ⁻¹ (-1))) with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem polyNormal_mul_dih (F : DihFacts m) (μ d : Perm (Fin m)) (hd : IsDih d) :
    polyNormal (μ * d) = polyNormal μ := by
  set ν := μ * Equiv.addRight (μ⁻¹ (-1)) with hν
  set ν' := μ * d * Equiv.addRight ((μ * d)⁻¹ (-1)) with hν'
  have hr : IsDih (ν⁻¹ * ν') := by
    have : ν⁻¹ * ν' = (Equiv.addRight (μ⁻¹ (-1)))⁻¹ * d * Equiv.addRight ((μ * d)⁻¹ (-1)) := by
      rw [hν, hν']; group
    rw [this]
    exact ((isDih_addRight _).inv' F |>.mul' F hd).mul' F (isDih_addRight _)
  have hν0 : ν 0 = -1 := by rw [hν]; simp
  have hν'0 : ν' 0 = -1 := by rw [hν']; simp
  have hr0 : (ν⁻¹ * ν') 0 = 0 := by
    rw [Perm.mul_apply, hν'0, Perm.inv_eq_iff_eq, hν0]
  obtain ⟨a, b, hab⟩ := hr
  have hst := F.stab a b (by rw [← hab]; exact hr0)
  rw [← hab] at hst
  have key : polyNormal (μ * d) = normStep ν' := rfl
  rw [key, polyNormal_eq, ← hν]
  rcases hst with h | h
  · have : ν' = ν := by
      have := congrArg (ν * ·) h
      simpa [← mul_assoc] using this
    rw [this]
  · have : ν' = ν * Equiv.neg (Fin m) := by
      have := congrArg (ν * ·) h
      simpa [← mul_assoc] using this
    rw [this, normStep_neg F]


abbrev Poly (m : ℕ) [NeZero m] := {l : Perm (Fin m) // polyNormal l = l}

theorem polyNormal_idem (F : DihFacts m) (μ : Perm (Fin m)) :
    polyNormal (polyNormal μ) = polyNormal μ := by
  obtain ⟨d, hd, h⟩ := polyNormal_exists μ
  conv_lhs => rw [h]
  exact polyNormal_mul_dih F μ d hd

theorem polyNormal_mul_polyNormal (F : DihFacts m) (σ μ : Perm (Fin m)) :
    polyNormal (σ * polyNormal μ) = polyNormal (σ * μ) := by
  obtain ⟨d, hd, h⟩ := polyNormal_exists μ
  rw [h, ← mul_assoc, polyNormal_mul_dih F _ d hd]

def polyAct (F : DihFacts m) (σ : Perm (Fin m)) (l : Poly m) : Poly m :=
  ⟨polyNormal (σ * l.1), polyNormal_idem F _⟩

theorem polySymm_isDih (F : DihFacts m) (σ μ : Perm (Fin m)) : IsDih (polySymm σ μ) := by
  obtain ⟨d, hd, h⟩ := polyNormal_exists (σ * μ)
  have : polySymm σ μ = d⁻¹ := by
    unfold polySymm; rw [h]; group
  rw [this]; exact hd.inv' F

theorem polySymm_mul (F : DihFacts m) (a b l : Perm (Fin m)) :
    polySymm (a * b) l = polySymm a (polyNormal (b * l)) * polySymm b l := by
  unfold polySymm
  rw [polyNormal_mul_polyNormal F]
  group

theorem polyCocycle_eq_sum (σ₁ σ₂ σ₃ : Perm (Fin m)) :
    polyCocycle m σ₁ σ₂ σ₃ = ∑ l : Poly m, dihedral (polySymm σ₁ (polyNormal (σ₂ * σ₃ * l.1)))
      (polySymm σ₂ (polyNormal (σ₃ * l.1))) (polySymm σ₃ l.1) := by
  unfold polyCocycle
  exact Finset.sum_subtype _ (fun l => by simp) _

theorem polyCocycle_cocycle (F : DihFacts m) (σ₁ σ₂ σ₃ σ₄ : Perm (Fin m)) :
    (m : ℤ) ∣ d3 (polyCocycle m) σ₁ σ₂ σ₃ σ₄ := by
  have ht := transfer_cocycle (M := ZMod m) (polyAct F)
    (fun a b l => Subtype.ext (by
      simp only [polyAct]; rw [polyNormal_mul_polyNormal F, mul_assoc]))
    (fun l => Subtype.ext (by simp only [polyAct, one_mul]; exact l.2))
    (fun σ l => polySymm σ l.1) (fun a b l => polySymm_mul F a b l.1)
    IsDih (fun a l => polySymm_isDih F a l.1) (fun a b c => ((dihedral a b c : ℤ) : ZMod m))
    (fun k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ => by
      have := dihedral_cocycle F k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      simpa only [d3, Int.cast_add, Int.cast_sub] using this)
    σ₁ σ₂ σ₃ σ₄
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [polyAct] at ht
  simpa only [d3, polyCocycle_eq_sum, Int.cast_add, Int.cast_sub, Int.cast_sum] using ht

theorem polySymm_zero (σ l : Perm (Fin m)) (hl : l 0 = -1) (hσ : σ (-1) = -1) :
    polySymm σ l 0 = 0 := by
  unfold polySymm
  rw [Perm.mul_apply, Perm.mul_apply, hl, hσ, Perm.inv_eq_iff_eq, polyNormal_zero]

theorem polyCocycle_fix (σ₁ σ₂ σ₃ : Perm (Fin m)) (hσ : σ₁ (-1) = -1) :
    polyCocycle m σ₁ σ₂ σ₃ = 0 := by
  unfold polyCocycle
  refine Finset.sum_eq_zero (fun l _ => ?_)
  unfold dihedral
  rw [polySymm_zero _ _ (polyNormal_zero _) hσ]
  simp

end dih

section subsets
variable {n m : ℕ}

def embX (t : Subsets n m) : Fin m ↪o Fin n := t.1.orderEmbOfFin t.2

theorem move_mul (g₁ g₂ : Perm (Fin n)) (t : Subsets n m) :
    move (g₁ * g₂) t = move g₁ (move g₂ t) := by
  apply Subtype.ext
  simp only [move, Finset.map_map]
  rfl

theorem move_one (t : Subsets n m) : move 1 t = t := by
  apply Subtype.ext
  simp only [move]
  exact Finset.map_refl

theorem embX_pattern (g : Perm (Fin n)) (t : Subsets n m) (i : Fin m) :
    embX (move g t) (pattern g t i) = g (embX t i) := by
  simp only [embX, pattern, ← Finset.coe_orderIsoOfFin_apply, Equiv.trans_apply,
    Equiv.subtypeEquiv_apply]
  erw [OrderIso.apply_symm_apply]
  rfl

theorem pattern_mul (g₁ g₂ : Perm (Fin n)) (t : Subsets n m) :
    pattern (g₁ * g₂) t = pattern g₁ (move g₂ t) * pattern g₂ t := by
  refine Equiv.ext (fun i => ?_)
  apply (embX (move (g₁ * g₂) t)).injective
  rw [embX_pattern, move_mul, Perm.mul_apply, Perm.mul_apply, embX_pattern, embX_pattern]

theorem pattern_one (t : Subsets n m) : pattern 1 t = 1 := by
  refine Equiv.ext (fun i => ?_)
  apply (embX (move 1 t)).injective
  rw [embX_pattern, move_one]
  rfl

theorem transferCochain_cocycle [NeZero m] (F : DihFacts m) (g₁ g₂ g₃ g₄ : Perm (Fin n)) :
    (m : ℤ) ∣ d3 (transferCochain n m (polyCocycle m)) g₁ g₂ g₃ g₄ := by
  have ht := transfer_cocycle (M := ZMod m) (X := Subsets n m) move move_mul move_one
    pattern pattern_mul (fun _ => True) (fun _ _ => trivial)
    (fun a b c => ((polyCocycle m a b c : ℤ) : ZMod m))
    (fun k₁ k₂ k₃ k₄ _ _ _ _ => by
      have := polyCocycle_cocycle F k₁ k₂ k₃ k₄
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      simpa only [d3, Int.cast_add, Int.cast_sub] using this)
    g₁ g₂ g₃ g₄
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [d3, transferCochain, Int.cast_add, Int.cast_sub, Int.cast_sum] using ht


/-- a permutation fixing every point `≥ m` keeps the largest element of a set that is not inside
`{0, …, m-1}`, hence its pattern fixes the last position -/
theorem pattern_last (p : Perm (Fin n)) (hp : ∀ x : Fin n, m ≤ x.val → p x = x)
    (t : Subsets n m) (ht : ∃ x ∈ t.1, m ≤ x.val) (hm : 0 < m) :
    pattern p t ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
  have hne : t.1.Nonempty := by obtain ⟨x, hx, -⟩ := ht; exact ⟨x, hx⟩
  set M := t.1.max' hne with hMdef
  have hM : m ≤ M.val := by
    obtain ⟨x, hx, hxm⟩ := ht
    exact le_trans hxm (Fin.le_def.1 (t.1.le_max' x hx))
  have hpM : p M = M := hp M hM
  have hlt : ∀ x : Fin n, x.val < m → (p x).val < m := by
    intro x hx
    by_contra h
    have h := not_lt.1 h
    have := hp (p x) h
    have : p x = x := p.injective this
    omega
  have hMmem : M ∈ (move p t).1 := by
    simp only [move, Finset.mem_map_equiv]
    have : p.symm M = M := by rw [Equiv.symm_apply_eq]; exact hpM.symm
    rw [this]; exact t.1.max'_mem hne
  have hne' : (move p t).1.Nonempty := ⟨M, hMmem⟩
  have hmax' : (move p t).1.max' hne' = M := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      simp only [move, Finset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      show p x ≤ M
      by_cases hxm : m ≤ x.val
      · rw [hp x hxm]; exact t.1.le_max' x hx
      · have := hlt x (by omega)
        rw [Fin.le_def]; omega
    · exact (move p t).1.le_max' M hMmem
  have h1 : embX t ⟨m - 1, by omega⟩ = M := by
    simp only [embX]
    rw [Finset.orderEmbOfFin_last t.2 hm]
  have h2 : embX (move p t) ⟨m - 1, by omega⟩ = M := by
    simp only [embX]
    rw [Finset.orderEmbOfFin_last (move p t).2 hm]
    exact hmax'
  apply (embX (move p t)).injective
  rw [embX_pattern, h1, hpM, h2]

theorem move_outside (p : Perm (Fin n)) (hp : ∀ x : Fin n, m ≤ x.val → p x = x)
    (t : Subsets n m) (ht : ∃ x ∈ t.1, m ≤ x.val) : ∃ x ∈ (move p t).1, m ≤ x.val := by
  obtain ⟨x, hx, hxm⟩ := ht
  refine ⟨x, ?_, hxm⟩
  simp only [move, Finset.mem_map_equiv]
  have : p.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hp x hxm).symm
  rw [this]; exact hx

theorem fix_pow (p : Perm (Fin n)) (hp : ∀ x : Fin n, m ≤ x.val → p x = x) (j : ℕ) :
    ∀ x : Fin n, m ≤ x.val → (p ^ j) x = x := by
  induction j with
  | zero => intro x _; rfl
  | succ j ih => intro x hx; rw [pow_succ, Perm.mul_apply, hp x hx, ih x hx]

/-- the set `{0, …, m-1}` -/
def setA (hmn : m ≤ n) : Subsets n m :=
  ⟨Finset.univ.map (Fin.castLEEmb hmn), by simp⟩

theorem mem_setA (hmn : m ≤ n) (x : Fin n) : x ∈ (setA hmn).1 ↔ x.val < m := by
  simp only [setA, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; simp
  · intro h; exact ⟨⟨x.val, h⟩, by ext; simp⟩

theorem embX_setA (hmn : m ≤ n) (i : Fin m) : embX (setA hmn) i = Fin.castLE hmn i := by
  have := Finset.orderEmbOfFin_unique (setA hmn).2 (f := Fin.castLE hmn)
    (fun x => by rw [mem_setA]; simp) (Fin.strictMono_castLE hmn)
  exact (congrFun this i).symm

theorem eq_setA_of_inside (hmn : m ≤ n) (t : Subsets n m) (ht : ∀ x ∈ t.1, x.val < m) :
    t = setA hmn := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; rw [mem_setA]; exact ht x hx
  · rw [t.2, (setA hmn).2]


theorem fix_mul (p q : Perm (Fin n)) (hp : ∀ x : Fin n, m ≤ x.val → p x = x)
    (hq : ∀ x : Fin n, m ≤ x.val → q x = x) : ∀ x : Fin n, m ≤ x.val → (p * q) x = x := by
  intro x hx; rw [Perm.mul_apply, hq x hx, hp x hx]

/-- the cycle `(0 1 … m-1)` in `S_n` -/
def cyc (hmn : m ≤ n) (hm : 0 < m) : Perm (Fin n) := Fin.cycleRange (⟨m - 1, by omega⟩ : Fin n)

theorem cyc_fix (hmn : m ≤ n) (hm : 0 < m) : ∀ x : Fin n, m ≤ x.val → cyc hmn hm x = x := by
  intro x hx
  exact Fin.cycleRange_of_gt (by rw [Fin.lt_def]; simp; omega)

theorem cyc_val (hmn : m ≤ n) (hm : 0 < m) (x : Fin n) (hx : x.val < m) :
    (cyc hmn hm x).val = if x.val = m - 1 then 0 else x.val + 1 := by
  unfold cyc
  rw [Fin.coe_cycleRange_of_le (by rw [Fin.le_def]; simp; omega)]
  simp only [Fin.ext_iff]

theorem move_cyc_setA (hmn : m ≤ n) (hm : 0 < m) : move (cyc hmn hm) (setA hmn) = setA hmn := by
  apply Subtype.ext
  ext y
  simp only [move, Finset.mem_map_equiv, mem_setA]
  have key : ∀ x : Fin n, (cyc hmn hm x).val < m ↔ x.val < m := by
    intro x
    by_cases hx : x.val < m
    · rw [cyc_val hmn hm x hx]; split_ifs <;> omega
    · rw [cyc_fix hmn hm x (by omega)]
  have := key ((cyc hmn hm).symm y)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem pattern_cyc_setA [NeZero m] (hmn : m ≤ n) (hm : 1 < m) :
    pattern (cyc hmn (by omega)) (setA hmn) = Equiv.addRight (1 : Fin m) := by
  refine Equiv.ext (fun i => ?_)
  apply (embX (setA hmn)).injective
  have := embX_pattern (cyc hmn (by omega)) (setA hmn) i
  rw [move_cyc_setA] at this
  rw [this, embX_setA, embX_setA]
  apply Fin.ext
  rw [cyc_val hmn _ _ (by simp)]
  simp only [Fin.val_castLE, Equiv.coe_addRight]
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm]
  have hi := i.isLt
  split_ifs with h
  · rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem move_pow_setA (hmn : m ≤ n) (hm : 0 < m) (j : ℕ) :
    move (cyc hmn hm ^ j) (setA hmn) = setA hmn := by
  induction j with
  | zero => rw [pow_zero, move_one]
  | succ j ih => rw [pow_succ', move_mul, ih, move_cyc_setA]

theorem pattern_pow_setA [NeZero m] (hmn : m ≤ n) (hm : 1 < m) (j : ℕ) :
    pattern (cyc hmn (by omega) ^ j) (setA hmn) = (Equiv.addRight (1 : Fin m)) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, pattern_one]
  | succ j ih => rw [pow_succ', pattern_mul, move_pow_setA, pattern_cyc_setA hmn hm, ih, pow_succ']

theorem cyc_pow (hmn : m ≤ n) (hm : 1 < m) : cyc hmn (by omega) ^ m = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hc : (⟨m - 1, by omega⟩ : Fin n) ≠ 0 := by
    intro h; rw [Fin.ext_iff] at h; simp at h; omega
  have : orderOf (cyc hmn (by omega)) = m := by
    rw [← Equiv.Perm.lcm_cycleType, cyc, Fin.cycleType_cycleRange hc]
    simp; omega
  have h1 := pow_orderOf_eq_one (cyc hmn (by omega : 0 < m))
  rwa [this] at h1

theorem invariant_value [NeZero m] (hm : 1 < m) (hmn : m ≤ n) (v : ZMod m)
    (hval : ∑ j ∈ Finset.range m, ((polyCocycle m (Equiv.addRight 1) ((Equiv.addRight 1) ^ j)
      (Equiv.addRight 1) : ℤ) : ZMod m) = v)
    (hlast : (-1 : Fin m) = ⟨m - 1, by omega⟩) :
    ∑ j ∈ Finset.range m, ((transferCochain n m (polyCocycle m) (cyc hmn (by omega))
      (cyc hmn (by omega) ^ j) (cyc hmn (by omega)) : ℤ) : ZMod m) = v := by
  simp only [transferCochain, Int.cast_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (setA hmn)]
  · rw [← hval]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [move_mul, move_cyc_setA, move_pow_setA, pattern_cyc_setA hmn hm,
      pattern_pow_setA hmn hm]
  · intro t _ hne
    have hout : ∃ x ∈ t.1, m ≤ x.val := by
      by_contra h
      apply hne
      apply eq_setA_of_inside hmn t
      intro x hx
      by_contra h'
      exact h ⟨x, hx, not_lt.1 h'⟩
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hfix := cyc_fix hmn (by omega : 0 < m)
    have hp2 := fix_mul _ _ (fix_pow _ hfix j) hfix
    rw [polyCocycle_fix, Int.cast_zero]
    rw [hlast]
    exact pattern_last _ hfix _ (move_outside _ hp2 t hout) (by omega)
  · intro h; exact absurd (Finset.mem_univ _) h

end subsets

theorem val3 : ∑ j ∈ Finset.range 3, ((polyCocycle 3 (Equiv.addRight 1) ((Equiv.addRight 1) ^ j)
    (Equiv.addRight 1) : ℤ) : ZMod 3) = 1 := by
  decide +kernel

theorem val4 : ∑ j ∈ Finset.range 4, ((polyCocycle 4 (Equiv.addRight 1) ((Equiv.addRight 1) ^ j)
    (Equiv.addRight 1) : ℤ) : ZMod 4) = 1 := by
  decide +kernel

theorem zmod12_eq_zero : ∀ a : ZMod 12, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) a = 0 →
    ZMod.castHom (show 4 ∣ 12 by norm_num) (ZMod 4) a = 0 → a = 0 := by
  decide

theorem main_aux (n : ℕ) (hn : 4 ≤ n) :
    IsThreeCocycle (cocycle12 n) ∧
      ∀ α : ZMod 12, α ≠ 0 →
        ¬ IsThreeCoboundary (fun g g' g'' => α * cocycle12 n g g' g'') := by
  have h3n : 3 ≤ n := by omega
  constructor
  · intro g g' g'' g'''
    obtain ⟨a, ha⟩ := transferCochain_cocycle (n := n) dihFacts3 g g' g'' g'''
    obtain ⟨b, hb⟩ := transferCochain_cocycle (n := n) dihFacts4 g g' g'' g'''
    have key : ((4 * d3 (transferCochain n 3 (polyCocycle 3)) g g' g'' g''' +
        3 * d3 (transferCochain n 4 (polyCocycle 4)) g g' g'' g''' : ℤ) : ZMod 12) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨a + b, by rw [ha, hb]; push_cast; ring⟩
    simp only [d3] at key
    unfold cocycle12
    push_cast at key ⊢
    linear_combination key
  · rintro α hα ⟨f, hf⟩
    apply hα
    set φ3 := ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) with hφ3
    set φ4 := ZMod.castHom (show 4 ∣ 12 by norm_num) (ZMod 4) with hφ4
    have hmod3 : φ3 α = 0 := by
      have hrel : ∀ g g' g'', φ3 α * ((transferCochain n 3 (polyCocycle 3) g g' g'' : ℤ) : ZMod 3)
          = φ3 (f g' g'') - φ3 (f (g * g') g'') + φ3 (f g (g' * g'')) - φ3 (f g g') := by
        intro g g' g''
        have := congrArg φ3 (hf g g' g'')
        simp only [cocycle12, map_mul, map_sub, map_add, map_intCast] at this
        rw [← this]
        push_cast
        have e4 : (4 : ZMod 3) = 1 := by decide
        have e3 : (3 : ZMod 3) = 0 := by decide
        rw [e4, e3]; ring
      have hsum := invariant_coboundary (fun a b => φ3 (f a b)) (cyc (m := 3) h3n (by norm_num)) 3
        (cyc_pow h3n (by norm_num))
      have hval := invariant_value (n := n) (m := 3) (by norm_num) h3n 1 val3 (Fin.ext rfl)
      have : φ3 α * ∑ j ∈ Finset.range 3, ((transferCochain n 3 (polyCocycle 3)
          (cyc h3n (by norm_num)) (cyc h3n (by norm_num) ^ j) (cyc h3n (by norm_num)) : ℤ) : ZMod 3)
          = 0 := by
        rw [Finset.mul_sum, ← hsum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrel]
      rwa [hval, mul_one] at this
    have hmod4 : φ4 α = 0 := by
      have hrel : ∀ g g' g'', φ4 α * (3 * ((transferCochain n 4 (polyCocycle 4) g g' g'' : ℤ) : ZMod 4))
          = φ4 (f g' g'') - φ4 (f (g * g') g'') + φ4 (f g (g' * g'')) - φ4 (f g g') := by
        intro g g' g''
        have := congrArg φ4 (hf g g' g'')
        simp only [cocycle12, map_mul, map_sub, map_add, map_intCast] at this
        rw [← this]
        push_cast
        have e4 : (4 : ZMod 4) = 0 := by decide
        rw [e4]; ring
      have hsum := invariant_coboundary (fun a b => φ4 (f a b)) (cyc (m := 4) hn (by norm_num)) 4
        (cyc_pow hn (by norm_num))
      have hval := invariant_value (n := n) (m := 4) (by norm_num) hn 1 val4 (Fin.ext rfl)
      have : φ4 α * (3 * ∑ j ∈ Finset.range 4, ((transferCochain n 4 (polyCocycle 4)
          (cyc hn (by norm_num)) (cyc hn (by norm_num) ^ j) (cyc hn (by norm_num)) : ℤ) : ZMod 4))
          = 0 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← hsum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrel]
      rw [hval, mul_one] at this
      have h9 : (3 : ZMod 4) * 3 = 1 := by decide
      calc φ4 α = φ4 α * 3 * 3 := by rw [mul_assoc, h9, mul_one]
        _ = 0 := by rw [this, zero_mul]
    exact zmod12_eq_zero α hmod3 hmod4

end OMA_mo_314626_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_314626_c2.main :=
  OMA_mo_314626_c2_aux.main_aux

