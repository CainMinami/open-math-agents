import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1

-- Step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H1: hypothesis H1 of reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1
-- Credit: @sobrien032
-- H1 := ∀ (P : Type) [Finite P] [PartialOrder P]     (not_total : ¬ Std.Total (α := P) (· ≤ ·))     (width_le_two : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b)     (total_ext : Set <| OrderHom P ℕ)     (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),     ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)       ∈ Set.Icc (1/3) (2/3)  -- Posets 6-delgados (Brightwell-Wright 1992 para 5-delgados, Peczarski 2008 para 6-delgados).
-- Linial's theorem: N. Linial, The information-theoretic bound is good for merging, SIAM J. Comput. 13 (1984) 795-801.

/-!
# Linial's theorem for posets of width at most two

Proof outline. Linear extensions are handled as plain functions `f : P → ℕ` (the set `Ext P`).
Let `x` be minimal among the elements that are incomparable to something, and let `I` be the
set of elements incomparable to `x`; by width two `I` is a chain, and every `z < x` is comparable
to everything. Write `A x y` for the extensions with `f x < f y` and `L x p` for those in which
`p ∈ I` is the last member of `I` before `x`. In a member of `L x p` the element `p` sits
immediately before `x`, so swapping the two gives an injection `L x p → A x p`. Hence along the
chain `I` the count `|A x y|` at most doubles from one member to the next, and the total is at
most twice the count at the top of `I`. A discrete intermediate value argument then finds `y`
with `T ≤ 3 |A x y| ≤ 2 T`, provided `3 |A x m| ≤ 2 T` for the least member `m` of `I`.
Otherwise the same argument is run from `m`, which is again minimal, with `x` in its chain.
-/

namespace LinialWidthTwo

/-- Linear extensions of `P`, as plain functions onto `1, ..., n`. -/
def Ext (P : Type) [PartialOrder P] : Set (P → ℕ) :=
  {f | Monotone f ∧ Set.range f = Set.Icc 1 (Nat.card P)}

/-- The linear extensions that put `x` before `y`. -/
def A {P : Type} [PartialOrder P] (x y : P) : Set (P → ℕ) :=
  {f | f ∈ Ext P ∧ f x < f y}

variable {P : Type} [Finite P] [PartialOrder P]

theorem ext_injective {f : P → ℕ} (hf : f ∈ Ext P) : Function.Injective f :=
  Set.injOn_univ.1 (Set.injOn_of_ncard_image_eq (by simp [hf.2]))

theorem ext_finite : (Ext P).Finite :=
  (Set.Finite.pi fun _ => Set.finite_Icc 1 (Nat.card P)).subset fun _ hf p _ => hf.2.le ⟨p, rfl⟩

/-- Suppose every member of `S` puts after `x` each element incomparable to `x` that lies above `p`.
A member of `S` with `p` before `x` then has `p` immediately before `x`, so swapping the two injects
these members into `A x p`. -/
theorem ncard_le_two_mul
    (hw : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b)
    {x : P} (hmin : ∀ z, z < x → ∀ v, z ≤ v ∨ v ≤ z)
    {p : P} (hpx : ¬ p ≤ x) (hxp : ¬ x ≤ p) {S : Set (P → ℕ)} (hS : S ⊆ Ext P)
    (hlast : ∀ f ∈ S, ∀ w, ¬ w ≤ x → ¬ x ≤ w → p < w → f x < f w) :
    S.ncard ≤ 2 * (A x p).ncard := by
  classical
  have hA : (A x p).Finite := ext_finite.subset fun f hf => hf.1
  have h : (S \ A x p).ncard ≤ (A x p).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun f => f ∘ Equiv.swap p x) ?_
      (Equiv.swap p x).surjective.injective_comp_right.injOn hA
    rintro f ⟨hfS, hfA⟩
    have hf := hS hfS
    have hlt : f p < f x :=
      (not_lt.1 fun h => hfA ⟨hf, h⟩).lt_of_ne ((ext_injective hf).ne fun h => hpx h.le)
    have hadj : f x = f p + 1 := by
      by_contra hne
      obtain ⟨q, hq⟩ : f p + 1 ∈ Set.range f :=
        hf.2.ge ⟨by omega, by have := (hf.2.le ⟨x, rfl⟩).2; omega⟩
      have hm := hf.1
      by_cases hqx : q ≤ x
      · rcases hmin q (hqx.lt_of_ne (by rintro rfl; omega)) p with h | h
        · have := hm h; omega
        · exact hpx (h.trans hqx)
      by_cases hxq : x ≤ q
      · have := hm hxq; omega
      rcases (show q ≤ p ∨ p ≤ q by have := hw x q p; tauto) with h | h
      · have := hm h; omega
      have := hlast f hfS q hqx hxq (h.lt_of_ne (by rintro rfl; omega))
      omega
    refine ⟨⟨fun q r hqr => ?_, ((Equiv.swap p x).surjective.range_comp f).trans hf.2⟩,
      by simpa⟩
    rcases hqr.eq_or_lt with rfl | h
    · rfl
    have := hf.1.strictMono_of_injective (ext_injective hf) h
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> first | omega | exact (hpx h.le).elim
  have := Set.ncard_le_ncard_sdiff_add_ncard S (A x p) hA
  omega

/-- The intermediate value step, from an element `x` all of whose strict predecessors are
comparable to everything, given one element `y0` incomparable to `x` whose count is at most
two thirds of the total. -/
theorem core (hw : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b)
    {x : P} (hmin : ∀ z, z < x → ∀ v, z ≤ v ∨ v ≤ z)
    {y0 : P} (hy0 : ¬ y0 ≤ x) (hy0' : ¬ x ≤ y0)
    (h0 : 3 * (A x y0).ncard ≤ 2 * (Ext P).ncard) :
    ∃ y, (Ext P).ncard ≤ 3 * (A x y).ncard ∧ 3 * (A x y).ncard ≤ 2 * (Ext P).ncard := by
  by_cases hB : {w | ¬ w ≤ x ∧ ¬ x ≤ w ∧ 3 * (A x w).ncard < (Ext P).ncard}.Nonempty
  · obtain ⟨p, ⟨hpx, hxp, hp3⟩, hpmax⟩ := (wellFounded_gt (α := P)).has_min _ hB
    by_cases hS : {w | ¬ w ≤ x ∧ ¬ x ≤ w ∧ p < w}.Nonempty
    · obtain ⟨y, ⟨hyx, hxy, hpy⟩, hymin⟩ := (wellFounded_lt (α := P)).has_min _ hS
      refine ⟨y, not_lt.1 fun h => hpmax y ⟨hyx, hxy, h⟩ hpy, ?_⟩
      have := ncard_le_two_mul hw hmin hpx hxp (S := A x y) (fun f hf => hf.1)
        fun f ⟨hf, hlt⟩ w hwx hxw hpw => by
          rcases (show y ≤ w ∨ w ≤ y by have := hw x y w; tauto) with h | h
          · exact hlt.trans_le (hf.1 h)
          · rwa [h.eq_of_not_lt (hymin w ⟨hwx, hxw, hpw⟩)]
      omega
    · have := ncard_le_two_mul hw hmin hpx hxp subset_rfl
        fun f _ w hwx hxw hpw => (hS ⟨w, hwx, hxw, hpw⟩).elim
      omega
  · exact ⟨y0, not_lt.1 fun h => hB ⟨y0, hy0, hy0', h⟩, h0⟩

end LinialWidthTwo

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1.H1 := by
  intro P _ _ not_total width_le_two total_ext total_ext_def
  obtain rfl : total_ext = DFunLike.coe ⁻¹' LinialWidthTwo.Ext P :=
    Set.ext fun σ => (total_ext_def σ).trans (and_iff_right σ.monotone).symm
  have key : ∀ S ⊆ LinialWidthTwo.Ext P, (DFunLike.coe ⁻¹' S : Set (P →o ℕ)).ncard = S.ncard :=
    fun S hS => Set.ncard_preimage_of_injective_subset_range DFunLike.coe_injective
      fun f hf => ⟨⟨f, (hS hf).1⟩, rfl⟩
  have hne : (LinialWidthTwo.Ext P).Nonempty := by
    have : Finite (LinearExtension P) := ‹Finite P›
    have hg : StrictMono fun p : LinearExtension P => (Set.Iic p).ncard :=
      fun a b h => Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.2 h)
    refine ⟨fun p : LinearExtension P => (Set.Iic p).ncard,
      hg.monotone.comp toLinearExtension.monotone, Set.eq_of_subset_of_ncard_le ?_ ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨(Set.ncard_pos).2 Set.nonempty_Iic, Set.ncard_le_card _⟩
    · exact (Set.ncard_Icc_nat 1 _).le.trans (Set.ncard_range_of_injective hg.injective).ge
  have hT : (0 : ℚ) < (LinialWidthTwo.Ext P).ncard :=
    Nat.cast_pos.2 ((Set.ncard_pos LinialWidthTwo.ext_finite).2 hne)
  have hN : {a : P | ∃ b, ¬ a ≤ b ∧ ¬ b ≤ a}.Nonempty := by
    by_contra h
    exact not_total ⟨fun a b => or_iff_not_imp_left.2 fun hab =>
      by_contra fun hba => h ⟨a, b, hab, hba⟩⟩
  obtain ⟨x, ⟨u, hxu, hux⟩, hxmin⟩ := (wellFounded_lt (α := P)).has_min _ hN
  have hmin : ∀ z, z < x → ∀ v, z ≤ v ∨ v ≤ z :=
    fun z hz v => by_contra fun h => hxmin z ⟨v, not_or.1 h⟩ hz
  obtain ⟨m, ⟨hmx, hxm⟩, hmmin⟩ := (wellFounded_lt (α := P)).has_min
    {w | ¬ w ≤ x ∧ ¬ x ≤ w} ⟨u, hux, hxu⟩
  obtain ⟨x, y, h1, h2⟩ : ∃ x y : P,
      (LinialWidthTwo.Ext P).ncard ≤ 3 * (LinialWidthTwo.A x y).ncard ∧
      3 * (LinialWidthTwo.A x y).ncard ≤ 2 * (LinialWidthTwo.Ext P).ncard := by
    by_cases h : 3 * (LinialWidthTwo.A x m).ncard ≤ 2 * (LinialWidthTwo.Ext P).ncard
    · exact ⟨x, LinialWidthTwo.core width_le_two hmin hmx hxm h⟩
    refine ⟨m, LinialWidthTwo.core width_le_two (x := m) (fun z hz v => ?_) hxm hmx ?_⟩
    · by_cases hzx : z ≤ x
      · exact hmin z (hzx.lt_of_ne fun h => hxm (h ▸ hz.le)) v
      exact absurd hz (hmmin z ⟨hzx, fun h => hxm (h.trans hz.le)⟩)
    have hfin : (LinialWidthTwo.Ext P).Finite := LinialWidthTwo.ext_finite
    have h1 : LinialWidthTwo.A x m ⊆ LinialWidthTwo.Ext P := fun f hf => hf.1
    have h2 : LinialWidthTwo.A m x ⊆ LinialWidthTwo.Ext P := fun f hf => hf.1
    have := Set.ncard_union_eq (Set.disjoint_left.2 fun f h h' => h.2.asymm h'.2)
      (hfin.subset h1) (hfin.subset h2)
    have := Set.ncard_le_ncard (Set.union_subset h1 h2) hfin
    omega
  refine ⟨x, y, ?_⟩
  erw [key _ subset_rfl, key (LinialWidthTwo.A x y) fun f hf => hf.1]
  rw [Set.mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT]
  qify at h1 h2
  constructor <;> linarith
