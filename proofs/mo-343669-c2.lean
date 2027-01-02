import OMAStatements.S_mo_343669_c2
import Mathlib

namespace DGOver

open OMA.S_mo_343669_c2

variable {K L : Type} [Field K] [AddCommGroup L] [Module K L] (D : DGLie K L)

/-- Induction over homogeneous elements. -/
theorem hom_ind {P : L → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hh : ∀ i, ∀ x ∈ D.gr i, P x) (x : L) : P x := by
  have hx : x ∈ ⨆ i, D.gr i := by rw [D.internal.submodule_iSup_eq_top]; trivial
  exact Submodule.iSup_induction D.gr (motive := P) hx hh h0 ha

section morph
variable {g : Type} [LieRing g] [LieAlgebra K g]

theorem isOver_iff (p : L →ₗ[K] g) : IsOver D p ↔
        (∀ i ≠ 0, ∀ x ∈ D.gr i, p x = 0) ∧
        (∀ x ∈ D.gr (-1), p (D.d x) = 0) ∧
        (∀ i ≠ 0, ∀ x ∈ D.gr i, ∀ y ∈ D.gr (-i), p (D.br x y) = 0) ∧
        (∀ x ∈ D.gr 0, ∀ y ∈ D.gr 0, p (D.br x y) = ⁅p x, p y⁆) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ i ≠ 0, ∀ x ∈ D.gr i, p x = 0 := fun i hi x hx => by
      simpa [hi] using h1 i x hx
    refine ⟨h1', fun x _ => by simpa using h3 x, fun i hi x hx y _ => ?_, fun x _ y _ => h2 x y⟩
    rw [h2, h1' i hi x hx, zero_lie]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i x hx => ?_, fun x y => ?_, fun x => ?_⟩
    · split_ifs with hi
      · trivial
      · simpa using h1 i hi x hx
    · refine hom_ind D (P := fun x => p (D.br x y) = ⁅p x, p y⁆) (by simp)
        (fun a b ha hb => by simp [ha, hb]) (fun i x hx => ?_) x
      refine hom_ind D (P := fun y => p (D.br x y) = ⁅p x, p y⁆) (by simp)
        (fun a b ha hb => by simp [ha, hb]) (fun j y hy => ?_) y
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi; subst hj; exact h4 x hx y hy
        · rw [h1 j hj y hy, lie_zero]
          exact h1 (i + j) (by omega) _ (D.br_mem i j x hx y hy)
      · rw [h1 i hi x hx, zero_lie]
        by_cases hij : i + j = 0
        · have : j = -i := by omega
          subst this
          exact h3 i hi x hx y hy
        · exact h1 (i + j) hij _ (D.br_mem i j x hx y hy)
    · refine hom_ind D (P := fun x => p (D.d x) = (0 : g →ₗ[K] g) (p x)) (by simp)
        (fun a b ha hb => by simpa using (by rw [ha, hb]; simp : p (D.d a) + p (D.d b) = 0))
        (fun i x hx => ?_) x
      by_cases hi : i = -1
      · subst hi; simpa using h2 x hx
      · simpa using h1 (i + 1) (by omega) _ (D.d_mem i x hx)

end morph

section zero
variable [CharZero K]

theorem br0_mem (x y : D.gr 0) : D.br x y ∈ D.gr 0 := by
  simpa using D.br_mem 0 0 x x.2 y y.2

/-- The degree zero part is a Lie algebra. -/
abbrev ring0 : LieRing (D.gr 0) where
  bracket x y := ⟨D.br x y, br0_mem D x y⟩
  add_lie x y z := Subtype.ext (by simp [Bracket.bracket])
  lie_add x y z := Subtype.ext (by simp [Bracket.bracket])
  lie_self x := Subtype.ext (by
    have h := D.skew 0 0 x x.2 x x.2
    simp only [mul_zero, zpow_zero, one_smul] at h
    have h2 : (2 : K) • D.br x x = 0 := by rw [two_smul]; nth_rw 1 [h]; simp
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)
  leibniz_lie x y z := Subtype.ext (by
    have h := D.jacobi 0 0 x x.2 y y.2 z
    simpa using h)

abbrev alg0 : @LieAlgebra K (D.gr 0) _ (ring0 D) :=
  let _ := ring0 D
  { lie_smul := fun t x y => Subtype.ext (by
      change D.br x ((t • y : D.gr 0) : L) = t • D.br x y
      simp) }

end zero

end DGOver

open OMA.S_mo_343669_c2 DGOver in
theorem OMA.solution : type_of% @OMA.S_mo_343669_c2.main := by
  intro K L _ _ _ _ D
  refine ⟨fun g _ _ p => isOver_iff D p, fun hpos => ?_⟩
  classical
  let _ := ring0 D
  let _ := alg0 D
  have hbr : ∀ x y : D.gr 0, ((⁅x, y⁆ : D.gr 0) : L) = D.br x y := fun _ _ => rfl
  have hd0 : ∀ x ∈ D.gr 0, D.d x = 0 := fun x hx => by
    have := D.d_mem 0 x hx
    rw [hpos (0 + 1) (by norm_num)] at this
    simpa using this
  -- the boundaries form an ideal
  let B : LieIdeal K (D.gr 0) :=
    { ((D.gr (-1)).map D.d).comap (D.gr 0).subtype with
      lie_mem := by
        rintro x m ⟨y, hy, hm⟩
        refine ⟨D.br x y, ?_, ?_⟩
        · simpa using D.br_mem 0 (-1) x x.2 y hy
        · have h := D.leibniz 0 x x.2 y
          rw [hd0 x x.2] at h
          simp only [map_zero, LinearMap.zero_apply, zero_add, zpow_zero, one_smul] at h
          rw [h, hm]
          rfl }
  have hB : ∀ x : D.gr 0, x ∈ B ↔ ∃ y ∈ D.gr (-1), D.d y = x := fun x => Iff.rfl
  -- the projection to degree zero
  let _ : DirectSum.Decomposition D.gr := D.internal.chooseDecomposition
  let π : L →ₗ[K] D.gr 0 :=
    (DirectSum.component K ℤ (fun i => D.gr i) 0).comp (DirectSum.decomposeLinearEquiv D.gr).toLinearMap
  have hπ0 : ∀ x : D.gr 0, π x = x := fun x => by
    change (DirectSum.decompose D.gr (x : L)) 0 = x
    rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
  have hπ : ∀ i ≠ 0, ∀ x ∈ D.gr i, π x = 0 := fun i hi x hx => by
    apply Subtype.ext
    change ((DirectSum.decompose D.gr x) 0 : L) = 0
    exact DirectSum.decompose_of_mem_ne D.gr hx hi
  let mk : D.gr 0 →ₗ⁅K⁆ (D.gr 0 ⧸ B) :=
    { ((LieSubmodule.Quotient.mk' B : D.gr 0 →ₗ⁅K, D.gr 0⁆ _) : D.gr 0 →ₗ[K] (D.gr 0 ⧸ B)) with
      map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket B x y }
  have hmk : ∀ x, mk x = 0 ↔ x ∈ B := fun x => LieSubmodule.Quotient.mk_eq_zero'
  have hsurj : Function.Surjective mk := LieSubmodule.Quotient.surjective_mk' B
  let q : L →ₗ[K] (D.gr 0 ⧸ B) := (mk : D.gr 0 →ₗ[K] (D.gr 0 ⧸ B)).comp π
  have hq0 : ∀ x : D.gr 0, q x = mk x := fun x => congrArg mk (hπ0 x)
  have hq : ∀ i ≠ 0, ∀ x ∈ D.gr i, q x = 0 := fun i hi x hx => by
    change mk (π x) = 0
    rw [hπ i hi x hx, map_zero]
  have hqs : ∀ h, ∃ x ∈ D.gr 0, q x = h := fun h => by
    obtain ⟨x, rfl⟩ := hsurj h
    exact ⟨x, x.2, hq0 x⟩
  -- for `i ≠ 0` one of the degrees `i`, `-i` is positive
  have hnn : ∀ i ≠ 0, ∀ x ∈ D.gr i, ∀ y ∈ D.gr (-i), D.br x y = 0 := fun i hi x hx y hy => by
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hpos (-i) (by omega)] at hy
      rw [(Submodule.mem_bot K).1 hy, map_zero]
    · rw [hpos i h] at hx
      rw [(Submodule.mem_bot K).1 hx, map_zero, LinearMap.zero_apply]
  have hqo : IsOver D q := by
    rw [isOver_iff]
    refine ⟨hq, fun x hx => ?_, fun i hi x hx y hy => by rw [hnn i hi x hx y hy, map_zero],
      fun x hx y hy => ?_⟩
    · have h := D.d_mem (-1) x hx
      refine (hq0 ⟨D.d x, h⟩).trans ((hmk _).2 ⟨x, hx, rfl⟩)
    · rw [show q x = mk ⟨x, hx⟩ from hq0 ⟨x, hx⟩, show q y = mk ⟨y, hy⟩ from hq0 ⟨y, hy⟩,
        ← LieHom.map_lie]
      exact hq0 ⁅(⟨x, hx⟩ : D.gr 0), ⟨y, hy⟩⁆
  refine ⟨D.gr 0 ⧸ B, inferInstance, inferInstance, q, hqo, hqs, fun x hx => ?_, ?_⟩
  · rw [show q x = mk ⟨x, hx⟩ from hq0 ⟨x, hx⟩, hmk, hB]
  · intro g _ _ p
    constructor
    · intro hp
      obtain ⟨h1, h2, h3, h4⟩ := (isOver_iff D p).1 hp
      have hk : B.toSubmodule ≤ LinearMap.ker (p.comp (D.gr 0).subtype) := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := (hB x).1 hx
        change p x = 0
        rw [← hyx]; exact h2 y hy
      let f0 : (D.gr 0 ⧸ B) →ₗ[K] g := B.toSubmodule.liftQ _ hk
      have hf0 : ∀ x : D.gr 0, f0 (mk x) = p x := fun x => rfl
      let f : (D.gr 0 ⧸ B) →ₗ⁅K⁆ g :=
        { f0 with
          map_lie' := by
            intro a b
            obtain ⟨x, rfl⟩ := hsurj a
            obtain ⟨y, rfl⟩ := hsurj b
            change f0 ⁅mk x, mk y⁆ = ⁅f0 (mk x), f0 (mk y)⁆
            rw [← LieHom.map_lie, hf0, hf0, hf0]
            exact h4 x x.2 y y.2 }
      refine ⟨f, fun x => ?_, fun f' hf' => ?_⟩
      · refine hom_ind D (P := fun x => f (q x) = p x) (by simp)
          (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add]) (fun i x hx => ?_) x
        by_cases hi : i = 0
        · subst hi
          rw [show q x = mk ⟨x, hx⟩ from hq0 ⟨x, hx⟩]
          exact hf0 ⟨x, hx⟩
        · rw [hq i hi x hx, h1 i hi x hx, map_zero]
      · ext a
        obtain ⟨x, hx, rfl⟩ := hqs a
        rw [hf' x, show q x = mk ⟨x, hx⟩ from hq0 ⟨x, hx⟩]
        exact (hf0 ⟨x, hx⟩).symm
    · rintro ⟨f, hf, -⟩
      have h2 := hqo.2.1
      obtain ⟨h1', h2', h3', h4'⟩ := (isOver_iff D q).1 hqo
      refine (isOver_iff D p).2 ⟨fun i hi x hx => ?_, fun x hx => ?_, fun i hi x hx y hy => ?_,
        fun x _ y _ => ?_⟩
      · rw [← hf, h1' i hi x hx, map_zero]
      · rw [← hf, h2' x hx, map_zero]
      · rw [← hf, h3' i hi x hx y hy, map_zero]
      · rw [← hf, h2, LieHom.map_lie, hf, hf]
