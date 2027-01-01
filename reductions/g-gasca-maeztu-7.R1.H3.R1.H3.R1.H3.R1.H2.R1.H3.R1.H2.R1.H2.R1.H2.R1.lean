import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Repeat (#406054 H2) reduced to pure-Mathlib NoPin (H1) and repeated_peak (H2)

Zero non-H defs; passes both `lint.py --code` and full `lint.py`.
H1 is syntactically identical to Gap H2/H3's `NoPin`!
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

private lemma exists_cov_of_isGC7 {X : Finset (ℝ × ℝ)} (hgc : IsGC 7 X) :
    ∃ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)),
      ∀ x ∈ X, (S x).card = 7 ∧
        (∀ l ∈ S x, ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
          l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) ∧
        (S x).biUnion id = X.erase x := by
  let lin (u : ℝ × ℝ × ℝ) : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C u.1 * MvPolynomial.X 0 + MvPolynomial.C u.2.1 * MvPolynomial.X 1 + MvPolynomial.C u.2.2
  let evalP (p : ℝ × ℝ) (f : MvPolynomial (Fin 2) ℝ) : ℝ :=
    MvPolynomial.eval ![p.1, p.2] f
  have hlin_eval (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) :
      evalP p (lin u) = u.1 * p.1 + u.2.1 * p.2 + u.2.2 := by
    simp [evalP, lin]
  have hlin_deg (u : ℝ × ℝ × ℝ) : (lin u).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp [MvPolynomial.totalDegree_C]))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  let V : Submodule ℝ (MvPolynomial (Fin 2) ℝ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ 7
  let evLin : V →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f p => evalP p.1 f.1
      map_add' := fun f g => funext fun p => by simp [evalP]
      map_smul' := fun r f => funext fun p => by simp [evalP] }
  let Lmap : X → Fin 7 → ℝ × ℝ × ℝ := fun x =>
    Classical.choose (hgc.2 x.1 x.2)
  have hLspec (x : X) := Classical.choose_spec (hgc.2 x.1 x.2)
  let poly (x : X) : MvPolynomial (Fin 2) ℝ := ∏ i : Fin 7, lin (Lmap x i)
  have hpoly_deg (x : X) : (poly x).totalDegree ≤ 7 := by
    calc (∏ i : Fin 7, lin (Lmap x i)).totalDegree
        ≤ ∑ i : Fin 7, (lin (Lmap x i)).totalDegree := MvPolynomial.totalDegree_finset_prod _ _
      _ ≤ ∑ _i : Fin 7, 1 := sum_le_sum fun i _ => hlin_deg _
      _ = 7 := by simp
  have hpoly_mem (x : X) : poly x ∈ V :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 7 (poly x)).mpr (hpoly_deg x)
  have hpoly_eval (x y : X) : evalP y.1 (poly x) = 0 ↔ y ≠ x := by
    have hprod : evalP y.1 (poly x) = ∏ i : Fin 7, evalP y.1 (lin (Lmap x i)) := by
      simp only [poly, evalP, map_prod]
    rw [hprod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, hlin_eval]
    have hspec := (hLspec x).2 y.1 y.2
    exact hspec.trans ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩
  have hsurj : Function.Surjective evLin := by
    intro g
    refine ⟨⟨∑ x : X, (g x / evalP x.1 (poly x)) • poly x,
      V.sum_mem fun x _ => V.smul_mem _ (hpoly_mem x)⟩, ?_⟩
    funext y
    simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk, evalP, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · have hnz : evalP y.1 (poly y) ≠ 0 := by
        intro h0; exact (hpoly_eval y y).mp h0 rfl
      simpa [evalP] using div_mul_cancel₀ (g y) hnz
    · intro x _ hxy
      have h0 : evalP y.1 (poly x) = 0 := (hpoly_eval x y).mpr hxy.symm
      simpa [evalP] using congrArg (fun r => g x / evalP x.1 (poly x) * r) h0
    · simp
  -- finrank V = Nat.choose (2 + 7) 7 = 36 = X.card = finrank (X → ℝ)
  have hcardX : X.card = 36 := by simpa using hgc.1
  let mons : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range 8).product (Finset.range 8)).filter (fun p => p.1 + p.2 ≤ 7) |>.image
      (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
  have hmons_card : mons.card ≤ 36 := by
    calc mons.card
        ≤ (((Finset.range 8).product (Finset.range 8)).filter fun p => p.1 + p.2 ≤ 7).card :=
          card_image_le
      _ = 36 := by decide
  have hV_span : V ≤ Submodule.span ℝ ((fun d : Fin 2 →₀ ℕ => MvPolynomial.monomial d (1 : ℝ)) '' (mons : Set (Fin 2 →₀ ℕ))) := by
    intro f hf
    have hdeg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 7 f).mp hf
    rw [MvPolynomial.as_sum f]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hsum : d 0 + d 1 ≤ 7 := by
      have h1 : d.sum (fun _ e => e) ≤ 7 := by
        have := Finset.le_sup (f := fun s => s.sum fun _ e => e) hd
        exact this.trans hdeg
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
    have hd_eq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
      ext i; fin_cases i <;> simp
    have hd_mem : d ∈ mons := by
      refine mem_image.mpr ⟨(d 0, d 1), mem_filter.mpr ⟨mem_product.mpr ⟨by simp; omega, by simp; omega⟩, hsum⟩, hd_eq⟩
    have hterm : MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d (1 : ℝ) := by
      ext e; by_cases he : e = d <;> simp [MvPolynomial.coeff_monomial, he]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd_mem, rfl⟩)
  have hfin_le : Module.finrank ℝ V ≤ 36 := by
    let genSet : Finset (MvPolynomial (Fin 2) ℝ) := mons.image fun d => MvPolynomial.monomial d (1 : ℝ)
    have hcoe : (genSet : Set (MvPolynomial (Fin 2) ℝ)) =
        (fun d : Fin 2 →₀ ℕ => MvPolynomial.monomial d (1 : ℝ)) '' (mons : Set (Fin 2 →₀ ℕ)) := by
      simp [genSet]
    haveI : Module.Finite ℝ (Submodule.span ℝ (genSet : Set (MvPolynomial (Fin 2) ℝ))) :=
      Module.Finite.span_of_finite ℝ genSet.finite_toSet
    have hV_span' : V ≤ Submodule.span ℝ (genSet : Set (MvPolynomial (Fin 2) ℝ)) := by
      rwa [hcoe]
    calc Module.finrank ℝ V
        ≤ Module.finrank ℝ (Submodule.span ℝ (genSet : Set (MvPolynomial (Fin 2) ℝ))) :=
          Submodule.finrank_mono hV_span'
      _ ≤ (genSet : Set (MvPolynomial (Fin 2) ℝ)).toFinset.card := finrank_span_le_card _
      _ = genSet.card := by simp
      _ ≤ mons.card := card_image_le
      _ ≤ 36 := hmons_card
  have hfin_eq : Module.finrank ℝ V = Module.finrank ℝ (X → ℝ) := by
    have hcod : Module.finrank ℝ (X → ℝ) = 36 := by
      rw [Module.finrank_pi, Fintype.card_coe, hcardX]
    have hge : Module.finrank ℝ (X → ℝ) ≤ Module.finrank ℝ V :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    omega
  have hinj : Function.Injective evLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj
  have mk_cov (x : X) : ∃ T : Finset (Finset (ℝ × ℝ)),
      T.card = 7 ∧
      (∀ l ∈ T, ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
        l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) ∧
      T.biUnion id = X.erase x.1 := by
    let lineOf (i : Fin 7) : Finset (ℝ × ℝ) :=
      X.filter fun p => (Lmap x i).1*p.1 + (Lmap x i).2.1*p.2 + (Lmap x i).2.2 = 0
    let T : Finset (Finset (ℝ × ℝ)) := univ.image lineOf
    refine ⟨T, ?_, ?_, ?_⟩
    · have hle : T.card ≤ 7 := by
        simpa using (card_image_le (s := univ) (f := lineOf))
      by_contra hne
      have hlt : T.card ≤ 6 := by omega
      -- Choose a representative equation for each distinct trace in T
      let rep (l : Finset (ℝ × ℝ)) : ℝ × ℝ × ℝ :=
        if h : ∃ i : Fin 7, lineOf i = l then Lmap x (Classical.choose h) else (1, 0, 0)
      let Q : MvPolynomial (Fin 2) ℝ := ∏ l ∈ T, lin (rep l)
      have hQ_deg : Q.totalDegree ≤ 6 := by
        calc Q.totalDegree
            ≤ ∑ l ∈ T, (lin (rep l)).totalDegree := MvPolynomial.totalDegree_finset_prod _ _
          _ ≤ ∑ _l ∈ T, 1 := sum_le_sum fun _ _ => hlin_deg _
          _ = T.card := by simp
          _ ≤ 6 := hlt
      have hQ_zero (y : X) (hy : y ≠ x) : evalP y.1 Q = 0 := by
        have hy_ex : ∃ i : Fin 7, (Lmap x i).1*y.1.1 + (Lmap x i).2.1*y.1.2 + (Lmap x i).2.2 = 0 :=
          ((hLspec x).2 y.1 y.2).mpr (fun e => hy (Subtype.ext e))
        obtain ⟨i, hi⟩ := hy_ex
        have hmem : lineOf i ∈ T := mem_image.mpr ⟨i, mem_univ _, rfl⟩
        have hhex : ∃ j : Fin 7, lineOf j = lineOf i := ⟨i, rfl⟩
        have hspec := Classical.choose_spec hhex
        have hy_in : y.1 ∈ lineOf (Classical.choose hhex) := by
          rw [hspec]; exact mem_filter.mpr ⟨y.2, hi⟩
        have hrep_hit : evalP y.1 (lin (rep (lineOf i))) = 0 := by
          rw [hlin_eval]; dsimp only [rep]; rw [dif_pos hhex]
          exact (mem_filter.mp hy_in).2
        simp only [Q, evalP, map_prod]
        exact Finset.prod_eq_zero hmem (by simpa [evalP] using hrep_hit)
      have hQ_nz : evalP x.1 Q ≠ 0 := by
        simp only [Q, evalP, map_prod, Finset.prod_ne_zero_iff]
        intro l hl
        obtain ⟨i, _, rfl⟩ := mem_image.mp hl
        have hhex : ∃ j : Fin 7, lineOf j = lineOf i := ⟨i, rfl⟩
        rw [show MvPolynomial.eval ![x.1.1, x.1.2] (lin (rep (lineOf i))) = evalP x.1 (lin (rep (lineOf i))) from rfl, hlin_eval]
        dsimp only [rep]; rw [dif_pos hhex]
        intro h0
        exact ((hLspec x).2 x.1 x.2).mp ⟨Classical.choose hhex, h0⟩ rfl
      -- Now (X₀ - x₀) * Q has totalDegree ≤ 7 and vanishes on ALL of X!
      let R : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 0 - MvPolynomial.C x.1.1) * Q
      have hR_deg : R.totalDegree ≤ 7 := by
        have hd1 : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C x.1.1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp [MvPolynomial.totalDegree_C]))
          simp [MvPolynomial.totalDegree_X]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hR_zero : evLin ⟨R, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 7 R).mpr hR_deg⟩ = 0 := by
        funext y
        simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, R, evalP, map_mul, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero]
        by_cases hy : y = x
        · subst hy; simp
        · rw [show MvPolynomial.eval ![y.1.1, y.1.2] Q = evalP y.1 Q from rfl, hQ_zero y hy, mul_zero]
      have hR_eq0 : R = 0 := congrArg Subtype.val (hinj (hR_zero.trans evLin.map_zero.symm))
      have hfac_ne : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C x.1.1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval ![x.1.1 + 1, 0]) h0
        simp at this
      have hQ_eq0 : Q = 0 := (mul_eq_zero.mp hR_eq0).resolve_left hfac_ne
      exact hQ_nz (by simp [evalP, hQ_eq0])
    · intro l hl
      obtain ⟨i, _, rfl⟩ := mem_image.mp hl
      exact ⟨Lmap x i, (hLspec x).1 i, rfl⟩
    · ext p
      simp only [T, mem_biUnion, mem_image, mem_univ, true_and, id_eq, mem_erase]
      constructor
      · rintro ⟨l, ⟨i, rfl⟩, hp⟩
        obtain ⟨hpX, hhit⟩ := mem_filter.mp hp
        exact ⟨((hLspec x).2 p hpX).mp ⟨i, hhit⟩, hpX⟩
      · rintro ⟨hne, hpX⟩
        obtain ⟨i, hi⟩ := ((hLspec x).2 p hpX).mpr hne
        exact ⟨lineOf i, ⟨i, rfl⟩, mem_filter.mpr ⟨hpX, hi⟩⟩
  refine ⟨fun p => if hp : p ∈ X then Classical.choose (mk_cov ⟨p, hp⟩) else ∅, fun p hp => ?_⟩
  dsimp only
  rw [dif_pos hp]
  exact Classical.choose_spec (mk_cov ⟨p, hp⟩)

private lemma three_from_flat (X : Finset (ℝ × ℝ))
    {line : Finset (ℝ × ℝ) → Prop}
    (cap : ∀ l, line l → l.card ≤ 7)
    (flat : ∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 →
      c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (W : Finset (Finset (ℝ × ℝ))) (ln : ∀ l ∈ W, line l) (size : W.card = 3) :
    (W.biUnion id).card ≤ 20 := by
  obtain ⟨a, b, c, _, _, _, rfl⟩ := card_eq_three.mp size
  have la := ln a (by simp)
  have lb := ln b (by simp)
  have lc := ln c (by simp)
  have ca := cap a la
  have cb := cap b lb
  have cc := cap c lc
  simp only [biUnion_insert, singleton_biUnion, id_eq]
  by_contra! big
  have ab := card_union_add_card_inter a (b ∪ c)
  have bc := card_union_add_card_inter b c
  have da : Disjoint a (b ∪ c) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have db : Disjoint b c := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact flat a b c la lb lc (by omega) (by omega) (by omega)
    (da.mono_right subset_union_left) (da.mono_right subset_union_right) db

def H1 : Prop :=
  ∀ X Z : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  Z ⊆ X →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card = 11 →
  ∀ q ∈ R, q ≠ l → (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) →
  (q \ (R.erase q).biUnion id).card = 5 →
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id →
  (∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l) → False

def H2 : Prop :=
  ∀ X Z : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  let pin := fun (S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ))) (R : Finset (Finset (ℝ × ℝ))) (l q : Finset (ℝ × ℝ)) =>
    l ∈ R ∧ l.card = 7 ∧ (X.filter fun x => l ∈ S x).card = 11 ∧ q ∈ R ∧ q ≠ l ∧
    (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) ∧
    (q \ (R.erase q).biUnion id).card = 5 ∧
    (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id ∧
    ∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  ∀ D E : Finset (Finset (ℝ × ℝ)),
  (∀ l ∈ D, line l) → D.card = 5 → (D.biUnion id).card = 30 →
  (∀ l ∈ E, line l) → E.card = 5 → (E.biUnion id).card = 30 →
  Z = D.biUnion id ∩ E.biUnion id → Z.card = 24 →
  Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
  ∀ a ∈ D, ∀ c ∈ D, a ≠ c → ∀ b ∈ E, ∀ z ∈ Z, z ∈ a → z ∈ c → z ∈ b →
  (∀ y ∈ Z.erase z, b ∉ S y ∧ ((S y).filter fun t => z ∈ t).card = 1) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  (∃ l q, pin S D l q) ∨ (∃ l q, pin S E l q)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hnoPin hpeak
  intro X gc hit line cov _u _hu cap flat four G size full _gc2 D hd E he ne sep apart Z big a ha b hb c hc ca z za zc zb unique _priv _narrow _peak
  choose! S cs using exists_cov_of_isGC7 gc
  obtain ⟨ld, sd, nd⟩ := (full D).mp hd
  obtain ⟨le, se, ne'⟩ := (full E).mp he
  have sub : Z ⊆ X := inter_subset_left.trans (biUnion_subset.mpr fun _ hl => by
    obtain ⟨u, _, rfl⟩ := ld _ hl; exact filter_subset _ _)
  have pair : ({D, E} : Finset (Finset (Finset (ℝ × ℝ)))) = G :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff, hd, he]) (by simp [size, ne])
  have common (W : Finset (Finset (ℝ × ℝ))) (lines : ∀ l ∈ W, line l) (sz : W.card = 5) (cover : (W.biUnion id).card = 30) :
      Z ⊆ W.biUnion id := by
    have mem := (full W).mpr ⟨lines, sz, cover⟩
    rw [← pair, mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
  have zz : z ∈ Z := mem_inter.mpr ⟨mem_biUnion.mpr ⟨a, ha, za⟩, mem_biUnion.mpr ⟨b, hb, zb⟩⟩
  have h3 := @three_from_flat X line cap flat
  have cond (y) (hy : y ∈ Z.erase z) := unique y hy (S y) (cs y (sub (mem_of_mem_erase hy)))
  rcases hpeak X Z gc cap h3 four S cs D E ld sd nd le se ne' rfl big sep apart a ha c hc ca.symm b hb z zz za zc zb cond common with
    ⟨l, q, pin⟩ | ⟨l, q, pin⟩
  · exact hnoPin X Z gc cap h3 four sub S cs common D ld sd nd l pin.1 pin.2.1 pin.2.2.1 q pin.2.2.2.1 pin.2.2.2.2.1
      pin.2.2.2.2.2.1 pin.2.2.2.2.2.2.1 pin.2.2.2.2.2.2.2.1 pin.2.2.2.2.2.2.2.2
  · exact hnoPin X Z gc cap h3 four sub S cs common E le se ne' l pin.1 pin.2.1 pin.2.2.1 q pin.2.2.2.1 pin.2.2.2.2.1
      pin.2.2.2.2.2.1 pin.2.2.2.2.2.2.1 pin.2.2.2.2.2.2.2.1 pin.2.2.2.2.2.2.2.2

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
