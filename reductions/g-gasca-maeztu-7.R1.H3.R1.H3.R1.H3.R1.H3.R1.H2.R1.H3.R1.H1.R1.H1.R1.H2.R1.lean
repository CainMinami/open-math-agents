import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Split heavy seven by special-row count

For every core point x ∈ Z, the Gasca-Maeztu property gives a seven-line
cover S x of X \ {x}. Counting core points whose cover contains six lines
covering thirty-three points (always a multiple of three, and in fact at most
twelve) splits the remaining heavy-seven configuration into three subcases:
- H1: r = 3 (one special group, g = 1).
- H2: r = 6 (two special groups, g = 2).
- H3: r ≠ 3 ∧ r ≠ 6 (zero, three, or four special groups, g ∈ {0, 3, 4}).

Cover-extraction lemmas adapted from public g-gasca-maeztu-7 proofs
(Apache-2.0), incl. @drdedge; original statement by @thatoneguy006.
-/

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

private lemma cover_eq {X : Finset (ℝ × ℝ)} {x : ℝ × ℝ} {L : Fin 7 → ℝ × ℝ × ℝ}
    (cover : ∀ p ∈ X, (∃ i, (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) ↔ p ≠ x) :
    (univ.biUnion fun i => X.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) =
      X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩

private lemma form_through (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) :
    MvPolynomial.aeval ![p.1, p.2]
      (MvPolynomial.C u.1 * MvPolynomial.X (0 : Fin 2) +
       MvPolynomial.C u.2.1 * MvPolynomial.X 1 + MvPolynomial.C u.2.2) = 0 ↔
      u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 := by
  simp

private lemma form_degree (u : ℝ × ℝ × ℝ) :
    (MvPolynomial.C u.1 * MvPolynomial.X (0 : Fin 2) +
     MvPolynomial.C u.2.1 * MvPolynomial.X 1 + MvPolynomial.C u.2.2).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  refine max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · simp

private lemma dim_space (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) = (d + 2) * (d + 1) / 2 := by
  let exps : Set (Fin 2 →₀ ℕ) := {m | m.sum (fun _ e => e) ≤ d}
  have exps_iff : ∀ m : Fin 2 →₀ ℕ, m ∈ exps ↔ m 0 + m 1 ≤ d := fun m => by
    simp only [exps, Set.mem_ofPred_eq]
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  let E : ↥exps ≃ (Σ i : Fin (d + 1), Fin (i.val + 1)) :=
    { toFun := fun m =>
        ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _).mp m.2)⟩,
         ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun ij =>
        ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
          rw [exps_iff]
          change ij.2.val + (ij.1.val - ij.2.val) ≤ d
          have := ij.2.isLt
          have := ij.1.isLt
          omega⟩
      left_inv := fun m => by
        ext i
        fin_cases i <;> simp
      right_inv := fun ij => by
        rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        have e : j + (i - j) = i := by simp only at hj; omega
        simp [e]
        exact (Fin.heq_ext_iff (by simp [e])).mpr rfl }
  let : Fintype ↥exps := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (MvPolynomial.restrictSupport ℝ exps) = _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℝ exps),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d + 2) * (d + 1) = (d + 1) * d + 2 * (d + 1) by ring]
  omega

private lemma vanishing_zero {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A)
    (f : MvPolynomial (Fin 2) ℝ) (hd : f.totalDegree ≤ n)
    (hv : ∀ p ∈ A, MvPolynomial.aeval ![p.1, p.2] f = 0) : f = 0 := by
  let samples : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n →ₗ[ℝ] (↥A → ℝ) :=
    { toFun := fun q p => MvPolynomial.aeval ![p.val.1, p.val.2] q.val
      map_add' := fun a b => by
        ext p
        change MvPolynomial.aeval ![p.val.1, p.val.2] (a.val + b.val) = _
        exact map_add _ _ _
      map_smul' := fun c a => by
        ext p
        change MvPolynomial.aeval ![p.val.1, p.val.2] (c • a.val) =
          c • MvPolynomial.aeval ![p.val.1, p.val.2] a.val
        exact map_smul _ _ _ }
  have sep : ∀ x : ↥A, ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n,
      ∀ y : ↥A, samples q y = if y = x then 1 else 0 := by
    intro x
    obtain ⟨L, _, cov⟩ := h.2 x.val x.property
    let F : MvPolynomial (Fin 2) ℝ :=
      ∏ i : Fin n, (MvPolynomial.C (L i).1 * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (L i).2.1 * MvPolynomial.X 1 + MvPolynomial.C (L i).2.2)
    have degree : F.totalDegree ≤ n := by
      refine (MvPolynomial.totalDegree_finsetProd univ _).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
    have hx : MvPolynomial.aeval ![x.val.1, x.val.2] F ≠ 0 := by
      unfold F
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro i _
      exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
    refine ⟨⟨(MvPolynomial.aeval ![x.val.1, x.val.2] F)⁻¹ • F,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        ((MvPolynomial.totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
    intro y
    change MvPolynomial.aeval ![y.val.1, y.val.2]
      ((MvPolynomial.aeval ![x.val.1, x.val.2] F)⁻¹ • F) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with e
    · subst y
      exact inv_mul_cancel₀ hx
    · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
      have z : MvPolynomial.aeval ![y.val.1, y.val.2] F = 0 := by
        unfold F
        rw [map_prod]
        exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
      rw [z, mul_zero]
  have onto : Function.Surjective samples := by
    choose q hq using sep
    intro g
    refine ⟨∑ x : ↥A, g x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have inj : Function.Injective samples := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr onto
    rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
  let g : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n :=
    ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply inj
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z

private lemma small_vanishing (d : ℕ) (A : Finset (ℝ × ℝ))
    (h : A.card < (d + 2) * (d + 1) / 2) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ d ∧
      ∀ p ∈ A, MvPolynomial.aeval ![p.1, p.2] f = 0 := by
  let samples : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d →ₗ[ℝ] (↥A → ℝ) :=
    { toFun := fun q p => MvPolynomial.aeval ![p.val.1, p.val.2] q.val
      map_add' := fun a b => by
        ext p
        change MvPolynomial.aeval ![p.val.1, p.val.2] (a.val + b.val) = _
        exact map_add _ _ _
      map_smul' := fun c a => by
        ext p
        change MvPolynomial.aeval ![p.val.1, p.val.2] (c • a.val) =
          c • MvPolynomial.aeval ![p.val.1, p.val.2] a.val
        exact map_smul _ _ _ }
  by_contra hh
  have hinj : Function.Injective samples := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e),
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p, hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m

private lemma off_curve {n d : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A)
    (hd : d ≤ n) {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (n - d + 2) * (n - d + 1) / 2 ≤
      (A.filter fun p => MvPolynomial.aeval ![p.1, p.2] f ≠ 0).card := by
  by_contra! small
  obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z : MvPolynomial.aeval ![p.1, p.2] f = 0
  · rw [z, zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp, z⟩), mul_zero]

private lemma curve_capacity {n d : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A)
    (hd : d ≤ n) {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (A.filter fun p => MvPolynomial.aeval ![p.1, p.2] f = 0).card +
      (n - d + 2) * (n - d + 1) / 2 ≤ (n + 2) * (n + 1) / 2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A)
    (fun p => MvPolynomial.aeval ![p.1, p.2] f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _

private lemma form_ne_zero {u : ℝ × ℝ × ℝ} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) :
    (MvPolynomial.C u.1 * MvPolynomial.X (0 : Fin 2) +
     MvPolynomial.C u.2.1 * MvPolynomial.X 1 + MvPolynomial.C u.2.2) ≠ 0 := by
  intro z
  have hv (p : ℝ × ℝ) : u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 :=
    (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0, 0)
  have a := hv (1, 0)
  have b := hv (0, 1)
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith

private lemma union_capacity {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A)
    {ι : Type} (s : Finset ι) (L : ι → ℝ × ℝ × ℝ)
    (good : ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e : s.card ≤ n) :
    (s.biUnion fun i => A.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0).card +
      (n - s.card + 2) * (n - s.card + 1) / 2 ≤ (n + 2) * (n + 1) / 2 := by
  let f : MvPolynomial (Fin 2) ℝ :=
    ∏ i ∈ s, (MvPolynomial.C (L i).1 * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (L i).2.1 * MvPolynomial.X 1 + MvPolynomial.C (L i).2.2)
  have nn : f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree : f.totalDegree ≤ s.card := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)

private lemma exclusive_nodes {A : Finset (ℝ × ℝ)} (h : IsGC 7 A)
    {x : ℝ × ℝ} (hx : x ∈ A) {L : Fin 7 → ℝ × ℝ × ℝ}
    (good : ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov : ∀ y ∈ A, (∃ i, (L i).1 * y.1 + (L i).2.1 * y.2 + (L i).2.2 = 0) ↔ y ≠ x)
    (i : Fin 7) :
    2 ≤ ((A.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) \
      ((univ.erase i).biUnion fun j =>
        A.filter fun p => (L j).1 * p.1 + (L j).2.1 * p.2 + (L j).2.2 = 0)).card := by
  let B := (univ.erase i).biUnion fun j =>
    A.filter fun p => (L j).1 * p.1 + (L j).2.1 * p.2 + (L j).2.2 = 0
  have en : (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b : B.card ≤ 33 := by unfold B; omega
  have ss : B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q : (A.erase x) \ B ⊆
      (A.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j, z⟩ := (cov y ha).mpr ne
    have ji : j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha, z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha, z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega

private lemma cover_exists {X : Finset (ℝ × ℝ)} (h : IsGC 7 X) {x : ℝ × ℝ} (hx : x ∈ X) :
    ∃ S : Finset (Finset (ℝ × ℝ)), S.card = 7 ∧
      (∀ l ∈ S, ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
        l = X.filter fun p => u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0) ∧
      S.biUnion id = X.erase x := by
  obtain ⟨L, good, cov⟩ := h.2 x hx
  have inj : Function.Injective (fun i =>
      X.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) := by
    intro i j eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub : (X.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) ⊆
        ((univ.erase i).biUnion fun k =>
          X.filter fun p => (L k).1 * p.1 + (L k).2.1 * p.2 + (L k).2.2 = 0) :=
      fun a ha => by
        let hmem : a ∈ X.filter (fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0) := ha
        exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff, mem_univ j⟩, (congrArg (a ∈ ·) eq).mp hmem⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨univ.image fun i => X.filter fun p => (L i).1 * p.1 + (L i).2.1 * p.2 + (L i).2.2 = 0,
    by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    exact ⟨L i, good i, rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov

def H1 : Prop :=
 let P:=Finset (ℝ×ℝ)
 let U:=fun A:Finset P=>A.biUnion id
 ∀X:P,IsGC 7 X→
 let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,L l→l.card≤7)→(∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
 let M:=fun R:Finset P=>X \ U R
 ∀G:Finset (Finset P),G.card=3→(∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→(∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→(∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→(∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
 let C:=G.biUnion id
 let Z:=X \ G.biUnion M
 Z.card=18→(∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→(∀R∈G,∀Q∈G,R≠Q→(∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
 (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
 ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→(∑R∈G,∑l∈R,l.card)≤93→(∀R∈G,(∑l∈R,l.card)≤32)→
 let c:=fun x (S:Finset P)=>
 S.card=7∧(∀l∈S,L l)∧U S=X.erase x
 (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
 6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→(∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
 let T:=X.powerset.filter L
 let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
 (∀B,C⊆B→B⊆T.filter (fun l=>5≤l.card)→
 let v:=fun x=>(B.filter fun l=>x∈l).card
 (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→(∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈C then
 (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
 else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
 let E:=T.filter fun l=>l.card=7
 let e:=(E\C).card
 let d:=fun p=>(E.filter fun l=>p∈l).card
 (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→(∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→(∀R∈G,(R∩E).card=3→
   ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→(∀R∈G,let k:=(E \ R).card
   let p:=∑x∈M R,d x*(d x - 1)
   8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
 e≤3→E.card≤7→(∃l∈E,(if l∈C then 2 else 9+(2-e))≤(Z.filter fun x=>∃S,c x S∧l∈S).card)→(e=3→E.card≤6∧
   (E.card=6→∀R∈G,(R∩E).card=1))→∀S:ℝ×ℝ→Finset P,(∀x∈Z,c x (S x))→let r:=(Z.filter fun x=>∃W⊆S x,W.card=6∧(U W).card=33).card;r=3→False

def H2 : Prop :=
 let P:=Finset (ℝ×ℝ)
 let U:=fun A:Finset P=>A.biUnion id
 ∀X:P,IsGC 7 X→
 let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,L l→l.card≤7)→(∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
 let M:=fun R:Finset P=>X \ U R
 ∀G:Finset (Finset P),G.card=3→(∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→(∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→(∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→(∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
 let C:=G.biUnion id
 let Z:=X \ G.biUnion M
 Z.card=18→(∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→(∀R∈G,∀Q∈G,R≠Q→(∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
 (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
 ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→(∑R∈G,∑l∈R,l.card)≤93→(∀R∈G,(∑l∈R,l.card)≤32)→
 let c:=fun x (S:Finset P)=>
 S.card=7∧(∀l∈S,L l)∧U S=X.erase x
 (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
 6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→(∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
 let T:=X.powerset.filter L
 let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
 (∀B,C⊆B→B⊆T.filter (fun l=>5≤l.card)→
 let v:=fun x=>(B.filter fun l=>x∈l).card
 (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→(∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈C then
 (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
 else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
 let E:=T.filter fun l=>l.card=7
 let e:=(E\C).card
 let d:=fun p=>(E.filter fun l=>p∈l).card
 (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→(∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→(∀R∈G,(R∩E).card=3→
   ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→(∀R∈G,let k:=(E \ R).card
   let p:=∑x∈M R,d x*(d x - 1)
   8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
 e≤3→E.card≤7→(∃l∈E,(if l∈C then 2 else 9+(2-e))≤(Z.filter fun x=>∃S,c x S∧l∈S).card)→(e=3→E.card≤6∧
   (E.card=6→∀R∈G,(R∩E).card=1))→∀S:ℝ×ℝ→Finset P,(∀x∈Z,c x (S x))→let r:=(Z.filter fun x=>∃W⊆S x,W.card=6∧(U W).card=33).card;r=6→False

def H3 : Prop :=
 let P:=Finset (ℝ×ℝ)
 let U:=fun A:Finset P=>A.biUnion id
 ∀X:P,IsGC 7 X→
 let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,L l→l.card≤7)→(∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
 let M:=fun R:Finset P=>X \ U R
 ∀G:Finset (Finset P),G.card=3→(∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→(∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→(∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→(∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
 let C:=G.biUnion id
 let Z:=X \ G.biUnion M
 Z.card=18→(∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→(∀R∈G,∀Q∈G,R≠Q→(∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
 (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
 ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→(∑R∈G,∑l∈R,l.card)≤93→(∀R∈G,(∑l∈R,l.card)≤32)→
 let c:=fun x (S:Finset P)=>
 S.card=7∧(∀l∈S,L l)∧U S=X.erase x
 (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
 6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→(∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
 let T:=X.powerset.filter L
 let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
 (∀B,C⊆B→B⊆T.filter (fun l=>5≤l.card)→
 let v:=fun x=>(B.filter fun l=>x∈l).card
 (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→(∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈C then
 (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
 else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
 let E:=T.filter fun l=>l.card=7
 let e:=(E\C).card
 let d:=fun p=>(E.filter fun l=>p∈l).card
 (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→(∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→(∀R∈G,(R∩E).card=3→
   ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→(∀R∈G,let k:=(E \ R).card
   let p:=∑x∈M R,d x*(d x - 1)
   8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
 e≤3→E.card≤7→(∃l∈E,(if l∈C then 2 else 9+(2-e))≤(Z.filter fun x=>∃S,c x S∧l∈S).card)→(e=3→E.card≤6∧
   (E.card=6→∀R∈G,(R∩E).card=1))→∀S:ℝ×ℝ→Finset P,(∀x∈Z,c x (S x))→let r:=(Z.filter fun x=>∃W⊆S x,W.card=6∧(U W).card=33).card;r≠3∧r≠6→False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 X gc L cap low M G three fam disj priv short C Z zs core pair total per
    cover used one T n rich fees E e d split pay triple order ext size heavy profile
  have hex : ∀ x ∈ Z, ∃ S : Finset (Finset (ℝ × ℝ)), cover x S :=
    fun x hx => cover_exists gc (mem_sdiff.mp hx).1
  choose! S hS using hex
  by_cases c3 : (Z.filter fun x => ∃ W ⊆ S x, W.card = 6 ∧ (W.biUnion id).card = 33).card = 3
  · exact h1 X gc cap low G three fam disj priv short zs core pair total per
      used one rich fees split pay triple order ext size heavy profile S hS c3
  by_cases c6 : (Z.filter fun x => ∃ W ⊆ S x, W.card = 6 ∧ (W.biUnion id).card = 33).card = 6
  · exact h2 X gc cap low G three fam disj priv short zs core pair total per
      used one rich fees split pay triple order ext size heavy profile S hS c6
  · exact h3 X gc cap low G three fam disj priv short zs core pair total per
      used one rich fees split pay triple order ext size heavy profile S hS ⟨c3, c6⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
