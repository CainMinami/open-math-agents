import OMAStatements.S_mo_127256_c2
open OMA.S_mo_127256_c2 Filter Topology
namespace Correction
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Submodule ℤ V} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (l : V →ₗ[ℝ] ℝ)
  {c : V}

lemma star (fin : ∀ a : holes X B, (nearest X B a.val).Finite)
    (lf : LocallyFinite (cell X B)) (cover : ∀ x, ∃ a, x ∈ cell X B a)
    (c v : V) : ∃ a, c ∈ cell X B a ∧ ∃ r : ℝ, 0 < r ∧ c + r • v ∈ cell X B a := by
  let J := {a : holes X B // c ∉ cell X B a}
  let bad := ⋃ j : J, cell X B j.val
  have closed : IsClosed bad :=
    (lf.comp_injective (g := fun j : J => j.val) Subtype.val_injective).isClosed_iUnion
      (fun j => (fin j.val).isClosed_convexHull ℝ)
  have good : c ∈ badᶜ := by
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact j.property hj
  have ht : Tendsto (fun r : ℝ => c + r • v) (𝓝[>] 0) (𝓝 c) := by
    have hc : Continuous (fun r : ℝ => c + r • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (closed.isOpen_compl.eventually_mem good))).exists
  obtain ⟨a,ha⟩ := cover (c + r • v)
  refine ⟨a, ?_, r, hr, ha⟩
  exact of_not_not fun hn => h (Set.mem_iUnion.mpr ⟨⟨a,hn⟩,ha⟩)

lemma incident (sym : ∀ x y, B x y = B y x) (pos : ∀ x, x ≠ 0 → 0 < B x x)
    (hc : c ∈ X) {a : holes X B} (ha : c ∈ cell X B a) :
    c ∈ nearest X B a.val := by
  refine ⟨hc, fun y hy => ?_⟩
  by_contra! h
  let f := B (a.val - c)
  have sub : nearest X B a.val ⊆ {z | f c < f z} := by
    intro z hz
    have lt := (hz.2 y hy).trans_lt h
    have nz : z - c ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ lt)
    have hp := pos _ nz
    change f c < f z
    simp only [f, map_sub, LinearMap.sub_apply] at lt hp ⊢
    rw [sym z a.val, sym c a.val] at lt
    rw [sym z c] at hp
    linarith
  exact lt_irrefl (f c) (convexHull_min sub (convex_halfSpace_gt f.isLinear (f c)) ha)

lemma gap (sym : ∀ x y, B x y = B y x) (a c y : V) :
    A B l y - A B l c - slope B l a (y - c) =
      (B (y - a) (y - a) - B (c - a) (c - a)) / 2 := by
  simp only [A, OMA.S_mo_127256_c2.slope, map_sub, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [sym y a, sym c a]
  ring

lemma support (sym : ∀ x y, B x y = B y x) {a : V} (ha : c ∈ nearest X B a)
    {p : V × ℝ} (hp : p ∈ Q X B l) : slope B l a (p.1 - c) ≤ p.2 - A B l c := by
  let f : V × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ V ℝ - (slope B l a).comp (LinearMap.fst ℝ V ℝ)
  have sub : (fun x => (x, A B l x)) '' (X : Set V) ⊆
      {z | f (c, A B l c) ≤ f z} := by
    rintro _ ⟨y, hy, rfl⟩
    change A B l c - slope B l a c ≤ A B l y - slope B l a y
    have g := gap l sym a c y
    rw [map_sub] at g
    linarith [ha.2 y hy]
  have h := convexHull_min sub (convex_halfSpace_ge f.isLinear _) hp
  change A B l c - slope B l a c ≤ p.2 - slope B l a p.1 at h
  rw [map_sub]
  linarith

lemma lower (sym : ∀ x y, B x y = B y x) {a : V} (ha : c ∈ nearest X B a)
    {p : V × ℝ} (hp : p ∈ cone X B l c) : slope B l a p.1 ≤ p.2 := by
  let K : ConvexCone ℝ (V × ℝ) := {
    carrier := {z | slope B l a z.1 ≤ z.2}
    smul_mem' := by
      intro r hr z hz
      change slope B l a (r • z.1) ≤ r • z.2
      rw [map_smul]
      exact smul_le_smul_of_nonneg_left hz hr.le
    add_mem' := by
      intro z hz w hw
      change slope B l a (z.1 + w.1) ≤ z.2 + w.2
      rw [map_add]
      exact add_le_add hz hw }
  have h : cone X B l c ≤ K := by
    apply ConvexCone.hull_min
    rintro _ ⟨q,hq,rfl⟩
    exact support l sym ha hq
  exact h hp

lemma generator {y : V} (hy : y ∈ X) :
    (y - c, A B l y - A B l c) ∈ cone X B l c := by
  apply ConvexCone.subset_hull
  exact ⟨(y, A B l y), subset_convexHull ℝ _ ⟨y, hy, rfl⟩, rfl⟩

lemma tight (sym : ∀ x y, B x y = B y x) {a y : V} (ha : c ∈ nearest X B a)
    (hy : y ∈ nearest X B a) : A B l y - A B l c = slope B l a (y - c) := by
  exact sub_eq_zero.mp ((gap l sym a c y).trans (by
    rw [le_antisymm (hy.2 c ha.1) (ha.2 y hy.1), sub_self, zero_div]))

lemma boundary (sym : ∀ x y, B x y = B y x) {a : holes X B}
    (ha : c ∈ nearest X B a.val) {v : V} {r : ℝ} (hr : 0 < r)
    (hv : c + r • v ∈ cell X B a) :
    (v, slope B l a.val v) ∈ cone X B l c := by
  let s := slope B l a.val
  let T := {y | (y - c, s (y - c)) ∈ cone X B l c}
  have sub : nearest X B a.val ⊆ T := by
    intro y hy
    have h := generator (B := B) (c := c) l hy.1
    rw [tight l sym ha hy] at h
    exact h
  have cv : Convex ℝ T := by
    intro y hy z hz u w hu hw huw
    have h := (cone X B l c).convex (x := (y - c, s (y - c))) hy
      (y := (z - c, s (z - c))) hz hu hw huw
    change (u • y + w • z - c, s (u • y + w • z - c)) ∈ cone X B l c
    rw [show u • y + w • z - c = u • (y - c) + w • (z - c) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, huw, one_smul],
      map_add, map_smul, map_smul]
    exact h
  have h := convexHull_min sub cv hv
  change (c + r • v - c, s (c + r • v - c)) ∈ cone X B l c at h
  rw [add_sub_cancel_left, map_smul] at h
  change r • (v, s v) ∈ cone X B l c at h
  simpa only [inv_smul_smul₀ hr.ne'] using
    (cone X B l c).smul_mem (inv_pos.mpr hr) h

lemma raiseHeight (pos : ∀ x, x ≠ 0 → 0 < B x x)
    (nonzero : ∃ v ∈ X, v ≠ (0 : V)) (hc : c ∈ X)
    {x : V} {h t : ℝ} (hx : (x,h) ∈ cone X B l c) (ht : h ≤ t) :
    (x,t) ∈ cone X B l c := by
  rcases ht.eq_or_lt with rfl | lt
  · exact hx
  obtain ⟨v,hv,nv⟩ := nonzero
  have up : ((0 : V), B v v) ∈ cone X B l c := by
    have e : (c + v - c, A B l (c + v) - A B l c) +
        (c - v - c, A B l (c - v) - A B l c) = (0, B v v) := by
      ext
      · simp
      · simp only [Prod.snd_add, A, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
        ring
    rw [← e]
    exact (cone X B l c).add_mem (generator l (X.add_mem hc hv))
      (generator l (X.sub_mem hc hv))
  have step := (cone X B l c).smul_mem (div_pos (sub_pos.mpr lt) (pos v nv)) up
  have hsum := (cone X B l c).add_mem hx step
  simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, div_mul_cancel₀ _ (pos v nv).ne',
    Prod.mk_add_mk, add_zero, add_sub_cancel] using hsum

end Correction

open Correction

theorem OMA.solution : type_of% @OMA.S_mo_127256_c2.main := by
  intro V _ _ _ X _ _ nz B sym pos l fin lf cover c hc
  let I := {a : holes X B // c ∈ cell X B a}
  have inc (a : I) := incident sym pos hc a.property
  have bd (v : V) : ∃ a : I, (v, slope B l a.val.val v) ∈ cone X B l c := by
    obtain ⟨a,ha,r,hr,hv⟩ := star fin lf cover c v
    exact ⟨⟨a,ha⟩, boundary l sym (incident sym pos hc ha) hr hv⟩
  have cut (x : V) (t : ℝ) : (x - c, t - A B l c) ∈ cone X B l c ↔
      ∀ a : I, slope B l a.val.val (x - c) ≤ t - A B l c := by
    constructor
    · exact fun h a => lower l sym (inc a) h
    · intro h
      obtain ⟨a,ha⟩ := bd (x - c)
      exact raiseHeight l pos nz hc ha (h a)
  refine ⟨cut, ?_, ?_⟩
  · intro a n
    constructor
    · rintro ⟨h1,_,hz⟩
      have eq : n.1 + slope B l a.val.val = 0 := by
        apply a.val.property
        have const (y : V) (hy : y ∈ nearest X B a.val.val) :
            (n.1 + slope B l a.val.val) y = (n.1 + slope B l a.val.val) c := by
          have h := hz y hy
          rw [h1, one_mul, tight l sym (inc a) hy, map_sub, map_sub] at h
          simp only [LinearMap.add_apply]
          linarith
        exact fun x hx y hy => (const x hx).trans (const y hy).symm
      exact Prod.ext (eq_neg_of_add_eq_zero_left eq) h1
    · rintro rfl
      refine ⟨rfl, ?_, ?_⟩
      · intro p hp
        simp only [LinearMap.neg_apply, one_mul]
        linarith [support l sym (inc a) hp]
      · intro y hy
        simp only [LinearMap.neg_apply, one_mul, tight l sym (inc a) hy, neg_add_cancel]
  · intro x
    obtain ⟨a,ha⟩ := bd (x - c)
    refine ⟨slope B l a.val.val (x - c), ⟨⟨a,rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨b,rfl⟩
      exact lower l sym (inc b) ha
    · intro t
      constructor
      · intro h
        linarith [(cut x t).mp h a]
      · intro h
        exact raiseHeight l pos nz hc ha (by linarith)
