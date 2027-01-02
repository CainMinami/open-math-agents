import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3

/-!
# Written on the Wall II, Conjecture 133, radius four and path order seven

The case is known from R1.H1.R2.H2.R1.H2, whose statement agrees with R3.H2.
We reuse the induced-eight dichotomy and conversion lemmas from that
Apache-2.0 proof, omitting unused sections on shorter paths. It in turn credits the following earlier proof.
https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.lean

Here we extract a strict bound on the real mean for any radius above
three and any induced path order below eight. This includes the boundary
where the density lemma applies with equality.
-/


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R1.H2.lean#L18-L345 (via LTS Wiki)
section OMA133_Partial133

namespace Graffiti133

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def FourCycleFree (G : SimpleGraph V) : Prop :=
  ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y

private lemma take_length {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    (p.take i).length = i := by
  induction p generalizing i with
  | nil =>
    have ei : i = 0 := by simpa using hi
    subst i
    rfl
  | cons h q ih =>
    cases i with
    | zero => rfl
    | succ i =>
        change (q.take i).length + 1 = i + 1
        rw [ih i (by simp only [Walk.length_cons] at hi; omega)]

private lemma drop_length {u v : V} (p : G.Walk u v) (i : ℕ) :
    (p.drop i).length = p.length - i := by
  induction p generalizing i with
  | nil => cases i <;> simp [Walk.drop]
  | cons h q ih =>
    cases i with
    | zero => simp [Walk.drop]
    | succ i =>
        change (q.drop i).length = (q.length + 1) - (i + 1)
        rw [ih i, Nat.add_sub_add_right]

private lemma prefix_level (hc : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have h₁ := G.dist_le (p.take i)
  rw [take_length p i hi] at h₁
  have h₂ := G.dist_le (p.drop i)
  rw [drop_length] at h₂
  have h₃ := hc.dist_triangle (u := u) (v := p.getVert i) (w := v)
  omega

/-- The vertices of a geodesic form an induced path, with no repetitions. -/
theorem geodesic_induced (hc : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) :
    ∃ f : Fin (p.length + 1) → V, Function.Injective f ∧
      ∀ i j : Fin (p.length + 1), i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  let f (i : Fin (p.length + 1)) := p.getVert i
  have levels (i : Fin (p.length + 1)) : G.dist u (f i) = i :=
    prefix_level hc p hp (by omega)
  refine ⟨f, ?_, ?_⟩
  · intro i j hh
    apply Fin.ext
    rw [← levels i, ← levels j, hh]
  · intro i j hij
    constructor
    · intro h
      have h₀ := hc.dist_triangle (u := u) (v := f i) (w := f j)
      rw [levels i, levels j, dist_eq_one_iff_adj.mpr h] at h₀
      change i.val < j.val at hij
      omega
    · intro h
      have hi : i.val < p.length := by omega
      have h₀ := p.adj_getVert_succ hi
      change G.Adj (p.getVert i) (p.getVert j)
      rw [← h]
      exact h₀

/-- Absence of four-cycles, expressed as uniqueness of common neighbours. -/
theorem extend_geodesic (hc : G.Connected) (hc4 : FourCycleFree G)
    {u v w : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hlen : 0 < p.length) (hw : G.Adj v w)
    (hwpen : w ≠ p.getVert (p.length - 1))
    (hwtri : ¬ G.Adj (p.getVert (p.length - 1)) w) :
    ∃ f : Fin (p.length + 2) → V, Function.Injective f ∧
      ∀ i j : Fin (p.length + 2), i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  let d := p.length
  have dpos : 0 < d := hlen
  have hdp : d = G.dist u v := hp
  have last : p.getVert d = v := p.getVert_length
  have lvl (i : ℕ) (hi : i ≤ d) : G.dist u (p.getVert i) = i := prefix_level hc p hp hi
  have adj_old (i j : ℕ) (hi : i < j) (hj : j ≤ d) :
      G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j := by
    constructor
    · intro ha
      have h := hc.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
      rw [lvl i (by omega), lvl j hj, dist_eq_one_iff_adj.mpr ha] at h
      omega
    · rintro rfl
      exact p.adj_getVert_succ (by omega)
  have pred_adj : G.Adj (p.getVert (d - 1)) v := by
    have e : d - 1 + 1 = d := by omega
    exact Eq.mp (congrArg (fun x => G.Adj (p.getVert (d - 1)) x) last)
      ((adj_old (d - 1) d (by omega) (by omega)).mpr e)
  have avoid (i : ℕ) (hi : i < d) : ¬ G.Adj (p.getVert i) w := by
    intro hiw
    have hdist := hc.dist_triangle (u := u) (v := w) (w := v)
    have hdist' := hc.dist_triangle (u := u) (v := p.getVert i) (w := w)
    rw [dist_eq_one_iff_adj.mpr hw.symm, ← hdp] at hdist
    rw [lvl i (by omega), dist_eq_one_iff_adj.mpr hiw] at hdist'
    by_cases hi' : i = d - 1
    · exact hwtri (hi' ▸ hiw)
    have e : i + 1 = d - 1 := by omega
    have he : p.getVert i ≠ v := by
      intro hh
      have h := lvl i (by omega)
      rw [hh, ← hdp] at h
      omega
    apply hwpen
    exact hc4 _ _ _ _ he hiw hw ((adj_old i (d - 1) (by omega) (by omega)).mpr e) pred_adj.symm
  have separate (i : ℕ) (hi : i ≤ d) : p.getVert i ≠ w := by
    intro he
    by_cases h : i = d
    · subst i
      exact hw.ne (last.symm.trans he)
    · have hp' : G.Adj (p.getVert i) (p.getVert d) := by rw [he, last]; exact hw.symm
      have eq := (adj_old i d (by omega) (by omega)).mp hp'
      have e : i = d - 1 := by omega
      exact hwpen (he.symm.trans (congrArg p.getVert e))
  let f (i : Fin (d + 2)) : V :=
    if i.val ≤ d then p.getVert i else w
  have f_old (i : Fin (d + 2)) (hi : i.val ≤ d) : f i = p.getVert i :=
    if_pos hi
  have f_new (i : Fin (d + 2)) (hi : ¬ i.val ≤ d) : f i = w := if_neg hi
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val ≤ d <;> by_cases hj : j.val ≤ d
    · rw [f_old _ hi, f_old _ hj] at h
      rw [← lvl i hi, ← lvl j hj, h]
    · rw [f_old _ hi, f_new _ hj] at h
      exact (separate i hi h).elim
    · rw [f_new _ hi, f_old _ hj] at h
      exact (separate j hj h.symm).elim
    · omega
  · intro i j hij
    change i.val < j.val at hij
    by_cases hj : j.val ≤ d
    · have hi : i.val ≤ d := by omega
      rw [f_old _ hi, f_old _ hj]
      exact adj_old i j hij hj
    · have hi : i.val ≤ d := by omega
      rw [f_old _ hi, f_new _ hj]
      by_cases he : i.val = d
      · rw [he, last]
        exact iff_of_true hw (by omega)
      · exact iff_of_false (avoid i (by omega)) (by omega)

/-- Three distinct neighbours at the end of a positive-length geodesic
guarantee a one-vertex induced extension in a graph with no four-cycle. -/
theorem extend_geodesic_end_three (hc : G.Connected) (hc4 : FourCycleFree G)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hlen : 0 < p.length)
    (hthree : ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ f : Fin (p.length + 2) → V, Function.Injective f ∧
      ∀ i j : Fin (p.length + 2), i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  classical
  let z := p.getVert (p.length - 1)
  have zv : G.Adj z v := by
    have ht := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at ht
  have exists_pair : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ b := by
    obtain ⟨a, b, c, ha, hb, hcc, hab, hac, hbc⟩ := hthree
    by_cases e : a = z
    · subst a
      exact ⟨b,c,hb,hcc,Ne.symm hab,Ne.symm hac,hbc⟩
    by_cases e₂ : b = z
    · subst b
      exact ⟨a,c,ha,hcc,e,Ne.symm hbc,hac⟩
    exact ⟨a,b,ha,hb,e,e₂,hab⟩
  obtain ⟨a,b,ha,hb,haz,hbz,hab⟩ := exists_pair
  by_cases hza : G.Adj z a
  · apply extend_geodesic hc hc4 p hp hlen hb hbz
    exact fun hzb => hab (hc4 z v a b zv.ne hza ha hzb hb)
  · exact extend_geodesic hc hc4 p hp hlen ha haz hza


variable [Fintype V]

/-- The minimum, over all vertices, of the maximum distance to another vertex. -/
noncomputable def catalogueRadiusNat (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min.getD 0

private lemma radius_le_ecc (G : SimpleGraph V) (u : V) :
    catalogueRadiusNat G ≤ Finset.univ.sup (G.dist u) := by
  classical
  unfold catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist u) ∈
      Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  cases hmin : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d => simpa [hmin, Option.getD] using hl

/-- The order is at least catalogueRadiusNat plus two for connected four-cycle-free
graphs that are not complete. This gives the real-average ≤ 2 band except
for the complete graphs (whose local independence is at most one). -/
theorem path_at_least_radius_add_two (G : SimpleGraph V) (hc : G.Connected)
    (hc4 : FourCycleFree G) (hnotcomplete : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    ∃ k, catalogueRadiusNat G + 2 ≤ k ∧ ∃ f : Fin k → V, Function.Injective f ∧
      ∀ i j : Fin k, i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  classical
  let r := catalogueRadiusNat G
  by_cases hfar : ∃ x y, r < G.dist x y
  · obtain ⟨x, y, hd⟩ := hfar
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    exact ⟨p.length + 1, by omega, geodesic_induced hc p hp⟩
  push Not at hfar
  have hr : 2 ≤ r := by
    obtain ⟨x,y,hne,hnadj⟩ := hnotcomplete
    have hd := hc.one_lt_dist_of_ne_of_not_adj hne hnadj
    exact hd.trans_le (hfar x y)
  have exact_ecc (x : V) : ∃ y, G.dist x y = r := by
    obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ (G.dist x)
      ⟨x, Finset.mem_univ _⟩
    have he : Finset.univ.sup (G.dist x) ≤ G.dist x y := Finset.sup_le_iff.mpr hy
    exact ⟨y, le_antisymm (hfar x y) ((radius_le_ecc G x).trans he)⟩
  by_cases hd3 : ∃ v a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨v,a,b,c,ha,hb,hc',hab,hac,hbc⟩ := hd3
    obtain ⟨u, hu⟩ := exact_ecc v
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    have hplen : p.length = r := by rw [hp, SimpleGraph.dist_comm, hu]
    exact ⟨p.length + 2, by omega, extend_geodesic_end_three hc hc4 p hp
      (by omega) ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩⟩
  letI : Nonempty V := hc.nonempty
  let u : V := Classical.choice ‹Nonempty V›
  obtain ⟨v, hv⟩ := exact_ecc u
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have hplen : p.length = r := hp.trans hv
  let z := p.getVert (p.length - 1)
  have zv : G.Adj z v := by
    have ht := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at ht
  have other_neighbor : ∃ w, G.Adj v w ∧ w ≠ z := by
    by_contra! hh
    obtain ⟨a, ha⟩ := exact_ecc z
    have hne : a ≠ v := by
      intro e
      have H : G.dist z v = 1 := dist_eq_one_iff_adj.mpr zv
      rw [e, H] at ha
      omega
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist v a
    have qpos : 0 < q.length := by
      cases q with
      | nil => exact (hne rfl).elim
      | cons e q => simp
    have qadj : G.Adj v (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) qpos
    have eq := hh _ qadj
    have hqle := G.dist_le (q.drop 1)
    rw [drop_length, eq, ha, hq] at hqle
    have := hfar v a
    omega
  obtain ⟨w, hw, hwz⟩ := other_neighbor
  have hwtri : ¬ G.Adj z w := by
    intro hzw
    let b := p.getVert (p.length - 2)
    have bz : G.Adj b z := by
      have ht := p.adj_getVert_succ (i := p.length - 2) (by omega)
      rwa [show p.length - 2 + 1 = p.length - 1 by omega] at ht
    have hb : G.dist u b = p.length - 2 := prefix_level hc p hp (by omega)
    have hbv : b ≠ v := by
      intro e
      rw [e, ← hp] at hb
      omega
    have hbw : b ≠ w := by
      intro e
      have hd := hc.dist_triangle (u := u) (v := w) (w := v)
      rw [dist_eq_one_iff_adj.mpr hw.symm, ← hp, ← e, hb] at hd
      omega
    exact hd3 ⟨z,b,v,w,bz.symm,zv,hzw,hbv,hbw,hw.ne⟩
  exact ⟨p.length + 2, by omega,
    extend_geodesic hc hc4 p hp (by omega) hw hwz hwtri⟩


open scoped BigOperators

noncomputable def localIndependentSets (G : SimpleGraph V) (v : V) : Finset (Finset V) := by
  classical
  exact ((Finset.univ.filter (G.Adj v)).powerset.filter
    (fun A => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y))

noncomputable def localIndependence (G : SimpleGraph V) (v : V) : ℕ :=
  (localIndependentSets G v).sup Finset.card

noncomputable def averageLocal (G : SimpleGraph V) : ℚ :=
  (∑ v, (localIndependence G v : ℚ)) / Fintype.card V

open Finset

universe u

def InducedPath {W : Type*} (H : SimpleGraph W) {k : ℕ} (f : Fin k → W) : Prop :=
  Function.Injective f ∧
    ∀ i j : Fin k, i < j → (H.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j)

omit [Fintype V] in
theorem fourCycleFree_iff (G : SimpleGraph V) :
    FourCycleFree G ↔ ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro h ⟨a,b,c,d,_,hac,_,_,hbd,_,hab,hbc,hcd,hda⟩
    exact hbd (h a c b d hac hab hbc.symm hda.symm hcd)
  · intro h a c b d hac hab hcb had hcd
    by_contra hbd
    exact h ⟨a,b,c,d,hab.ne,hac,had.ne,hcb.ne.symm,hbd,hcd.ne,hab,hcb.symm,hcd,had.symm⟩

end Graffiti133

end OMA133_Partial133

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R1.H2.lean#L409-L494 (via LTS Wiki)
section OMA133_RoundedBand133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Finset
open scoped BigOperators
variable {V : Type*} [Fintype V]

theorem nat_density_of_le_average (G : SimpleGraph V) [Nonempty V] (d : ℕ)
    (h : (d : ℚ) ≤ averageLocal G) :
    d * Fintype.card V ≤ ∑ x, localIndependence G x := by
  classical
  unfold averageLocal at h
  have hn : (0 : ℚ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hu := (le_div_iff₀ hn).mp h
  rw [← Nat.cast_sum, ← Nat.cast_mul] at hu
  exact_mod_cast hu

end Graffiti133Revisit

end OMA133_RoundedBand133

section OMA133_SixCycle133

namespace Graffiti133RevisitSix
open SimpleGraph Graffiti133 Graffiti133Revisit Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem prepend_induced_with_positions {k : ℕ} (hk : 0 < k) {f : Fin k → V}
    (hf : InducedPath G f) (w : V) (hnew : ∀ i, w ≠ f i)
    (h₀ : G.Adj w (f ⟨0,hk⟩)) (h₁ : ∀ i : Fin k, 0 < i.val → ¬ G.Adj w (f i)) :
    ∃ ff : Fin (k+1) → V, InducedPath G ff ∧ ff ⟨0,by omega⟩ = w ∧
      ∀ i : Fin (k+1), ∀ hi : 0 < i.val, ff i = f ⟨i.val-1,by have := i.isLt; omega⟩ := by
  let F (i : Fin (k+1)) : V :=
    if h : i.val = 0 then w else f ⟨i.val-1,by omega⟩
  have head (i : Fin (k+1)) (hi : i.val = 0) : F i = w := dif_pos hi
  have tail (i : Fin (k+1)) (hi : i.val ≠ 0) :
      F i = f ⟨i.val-1,by have := i.isLt; omega⟩ := dif_neg hi
  refine ⟨F,⟨?_,?_⟩,head _ rfl, fun i hi => tail i (by omega)⟩
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · omega
    · rw [head _ hi,tail _ hj] at h
      exact (hnew _ h).elim
    · rw [tail _ hi,head _ hj] at h
      exact (hnew _ h.symm).elim
    · rw [tail _ hi,tail _ hj] at h
      have hh := congrArg Fin.val (hf.1 h)
      change i.val-1 = j.val-1 at hh
      omega
  · intro i j hij
    change i.val < j.val at hij
    have hji := j.isLt
    have hj : j.val ≠ 0 := by omega
    rw [tail _ hj]
    by_cases hi : i.val = 0
    · rw [head _ hi]
      by_cases h : j.val = 1
      · have hindex : (⟨j.val-1,by omega⟩ : Fin k) = ⟨0,hk⟩ :=
          Fin.ext (by change j.val-1=0; omega)
        rw [hindex]
        exact iff_of_true h₀ (by omega)
      · exact iff_of_false (h₁ _ (by change 0 < j.val-1; omega)) (by omega)
    · rw [tail _ hi,hf.2 _ _ (by change i.val-1 < j.val-1; omega)]
      change (i.val-1+1 = j.val-1) ↔ (i.val+1 = j.val)
      omega

end Graffiti133RevisitSix

end OMA133_SixCycle133

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R1.H2.lean#L496-L579 (via LTS Wiki)
section OMA133_PentagonStructure133

namespace Graffiti133Pentagon
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133RevisitSix Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace PentagonFrame
theorem memLocalSet {v : V} {A : Finset V} :
    A ∈ localIndependentSets G v ↔ (∀ x ∈ A, G.Adj v x) ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) := by
  classical
  simp only [localIndependentSets, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_iff, Finset.mem_univ, true_and]

theorem maxLocalSet (v : V) :
    ∃ A ∈ localIndependentSets G v, A.card = localIndependence G v := by
  classical
  obtain ⟨A,hA,hM⟩ := Finset.exists_max_image (localIndependentSets G v) Finset.card
    ⟨∅, memLocalSet.mpr (by simp)⟩
  exact ⟨A,hA,le_antisymm (Finset.le_sup (f := Finset.card) hA)
    (Finset.sup_le_iff.mpr hM)⟩

end PentagonFrame
end Graffiti133Pentagon

end OMA133_PentagonStructure133

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R1.H2.lean#L817-L888 (via LTS Wiki)
section OMA133_NoFiveHoles133

namespace Graffiti133NoFive
open SimpleGraph Graffiti133 Graffiti133Revisit Finset

def Cyclic {n : ℕ} (i j : Fin n) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n)

instance {n : ℕ} : DecidableRel (@Cyclic n) := by
  intro i j
  unfold Cyclic
  infer_instance

theorem cyclic_symm {n : ℕ} (i j : Fin n) : Cyclic i j ↔ Cyclic j i := by
  unfold Cyclic
  tauto

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def Outside {n : ℕ} (c : Fin n → V) (x : V) : Prop := ∀ i, x ≠ c i

structure Hole (G : SimpleGraph V) (n : ℕ) where
  c : Fin n → V
  inj : Function.Injective c
  adj : ∀ i j, G.Adj (c i) (c j) ↔ Cyclic i j

end Graffiti133NoFive

end OMA133_NoFiveHoles133

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R1.H2.lean#L3847-L5809 (via LTS Wiki)
namespace OMA133Port
open SimpleGraph Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

def inducedList (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ ∀ i j : Fin p.length, G.Adj (p.get i) (p.get j) ↔
    i.val+1=j.val ∨ j.val+1=i.val

theorem inducedList_ofFn (G : SimpleGraph V) {n : ℕ} (f : Fin n→V)
    (hf : Graffiti133.InducedPath G f) : inducedList G (List.ofFn f) := by
  refine ⟨List.nodup_ofFn.mpr hf.1,?_⟩
  intro i j
  have hi : i.val<n := by simpa using i.isLt
  have hj : j.val<n := by simpa using j.isLt
  let a : Fin n := ⟨i.val,hi⟩
  let b : Fin n := ⟨j.val,hj⟩
  have ha : (List.ofFn f).get i=f a := by simp [a,List.get_eq_getElem]
  have hb : (List.ofFn f).get j=f b := by simp [b,List.get_eq_getElem]
  rw [ha,hb]
  rcases lt_trichotomy a b with ab|same|ba
  · rw [hf.2 _ _ ab]
    have ab' : i.val < j.val := ab
    change i.val+1=j.val ↔ _
    omega
  · have eq : i.val=j.val := congrArg (fun t : Fin n => t.val) same
    rw [same]
    simp [show i.val+1≠j.val by omega,show j.val+1≠i.val by omega]
  · rw [SimpleGraph.adj_comm,hf.2 _ _ ba]
    have ba' : j.val < i.val := ba
    change j.val+1=i.val ↔ _
    omega

theorem neighborhood_indepNum_eq (G : SimpleGraph V) (v : V) :
    (G.induce (G.neighborSet v)).indepNum = Graffiti133.localIndependence G v := by
  classical
  let H := G.induce (G.neighborSet v)
  have setMem (T : Finset V) : T∈Graffiti133.localIndependentSets G v ↔
      (∀ x∈T,G.Adj v x) ∧ ∀ x∈T,∀ y∈T,¬ G.Adj x y := by
    simp only [Graffiti133.localIndependentSets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_univ, true_and]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    let T := s.map (Function.Embedding.subtype _)
    have Tm : T ∈ Graffiti133.localIndependentSets G v := (setMem T).mpr (by
      constructor
      · intro x hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
        exact y.2
      · intro x hx y hy ad
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
        have ane : a≠b := fun eq=>ad.ne (congrArg Subtype.val eq)
        exact hs.isIndepSet ha hb ane ad)
    have tl : T.card ≤ Graffiti133.localIndependence G v := Finset.le_sup (f := Finset.card) Tm
    rwa [Finset.card_map, hs.card_eq] at tl
  · apply Finset.sup_le_iff.mpr
    intro T Tm
    obtain ⟨tb,ti⟩ := (setMem T).mp Tm
    let U : Finset (G.neighborSet v) := T.subtype (fun x=>x∈G.neighborSet v)
    have eq : U.card=T.card := by
      rw [Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem (fun x hx=>tb x hx)
    rw [←eq]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro a ha b hb _
    exact ti _ (Finset.mem_subtype.mp ha) _ (Finset.mem_subtype.mp hb)

noncomputable def meanReal (G : SimpleGraph V) : ℝ :=
  (∑ v, ((G.induce (G.neighborSet v)).indepNum : ℝ))/Fintype.card V

theorem meanReal_eq (G : SimpleGraph V) : meanReal G=(Graffiti133.averageLocal G : ℝ) := by
  unfold meanReal Graffiti133.averageLocal
  have hs := map_sum (Rat.castHom ℝ)
    (fun v : V => (Graffiti133.localIndependence G v : ℚ)) (Finset.univ : Finset V)
  simp only [Rat.castHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hs
  rw [Rat.cast_div, hs, Rat.cast_natCast]
  simp only [neighborhood_indepNum_eq, Rat.cast_natCast]

end OMA133Port

namespace Graffiti133Revisit
open Graffiti133
theorem trim_path {V : Type*} {G : SimpleGraph V} {k m : ℕ} (bound : k ≤ m)
    {f : Fin m → V} (h : InducedPath G f) : ∃ g : Fin k → V, InducedPath G g := by
  refine ⟨f ∘ Fin.castLE bound,h.1.comp (Fin.castLE_injective bound),?_⟩
  intro i j hlt
  exact h.2 (Fin.castLE bound i) (Fin.castLE bound j) hlt

end Graffiti133Revisit

section OMA133_CambyDomBase133
/-! Finite connected domination, following Camby–Schaudt (arXiv:1402.7213). -/
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133RevisitSix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def CD (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y

def MinimalSize (G : SimpleGraph V) (S : Finset V) : Prop :=
  CD G S ∧ ∀ T, CD G T → S.card ≤ T.card

theorem exists_minimalSize (hc : G.Connected) : ∃ S : Finset V, MinimalSize G S := by
  classical
  have hU : CD G (Finset.univ : Finset V) := by
    refine ⟨?_,by intro x; exact Or.inl (Finset.mem_univ _)⟩
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨x⟩ := hc.nonempty
    refine ⟨⟨x,Finset.mem_univ _⟩,?_⟩
    let F : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
      ⟨fun x => ⟨x,Finset.mem_univ _⟩,fun h => h⟩
    intro v
    obtain ⟨w⟩ := hc x v.val
    exact ⟨w.map F⟩
  let Q := Finset.univ.filter (CD G)
  have mem : ∀ T : Finset V, T∈Q ↔ CD G T := by intro T; simp [Q]
  obtain ⟨S,hS,lower⟩ := Finset.exists_min_image Q Finset.card ⟨_,(mem _).mpr hU⟩
  exact ⟨S,(mem _).mp hS,fun T h => lower T ((mem _).mpr h)⟩

def Inside (S : Finset V) {n : ℕ} (f : Fin n → V) : Prop := ∀ i, f i ∈ S
def NoPath (G : SimpleGraph V) (n : ℕ) : Prop := ¬∃ f : Fin n → V, InducedPath G f
def NoPathIn (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ¬∃ f : Fin n → V, InducedPath G f ∧ Inside S f
def PrivateAt (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  y ∉ S ∧ G.Adj y x ∧ ∀ z ∈ S, z≠x → ¬G.Adj y z

theorem private_of_noncut {S : Finset V} (hS : MinimalSize G S)
    {x y : V} (hx : x∈S) (hy : y∈S.erase x) (e : G.Adj x y)
    (conn : (G.induce (↑(S.erase x) : Set V)).Connected) : ∃ z, PrivateAt G S x z := by
  classical
  have small := Finset.card_erase_add_one hx
  have fail : ¬(∀ z, z∈S.erase x ∨ ∃ w ∈ S.erase x, G.Adj z w) := by
    intro h
    have hh := hS.2 (S.erase x) ⟨conn,h⟩
    omega
  push Not at fail
  obtain ⟨z,hz,hn⟩ := fail
  have zne : z ≠ x := fun eq => hn y hy (eq.symm ▸ e)
  have off : z∉S := fun h => hz (Finset.mem_erase.mpr ⟨zne,h⟩)
  obtain hit | ⟨w,hw,edge⟩ := hS.1.2 z
  · exact (off hit).elim
  · have ex : w=x := by
      by_contra no
      exact hn w (Finset.mem_erase.mpr ⟨no,hw⟩) edge
    exact ⟨z,off,ex ▸ edge,fun w hw hne => hn w (Finset.mem_erase.mpr ⟨hne,hw⟩)⟩

theorem cut_tip_witness {n : ℕ} (hn : 2 ≤ n) {f : Fin n → V}
    (hf : InducedPath G f) {S : Finset V} (hin : Inside S f)
    (conn : (G.induce (S : Set V)).Connected)
    (hcut : ¬(G.induce (↑(S.erase (f ⟨0,by omega⟩)) : Set V)).Connected) :
    ∃ y∈S, (∀ i, y≠f i) ∧ G.Adj y (f ⟨0,by omega⟩) ∧
      ∀ i : Fin n, 0 < i.val → ¬G.Adj y (f i) := by
  classical
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  let a := f i₀
  let U := S.erase a
  let J := G.induce (U : Set V)
  have inU (i : Fin n) (hi : 0 < i.val) : f i∈U := by
    apply Finset.mem_erase.mpr
    refine ⟨fun e => ?_,hin i⟩
    have q := congrArg Fin.val (hf.1 e)
    change i.val=0 at q
    omega
  let p : (U : Set V) := ⟨f i₁,inU _ (by change 0 < 1; decide)⟩
  let R (x : V) : Prop := ∃ h : x∈U, J.Reachable p ⟨x,h⟩
  have move {x y : V} (hx : R x) (hy : y∈U) (e : G.Adj x y) : R y := by
    obtain ⟨hh,⟨w⟩⟩ := hx
    exact ⟨hy,⟨w.append (Walk.cons (show J.Adj ⟨x,hh⟩ ⟨y,hy⟩ from e) Walk.nil)⟩⟩
  have fR (j : ℕ) : ∀ (hj : j+1 < n), R (f ⟨j+1,hj⟩) := by
    induction j with
    | zero => intro hj; exact ⟨inU _ (by change 0 < 1; decide),⟨Walk.nil⟩⟩
    | succ j ih =>
      intro hj
      have pj : j+1 < n := by omega
      apply move (ih pj) (inU ⟨j+1+1,hj⟩ (by change 0 < j+1+1; omega))
      exact (hf.2 ⟨j+1,pj⟩ ⟨j+1+1,hj⟩ (by change j+1 < j+1+1; omega)).mpr rfl
  have pathR (i : Fin n) (hi : 0 < i.val) : R (f i) := by
    have h := fR (i.val-1) (by have := i.isLt; omega)
    have eq : (⟨i.val-1+1,by have := i.isLt; omega⟩ : Fin n)=i :=
      Fin.ext (by change i.val-1+1=i.val; omega)
    exact eq ▸ h
  apply Classical.byContradiction
  intro no
  have adj_a (y : V) (hy : y∈S) (e : G.Adj y a) : R y := by
    apply Classical.byContradiction
    intro nr
    have iny : y∈U := Finset.mem_erase.mpr ⟨e.ne,hy⟩
    have off (i : Fin n) : y≠f i := by
      intro eq
      by_cases he : i.val=0
      · exact e.ne (eq.trans (congrArg f (Fin.ext he)))
      · exact nr (eq.symm ▸ pathR i (by omega))
    exact no ⟨y,hy,off,e,fun i hi hit => nr (move (pathR i hi) iny hit.symm)⟩
  have step {x y : (S : Set V)} (e : (G.induce (S : Set V)).Adj x y)
      (rx : x.val=a ∨ R x.val) : y.val=a ∨ R y.val := by
    have edge : G.Adj x.val y.val := e
    by_cases h : y.val=a
    · exact Or.inl h
    have hy : y.val∈U := Finset.mem_erase.mpr ⟨h,y.property⟩
    rcases rx with eq | hh
    · exact Or.inr (adj_a y.val y.property (eq ▸ edge.symm))
    · exact Or.inr (move hh hy edge)
  have walk {x y : (S : Set V)} (w : (G.induce (S : Set V)).Walk x y)
      (hh : x.val=a ∨ R x.val) : y.val=a ∨ R y.val := by
    induction w with
    | nil => exact hh
    | cons e w ih => exact ih (step e hh)
  apply hcut
  rw [connected_iff_exists_forall_reachable]
  refine ⟨p,?_⟩
  intro q
  let x : (S : Set V) := ⟨a,hin i₀⟩
  let y : (S : Set V) := ⟨q.val,Finset.erase_subset _ _ q.property⟩
  obtain ⟨w⟩ := conn x y
  have hh := walk w (Or.inl rfl)
  change q.val=a ∨ R q.val at hh
  rcases hh with eq | ⟨h,reach⟩
  · exact ((Finset.mem_erase.mp q.property).1 eq).elim
  · exact reach

end Graffiti133Camby
end OMA133_CambyDomBase133

section OMA133_CambyPathEnds133
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem reverse_path {n : ℕ} {f : Fin n → V} (hf : InducedPath G f) :
    InducedPath G (f ∘ Fin.rev) := by
  refine ⟨hf.1.comp Fin.rev_involutive.injective,?_⟩
  intro i j h
  have ht : Fin.rev j < Fin.rev i := by
    change i.val < j.val at h
    simp only [Fin.lt_def,Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  change G.Adj (f (Fin.rev i)) (f (Fin.rev j)) ↔ _
  rw [G.adj_comm,hf.2 _ _ ht]
  simp only [Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem no_shorter_inside {n : ℕ} (hn : 2 ≤ n) {S : Finset V}
    (hS : MinimalSize G S) (hNo : NoPath G (n+1)) :
    NoPathIn G S n := by
  rintro ⟨f,hf,hin⟩
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  have ne : f i₁ ≠ f i₀ := hf.1.ne (by intro e; have hh := congrArg Fin.val e; simp [i₀,i₁] at hh)
  have e : G.Adj (f i₀) (f i₁) := (hf.2 _ _ (by change 0 < 1; decide)).mpr rfl
  by_cases conn : (G.induce (↑(S.erase (f i₀)) : Set V)).Connected
  · obtain ⟨z,off,ez,nz⟩ := private_of_noncut hS (hin i₀)
      (Finset.mem_erase.mpr ⟨ne,hin i₁⟩) e conn
    have fresh (i : Fin n) : z≠f i := fun eq => off (eq.symm ▸ hin i)
    have no (i : Fin n) (hi : 0 < i.val) : ¬G.Adj z (f i) :=
      nz _ (hin _) (hf.1.ne (fun eq => (Nat.ne_of_gt hi) (congrArg Fin.val eq)))
    obtain ⟨p,hp,_,_⟩ := prepend_induced_with_positions (by omega) hf z fresh ez no
    exact hNo ⟨p,hp⟩
  · obtain ⟨z,_,off,ez,nz⟩ := cut_tip_witness hn hf hin hS.1.1 conn
    obtain ⟨p,hp,_,_⟩ := prepend_induced_with_positions (by omega) hf z off ez nz
    exact hNo ⟨p,hp⟩

theorem noncut_first {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : CD G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) :
    (G.induce (↑(S.erase (f ⟨0,by omega⟩)) : Set V)).Connected := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨z,hz,off,ez,nt⟩ := cut_tip_witness hn hf hin hS.1 fail
  obtain ⟨p,hp,hhead,htail⟩ := prepend_induced_with_positions (by omega) hf z off ez nt
  apply no ⟨p,hp,?_⟩
  intro i
  by_cases h : i.val=0
  · have eq : i=⟨0,by omega⟩ := Fin.ext h
    rw [eq,hhead]
    exact hz
  · rw [htail i (Nat.pos_of_ne_zero h)]
    exact hin _

theorem noncut_last {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : CD G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) :
    (G.induce (↑(S.erase (f ⟨n-1,by omega⟩)) : Set V)).Connected := by
  have h := noncut_first hn hS (reverse_path hf) (fun i => hin (Fin.rev i)) no
  exact h

theorem private_first {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : MinimalSize G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) : ∃ y, PrivateAt G S (f ⟨0,by omega⟩) y := by
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  have ne : f i₁ ≠ f i₀ := hf.1.ne (by intro h; have q := congrArg Fin.val h; simp [i₀,i₁] at q)
  exact private_of_noncut hS (hin i₀) (Finset.mem_erase.mpr ⟨ne,hin i₁⟩)
    ((hf.2 _ _ (by change 0 < 1; decide)).mpr rfl) (noncut_first hn hS.1 hf hin no)

theorem private_last {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : MinimalSize G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) : ∃ y, PrivateAt G S (f ⟨n-1,by omega⟩) y := by
  exact private_first hn hS (reverse_path hf) (fun i => hin (Fin.rev i)) no

theorem append_induced {n : ℕ} (hn : 0 < n) {f : Fin n → V} (hf : InducedPath G f)
    (z : V) (off : ∀ i,z≠f i) (adj : G.Adj z (f ⟨n-1,by omega⟩))
    (none : ∀ i : Fin n, i.val+1 < n → ¬G.Adj z (f i)) :
    InducedPath G (Fin.lastCases z f) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro e; exact (off _ (by simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using e)).elim
    · intro e; exact (off _ (by simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using e.symm)).elim
    · intro e
      exact congrArg Fin.castSucc (hf.1 (by simpa only [Fin.lastCases_castSucc] using e))
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h; exact (lt_irrefl _ h).elim
    · intro h
      have q := Fin.castSucc_lt_last j
      exact ((lt_asymm q) h).elim
    · intro _
      simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
      change G.Adj (f i) z ↔ i.val+1=n
      by_cases h : i.val+1=n
      · have eq : i=⟨n-1,by omega⟩ := Fin.ext (by change i.val=n-1; omega)
        exact ⟨fun _ => h,fun _ => eq.symm ▸ adj.symm⟩
      · exact iff_of_false (fun e => none i (by have := i.isLt; omega) e.symm) h
    · intro h
      simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using hf.2 i j h

theorem connected_insert_of_edge {S : Finset V} (h : (G.induce (S:Set V)).Connected)
    {a b : V} (ha : a∈S) (e : G.Adj b a) :
    (G.induce (↑(insert b S):Set V)).Connected := by
  classical
  rw [connected_iff_exists_forall_reachable]
  let sub : (S : Set V) ≤ (↑(insert b S):Set V) := fun _ x => Finset.mem_insert_of_mem x
  let emb := (G.induceHomOfLE sub).toHom
  refine ⟨emb ⟨a,ha⟩,?_⟩
  intro v
  rcases Finset.mem_insert.mp v.property with hit | hit
  · have ee : (G.induce (↑(insert b S):Set V)).Adj (emb ⟨a,ha⟩) v := by
      change G.Adj a v.val
      rw [hit]
      exact e.symm
    exact ⟨Walk.cons ee Walk.nil⟩
  · obtain ⟨p⟩ := h ⟨a,ha⟩ ⟨v.val,hit⟩
    exact ⟨p.map emb⟩

end Graffiti133Camby
end OMA133_CambyPathEnds133

section OMA133_CambySwap133
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem tip_data {n : ℕ} (hn : 2≤n) {S : Finset V} {f : Fin n → V}
    (hf : InducedPath G f) (hin : Inside S f) {y z : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (hz : PrivateAt G S (f ⟨n-1,by omega⟩) z) :
    ∃ p : Fin (n+1) → V, InducedPath G p ∧ p ⟨0,by omega⟩=y ∧
      (∀ i, z≠p i) ∧ G.Adj z (p ⟨n,by omega⟩) ∧
      (∀ i : Fin (n+1), 0 < i.val → i.val < n → ¬G.Adj z (p i)) ∧
      (∀ i : Fin n, ∃ j, p j=f i) := by
  have offy (i : Fin n) : y≠f i := fun e => hy.1 (e.symm ▸ hin i)
  have offz (i : Fin n) : z≠f i := fun e => hz.1 (e.symm ▸ hin i)
  have ney (i : Fin n) (h : 0 < i.val) : ¬G.Adj y (f i) :=
    hy.2.2 _ (hin i) (hf.1.ne (fun e => (Nat.ne_of_gt h) (congrArg Fin.val e)))
  have neyZ : z≠y := by
    intro eq
    have ne : f (⟨0,by omega⟩ : Fin n) ≠ f ⟨n-1,by omega⟩ :=
      hf.1.ne (fun e => by have h := congrArg Fin.val e; change 0=n-1 at h; omega)
    exact hz.2.2 _ (hin _) ne (eq.symm ▸ hy.2.1)
  obtain ⟨p,hp,h0,ht⟩ := prepend_induced_with_positions (by omega) hf y offy hy.2.1 ney
  refine ⟨p,hp,h0,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i.val=0
    · have q : i=⟨0,by omega⟩ := Fin.ext h
      rw [q,h0]
      exact neyZ
    · rw [ht i (Nat.pos_of_ne_zero h)]
      exact offz _
  · have q := ht ⟨n,by omega⟩ (by change 0 < n; omega)
    exact q.symm ▸ hz.2.1
  · intro i hi h
    rw [ht i hi]
    apply hz.2.2 _ (hin _)
    apply hf.1.ne
    intro q
    have hh := congrArg Fin.val q
    change i.val-1 = n-1 at hh
    omega
  · intro i
    let j : Fin (n+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    refine ⟨j,?_⟩
    rw [ht j (by change 0 < i.val+1; omega)]
    exact congrArg f (Fin.ext (by change i.val+1-1=i.val; omega))

theorem either_adjacent_private_or_more_path {n : ℕ} (hn : 2≤n) {S : Finset V} {f : Fin n → V}
    (hf : InducedPath G f) (hin : Inside S f) {y z : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (hz : PrivateAt G S (f ⟨n-1,by omega⟩) z)
    (no : NoPath G (n+2)) : G.Adj z y := by
  by_contra ne
  obtain ⟨p,hp,h0,off,adj,nt,_⟩ := tip_data hn hf hin hy hz
  apply no
  refine ⟨Fin.lastCases z p,append_induced (by omega) hp z off adj ?_⟩
  intro i hi
  by_cases h : i.val=0
  · have q : i=⟨0,by omega⟩ := Fin.ext h
    rw [q,h0]
    exact ne
  · exact nt i (Nat.pos_of_ne_zero h) (by omega)

theorem cycle_of_private_tips {n : ℕ} (hn : 2≤n) {S : Finset V} {f : Fin n → V}
    (hf : InducedPath G f) (hin : Inside S f) {y z : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (hz : PrivateAt G S (f ⟨n-1,by omega⟩) z)
    (no : NoPath G (n+2)) :
    ∃ H : Hole G (n+2), ∀ i, ∃ j, H.c j = f i := by
  have ed := either_adjacent_private_or_more_path hn hf hin hy hz no
  obtain ⟨p,hp,h0,off,adj,nt,contain⟩ := tip_data hn hf hin hy hz
  let c (i : Fin ((n+1)+1)) : V :=
    if hi : i.val < n+1 then p ⟨i.val,hi⟩ else z
  have cP (i : Fin (n+1)) : c i.castSucc = p i := by simp [c,show ¬ n < i.val by omega]
  have cZ : c (Fin.last (n+1)) = z := by simp [c]
  have near (i : Fin (n+1)) : G.Adj z (p i) ↔ i.val=0 ∨ i.val=n := by
    constructor
    · intro e
      by_cases a : i.val=0
      · exact Or.inl a
      · by_cases b : i.val=n
        · exact Or.inr b
        · exact (nt i (Nat.pos_of_ne_zero a) (by have:=i.isLt; omega) e).elim
    · rintro (h|h)
      · have eq : i=⟨0,by omega⟩ := Fin.ext h
        rw [eq,h0]
        exact ed
      · have eq : i=⟨n,by omega⟩ := Fin.ext h
        exact eq.symm ▸ adj
  have ringOld (i j : Fin (n+1)) :
      Cyclic i.castSucc j.castSucc ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    change (i.val+1=j.val ∨ j.val+1=i.val ∨
      (i.val=0 ∧ j.val+1=(n+1)+1) ∨ (j.val=0 ∧ i.val+1=(n+1)+1)) ↔ _
    have hi := i.isLt
    have hj := j.isLt
    omega
  have ringLast (i : Fin (n+1)) : Cyclic (Fin.last (n+1)) i.castSucc ↔ i.val=0 ∨ i.val=n := by
    change (n+1+1=i.val ∨ i.val+1=n+1 ∨
      (n+1=0 ∧ i.val+1=(n+1)+1) ∨ (i.val=0 ∧ (n+1)+1=(n+1)+1)) ↔ _
    have hi := i.isLt
    omega
  have inj : Function.Injective c := by
    intro i j
    refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
    · intro _; rfl
    · rw [cP,cZ]; exact fun e => (off _ e).elim
    · rw [cP,cZ]; exact fun e => (off _ e.symm).elim
    · rw [cP,cP]; exact fun e => congrArg Fin.castSucc (hp.1 e)
  have hRel (i j : Fin ((n+1)+1)) : G.Adj (c i) (c j) ↔ Cyclic i j := by
    refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
    · rw [cZ]
      refine iff_of_false (G.loopless.irrefl _) ?_
      unfold Cyclic
      simp only [Fin.val_last]
      omega
    · rw [cZ,cP,near,ringLast]
    · rw [cP,cZ,G.adj_comm,near,(cyclic_symm _ _),ringLast]
    · rw [cP,cP,ringOld]
      rcases lt_trichotomy i j with h|rfl|h
      · rw [hp.2 _ _ h]
        change i.val < j.val at h
        exact ⟨Or.inl,fun q => q.resolve_right (by omega)⟩
      · simp [G.loopless]
      · rw [G.adj_comm,hp.2 _ _ h]
        change j.val < i.val at h
        exact ⟨Or.inr,fun q => q.resolve_left (by omega)⟩
  refine ⟨⟨c,inj,hRel⟩,?_⟩
  intro i
  obtain ⟨j,h⟩ := contain i
  exact ⟨j.castSucc,(cP j).trans h⟩

theorem swap_tip {n : ℕ} (hn : 2≤n) {S : Finset V} (hm : MinimalSize G S)
    {f : Fin n → V} (hf : InducedPath G f) (hin : Inside S f) {y : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (no : NoPath G (n+2)) :
    MinimalSize G (insert y (S.erase (f ⟨n-1,by omega⟩))) := by
  classical
  let a := f (⟨0,by omega⟩ : Fin n)
  let b := f (⟨n-1,by omega⟩ : Fin n)
  let T := insert y (S.erase b)
  have n1 : a≠b := hf.1.ne (fun e => by have q := congrArg Fin.val e; change 0=n-1 at q; omega)
  have noInner : NoPathIn G S (n+1) := no_shorter_inside (by omega) hm no
  have c : (G.induce (T : Set V)).Connected :=
    connected_insert_of_edge (noncut_last hn hm.1 hf hin noInner)
      (Finset.mem_erase.mpr ⟨n1,hin _⟩) hy.2.1
  have card : T.card = S.card := by
    rw [Finset.card_insert_of_notMem (show y∉S.erase b from fun h => hy.1 (Finset.erase_subset _ _ h)),
      Finset.card_erase_add_one (hin (⟨n-1,by omega⟩ : Fin n))]
  refine ⟨⟨c,?_⟩,fun U h => card ▸ hm.2 U h⟩
  intro z
  by_contra fail
  have noMem : z∉T := fun h => fail (Or.inl h)
  have noEdge (w : V) (hw : w∈T) : ¬G.Adj z w := fun e => fail (Or.inr ⟨w,hw,e⟩)
  let j : Fin n := ⟨n-2,by omega⟩
  have e : G.Adj b (f j) := ((hf.2 j ⟨n-1,by omega⟩ (by change n-2 < n-1; omega)).mpr (by change n-2+1=n-1; omega)).symm
  have znb : z≠b := fun eq => noEdge (f j)
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e.ne.symm,hin j⟩)) (eq.symm ▸ e)
  have out : z∉S := fun h => noMem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨znb,h⟩))
  obtain hz | ⟨w,hw,ew⟩ := hm.1.2 z
  · exact out hz
  have wb : w=b := by
    by_contra wn
    exact noEdge w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wn,hw⟩)) ew
  have priv : PrivateAt G S b z :=
    ⟨out,wb ▸ ew,fun w hw ne => noEdge w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hw⟩))⟩
  exact noEdge y (Finset.mem_insert_self _ _) (either_adjacent_private_or_more_path hn hf hin hy priv no)

end Graffiti133Camby
end OMA133_CambySwap133

section OMA133_CambyCycleDecomp133
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133NoFive Graffiti133RevisitSix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private def Window (S K : Finset V) {n : ℕ} (f : Fin n → V) : Prop :=
  (∀ x, x∈S ↔ x∈K ∨ ∃ i, f i=x) ∧ ∀ i, f i∉K

private def Gap (G : SimpleGraph V) (K : Finset V) {n : ℕ} (f : Fin n → V) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val<k → ∀ x∈K, ¬ G.Adj (f i) x

private theorem slide {n k : ℕ} (hn : 2≤n) {S K : Finset V} {f : Fin n → V}
    (hm : MinimalSize G S) (hf : InducedPath G f) (hw : Window S K f)
    (hg : Gap G K f k) (no : NoPath G (n+2)) :
    ∃ (T : Finset V) (q : Fin n → V), MinimalSize G T ∧ InducedPath G q ∧ Window T K q ∧ Gap G K q (k+1) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have hi : Inside S f := fun i => (hw.1 _).2 (Or.inr ⟨i,rfl⟩)
  have no' : NoPath G ((n+1)+1) := no
  obtain ⟨y,hy⟩ := private_first hn hm hf hi (no_shorter_inside (n := n+1) (by omega) hm no')
  change PrivateAt G S (f a) y at hy
  obtain ⟨p,hp,hhead,htail⟩ := prepend_induced_with_positions (by omega) hf y
    (fun i e => hy.1 (e.symm ▸ hi i)) hy.2.1
    (fun i hi0 => hy.2.2 _ (hi i) (hf.1.ne (fun eq => by
      have ee := congrArg Fin.val eq
      change i.val=0 at ee
      omega)))
  let q : Fin n → V := fun i => p i.castSucc
  have hq : InducedPath G q := ⟨fun i j e => Fin.ext (congrArg (fun x : Fin (n+1) => x.val) (hp.1 e)),fun i j h => hp.2 i.castSucc j.castSucc h⟩
  have qzero : q a=y := hhead
  have qtail (i : Fin n) (h : 0 < i.val) : q i=f ⟨i.val-1,by omega⟩ :=
    htail i.castSucc h
  let T := insert y (S.erase (f b))
  refine ⟨T,q,swap_tip hn hm hf hi hy no,hq,⟨?_,?_⟩,?_⟩
  · intro x
    have keep : ∀ i : Fin n, i≠b → ∃ j : Fin n, q j=f i := by
      intro i ne
      have hn' : i.val+1<n := by
        by_contra! hh
        apply ne
        apply Fin.ext
        change i.val=n-1
        omega
      let j : Fin n := ⟨i.val+1,hn'⟩
      refine ⟨j,?_⟩
      rw [qtail j (by change 0 < i.val+1; omega)]
      congr 1
    have inT : ∀ j : Fin n, q j∈T := by
      intro j
      by_cases h : j.val=0
      · have e : j=a := Fin.ext h
        rw [e,qzero]
        exact Finset.mem_insert_self _ _
      · have hpos : 0 < j.val := by omega
        rw [qtail j hpos]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_erase.mpr
        refine ⟨hf.1.ne (fun e => ?_),hi _⟩
        have ee := congrArg Fin.val e
        change j.val-1=n-1 at ee
        omega
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with e|e
      · exact Or.inr ⟨a,qzero.trans e.symm⟩
      · have ge := Finset.mem_erase.mp e
        rcases (hw.1 x).mp ge.2 with hK|⟨i,eq⟩
        · exact Or.inl hK
        · have ne : i≠b := fun e => ge.1 (eq.symm.trans (congrArg f e))
          obtain ⟨j,ej⟩ := keep i ne
          exact Or.inr ⟨j,ej.trans eq⟩
    · rintro (hh|⟨j,rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun e => hw.2 b (e ▸ hh), (hw.1 x).mpr (Or.inl hh)⟩)
      · exact inT j
  · intro i hmem
    by_cases hi0 : i.val=0
    · have e : i=a := Fin.ext hi0
      rw [e,qzero] at hmem
      exact hy.1 ((hw.1 y).mpr (Or.inl hmem))
    · rw [qtail i (by omega)] at hmem
      exact hw.2 _ hmem
  · intro i hiK x hx
    by_cases hi0 : i.val=0
    · have e : i=a := Fin.ext hi0
      rw [e,qzero]
      exact hy.2.2 _ ((hw.1 x).mpr (Or.inl hx)) (fun e => hw.2 a (e ▸ hx))
    · rw [qtail i (by omega)]
      exact hg _ (by simp; omega) x hx

private theorem run_slides {n : ℕ} (hn : 2≤n) {S K : Finset V} {f : Fin n → V}
    (hm : MinimalSize G S) (hf : InducedPath G f) (hw : Window S K f)
    (no : NoPath G (n+2)) (k : ℕ) (hk : k≤n) :
    ∃ (T : Finset V) (q : Fin n → V),
      MinimalSize G T ∧ InducedPath G q ∧ Window T K q ∧ Gap G K q k := by
  induction k with
  | zero => exact ⟨S,f,hm,hf,hw,fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    obtain ⟨T,q,hT,hq,hW,hG⟩ := ih (by omega)
    exact slide hn hT hq hW hG no

private theorem all_gap {n : ℕ} (hn : 2≤n) {T K : Finset V} {q : Fin n → V}
    (hT : CD G T) (hw : Window T K q) (hg : Gap G K q n) : K=∅ := by
  let a : Fin n := ⟨0,by omega⟩
  let u : (T : Set V) := ⟨q a,(hw.1 _).mpr (Or.inr ⟨a,rfl⟩)⟩
  have prop : ∀ {s t : (T : Set V)}, (G.induce (T : Set V)).Walk s t →
      (∃ i,q i=s.val) → ∃ i,q i=t.val := by
    intro s t p
    induction p with
    | nil => exact id
    | @cons s t r e p ih =>
      rintro ⟨i,eq⟩
      apply ih
      rcases (hw.1 _).mp t.property with hv|hv
      · have edge : G.Adj s.val t.val := e
        exact (hg i i.isLt _ hv (eq.symm ▸ edge)).elim
      · exact hv
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let v : (T : Set V) := ⟨x,(hw.1 _).mpr (Or.inl hx)⟩
  obtain ⟨p⟩ := hT.1 u v
  obtain ⟨i,eq⟩ := prop p ⟨a,rfl⟩
  exact hw.2 i (eq.symm ▸ hx)

theorem connected_domination_decomposition (G : SimpleGraph V) (hc : G.Connected)
    (n : ℕ) (hn : 2≤n) (no : NoPath G (n+2)) :
    (∃ S, CD G S ∧ NoPathIn G S n) ∨
      ∃ H : Hole G (n+2), ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i) := by
  classical
  obtain ⟨S,hm⟩ := exists_minimalSize hc
  by_cases hs : NoPathIn G S n
  · exact Or.inl ⟨S,hm.1,hs⟩
  · obtain ⟨f,hf,hi⟩ := Classical.not_not.mp hs
    let K := S.filter (fun x => ¬∃ i, f i=x)
    have hw : Window S K f := by
      refine ⟨?_,?_⟩
      · intro x
        constructor
        · intro hx
          by_cases h : ∃ i,f i=x
          · exact Or.inr h
          · exact Or.inl (Finset.mem_filter.mpr ⟨hx,h⟩)
        · rintro (h|⟨i,rfl⟩)
          · exact (Finset.mem_filter.mp h).1
          · exact hi i
      · exact fun i h => (Finset.mem_filter.mp h).2 ⟨i,rfl⟩
    obtain ⟨T,q,hT,_,hW,hG⟩ := run_slides hn hm hf hw no n (le_refl _)
    have empty := all_gap hn hT.1 hW hG
    have spans : ∀ x∈S, ∃ i,f i=x := by
      intro x hx
      simpa [empty] using (hw.1 x).mp hx
    have no' := no_shorter_inside (n := n+1) (by omega) hm no
    obtain ⟨y,hy⟩ := private_first hn hm hf hi no'
    obtain ⟨z,hz⟩ := private_last hn hm hf hi no'
    obtain ⟨H,hcarry⟩ := cycle_of_private_tips hn hf hi hy hz no
    have carry : ∀ x∈S, ∃ j,H.c j=x := fun x hx => by
      obtain ⟨i,ei⟩ := spans x hx
      obtain ⟨j,ej⟩ := hcarry i
      exact ⟨j,ej.trans ei⟩
    refine Or.inr ⟨H,fun x hx => ?_⟩
    rcases hm.1.2 x with h|⟨v,hv,e⟩
    · obtain ⟨j,hj⟩ := carry x h
      exact (hx j hj.symm).elim
    · obtain ⟨j,hj⟩ := carry v hv
      exact ⟨j,hj.symm ▸ e⟩

end Graffiti133Camby
end OMA133_CambyCycleDecomp133



section OMA133_P8HeawoodCertBase
namespace Graffiti133P8Heawood
open Graffiti133NoFive

def edgeRel {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) : Prop :=
  (i.val,j.val) ∈ es ∨ (j.val,i.val) ∈ es

instance {n : ℕ} (es : List (ℕ × ℕ)) : DecidableRel (edgeRel (n:=n) es) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def edgeAnchor : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(0,7),(4,7),(0,8),(6,8)]

def edgeCore : List (ℕ × ℕ) :=
  edgeAnchor ++ [(1,9),(5,9),(2,10),(6,10),(7,11),(3,12),(8,12),(10,11)]

def edgeHeawood : List (ℕ × ℕ) := edgeCore ++ [(9,13),(11,13),(12,13)]

def Anchor : Fin 9 → Fin 9 → Prop := edgeRel edgeAnchor
instance : DecidableRel Anchor := inferInstanceAs (DecidableRel (edgeRel edgeAnchor))

def Core : Fin 13 → Fin 13 → Prop := edgeRel edgeCore
instance : DecidableRel Core := inferInstanceAs (DecidableRel (edgeRel edgeCore))

def Heawood : Fin 14 → Fin 14 → Prop := edgeRel edgeHeawood
instance : DecidableRel Heawood := inferInstanceAs (DecidableRel (edgeRel edgeHeawood))

def Profile (t : Fin 4) (i : Fin 9) : Bool :=
  decide (if t.val=0 then i.val=1 ∨ i.val=5 else
    if t.val=1 then i.val=2 ∨ i.val=6 else
    if t.val=2 then i.val=7 else i.val=3 ∨ i.val=8)

def ext {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i j : Fin (n+1)) : Prop :=
  if hi : i.val < n then
    if hj : j.val < n then R ⟨i.val,hi⟩ ⟨j.val,hj⟩ else b ⟨i.val,hi⟩=true
  else if hj : j.val < n then b ⟨j.val,hj⟩=true else False

instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (b : Fin n → Bool) :
    DecidableRel (ext R b) := by
  intro i j
  unfold ext
  split <;> split <;> infer_instance

@[simp] theorem ext_old {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i j : Fin n) : ext R b i.castSucc j.castSucc ↔ R i j := by
  simp [ext,i.isLt,j.isLt]

@[simp] theorem ext_from_old {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i : Fin n) : ext R b i.castSucc (Fin.last n) ↔ b i=true := by
  simp [ext,i.isLt]

@[simp] theorem ext_to_old {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i : Fin n) : ext R b (Fin.last n) i.castSucc ↔ b i=true := by
  simp [ext,i.isLt]

@[simp] theorem ext_last {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool) :
    ¬ext R b (Fin.last n) (Fin.last n) := by simp [ext]

def pairMask (j : Fin 4) (e : Bool) : Fin 10 → Bool := fun k =>
  if h : k.val < 9 then Profile j ⟨k.val,h⟩ else e

@[simp] theorem pairMask_old (j : Fin 4) (e : Bool) (k : Fin 9) :
    pairMask j e k.castSucc = Profile j k := by simp [pairMask,k.isLt]

@[simp] theorem pairMask_new (j : Fin 4) (e : Bool) : pairMask j e (Fin.last 9) = e := rfl

def AnchorPair (i j : Fin 4) (e : Bool) : Fin 11 → Fin 11 → Prop :=
  ext (ext Anchor (Profile i)) (pairMask j e)
instance (i j : Fin 4) (e : Bool) : DecidableRel (AnchorPair i j e) :=
  inferInstanceAs (DecidableRel (ext (ext Anchor (Profile i)) (pairMask j e)))

def AllowedPair (i j : Fin 4) (e : Bool) : Prop :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a=0 ∧ 1≤b ∧ e=false) ∨
  (a=1 ∧ b=2 ∧ e=true) ∨
  (a=1 ∧ b=3 ∧ e=false) ∨
  (a=2 ∧ (b=2 ∨ b=3 ∧ e=false))
instance (i j : Fin 4) (e : Bool) : Decidable (AllowedPair i j e) :=
  inferInstanceAs (Decidable (_ ∨ _))

def InjectiveFin {n m : ℕ} (p : Fin n → Fin m) : Prop :=
  ∀ i j, p i = p j → i=j
instance {n m : ℕ} (p : Fin n → Fin m) : Decidable (InjectiveFin p) :=
  inferInstanceAs (Decidable (∀ i j, p i=p j → i=j))

structure Good {n : ℕ} (R : Fin n → Fin n → Prop) : Prop where
  h4 : ∀ i j a b, i≠j → a≠b → R i a → R j a → R i b → R j b → False
  h5 : ∀ p : Fin 5 → Fin n, InjectiveFin p → (∀ i, R (p i) (p (i+1))) → False
  h8 : ∀ p : Fin 8 → Fin n, InjectiveFin p →
    (∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)) → False

inductive Cert (n : ℕ)
| pass
| four (i j a b : Fin n)
| five (p : Fin 5 → Fin n)
| eight (p : Fin 8 → Fin n)

def Cert.Valid {n : ℕ} (R : Fin n → Fin n → Prop) (s : Prop) : Cert n → Prop
| .pass => s
| .four i j a b => i≠j ∧ a≠b ∧ R i a ∧ R j a ∧ R i b ∧ R j b
| .five p => InjectiveFin p ∧ ∀ i, R (p i) (p (i+1))
| .eight p => InjectiveFin p ∧ ∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)

instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (s : Prop) [Decidable s] :
    DecidablePred (Cert.Valid R s) := by
  intro c
  cases c <;> unfold Cert.Valid <;> infer_instance

theorem Cert.sound {n : ℕ} {R : Fin n → Fin n → Prop} {s : Prop}
    (c : Cert n) (ok : c.Valid R s) (h : Good R) : s := by
  cases c with
  | pass => exact ok
  | four i j a b =>
    obtain ⟨ij,ab,e1,e2,e3,e4⟩ := ok
    exact (h.h4 i j a b ij ab e1 e2 e3 e4).elim
  | five p => exact (h.h5 p ok.1 ok.2).elim
  | eight p => exact (h.h8 p ok.1 ok.2).elim

end Graffiti133P8Heawood
end OMA133_P8HeawoodCertBase

section OMA133_P8ModelLift133
namespace Graffiti133Eighth
open SimpleGraph Graffiti133 Graffiti133P8Heawood Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}

structure Model (G : SimpleGraph V) (R : Fin n → Fin n → Prop) where
  f : Fin n → V
  inj : Function.Injective f
  adj (i j) : R i j ↔ G.Adj (f i) (f j)

namespace Model
variable {R : Fin n → Fin n → Prop} (M : Model G R)

def Fresh (v : V) := ∀ i, v ≠ M.f i

noncomputable def contacts (v : V) (i : Fin n) : Bool :=
  @decide (G.Adj v (M.f i)) (Classical.propDecidable _)

@[simp] theorem contacts_true (v : V) (i : Fin n) :
    M.contacts v i = true ↔ G.Adj v (M.f i) := by simp [contacts]

def extend (v : V) (hn : M.Fresh v) {B : Fin n → Bool}
    (hB : ∀ i, B i = true ↔ G.Adj v (M.f i)) : Model G (ext R B) where
  f := Fin.lastCases v M.f
  inj := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h
      exact (hn _ (by simpa using h)).elim
    · intro h
      exact (hn _ (by simpa using h.symm)).elim
    · intro h
      exact congrArg Fin.castSucc (M.inj (by simpa using h))
  adj := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [G.loopless]
    · simpa using hB j
    · simpa only [ext_from_old,Fin.lastCases_castSucc,Fin.lastCases_last,G.adj_comm] using hB i
    · simpa using M.adj i j

@[simp] theorem extend_f_old (v : V) (hn : M.Fresh v) {B : Fin n → Bool}
    (hB : ∀ i, B i = true ↔ G.Adj v (M.f i)) (i : Fin n) :
    (M.extend v hn hB).f i.castSucc = M.f i := by simp [extend]

@[simp] theorem extend_f_new (v : V) (hn : M.Fresh v) {B : Fin n → Bool}
    (hB : ∀ i, B i = true ↔ G.Adj v (M.f i)) :
    (M.extend v hn hB).f (Fin.last n) = v := by simp [extend]

end Model

end Graffiti133Eighth
end OMA133_P8ModelLift133

section OMA133_DominatingHex133
namespace Graffiti133DominatingHex
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Frame (G : SimpleGraph V) extends Hole G 6 where
  h4 : FourCycleFree G
  no8 : ¬∃ p : Fin 8 → V, InducedPath G p
  dom : ∀ x, Outside c x → ∃ i, G.Adj x (c i)

namespace Frame
variable (F : Frame G)

def Single (x : V) (i : Fin 6) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=i
def Double (x : V) (i : Fin 6) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=i ∨ j=i+1

def frontInd (i : Fin 3) : Fin 6 := i.castLE (by decide)
def Opp (x : V) (i : Fin 3) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=frontInd i ∨ j=frontInd i+3

def Near (x : V) : Prop := Outside F.c x ∧ ∃ i, G.Adj x (F.c i)
def Far (x : V) : Prop := Outside F.c x ∧ ∀ i, ¬G.Adj x (F.c i)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
private lemma allowed6 : ∀ b : Fin 6 → Bool,
    (∀ i, b i = true → b (i+2) = false) → (∃ i, b i = true) →
    (∃ i, ∀ j, b j=true ↔ j=i) ∨ (∃ i, ∀ j, b j=true ↔ j=i ∨ j=i+1) ∨
      (∃ i : Fin 3, ∀ j, b j=true ↔ j=frontInd i ∨ j=frontInd i+3) := by decide

private lemma step6 : ∀ i : Fin 6, Cyclic i (i+1) ∧ Cyclic (i+1) (i+2) ∧ i≠i+2 := by decide

theorem classify {x : V} (hx : F.Near x) :
    (∃ i, F.Single x i) ∨ (∃ i, F.Double x i) ∨ ∃ i, F.Opp x i := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  have sep (i : Fin 6) (h : b i=true) : b (i+2)=false := by
    cases he : b (i+2)
    · rfl
    · have t := step6 i
      have eq := F.h4 (F.c i) (F.c (i+2)) x (F.c (i+1))
        (fun e => t.2.2 (F.inj e)) ((bt _).mp h).symm ((bt _).mp he).symm
        ((F.adj _ _).mpr t.1) ((F.adj _ _).mpr t.2.1).symm
      exact (hx.1 _ eq).elim
  obtain ⟨i,hi⟩ := hx.2
  rcases allowed6 b sep ⟨i,(bt _).mpr hi⟩ with a | a | a
  · obtain ⟨j,hj⟩ := a
    exact Or.inl ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩
  · obtain ⟨j,hj⟩ := a
    exact Or.inr (Or.inl ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩)
  · obtain ⟨j,hj⟩ := a
    exact Or.inr (Or.inr ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩)

theorem contact_forbid {x y : V} (hx : Outside F.c x) (hy : Outside F.c y)
    (e : G.Adj x y) {i j : Fin 6} (ex : G.Adj x (F.c i)) (ey : G.Adj y (F.c j)) :
    ¬Cyclic i j := by
  intro ed
  have h := F.h4 x (F.c j) y (F.c i) (hx j) e ey.symm ex ((F.adj _ _).mpr ed).symm
  exact hy _ h

theorem stamp_uniq {x y z : V} {i : Fin 6} (hx : x ≠ F.c i)
    (ex : G.Adj x y) (ez : G.Adj x z) (no : ¬G.Adj y z)
    (hy : y = F.c i ∨ G.Adj y (F.c i)) (hz : z = F.c i ∨ G.Adj z (F.c i)) :
    y=z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hy.trans hz.symm
  · exact (no (hy.symm ▸ hz.symm)).elim
  · exact (no (hz.symm ▸ hy)).elim
  · exact F.h4 x (F.c i) y z hx ex hy.symm ez hz.symm


theorem exists_cycle {x : V} (hx : ¬Outside F.c x) : ∃ i, x=F.c i := by
  apply Classical.byContradiction
  intro no
  exact hx (fun i e => no ⟨i,e⟩)

theorem cycle_adj (i j : Fin 6) (h : Cyclic i j) : G.Adj (F.c i) (F.c j) :=
  (F.adj _ _).mpr h

private lemma cycle_path_at_most_two : ∀ i j : Fin 6, j≠i+3 →
    i=j ∨ Cyclic i j ∨ ∃ k, Cyclic i k ∧ Cyclic k j := by decide
private lemma cycle_path_three : ∀ i : Fin 6,
    Cyclic i (i+1) ∧ Cyclic (i+1) (i+2) ∧ Cyclic (i+2) (i+3) := by decide
private lemma cycle_neighbors : ∀ i j : Fin 6, Cyclic i j ↔ j=i+1 ∨ j=i+5 := by decide
private lemma cycle_distinct : ∀ i j : Fin 6, Cyclic i j → i≠j := by decide
private lemma cycle_step : ∀ i : Fin 6, Cyclic i (i+1) := by decide

theorem cycle_dist_two (hc : G.Connected) {i j : Fin 6} (h : j≠i+3) :
    G.dist (F.c i) (F.c j) ≤ 2 := by
  rcases cycle_path_at_most_two i j h with rfl | e | ⟨k,e1,e2⟩
  · simpa only [dist_self] using Nat.zero_le 2
  · rw [dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e)]
    decide
  · have L := hc.dist_triangle (u:=F.c i) (v:=F.c k) (w:=F.c j)
    rw [dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e1),
      dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e2)] at L
    exact L

theorem cycle_dist_three (hc : G.Connected) (i j : Fin 6) :
    G.dist (F.c i) (F.c j) ≤ 3 := by
  by_cases h : j=i+3
  · subst j
    have eq : i+2 ≠ i+3 := (by decide : ∀ i : Fin 6, i+2≠i+3) i
    have L := F.cycle_dist_two hc eq
    have tri := hc.dist_triangle (u:=F.c i) (v:=F.c (i+2)) (w:=F.c (i+3))
    rw [dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ (cycle_path_three i).2.2)] at tri
    omega
  · exact (F.cycle_dist_two hc h).trans (by decide)

private theorem radius_to (G : SimpleGraph V) (v : V) (k : ℕ) (h : ∀ w,G.dist v w≤k) :
    catalogueRadiusNat G ≤ k := by
  classical
  unfold catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist v) ∈ Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  have hs : Finset.univ.sup (G.dist v) ≤ k := Finset.sup_le_iff.mpr (fun w _ => h w)
  cases eq : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d =>
    have h' : d ≤ Finset.univ.sup (G.dist v) := by simpa [eq] using hl
    exact h'.trans hs

/- An opposite spoke supplies a catalogueRadiusNat-three center when C6 dominates. -/
theorem radius_three_of_opp (hc : G.Connected) {x : V} {i : Fin 3} (hx : F.Opp x i) :
    catalogueRadiusNat G ≤ 3 := by
  have all (j : Fin 6) : G.dist (F.c (frontInd i)) (F.c j)≤2 := by
    by_cases eq : j=frontInd i+3
    · subst j
      have h := hc.dist_triangle (u:=F.c (frontInd i)) (v:=x) (w:=F.c (frontInd i+3))
      rw [dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inl rfl)).symm,
        dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inr rfl))] at h
      exact h
    · exact F.cycle_dist_two hc eq
  apply radius_to G (F.c (frontInd i)) 3
  intro y
  by_cases out : Outside F.c y
  · obtain ⟨j,e⟩ := F.dom y out
    have hh := all j
    have h := hc.dist_triangle (u:=F.c (frontInd i)) (v:=F.c j) (w:=y)
    rw [dist_eq_one_iff_adj.mpr e.symm] at h
    omega
  · obtain ⟨j,rfl⟩ := F.exists_cycle out
    exact (all j).trans (by decide)

theorem only_single_double (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x : V}
    (out : Outside F.c x) : (∃ i,F.Single x i) ∨ (∃ i,F.Double x i) := by
  rcases F.classify ⟨out,F.dom x out⟩ with s | d | ⟨i,h⟩
  · exact Or.inl s
  · exact Or.inr d
  · exact (Nat.not_le_of_gt hr (F.radius_three_of_opp hc h)).elim

def Witness (x : V) (i : Fin 6) : Prop :=
  F.Single x i ∧ 3 < G.dist (F.c (i+3)) x

theorem exists_witness (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) (i : Fin 6) :
    ∃ x,F.Witness x i := by
  classical
  have wx : ∃ x, 3 < G.dist (F.c (i+3)) x := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_gt hr (radius_to G (F.c (i+3)) 3
      (fun x => Nat.le_of_not_gt (fun h => no ⟨x,h⟩)))
  obtain ⟨x,dx⟩ := wx
  have off : Outside F.c x := by
    intro j e
    exact Nat.not_le_of_gt dx (e.symm ▸ F.cycle_dist_three hc (i+3) j)
  have root (j : Fin 6) (e : G.Adj x (F.c j)) : j=i := by
    by_contra ne
    have test : ∀ i j : Fin 6, j≠i → j≠(i+3)+3 := by decide
    have d := F.cycle_dist_two hc (test i j ne)
    have tri := hc.dist_triangle (u:=F.c (i+3)) (v:=F.c j) (w:=x)
    rw [dist_eq_one_iff_adj.mpr e.symm] at tri
    omega
  obtain ⟨j,e⟩ := F.dom x off
  refine ⟨x,⟨off,fun k => ?_⟩,dx⟩
  exact ⟨root k,fun h => h.symm ▸ (root j e ▸ e)⟩

private lemma near_or_same : ∀ i j : Fin 6, ¬Cyclic i j → (j≠i+3) →
    ¬Cyclic (i+3) j → j=i := by decide

theorem witness_contact (hc : G.Connected) {x y : V} {i j : Fin 6}
    (wx : F.Witness x i) (oy : Outside F.c y) (a : G.Adj x y)
    (b : G.Adj y (F.c j)) : j=i := by
  have n1 := F.contact_forbid wx.1.1 oy a ((wx.1.2 i).mpr rfl) b
  have lo : G.dist (F.c (i+3)) (F.c j) ≤ 1 → False := by
    intro d
    have h := hc.dist_triangle (u:=F.c (i+3)) (v:=F.c j) (w:=y)
    have k := hc.dist_triangle (u:=F.c (i+3)) (v:=y) (w:=x)
    rw [dist_eq_one_iff_adj.mpr b.symm] at h
    rw [dist_eq_one_iff_adj.mpr a.symm] at k
    have far := wx.2
    omega
  have n2 : j≠i+3 := by
    intro e
    subst j
    exact lo (by simpa only [dist_self] using Nat.zero_le 1)
  have n3 : ¬Cyclic (i+3) j := fun e => lo (dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e)).le
  exact near_or_same i j n1 n2 n3

open Graffiti133P8Heawood
open Graffiti133Eighth

private def baseEdges : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11)]
private def Base : Fin 12 → Fin 12 → Prop := edgeRel baseEdges
private instance : DecidableRel Base := inferInstanceAs (DecidableRel (edgeRel baseEdges))
private def site (t : Fin 5) : Fin 6 := ![2,3,4,2,3] t
private def siteMask (t : Fin 5) (j : Fin 6) : Bool :=
  decide (j=site t ∨ (3≤t.val ∧ j=site t+1))
private def xMask (b : Bool) (i : Fin 12) : Bool :=
  if i.val=0 then true else if i.val=6 then b else false
private def yMask (t : Fin 5) (b : Bool) (i : Fin 13) : Bool :=
  if hi : i.val < 6 then siteMask t ⟨i.val,hi⟩
  else if i.val=12 then true
  else if t.val < 3 ∧ i.val=6+(site t).val then b else false
private def testModel (t : Fin 5) (a b : Bool) : Fin 14 → Fin 14 → Prop :=
  ext (ext Base (xMask a)) (yMask t b)
private instance (t : Fin 5) (a b : Bool) : DecidableRel (testModel t a b) :=
  inferInstanceAs (DecidableRel (ext (ext Base (xMask a)) (yMask t b)))

private def p8 (t : Fin 5) (a : Bool) : Fin 8 → Fin 14 :=
  match t.val with
  | 0 => if a then ![6,12,13,2,3,4,5,11] else ![6,0,12,13,2,3,4,10]
  | 1 => ![7,1,0,12,13,3,4,10]
  | 2 => if a then ![6,12,13,4,3,2,1,7] else ![6,0,12,13,4,3,2,8]
  | 3 => ![7,1,0,12,13,3,4,10]
  | _ => ![8,2,1,0,12,13,4,10]

private lemma test_cert : ∀ (t : Fin 5) (a b : Bool),
    (Cert.eight (p8 t a)).Valid (testModel t a b) False := by decide

private lemma base_cc : ∀ i j : Fin 6, Base (i.castAdd 6) (j.castAdd 6) ↔ Cyclic i j := by decide
private lemma base_cw : ∀ i j : Fin 6, Base (i.castAdd 6) (j.natAdd 6) ↔ i=j := by decide
private lemma base_wc : ∀ i j : Fin 6, Base (i.natAdd 6) (j.castAdd 6) ↔ j=i := by decide
private lemma base_ww : ∀ i j : Fin 6, ¬Base (i.natAdd 6) (j.natAdd 6) := by decide

private def baseModel (hc : G.Connected) (w : Fin 6 → V) (hw : ∀ i,F.Witness (w i) i) :
    Model G Base where
  f := fun i => @Fin.addCases 6 6 (fun _ => V) F.c w i
  inj := by
    intro i j
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j e
        exact congrArg (Fin.castAdd 6) (F.inj (by simpa only [Fin.addCases_left] using e))
      · intro j e
        exact ((hw j).1.1 i (by simpa only [Fin.addCases_left,Fin.addCases_right] using e.symm)).elim
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j e
        exact ((hw i).1.1 j (by simpa only [Fin.addCases_left,Fin.addCases_right] using e)).elim
      · intro j e
        have eq : w i=w j := by simpa only [Fin.addCases_right] using e
        exact congrArg (Fin.natAdd 6) ((hw j).1.2 i |>.mp (eq ▸ ((hw i).1.2 i).mpr rfl))
  adj := by
    intro i j
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j
        simpa only [Fin.addCases_left] using (base_cc i j).trans (F.adj i j).symm
      · intro j
        simp only [Fin.addCases_left,Fin.addCases_right]
        rw [G.adj_comm]
        exact (base_cw i j).trans ((hw j).1.2 i).symm
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j
        simpa only [Fin.addCases_left,Fin.addCases_right] using (base_wc i j).trans ((hw i).1.2 j).symm
      · intro j
        simp only [Fin.addCases_right]
        apply iff_of_false (base_ww i j)
        intro e
        have he : j=i := F.witness_contact hc (hw i) (hw j).1.1 e (((hw j).1.2 j).mpr rfl)
        subst j
        exact G.loopless.irrefl _ e

private lemma profile_case : ∀ b : Fin 6 → Bool,
    b 0=false → b 1=false → b 5=false →
    ((∃ i,∀ j,b j=true ↔ j=i) ∨ (∃ i,∀ j,b j=true ↔ j=i ∨ j=i+1)) →
    ∃ t : Fin 5, ∀ j,siteMask t j=b j := by decide

private theorem exterior_profile (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x y : V}
    (sx : F.Single x 0) (oy : Outside F.c y) (ed : G.Adj x y) (ny : ¬G.Adj y (F.c 0)) :
    ∃ t : Fin 5, ∀ j,siteMask t j=true ↔ G.Adj y (F.c j) := by
  classical
  let b (j : Fin 6) := decide (G.Adj y (F.c j))
  have bb (j : Fin 6) : b j=true ↔ G.Adj y (F.c j) := by simp [b]
  have np (j : Fin 6) (p : Cyclic 0 j) : b j=false := Bool.eq_false_iff.mpr (fun e =>
    F.contact_forbid sx.1 oy ed ((sx.2 _).mpr rfl) ((bb j).mp e) p)
  have sh : (∃ i,∀ j,b j=true ↔ j=i) ∨ (∃ i,∀ j,b j=true ↔ j=i ∨ j=i+1) := by
    rcases F.only_single_double hc hr oy with ⟨i,h⟩ | ⟨i,h⟩
    · exact Or.inl ⟨i,fun j => (bb j).trans (h.2 j)⟩
    · exact Or.inr ⟨i,fun j => (bb j).trans (h.2 j)⟩
  obtain ⟨t,h⟩ := profile_case b (Bool.eq_false_iff.mpr (fun e => ny ((bb _).mp e)))
    (np 1 (by decide)) (np 5 (by decide)) sh
  exact ⟨t,fun j => h j ▸ bb j⟩

private lemma profile_singleton_check : ∀ (t : Fin 5) (i : Fin 6),
    (∀ j,siteMask t j=true ↔ j=i) → t.val < 3 ∧ i=site t := by decide
private lemma mask_base_x : ∀ (a : Bool) (i : Fin 6), xMask a (i.castAdd 6)=decide (i=0) := by decide
private lemma mask_base_w : ∀ (a : Bool) (i : Fin 6), xMask a (i.natAdd 6)=(if i=0 then a else false) := by decide
private lemma mask_add_c : ∀ (t : Fin 5) (b : Bool) (i : Fin 6),
    yMask t b (i.castAdd 6).castSucc=siteMask t i := by decide
private lemma mask_add_w : ∀ (t : Fin 5) (b : Bool) (i : Fin 6),
    yMask t b (i.natAdd 6).castSucc=(if t.val < 3 ∧ i=site t then b else false) := by decide
private lemma mask_add_last : ∀ (t : Fin 5) (b : Bool), yMask t b (Fin.last 12)=true := by decide

/- A singleton in the catalogueRadiusNat-four geometry has no exterior edge to a
vertex that misses its anchor. The certificate is the 7 explicit P8s. -/
theorem singleton_neighbors_zero (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x y : V}
    (sx : F.Single x 0) (oy : Outside F.c y) (ed : G.Adj x y) : G.Adj y (F.c 0) := by
  classical
  apply Classical.byContradiction
  intro ny
  obtain ⟨t,ht⟩ := F.exterior_profile hc hr sx oy ed ny
  choose w hw using F.exists_witness hc hr
  let M := F.baseModel hc w hw
  have cMap (i : Fin 6) : M.f (i.castAdd 6)=F.c i := by simp only [M,baseModel,Fin.addCases_left]
  have wMap (i : Fin 6) : M.f (i.natAdd 6)=w i := by simp only [M,baseModel,Fin.addCases_right]
  have xoff (i : Fin 6) : x≠w i := by
    intro eq
    have ei : (0:Fin 6)=i := (hw i).1.2 0 |>.mp (eq ▸ ((sx.2 0).mpr rfl))
    obtain ⟨j,ej⟩ := F.dom y oy
    have eJ : j=i := F.witness_contact hc (eq.symm ▸ hw i) oy ed ej
    exact ny ((eJ.trans ei.symm) ▸ ej)
  have yoff (i : Fin 6) : y≠w i := by
    intro eq
    have ei : (0:Fin 6)=i := F.witness_contact hc (eq.symm ▸ hw i) sx.1 ed.symm ((sx.2 0).mpr rfl)
    exact ny (ei.symm ▸ (eq.symm ▸ ((hw i).1.2 i).mpr rfl))
  let a := decide (G.Adj x (w 0))
  let b := decide (G.Adj y (w (site t)))
  have xFresh : M.Fresh x := by
    intro i
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro j; rw [cMap]; exact sx.1 j
    · intro j; rw [wMap]; exact xoff j
  have xHit (i : Fin 12) : xMask a i=true ↔ G.Adj x (M.f i) := by
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro j; rw [cMap,mask_base_x,decide_eq_true_eq,sx.2]
    · intro j
      rw [wMap,mask_base_w]
      by_cases eq : j=0
      · subst j; simp [a]
      · have ee : ¬G.Adj x (w j) := fun e => eq
          (F.witness_contact hc (hw j) sx.1 e.symm ((sx.2 0).mpr rfl)).symm
        simp [eq,ee]
  let T := M.extend x xFresh xHit
  have yFresh : T.Fresh y := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [T,Model.extend_f_new] using ed.ne.symm
    · rw [show T.f j.castSucc=M.f j from M.extend_f_old x xFresh xHit j]
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro i; rw [cMap]; exact oy i
      · intro i; rw [wMap]; exact yoff i
  have yHit (i : Fin 13) : yMask t b i=true ↔ G.Adj y (T.f i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [mask_add_last,T,Model.extend_f_new,ed.symm,iff_true]
    · rw [show T.f j.castSucc=M.f j from M.extend_f_old x xFresh xHit j]
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro i; rw [cMap,mask_add_c]; exact ht i
      · intro i
        rw [wMap,mask_add_w]
        by_cases ok : t.val < 3 ∧ i=site t
        · have e := ok.2
          rw [if_pos ok,e]
          simp [b]
        · have no : ¬G.Adj y (w i) := by
            intro yW
            have loc (j : Fin 6) (ej : G.Adj y (F.c j)) : j=i :=
              F.witness_contact hc (hw i) oy yW.symm ej
            obtain ⟨j,e⟩ := F.dom y oy
            have snd : ∀ j,siteMask t j=true ↔ j=i :=
              fun j => ⟨fun h => loc j ((ht j).mp h),fun h => (ht j).mpr (h.symm ▸ (loc _ e ▸ e))⟩
            exact ok (profile_singleton_check t i snd)
          simp [ok,no]
  let U := T.extend y yFresh yHit
  have cv := test_cert t a b
  apply F.no8
  exact ⟨U.f ∘ p8 t a,U.inj.comp (fun {_ _} => cv.1 _ _),
    fun i j h => (U.adj _ _).symm.trans (cv.2 _ _ h)⟩

private lemma rotate_inj (a : Fin 6) : Function.Injective (fun j : Fin 6 => a+j) := by
  intro u v h
  have h' : ∀ a u v : Fin 6, a+u=a+v → u=v := by decide
  exact h' a u v h
private lemma rotate_rel : ∀ a i j : Fin 6, Cyclic (a+i) (a+j) ↔ Cyclic i j := by decide
private lemma rotate_surj : ∀ a j : Fin 6, ∃ i, a+i=j := by decide
private lemma rotate_center : ∀ a j : Fin 6, a+j=a ↔ j=0 := by decide

private def rotated (a : Fin 6) : Frame G where
  c := fun j => F.c (a+j)
  inj := F.inj.comp (rotate_inj a)
  adj i j := (F.adj _ _).trans (rotate_rel _ _ _)
  h4 := F.h4
  no8 := F.no8
  dom := by
    intro x out
    have off (j : Fin 6) : x≠F.c j := by
      obtain ⟨i,hi⟩ := rotate_surj a j
      exact hi ▸ out i
    obtain ⟨j,e⟩ := F.dom x off
    obtain ⟨i,hi⟩ := rotate_surj a j
    exact ⟨i,hi.symm ▸ e⟩

theorem singleton_neighbors (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x y : V} {i : Fin 6}
    (sx : F.Single x i) (oy : Outside F.c y) (exy : G.Adj x y) : G.Adj y (F.c i) := by
  let H := F.rotated i
  have hs : H.Single x 0 := by
    refine ⟨fun j => sx.1 _,fun j => ?_⟩
    change G.Adj x (F.c (i+j)) ↔ j=0
    exact (sx.2 _).trans (rotate_center _ _)
  have hy : Outside H.c y := fun j => oy _
  have h := H.singleton_neighbors_zero hc hr hs hy exy
  change G.Adj y (F.c (i+0)) at h
  simpa using h

theorem local_single_bound (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x : V} {i : Fin 6}
    (hx : F.Single x i) : localIndependence G x≤1 := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  have seat (u : V) (hu : u∈A) : u=F.c i ∨ G.Adj u (F.c i) := by
    by_cases off : Outside F.c u
    · exact Or.inr (F.singleton_neighbors hc hr hx off (hN _ hu))
    · obtain ⟨j,rfl⟩ := F.exists_cycle off
      exact Or.inl (congrArg F.c ((hx.2 j).mp (hN _ hu)))
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact F.stamp_uniq (hx.1 i) (hN _ ha) (hN _ hb) (hI _ ha _ hb) (seat _ ha) (seat _ hb)

private lemma double_seats : ∀ i j : Fin 6, ¬Cyclic i j → ¬Cyclic (i+1) j →
    j=i+3 ∨ j=i+4 := by decide

theorem local_double_bound {x : V} {i : Fin 6} (hx : F.Double x i) :
    localIndependence G x≤3 := by
  classical
  obtain ⟨A,hA,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) x
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let T : Finset (Fin 6) := {i,i+3,i+4}
  have seat (y : V) (hy : y∈A) : ∃ j ∈ T, y=F.c j ∨ G.Adj y (F.c j) := by
    have e := hN _ hy
    by_cases out : Outside F.c y
    · obtain ⟨j,hj⟩ := F.dom y out
      have hj1 := F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inl rfl)) hj
      have hj2 := F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inr rfl)) hj
      rcases double_seats i j hj1 hj2 with rfl | rfl
      · exact ⟨i+3,by simp [T],Or.inr hj⟩
      · exact ⟨i+4,by simp [T],Or.inr hj⟩
    · obtain ⟨j,rfl⟩ := F.exists_cycle out
      refine ⟨i,by simp [T],?_⟩
      rcases (hx.2 j).mp e with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ((F.adj _ _).mpr (cycle_step i)).symm
  let f (y : V) := if h : y∈A then Classical.choose (seat y h) else i
  have hs {y : V} (h : y∈A) : f y∈T ∧ (y=F.c (f y) ∨ G.Adj y (F.c (f y))) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (seat y h)
  have inj : Set.InjOn f (↑A : Set V) := by
    intro y hy z hz he
    exact F.stamp_uniq (hx.1 (f y)) (hN _ hy) (hN _ hz) (hI _ hy _ hz)
      (hs hy).2 (he.symm ▸ (hs hz).2)
  have hT : T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact eq ▸ (Finset.card_le_card_of_injOn f (fun _ h => (hs h).1) inj).trans hT

private def Stamp (y : V) (j : Fin 6) : Prop :=
  y = F.c j ∨ (Outside F.c y ∧ G.Adj y (F.c j))

private theorem stamp_single {x y z : V} {j : Fin 6} (hne : x ≠ F.c j)
    (ey : G.Adj x y) (ez : G.Adj x z) (no : ¬G.Adj y z)
    (sy : F.Stamp y j) (sz : F.Stamp z j) : y = z := by
  refine F.stamp_uniq hne ey ez no ?_ ?_
  · exact sy.imp id (fun h => h.2)
  · exact sz.imp id (fun h => h.2)

private noncomputable def singleSite (F : Frame G) (i : Fin 6) : Finset V := by
  classical exact Finset.univ.filter (fun x => F.Single x i)

private lemma site_mem (F : Frame G) {i : Fin 6} {x : V} :
    x ∈ singleSite F i ↔ F.Single x i := by
  classical simp [singleSite]

private theorem local_cycle_bound (F : Frame G) (hc : G.Connected)
    (hr : 3 < catalogueRadiusNat G) (i : Fin 6) :
    localIndependence G (F.c i) ≤ 2 + (singleSite F i).card := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let B := A \ singleSite F i
  let seats : Finset (Fin 6) := {i+1,i+5}
  have label (w : V) (hw : w ∈ B) : ∃ j, Cyclic i j ∧ F.Stamp w j := by
    have e := hN w (Finset.mem_sdiff.mp hw).1
    by_cases out : Outside F.c w
    · rcases F.only_single_double hc hr out with ⟨j,hj⟩ | ⟨j,hj⟩
      · have he := (hj.2 i).mp e.symm
        exact ((Finset.mem_sdiff.mp hw).2 ((site_mem F).mpr (he.symm ▸ hj))).elim
      · rcases (hj.2 i).mp e.symm with he | he
        · have m : Cyclic i (j+1) := (cycle_neighbors _ _).mpr (Or.inl (by rw [he]))
          exact ⟨j+1,m,Or.inr ⟨out,(hj.2 _).mpr (Or.inr rfl)⟩⟩
        · have m : Cyclic i j := (cyclic_symm _ _).mpr ((cycle_neighbors _ _).mpr (Or.inl he))
          exact ⟨j,m,Or.inr ⟨out,(hj.2 _).mpr (Or.inl rfl)⟩⟩
    · obtain ⟨j,hj⟩ : ∃ j, w = F.c j := by
        apply Classical.byContradiction
        intro no
        exact out (fun j eq => no ⟨j,eq⟩)
      exact ⟨j,(F.adj _ _).mp (hj ▸ e),Or.inl hj⟩
  let f (w : V) := if hw : w ∈ B then Classical.choose (label w hw) else i
  have fs (w : V) (hw : w ∈ B) : Cyclic i (f w) ∧ F.Stamp w (f w) := by
    simpa only [f,dif_pos hw] using Classical.choose_spec (label w hw)
  have hf (w : V) (hw : w ∈ B) : f w ∈ seats := by
    simpa [seats] using (cycle_neighbors _ _).mp (fs w hw).1
  have inj : Set.InjOn f (↑B : Set V) := by
    intro y hy z hz e
    have hyA := (Finset.mem_sdiff.mp hy).1
    have hzA := (Finset.mem_sdiff.mp hz).1
    have ne : F.c i ≠ F.c (f y) := F.inj.ne (cycle_distinct _ _ (fs y hy).1)
    exact F.stamp_single ne (hN _ hyA) (hN _ hzA) (hI _ hyA _ hzA)
      (fs y hy).2 (e.symm ▸ (fs z hz).2)
  have cb : B.card ≤ 2 := (Finset.card_le_card_of_injOn f hf inj).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  have hInt := Finset.card_le_card (show A ∩ singleSite F i ⊆ singleSite F i from Finset.inter_subset_right)
  have hC : B.card + (A ∩ singleSite F i).card = A.card := Finset.card_sdiff_add_card_inter A _
  omega


private noncomputable def singles (F : Frame G) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ i, F.Single x i)

private lemma singles_iff (F : Frame G) (x : V) :
    x ∈ singles F ↔ ∃ i, F.Single x i := by classical simp [singles]

private noncomputable def core (F : Frame G) : Finset V := by
  classical
  exact (Finset.univ : Finset (Fin 6)).image F.c

private noncomputable def fSite (F : Frame G) (x : V) : Fin 6 := by
  classical exact if h : ∃ i, F.Single x i then Classical.choose h else 0

private theorem sum_sites (F : Frame G) : (∑ i, (singleSite F i).card) = (singles F).card := by
  classical
  have fiber (i : Fin 6) : singleSite F i = (singles F).filter (fun x => fSite F x = i) := by
    ext x
    rw [site_mem,Finset.mem_filter]
    have fvalid (h : x ∈ singles F) : F.Single x (fSite F x) := by
      have q := (singles_iff F x).mp h
      unfold fSite
      rw [dif_pos q]
      exact Classical.choose_spec q
    refine ⟨?_,fun ⟨h,he⟩ => he ▸ fvalid h⟩
    intro h
    have hS := (singles_iff F x).mpr ⟨i,h⟩
    exact ⟨hS,(h.2 _).mp (((fvalid hS).2 _).mpr rfl)⟩
  simpa only [fiber] using
    (Finset.card_eq_sum_card_fiberwise (s:=singles F) (t:=Finset.univ)
      (f:=fSite F) (fun _ _ => Finset.mem_univ _)).symm

private noncomputable def charge (F : Frame G) (x : V) : ℕ := by
  classical exact ∑ i : Fin 6, if x = F.c i then (singleSite F i).card else 0

private noncomputable def fee (F : Frame G) (x : V) : ℕ := by
  classical exact if x ∈ core F ∪ singles F then 1 else 0

/- A dominating induced hexagon imposes a strict density bound in the
ordinary-C4-free induced-P8-free class at catalogueRadiusNat at least four: sum of local independence plus six is at
most three times the order. -/
theorem hex_budget (F : Frame G) (conn : G.Connected) (hr : 3 < catalogueRadiusNat G) :
    (∑ x, localIndependence G x) + 6 ≤ 3 * Fintype.card V := by
  classical
  have pointwise (x : V) : localIndependence G x + fee F x ≤ 3 + charge F x := by
    by_cases out : Outside F.c x
    · have b : fee F x ≤ 1 := by
        unfold fee
        split <;> omega
      rcases F.only_single_double conn hr out with ⟨i,h⟩ | ⟨i,h⟩
      · have l := F.local_single_bound conn hr h
        omega
      · have l := F.local_double_bound h
        have zz : fee F x=0 := by
          unfold fee
          apply if_neg
          intro hmem
          rcases Finset.mem_union.mp hmem with cc | ss
          · obtain ⟨j,_,he⟩ := Finset.mem_image.mp cc
            exact out j he.symm
          · obtain ⟨j,hj⟩ := (singles_iff F x).mp ss
            have q : i=j := (hj.2 _).mp ((h.2 _).mpr (Or.inl rfl))
            have r : i+1=j := (hj.2 _).mp ((h.2 _).mpr (Or.inr rfl))
            exact (by decide : ∀ i : Fin 6, i≠i+1) i (q.trans r.symm)
        omega
    · obtain ⟨i,e⟩ : ∃ i, x = F.c i := by
        apply Classical.byContradiction
        intro no
        exact out fun j e => no ⟨j,e⟩
      have hL := local_cycle_bound F conn hr i
      rw [← e] at hL
      have hl : (singleSite F i).card ≤ charge F x := by
        have hh := Finset.single_le_sum (f := fun j : Fin 6 =>
          if x = F.c j then (singleSite F j).card else 0) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
        simpa [charge,e] using hh
      have b : fee F x ≤ 1 := by
        unfold fee
        split <;> omega
      omega
  have disj : Disjoint (core F) (singles F) := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := (singles_iff F x).mp hs
    exact hi.1 a e.symm
  have hc : (core F).card = 6 := by
    unfold core
    rw [Finset.card_image_of_injective _ F.inj]
    simp
  have hfee : (∑ x, fee F x) = 6+(singles F).card := by
    have hF : (Finset.univ : Finset V).filter (fun x => x ∈ core F ∪ singles F) = core F ∪ singles F := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [fee,Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,nsmul_eq_mul,
      Nat.cast_id,mul_one,mul_zero,add_zero,hF,Finset.card_union_of_disjoint disj,hc]
  have hcharge : (∑ x, charge F x) = (singles F).card := by
    unfold charge
    rw [Finset.sum_comm]
    simp [sum_sites F]
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun x _ => pointwise x)
  have hu : (∑ x, localIndependence G x) + (6+(singles F).card) ≤
      3*Fintype.card V + (singles F).card := by
    simpa [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hfee,hcharge,
      Nat.mul_comm] using h
  omega

private def path6 (i : Fin 6) (positive : Bool) : Fin 6 → Fin 7 :=
  ![6,i.castSucc,(i+(if positive then 1 else 5)).castSucc,
    (i+(if positive then 2 else 4)).castSucc,(i+3).castSucc,
    (i+(if positive then 4 else 2)).castSucc]

private lemma normal6 : ∀ b : Fin 6 → Bool,
    ((∃ i, ∀ j,b j=true ↔ j=i) ∨ (∃ i, ∀ j,b j=true ↔ j=i ∨ j=i+1)) →
    ∃ i pos,
      (∀ a c : Fin 6,path6 i pos a=path6 i pos c → a=c) ∧
      (∀ a c : Fin 6,a < c → (ext (@Cyclic 6) b (path6 i pos a) (path6 i pos c) ↔ a.val+1=c.val)) ∧
      (∀ a : Fin 6,0 < a.val → (path6 i pos a).val < 6) := by decide


theorem P6_of_single_or_double {x : V} (hx : Outside F.c x)
    (kind : (∃ i, F.Single x i) ∨ ∃ i, F.Double x i) :
    ∃ p : Fin 6 → V, InducedPath G p := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  have shape : (∃ i, ∀ j,b j=true ↔ j=i) ∨ (∃ i,∀ j,b j=true ↔ j=i ∨ j=i+1) := by
    rcases kind with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i,fun j => (bt j).trans (hi.2 j)⟩
    · exact Or.inr ⟨i,fun j => (bt j).trans (hi.2 j)⟩
  obtain ⟨i,pos,hi,he,_⟩ := normal6 b shape
  let M : Model G (@Cyclic 6) := ⟨F.c,F.inj,fun i j => (F.adj i j).symm⟩
  let T := M.extend x hx bt
  exact ⟨T.f ∘ path6 i pos,T.inj.comp (fun {_ _} => hi _ _),
    fun i j h => (T.adj _ _).symm.trans (he _ _ h)⟩

private lemma opp_near_site : ∀ a : Fin 6, ∀ b : Fin 3,
    ∃ j : Fin 6, (j=frontInd b ∨ j=frontInd b+3) ∧ (a=j ∨ Cyclic a j) := by decide

theorem radius_two_of_all_opp (hc : G.Connected)
    (every : ∀ x,Outside F.c x → ∃ i,F.Opp x i)
    {x : V} {i : Fin 3} (hx : F.Opp x i) : catalogueRadiusNat G≤2 := by
  let a := frontInd i
  have all (j : Fin 6) : G.dist (F.c a) (F.c j)≤2 := by
    by_cases eq : j=a+3
    · subst j
      have h := hc.dist_triangle (u:=F.c a) (v:=x) (w:=F.c (a+3))
      rw [dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inl rfl)).symm,
        dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inr rfl))] at h
      exact h
    · exact F.cycle_dist_two hc eq
  apply radius_to G (F.c a) 2
  intro y
  by_cases out : Outside F.c y
  · obtain ⟨i,ho⟩ := every y out
    obtain ⟨j,site,near⟩ := opp_near_site a i
    have hit := (ho.2 j).mpr site
    have nearDist : G.dist (F.c a) (F.c j)≤1 := by
      rcases near with eq | e
      · rw [eq,dist_self]
        exact Nat.zero_le _
      · exact (dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e)).le
    have tri := hc.dist_triangle (u:=F.c a) (v:=F.c j) (w:=y)
    rw [dist_eq_one_iff_adj.mpr hit.symm] at tri
    omega
  · obtain ⟨j,rfl⟩ := F.exists_cycle out
    exact all j

/- A dominating C6 in a P6-free C4-free connected graph either spans or
provides a center of catalogueRadiusNat at most two, even when C5 is permitted. -/
theorem P6free_hex_radius_two_or_spans (hc : G.Connected)
    (no6 : ¬∃ p : Fin 6 → V, InducedPath G p) :
    catalogueRadiusNat G≤2 ∨ Function.Surjective F.c := by
  classical
  by_cases sur : Function.Surjective F.c
  · exact Or.inr sur
  · have out : ∃ x,Outside F.c x := by
      apply Classical.byContradiction
      intro no
      apply sur
      intro x
      have e : ¬Outside F.c x := fun h => no ⟨x,h⟩
      obtain ⟨i,he⟩ := F.exists_cycle e
      exact ⟨i,he.symm⟩
    have every (x : V) (h : Outside F.c x) : ∃ i,F.Opp x i := by
      rcases F.classify ⟨h,F.dom x h⟩ with s | d | opp
      · exact (no6 (F.P6_of_single_or_double h (Or.inl s))).elim
      · exact (no6 (F.P6_of_single_or_double h (Or.inr d))).elim
      · exact opp
    obtain ⟨x,hx⟩ := out
    obtain ⟨i,hi⟩ := every x hx
    exact Or.inl (F.radius_two_of_all_opp hc every hi)



end Frame

theorem dominating_hex_radius_or_strict_density (H : Hole G 6) (hc : G.Connected)
    (h4 : FourCycleFree G) (h8 : ¬∃ p : Fin 8 → V, InducedPath G p)
    (dom : ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i)) :
    catalogueRadiusNat G ≤ 3 ∨ (∑ x, localIndependence G x) + 6 ≤ 3 * Fintype.card V := by
  by_cases hr : catalogueRadiusNat G≤3
  · exact Or.inl hr
  · let F : Frame G := ⟨H,h4,h8,dom⟩
    exact Or.inr (F.hex_budget hc (Nat.lt_of_not_ge hr))

end Graffiti133DominatingHex
end OMA133_DominatingHex133

section OMA133_DominatingOctagonAllowFive133
namespace Graffiti133Eighth
open SimpleGraph Graffiti133 Graffiti133NoFive Graffiti133P8Heawood Finset
private abbrev Ring : Fin 8 → Fin 8 → Prop := Cyclic
def OctWide (i j : Fin 8) : Prop := j=i+3 ∨ j=i+4 ∨ j=i+5
instance : DecidableRel OctWide := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
private def One (i k : Fin 8) : Bool := decide (k=i)
private def Two (i j k : Fin 8) : Bool := decide (k=i ∨ k=j)
private lemma common : ∀ i j : Fin 8, i≠j → ¬Ring i j → ¬OctWide i j →
    ∃ k,Ring i k ∧ Ring j k := by decide
private lemma noTri : ∀ i j k : Fin 8, Ring i j → Ring i k → Ring j k → False := by decide
private lemma sides : ∀ i j : Fin 8, Ring i j → j=i+1 ∨ j=i+7 := by decide
private def plus (i : Fin 8) : Fin 8 → Fin 9 :=
  ![Fin.last 8,i.castSucc,(i+1).castSucc,(i+2).castSucc,(i+3).castSucc,
    (i+4).castSucc,(i+5).castSucc,(i+6).castSucc]
private def minus (i : Fin 8) : Fin 8 → Fin 9 :=
  ![Fin.last 8,i.castSucc,(i+7).castSucc,(i+6).castSucc,(i+5).castSucc,
    (i+4).castSucc,(i+3).castSucc,(i+2).castSucc]
private lemma p1 : ∀ i, (Cert.eight (plus i)).Valid (ext Ring (One i)) False := by decide
private lemma p2 : ∀ i, (Cert.eight (minus i)).Valid (ext Ring (Two i (i+1))) False := by decide
private lemma p3 : ∀ i, (Cert.eight (plus i)).Valid (ext Ring (Two i (i+7))) False := by decide

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
private def wideModel (H : Hole G 8) : Model G (@Cyclic 8) :=
  ⟨H.c,H.inj,fun i j => (H.adj i j).symm⟩
theorem outside_octagon_wide_pair (H : Hole G 8) (h4 : FourCycleFree G)
    (h8 : ¬∃ p : Fin 8 → V, InducedPath G p)
    {x : V} (out : Outside H.c x) (contact : ∃ i, G.Adj x (H.c i)) :
    ∃ i j, OctWide i j ∧ G.Adj x (H.c i) ∧ G.Adj x (H.c j) := by
  classical
  apply Classical.byContradiction
  intro no
  let M := wideModel H
  let b := M.contacts x
  have tr (i) : b i=true ↔ G.Adj x (H.c i) := M.contacts_true x i
  have narrow (i j : Fin 8) (ij : i≠j) (ai : b i=true) (aj : b j=true) : Ring i j := by
    by_contra ni
    obtain ⟨k,ik,jk⟩ := common i j ij ni (fun w => no ⟨i,j,w,(tr _).mp ai,(tr _).mp aj⟩)
    exact out k (h4 _ _ _ _ (H.inj.ne ij) ((tr _).mp ai).symm ((tr _).mp aj).symm
      ((H.adj _ _).mpr ik) ((H.adj _ _).mpr jk))
  have rule (p : Fin 8 → Fin 9) (ok : (Cert.eight p).Valid (ext Ring b) False) : False := by
    let N := M.extend x out tr
    have inj : InjectiveFin p := ok.1
    exact h8 ⟨N.f ∘ p,N.inj.comp (fun {_ _} => inj _ _),
      fun i j lt => (N.adj _ _).symm.trans (ok.2 i j lt)⟩
  obtain ⟨i,ei⟩ := contact
  have bi := (tr i).mpr ei
  by_cases other : ∃ j, i≠j ∧ b j=true
  · obtain ⟨j,ij,bj⟩ := other
    have all (k) (hk : b k=true) : k=i ∨ k=j := by
      by_contra ne
      push Not at ne
      exact noTri i j k (narrow i j ij bi bj)
        (narrow i k ne.1.symm bi hk) (narrow j k ne.2.symm bj hk)
    have eq : b=Two i j := by
      funext k
      by_cases hk : k=i ∨ k=j
      · rw [show Two i j k=true by simp [Two,hk]]
        rcases hk with rfl | rfl <;> assumption
      · cases bk : b k
        · simp [Two,hk]
        · exact (hk (all _ bk)).elim
    rcases sides i j (narrow i j ij bi bj) with h | h
    · apply rule (minus i)
      rw [eq,h]
      exact p2 i
    · apply rule (plus i)
      rw [eq,h]
      exact p3 i
  · have eq : b=One i := by
      funext k
      by_cases h : k=i
      · simpa [One,h] using (h.symm ▸ bi : b k=true)
      · cases hk : b k
        · simp [One,h]
        · exact (other ⟨k,fun e => h e.symm,hk⟩).elim
    apply rule (plus i)
    rw [eq]
    exact p1 i

private def Reach {n : ℕ} (R : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
| 0,i,j => i=j
| k+1,i,j => i=j ∨ ∃ u,R i u ∧ Reach R k u j
private instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (k : ℕ) :
    DecidableRel (Reach R k) := by
  induction k with
  | zero => intro i j; exact inferInstanceAs (Decidable (i=j))
  | succ k ih =>
    intro i j
    letI : DecidableRel (Reach R k) := ih
    exact inferInstanceAs (Decidable (i=j ∨ ∃ u,R i u ∧ Reach R k u j))
private lemma shortcut : ∀ i j : Fin 8, OctWide i j → ∀ k : Fin 8,
    Reach (ext Ring (Two i j)) 3 i.castSucc k.castSucc := by decide
private lemma close_site : ∀ c i j : Fin 8, OctWide i j → Reach Ring 2 c i ∨ Reach Ring 2 c j := by decide

private theorem dist_le_reach {n : ℕ} {R : Fin n → Fin n → Prop} (f : Fin n → V)
    (edges : ∀ i j, R i j → G.Adj (f i) (f j)) (hc : G.Connected)
    {k : ℕ} {i j : Fin n} (p : Reach R k i j) : G.dist (f i) (f j) ≤ k := by
  induction k generalizing i j with
  | zero =>
    change i=j at p
    subst j
    simp
  | succ k ih =>
    change i=j ∨ ∃ u,R i u ∧ Reach R k u j at p
    rcases p with rfl | ⟨u,e,r⟩
    · simp [dist_self]
    · have old := ih r
      have tri := hc.dist_triangle (u:=f i) (v:=f u) (w:=f j)
      rw [dist_eq_one_iff_adj.mpr (edges _ _ e)] at tri
      omega

private theorem ext_subset {a b : Fin 8 → Bool}
    (sub : ∀ i,a i=true → b i=true) (i j : Fin 9) :
    ext Ring a i j → ext Ring b i j := by
  refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
  · intro no
    exact (ext_last Ring a no).elim
  · simpa only [ext_to_old] using sub l
  · simpa only [ext_from_old] using sub k
  · simp

private theorem radius_bound (G : SimpleGraph V) (v : V) {k : ℕ} (h : ∀ w,G.dist v w ≤ k) :
    Graffiti133.catalogueRadiusNat G ≤ k := by
  classical
  unfold Graffiti133.catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist v) ∈ Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  have ht : Finset.univ.sup (G.dist v) ≤ k := Finset.sup_le_iff.mpr (fun w _ => h w)
  cases hmin : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d => exact (show d ≤ Finset.univ.sup (G.dist v) by simpa [hmin, Option.getD] using hl).trans ht

theorem radius_le_three_or_spans_of_dominating_octagon_allow_five (H : Hole G 8) (hc : G.Connected)
    (h4 : FourCycleFree G) (h8 : ¬∃ p : Fin 8 → V, InducedPath G p)
    (dom : ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i)) :
    Graffiti133.catalogueRadiusNat G ≤ 3 ∨ Function.Surjective H.c := by
  classical
  by_cases sur : Function.Surjective H.c
  · exact Or.inr sur
  have fresh : ∃ x, Outside H.c x := by
    by_contra none
    apply sur
    intro x
    by_contra bad
    exact none ⟨x,fun i ei => bad ⟨i,ei.symm⟩⟩
  obtain ⟨x,out⟩ := fresh
  obtain ⟨i,j,wide,e1,e2⟩ := outside_octagon_wide_pair H h4 h8 out (dom x out)
  let M := wideModel H
  let N := M.extend x out (M.contacts_true x)
  have sub (k : Fin 8) (e : Two i j k=true) : M.contacts x k=true := by
    rcases (show k=i ∨ k=j by simpa [Two] using e) with rfl | rfl
    · exact (M.contacts_true _ _).mpr e1
    · exact (M.contacts_true _ _).mpr e2
  apply Or.inl
  apply radius_bound G (H.c i)
  intro v
  by_cases on : ∃ j, H.c j=v
  · obtain ⟨k,rfl⟩ := on
    have le := dist_le_reach N.f (fun a b e => (N.adj a b).mp (ext_subset sub a b e)) hc (shortcut i j wide k)
    simpa [N,M,wideModel] using le
  · have outv : Outside H.c v := fun j e => on ⟨j,e.symm⟩
    obtain ⟨a,b,ab,ea,eb⟩ := outside_octagon_wide_pair H h4 h8 outv (dom v outv)
    have close (t : Fin 8) (p : Reach Ring 2 i t) (e : G.Adj v (H.c t)) : G.dist (H.c i) v ≤ 3 := by
      have le := dist_le_reach H.c (fun a b => (H.adj a b).mpr) hc p
      have tri := hc.dist_triangle (u:=H.c i) (v:=H.c t) (w:=v)
      rw [dist_eq_one_iff_adj.mpr e.symm] at tri
      omega
    rcases close_site i a b ab with l | r
    · exact close a l ea
    · exact close b r eb

end Graffiti133Eighth
end OMA133_DominatingOctagonAllowFive133

section OMA133_FinalEight133
namespace Graffiti133FinalEight
open SimpleGraph Graffiti133 Graffiti133Camby Graffiti133NoFive Graffiti133Revisit Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem center_exists (G : SimpleGraph V) (hc : G.Connected) :
    ∃ v, ∀ x, G.dist v x ≤ catalogueRadiusNat G := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  let E (x : V) := Finset.univ.sup (G.dist x)
  let A := Finset.univ.image E
  have hA : A.Nonempty := ⟨E v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨c,_,he⟩ := Finset.mem_image.mp (Finset.min'_mem A hA)
  have hr : catalogueRadiusNat G = A.min' hA := by
    unfold catalogueRadiusNat
    change A.min.getD 0 = _
    rw [← Finset.coe_min' hA]
    rfl
  exact ⟨c,fun x => hr.symm ▸ he ▸ Finset.le_sup (f := G.dist c) (Finset.mem_univ x)⟩

private theorem radius_to (G : SimpleGraph V) (v : V) (k : ℕ) (h : ∀ w,G.dist v w≤k) :
    catalogueRadiusNat G ≤ k := by
  classical
  unfold catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist v) ∈ Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  cases e : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d =>
    have hu : d ≤ Finset.univ.sup (G.dist v) := by simpa [e, Option.getD] using hl
    exact hu.trans (Finset.sup_le_iff.mpr (fun w _ => h w))

private theorem radius_of_cd [DecidableEq V] (hc : G.Connected) {S : Finset V}
    (h : CD G S) : catalogueRadiusNat G ≤ catalogueRadiusNat (G.induce (S : Set V)) + 1 := by
  let J := G.induce (S : Set V)
  obtain ⟨v, hv⟩ := center_exists J h.1
  apply radius_to _ v.val
  have cast_dist (w : (S : Set V)) : G.dist v.val w.val ≤ J.dist v w := by
    let F : J →g G := ⟨Subtype.val,fun e => e⟩
    obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist v w
    calc G.dist v.val w.val ≤ (p.map F).length := G.dist_le _
      _ = J.dist v w := (Walk.length_map F p).trans hp
  intro x
  change G.dist v.val x ≤ catalogueRadiusNat J + 1
  rcases h.2 x with hit|⟨y,hy,e⟩
  · have near := (cast_dist ⟨x,hit⟩).trans (hv ⟨x,hit⟩)
    change G.dist v.val x ≤ catalogueRadiusNat J at near
    omega
  · have near := (cast_dist ⟨y,hy⟩).trans (hv ⟨y,hy⟩)
    change G.dist v.val y ≤ catalogueRadiusNat J at near
    have t : G.dist v.val x ≤ G.dist v.val y + G.dist y x := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e.symm] at t
    omega

private theorem four_induce {S : Set V} (h4 : FourCycleFree G) :
    FourCycleFree (G.induce S) := by
  intro a b c d ne ac bc ad bd
  exact Subtype.ext (h4 a.val b.val c.val d.val (fun e => ne (Subtype.ext e)) ac bc ad bd)

private theorem no_induce {S : Set V} {n : ℕ} (h : NoPath G n) : NoPath (G.induce S) n := by
  rintro ⟨p,hp⟩
  exact h ⟨Subtype.val ∘ p, Subtype.val_injective.comp hp.1, hp.2⟩

private theorem no_inside_to_no_induce {S : Finset V} {n : ℕ} (h : NoPathIn G S n) :
    NoPath (G.induce (S : Set V)) n := by
  rintro ⟨p,hp⟩
  exact h ⟨Subtype.val ∘ p, ⟨Subtype.val_injective.comp hp.1, hp.2⟩,fun i => (p i).property⟩

private theorem radius_of_no_four_path (hc : G.Connected) (h4 : FourCycleFree G)
    (h : NoPath G 4) : catalogueRadiusNat G ≤ 1 := by
  classical
  by_cases n : ∃ x y, x ≠ y ∧ ¬ G.Adj x y
  · by_contra! hi
    obtain ⟨k,hk,p,hp,hp'⟩ := path_at_least_radius_add_two G hc h4 n
    exact h (trim_path (by omega) ⟨hp,hp'⟩)
  · push Not at n
    obtain ⟨v⟩ := hc.nonempty
    apply radius_to _ v
    intro x
    by_cases e : v=x
    · subst x
      rw [SimpleGraph.dist_self]
      decide
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (n _ _ e))

private theorem spanning_octagon_bound (H : Hole G 8) (sur : Function.Surjective H.c) :
    (∑ x, localIndependence G x) ≤ 2 * Fintype.card V := by
  classical
  have pt (v : V) : localIndependence G v ≤ 2 := by
    obtain ⟨i,rfl⟩ := sur v
    obtain ⟨A,hA,hc⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G := G) (H.c i)
    rw [←hc]
    have neigh := (Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA).1
    let B := ({H.c (i+1), H.c (i-1)} : Finset V)
    have sub : A ⊆ B := by
      intro y hy
      obtain ⟨j,rfl⟩ := sur y
      have ed := (H.adj i j).mp (neigh _ hy)
      have ij : ∀ i j : Fin 8, Cyclic i j → j=i+1 ∨ j=i-1 := by decide
      rcases ij i j ed with ee|ee
      · simp [B,ee]
      · simp [B,ee]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  calc (∑ x, localIndependence G x) ≤ ∑ _x : V, 2 := Finset.sum_le_sum (fun x _ => pt x)
    _ = 2 * Fintype.card V := by simp [Nat.mul_comm]

theorem induced_eight_or_radius_three (G : SimpleGraph V) (hc : G.Connected)
    (h4 : FourCycleFree G) (dense : 3 * Fintype.card V ≤ ∑ x, localIndependence G x) :
    (∃ p : Fin 8 → V, InducedPath G p) ∨ catalogueRadiusNat G ≤ 3 := by
  classical
  by_cases no : NoPath G 8
  · right
    have hx6 (H : Hole G 6) (dom : ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i)) : catalogueRadiusNat G ≤ 3 := by
      rcases Graffiti133DominatingHex.dominating_hex_radius_or_strict_density H hc h4 no dom with h|h
      · exact h
      · omega
    rcases connected_domination_decomposition G hc 6 (by decide) no with ⟨D,hD,noD⟩|⟨H,dom⟩
    · let J := G.induce (D : Set V)
      have noJ : NoPath J 6 := no_inside_to_no_induce noD
      have fourJ : FourCycleFree J := four_induce h4
      rcases connected_domination_decomposition J hD.1 4 (by decide) noJ with ⟨E,hE,noE⟩|⟨H,dom⟩
      · have noK := no_inside_to_no_induce noE
        have small := radius_of_no_four_path hE.1 (four_induce fourJ) noK
        have a := radius_of_cd hD.1 hE
        have b := radius_of_cd hc hD
        change catalogueRadiusNat J ≤ catalogueRadiusNat (J.induce (E : Set (D : Set V)))+1 at a
        change catalogueRadiusNat G ≤ catalogueRadiusNat J+1 at b
        omega
      · let F : Graffiti133DominatingHex.Frame J :=
          { toHole := H, h4 := fourJ, no8 := no_induce no, dom := dom }
        rcases F.P6free_hex_radius_two_or_spans hD.1 noJ with new|spans
        · have b := radius_of_cd hc hD
          change catalogueRadiusNat J ≤ 2 at new
          change catalogueRadiusNat G ≤ catalogueRadiusNat J+1 at b
          omega
        · let K : Hole G 6 := ⟨Subtype.val ∘ H.c, Subtype.val_injective.comp H.inj,H.adj⟩
          apply hx6 K
          intro x hx
          rcases hD.2 x with on|⟨y,hy,e⟩
          · obtain ⟨i,eq⟩ := spans (⟨x,on⟩ : (D : Set V))
            exact (hx i (congrArg Subtype.val eq).symm).elim
          · obtain ⟨i,eq⟩ := spans (⟨y,hy⟩ : (D : Set V))
            refine ⟨i,?_⟩
            change G.Adj x ((F.c i).val)
            rw [eq]
            exact e
    · rcases Graffiti133Eighth.radius_le_three_or_spans_of_dominating_octagon_allow_five H hc h4 no dom with hh|sur
      · exact hh
      · letI := hc.nonempty
        have pos : 0 < Fintype.card V := Fintype.card_pos
        have bd := spanning_octagon_bound H sur
        omega
  · exact Or.inl (Classical.not_not.mp no)

end Graffiti133FinalEight
end OMA133_FinalEight133

namespace OMA133RadiusFour
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

private theorem mathlib_radius_le (G : SimpleGraph V) (hc : G.Connected) {k : ℕ}
    (h : Graffiti133.catalogueRadiusNat G ≤ k) : G.radius.toNat ≤ k := by
  obtain ⟨v,hv⟩ := Graffiti133FinalEight.center_exists G hc
  have he : G.eccent v ≤ (k : ℕ∞) := (G.eccent_le_iff v k).mpr fun w => by
    rw [← (hc v w).coe_dist_eq_edist]
    exact_mod_cast (hv w).trans h
  simpa using ENat.toNat_le_toNat (G.radius_le_eccent.trans he) (ENat.natCast_ne_top k)

end OMA133RadiusFour

open SimpleGraph

/-- A connected C₄-free graph of mean local independence at least three has an induced
path on eight vertices or a vertex of eccentricity at most three. -/
theorem OMA.mean_lt_three_of_radius_and_path {V : Type} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) (hc : G.Connected)
    (h4 : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (hr : 3 < G.radius.toNat) (hp : G.path < 8) : G.l < 3 := by
  by_contra! hm
  change 3 ≤ OMA133Port.meanReal G at hm
  rw [OMA133Port.meanReal_eq] at hm
  have ha : (3 : ℚ) ≤ Graffiti133.averageLocal G := by exact_mod_cast hm
  have hd := Graffiti133Revisit.nat_density_of_le_average G 3 ha
  rcases Graffiti133FinalEight.induced_eight_or_radius_three G hc
      ((Graffiti133.fourCycleFree_iff G).mpr h4) hd with ⟨f, hf⟩ | hs
  · apply hp.not_ge
    simpa only [List.length_ofFn] using
      G.length_le_path_of_isInducedPath (List.ofFn f) (OMA133Port.inducedList_ofFn G f hf)
  · exact hr.not_ge (OMA133RadiusFour.mathlib_radius_le G hc hs)

theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3.H2 := by
  intro V _ _ _ G hc h4 hr hp _ _ _
  have hm := OMA.mean_lt_three_of_radius_and_path G hc h4 (by omega) (by omega)
  rw [hr, hp]
  norm_num
  linarith
