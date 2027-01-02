import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Successive normal contractions over a simplex

Process the nonempty subfaces in order of increasing cardinality. At each
processed open face with projection Q the running map F agrees to infinite
order with F ∘ Q. The coordinate test for the fibres makes the projections
compatible under inclusion, even though tubes are chosen independently.

For the next projection P and contraction G, split F into F ∘ P and a
remainder. The former is unchanged by G. The latter is flat along the
boundary by the invariant for smaller faces, so its composition with G
extends smoothly across the only possible singularities.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1

open Set Filter
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2
open Geometry.SimplicialComplex

/-- A single normal tube. The projection fibres are perpendicular to the
edge directions. Off the boundary the contraction is smooth, with at most
polynomial growth of each derivative near the boundary. -/
def H1 : Prop :=
  let φ : ℝ → ℝ := fun u =>
    if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∀ s ∈ K.faces,
    let D := {x | ∃ q ∈ K.faces, q ⊂ s ∧ x ∈ hull q}
    ∃ P G : Space n → Space n, EqOn P id (hull s) ∧ ContDiff ℝ ∞ P ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (P x) (P y) ≤ L * dist x y) ∧
      (∀ x y, P x = P y ↔ ∀ a ∈ s, ∀ b ∈ s, ∑ i, (a i - b i) * (x i - y i) = 0) ∧
      (∀ x, P (G x) = P x ∧ P (P x) = P x ∧ G (P x) = P x) ∧
      (∀ q ∈ K.faces, ¬s ⊆ q → ∀ x ∈ hull q, G x = x ∧ (x ∉ hull s → G =ᶠ[𝓝 x] id)) ∧
      (∀ x ∉ D, ContDiffAt ℝ ∞ G x) ∧
      (∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ y ∉ D, Metric.infDist y D < 1 →
        ‖iteratedFDeriv ℝ k G y‖ * Metric.infDist y D ^ (m + 1) ≤ C) ∧
      (∀ x ∈ hull s \ D,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, P y ∈ hull s ∧ ∃ u ∈ Icc 0 (C * dist y x),
          ∃ v : Space n, ‖v‖ ≤ C ∧ G y = P y + φ u • v) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (G x) (G y) ≤ L * dist x y) ∧
      DefinableGraph true univ (fun x : K.space => G x.val) ∧
      ∃ (r : Space n → ℝ) (p : Space n × ℝ → Space n),
        (∀ x, 0 < r x ∧ r (G x) = φ (r x) ∧ p (G x, r x) = x) ∧
        ∀ q ∈ K.faces,
          let A := hull q
          let B := intrinsicInterior ℝ A
          (EqOn G id A ∨ ∀ x ∈ B, DifferentiableAt ℝ G x ∧
            DifferentiableAt ℝ r x ∧ DifferentiableAt ℝ p (G x, r x)) ∧
          ∀ x ∈ A, G x = x ∨
            (r x ≤ 1 ∧ p (x, r x) = x ∧ ∀ u ∈ Ioc (0 : ℝ) 1,
              p (x, u) ∈ A ∧ (x ∈ B → p (x, u) ∈ B) ∧ G (p (x, u)) = p (x, φ u))

/-- Pullback of a flat function by a Lipschitz map fixing a compact set,
with polynomial derivative bounds away from that set. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : Set (Space n)), IsCompact D → ∀ G : Space n → Space n,
    EqOn G id D →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (G x) (G y) ≤ L * dist x y) →
    (∀ x ∉ D, ContDiffAt ℝ ∞ G x) →
    (∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ y ∉ D, Metric.infDist y D < 1 →
      ‖iteratedFDeriv ℝ k G y‖ * Metric.infDist y D ^ (m + 1) ≤ C) →
    ∀ f : Space n → Space n, ContDiff ℝ ∞ f →
      (∀ x ∈ D, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x,
        ‖f y‖ ≤ C * dist y x ^ (m + 1)) → ContDiff ℝ ∞ (f ∘ G)

section Helpers

private noncomputable def profile (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0

private lemma profile_zero : profile 0 = 0 := by simp [profile]

private lemma increasing {u v : ℝ} (hu : 0 < u) (lt : u < v) : profile u < profile v := by
  have hv := hu.trans lt
  by_cases small : v < 1
  · have su := lt.trans small
    have e : Real.exp (-1 / (1 - v)) ≤ Real.exp (-1 / (1 - u)) := by
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr small)
        (sub_le_sub_left lt.le _)
    unfold profile
    rw [if_pos (And.intro hu su), if_pos (And.intro hv small)]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right lt (Real.exp_pos _))
    apply mul_le_mul_of_nonneg_left _ hv.le
    apply Real.exp_le_exp.mpr
    exact neg_le_neg ((div_le_div_of_nonneg_right e hv.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hu lt.le))
  · have ev : profile v = v := by
      rw [profile, if_neg (show ¬(0 < v ∧ v < 1) from fun h => small h.2), max_eq_left hv.le]
    rw [ev, profile]
    split
    · exact lt_of_le_of_lt (mul_le_of_le_one_right hu.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le hu.le)))) lt
    · rw [max_eq_left hu.le]
      exact lt

-- Split the exponent into k equal pieces and use the linear bound on exp.
private lemma expBound (k : ℕ) (hk : 0 < k) {a b u : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (hu : 0 < u) :
    Real.exp (-(a / u)) ≤ ((k : ℝ) / b * u) ^ k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let w := b / u / (k : ℝ)
  have hw : (k : ℝ) * -w = -(b / u) := by
    unfold w
    rw [mul_neg, mul_comm (k : ℝ), div_mul_cancel₀ _ hk'.ne']
  have bound : Real.exp (-w) ≤ (k : ℝ) / b * u := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos w)]
    calc
      (1 : ℝ) = (k : ℝ) / b * u * w := by
        unfold w
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp w))
        (mul_nonneg (div_nonneg hk'.le hb.le) hu.le)
  calc
    _ ≤ Real.exp (-(b / u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hba hu.le))
    _ = Real.exp (-w) ^ k := by rw [← Real.exp_nat_mul, hw]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le bound k

private lemma profileBound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ, 0 ≤ u → u < 1 / 2 → |profile u| ≤ D * u ^ (m + 1) := by
  let b := Real.exp (-2)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨(((m + 1 : ℕ) : ℝ) / b) ^ (m + 1), by positivity, ?_⟩
  intro u hu small
  rcases hu.eq_or_lt with e | pos
  · subst u
    simp [profile_zero]
  have lt : u < 1 := by linarith
  have lower : b ≤ Real.exp (-1 / (1 - u)) := by
    unfold b
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (sub_pos.mpr lt)]
    linarith
  rw [profile, if_pos (show 0 < u ∧ u < 1 from ⟨pos, lt⟩),
    abs_of_pos (mul_pos pos (Real.exp_pos _)), ← mul_pow]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le lt.le).trans
    (expBound (m + 1) (Nat.succ_pos m) hb lower pos)

variable {n : ℕ} {K : OMA.S_arxiv_2611_16672_c2.Complex n}
variable {s q : Finset (Space n)} {x : Space n}
variable {F G P Q : Space n → Space n}

private lemma hullSubset (sub : q ⊆ s) : hull q ⊆ hull s := by
  unfold hull
  apply convexHull_mono
  exact fun _ h => sub h

private def rim (K : OMA.S_arxiv_2611_16672_c2.Complex n) (s : Finset (Space n)) :
    Set (Space n) := {x | ∃ q ∈ K.faces, q ⊂ s ∧ x ∈ hull q}

private lemma compactRim (fin : K.faces.Finite) (s : Finset (Space n)) :
    IsCompact (rim K s) := by
  let A := {q | q ∈ K.faces ∧ q ⊂ s}
  have fa : A.Finite := fin.subset fun _ h => h.1
  have e : rim K s = ⋃ q ∈ A, hull q := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hq, sub, hy⟩
      exact ⟨q, ⟨hq, sub⟩, hy⟩
    · rintro ⟨q, ⟨hq, sub⟩, hy⟩
      exact ⟨q, hq, sub, hy⟩
  rw [e]
  exact fa.isCompact_biUnion fun q _ => q.finite_toSet.isCompact_convexHull ℝ

private lemma carrier (hs : s ∈ K.faces) (hx : x ∈ hull s) :
    ∃ q ∈ K.faces, q ⊆ s ∧ x ∈ hull q \ rim K q := by
  suffices ∀ d : ℕ, ∀ a ∈ K.faces, a.card ≤ d → x ∈ hull a →
      ∃ q ∈ K.faces, q ⊆ a ∧ x ∈ hull q \ rim K q from this _ s hs le_rfl hx
  intro d
  induction d with
  | zero =>
    intro a ha size _
    have pos := Finset.card_pos.mpr (nonempty_of_mem_faces ha)
    omega
  | succ d ih =>
    intro a ha size mem
    by_cases h : x ∈ rim K a
    · obtain ⟨b, hb, sub, u⟩ := h
      have lt := Finset.card_lt_card sub
      obtain ⟨c, hc, inc, v⟩ := ih b hb (by omega) u
      exact ⟨c, hc, inc.trans sub.1, v⟩
    exact ⟨a, ha, fun _ u => u, mem, h⟩

private lemma carrierSub (hq : q ∈ K.faces) (hs : s ∈ K.faces)
    (hx : x ∈ hull q \ rim K q) (hy : x ∈ hull s) : q ⊆ s := by
  have h : x ∈ hull q ∩ hull s := ⟨hx.1, hy⟩
  have e : hull q ∩ hull s = hull (q ∩ s) := by
    unfold hull
    rw [Finset.coe_inter, convexHull_inter_convexHull hq hs]
  rw [e] at h
  have face : q ∩ s ∈ K.faces := K.down_closed hq Finset.inter_subset_left
    (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, h⟩))
  by_contra no
  apply hx.2
  refine ⟨_, face, ⟨Finset.inter_subset_left, ?_⟩, h⟩
  exact fun sub => no (sub.trans Finset.inter_subset_right)

private def Lip (F : Space n → Space n) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (F x) (F y) ≤ L * dist x y

private lemma lipComp (hf : Lip F) (hg : Lip G) : Lip (F ∘ G) := by
  obtain ⟨L, hl, lf⟩ := hf
  obtain ⟨M, hm, lg⟩ := hg
  refine ⟨L * M, mul_nonneg hl hm, ?_⟩
  intro y z
  rw [mul_assoc]
  exact (lf _ _).trans (mul_le_mul_of_nonneg_left (lg y z) hl)

private def Same (x : Space n) (F G : Space n → Space n) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, dist (F y) (G y) ≤ C * dist y x ^ (m + 1)

private lemma sameTrans (a : Same x F G) (b : Same x G P) : Same x F P := by
  intro m
  obtain ⟨C, hc, u⟩ := a m
  obtain ⟨D, hd, v⟩ := b m
  refine ⟨C + D, add_nonneg hc hd, ?_⟩
  filter_upwards [u, v] with y hy ky
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add hy ky)

private lemma post (a : Same x G P) (lf : Lip F) : Same x (F ∘ G) (F ∘ P) := by
  obtain ⟨L, hl, b⟩ := lf
  intro m
  obtain ⟨C, hc, u⟩ := a m
  refine ⟨L * C, mul_nonneg hl hc, ?_⟩
  filter_upwards [u] with y hy
  rw [mul_assoc]
  exact (b _ _).trans (mul_le_mul_of_nonneg_left hy hl)

private lemma pre (a : Same x F P) (lg : Lip G) (fixed : G x = x) :
    Same x (F ∘ G) (P ∘ G) := by
  obtain ⟨L, hl, b⟩ := lg
  have d (y) : dist (G y) x ≤ L * dist y x := by
    simpa only [fixed] using b y x
  have tend : Tendsto G (𝓝 x) (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have cont : Continuous (fun y => L * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    have atBase : L * dist x x < ε := by simpa using he
    have small : ∀ᶠ y in 𝓝 x, L * dist y x < ε :=
      (cont.tendsto x).eventually (gt_mem_nhds atBase)
    exact small.mono fun y hy => (d y).trans_lt hy
  intro m
  obtain ⟨C, hc, u⟩ := a m
  refine ⟨C * L ^ (m + 1), mul_nonneg hc (pow_nonneg hl _), ?_⟩
  filter_upwards [tend.eventually u] with y hy
  rw [mul_assoc, ← mul_pow]
  exact hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (d y) _) hc)

-- F has no normal variation in its Taylor expansion along this fibre.
private lemma invariant (a : Same x F (F ∘ Q)) (lg : Lip G) (fixed : G x = x)
    (keep : ∀ᶠ y in 𝓝 x, Q (G y) = Q y) : Same x (F ∘ G) F := by
  refine sameTrans (pre a lg fixed) ?_
  intro m
  obtain ⟨C, hc, b⟩ := a m
  refine ⟨C, hc, ?_⟩
  filter_upwards [b, keep] with y hy e
  change dist (F (Q (G y))) (F y) ≤ _
  rw [e, dist_comm]
  exact hy

private def Projection (s : Finset (Space n)) (P : Space n → Space n) : Prop :=
  EqOn P id (hull s) ∧ Lip P ∧
    ∀ x y, P x = P y ↔ ∀ a ∈ s, ∀ b ∈ s, ∑ i, (a i - b i) * (x i - y i) = 0

private lemma nested (hq : Projection q Q) (hp : Projection s P) (sub : q ⊆ s)
    {y z : Space n} (e : P y = P z) : Q y = Q z := by
  apply (hq.2.2 _ _).mpr
  exact fun a ha b hb => (hp.2.2 _ _).mp e a (sub ha) b (sub hb)

private def Ray (s : Finset (Space n)) (P G : Space n → Space n) (x : Space n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, P y ∈ hull s ∧ ∃ u ∈ Icc 0 (C * dist y x),
    ∃ v : Space n, ‖v‖ ≤ C ∧ G y = P y + profile u • v

private lemma flatRay (ray : Ray s P G x) : Same x G P := by
  obtain ⟨C, hc, h⟩ := ray
  intro m
  obtain ⟨D, hd, bound⟩ := profileBound m
  refine ⟨D * C ^ (m + 1) * C, by positivity, ?_⟩
  have cont : Continuous (fun y => C * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have atBase : C * dist x x < 1 / 2 := by
    rw [dist_self, mul_zero]
    norm_num
  have small : ∀ᶠ y in 𝓝 x, C * dist y x < 1 / 2 :=
    (cont.tendsto x).eventually (gt_mem_nhds atBase)
  filter_upwards [h, small] with y hy lt
  obtain ⟨_, u, hu, v, hv, e⟩ := hy
  rw [e, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ D * (C * dist y x) ^ (m + 1) * C := by
      have b := (bound u hu.1 (hu.2.trans_lt lt)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 _) hd)
      exact mul_le_mul b hv (norm_nonneg _) ((abs_nonneg _).trans b)
    _ = _ := by rw [mul_pow]; ring

private def Step (K : OMA.S_arxiv_2611_16672_c2.Complex n) (G : Space n → Space n) : Prop :=
  DefinableGraph true univ (fun x : K.space => G x.val) ∧ Lip G ∧
    ∃ (r : Space n → ℝ) (p : Space n × ℝ → Space n),
      (∀ x, 0 < r x ∧ r (G x) = profile (r x) ∧ p (G x, r x) = x) ∧
      ∀ q ∈ K.faces,
        let A := hull q
        let B := intrinsicInterior ℝ A
        (EqOn G id A ∨ ∀ x ∈ B, DifferentiableAt ℝ G x ∧
          DifferentiableAt ℝ r x ∧ DifferentiableAt ℝ p (G x, r x)) ∧
        ∀ x ∈ A, G x = x ∨
          (r x ≤ 1 ∧ p (x, r x) = x ∧ ∀ u ∈ Ioc (0 : ℝ) 1,
            p (x, u) ∈ A ∧ (x ∈ B → p (x, u) ∈ B) ∧ G (p (x, u)) = p (x, profile u))

-- Project the common-output relation of two copies of the same graph.
private lemma diagonal (g : Step K G) :
    DefinableGraph true univ (fun x : K.space => id x.val) := by
  obtain ⟨graph, _, r, p, coord, _⟩ := g
  have inj : Function.Injective G := by
    intro y z e
    have h : profile (r y) = profile (r z) := by rw [← (coord y).2.1, e, (coord z).2.1]
    have eq : r y = r z := by
      rcases lt_trichotomy (r y) (r z) with lt | eq | gt
      · exact ((increasing (coord y).1 lt).ne h).elim
      · exact eq
      · exact ((increasing (coord z).1 gt).ne h.symm).elim
    exact (coord y).2.2.symm.trans (by rw [e, eq, (coord z).2.2])
  let a : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let b : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (fun i => .inl (.inr i)) Sum.inr
  unfold DefinableGraph at graph ⊢
  have d := ((graph.preimage_comp a).inter (graph.preimage_comp b)).exists_of_finite
  convert d using 1
  ext z
  change (∃ x : K.space, x.val ∈ univ ∧ (∀ i, z (.inl i) = x.val i) ∧
      ∀ j, z (.inr j) = x.val j) ↔
    ∃ y : Space n, (∃ x : K.space, x.val ∈ univ ∧
        (∀ i, z (.inl i) = x.val i) ∧ ∀ j, y j = G x.val j) ∧
      ∃ u : K.space, u.val ∈ univ ∧ (∀ i, z (.inr i) = u.val i) ∧ ∀ j, y j = G u.val j
  constructor
  · rintro ⟨x, hx, l, h⟩
    exact ⟨G x.val, ⟨x, hx, l, fun _ => rfl⟩, x, hx, h, fun _ => rfl⟩
  · rintro ⟨y, ⟨x, hx, l, e⟩, u, _, h, f⟩
    have eq : u.val = x.val := inj ((funext f).symm.trans (funext e))
    exact ⟨x, hx, l, by rwa [eq] at h⟩

private def Tube (K : OMA.S_arxiv_2611_16672_c2.Complex n) (s : Finset (Space n))
    (P G : Space n → Space n) : Prop :=
  Projection s P ∧ ContDiff ℝ ∞ P ∧
    (∀ x, P (G x) = P x ∧ P (P x) = P x ∧ G (P x) = P x) ∧
    (∀ q ∈ K.faces, ¬s ⊆ q → ∀ x ∈ hull q, G x = x ∧ (x ∉ hull s → G =ᶠ[𝓝 x] id)) ∧
    (∀ x ∉ rim K s, ContDiffAt ℝ ∞ G x) ∧
    (∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ y ∉ rim K s, Metric.infDist y (rim K s) < 1 →
      ‖iteratedFDeriv ℝ k G y‖ * Metric.infDist y (rim K s) ^ (m + 1) ≤ C) ∧
    (∀ x ∈ hull s \ rim K s, Ray s P G x) ∧ Step K G

private lemma selectTube (one : H1) (fin : K.faces.Finite) (hs : s ∈ K.faces) :
    ∃ P G, Tube K s P G := by
  obtain ⟨P, G, fixP, dp, lp, ker, proj, fixG, dg, grow, ray, lg, graph, data⟩ :=
    one n K fin s hs
  exact ⟨P, G, ⟨fixP, lp, ker⟩, dp, proj, fixG, dg, grow, ray, graph, lg, data⟩

variable {S : Finset (Finset (Space n))}

private def Prepared (K : OMA.S_arxiv_2611_16672_c2.Complex n)
    (S : Finset (Finset (Space n))) (F : Space n → Space n) : Prop :=
  ∀ q ∈ S, ∃ Q, Projection q Q ∧ ∀ x ∈ hull q \ rim K q, Same x F (F ∘ Q)

private lemma sameSymm (h : Same x F G) : Same x G F := by
  intro m
  obtain ⟨C, hc, b⟩ := h m
  refine ⟨C, hc, ?_⟩
  filter_upwards [b] with y hy
  rw [dist_comm]
  exact hy

private lemma smoothNext (pull : H2) (fin : K.faces.Finite)
    (old : Prepared K S F) (prior : ∀ q ∈ K.faces, q ⊂ s → q ∈ S)
    (df : ContDiff ℝ ∞ F) (tube : Tube K s P G) : ContDiff ℝ ∞ (F ∘ G) := by
  obtain ⟨hp, dp, proj, fixG, dg, grow, _, step⟩ := tube
  have fixed : EqOn G id (rim K s) := by
    rintro y ⟨q, hq, sub, hy⟩
    exact (fixG q hq sub.2 y hy).1
  let f := fun y => F y - F (P y)
  have rem : ContDiff ℝ ∞ (f ∘ G) := by
    apply pull n _ (compactRim fin s) G fixed step.2.1 dg grow f (df.sub (df.comp dp))
    rintro x ⟨q, hq, sub, hx⟩ m
    obtain ⟨a, ha, inc, u⟩ := carrier hq hx
    have small : a ⊂ s := ⟨inc.trans sub.1, fun h => sub.2 (h.trans inc)⟩
    obtain ⟨Q, hQ, flat⟩ := old a (prior a ha small)
    have fx : P x = x := hp.1 (hullSubset sub.1 hx)
    have keep : ∀ᶠ y in 𝓝 x, Q (P y) = Q y :=
      Eventually.of_forall fun y => nested hQ hp small.1 (proj y).2.1
    obtain ⟨C, hc, b⟩ := sameSymm (invariant (flat x u) hp.2.1 fx keep) m
    refine ⟨C, hc, ?_⟩
    filter_upwards [b] with y hy
    rw [dist_eq_norm] at hy
    exact hy
  have eq : F ∘ G = fun y => (f ∘ G) y + (F ∘ P) y := by
    funext y
    change F (G y) = F (G y) - F (P (G y)) + F (P y)
    rw [(proj y).1, sub_add_cancel]
  rw [eq]
  exact rem.add (df.comp dp)

private lemma prepareNext (hs : s ∈ K.faces) (old : Prepared K S F)
    (before : ∀ q ∈ S, q ∈ K.faces ∧ ¬s ⊆ q) (lf : Lip F) (tube : Tube K s P G) :
    Prepared K (insert s S) (F ∘ G) := by
  obtain ⟨hp, _, proj, fixG, _, _, ray, step⟩ := tube
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | mem
  · refine ⟨P, hp, ?_⟩
    intro x hx
    have e : (F ∘ G) ∘ P = F ∘ P := funext fun y => congrArg F (proj y).2.2
    rw [e]
    exact post (flatRay (ray x hx)) lf
  obtain ⟨Q, hQ, flat⟩ := old q mem
  obtain ⟨face, earlier⟩ := before q mem
  refine ⟨Q, hQ, ?_⟩
  intro x hx
  obtain ⟨fixed, away⟩ := fixG q face earlier x hx.1
  have keep : ∀ᶠ y in 𝓝 x, Q (G y) = Q y := by
    by_cases u : x ∈ hull s
    · have inc := carrierSub face hs hx u
      exact Eventually.of_forall fun y => nested hQ hp inc (proj y).1
    · filter_upwards [away u] with y e
      exact congrArg Q e
  have same := invariant (flat x hx) step.2.1 fixed keep
  exact sameTrans same (sameTrans (flat x hx) (sameSymm (pre same hQ.2.1 (hQ.1 hx.1))))

private def Covered (N : ℕ) (B : ℕ → Space n → Space n) (s : Finset (Space n))
    (x : Space n) : Prop :=
  ∃ i < N, (∀ j, i < j → j < N → B j x = x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∃ z ∈ hull s, ∃ u ∈ Icc 0 (C * dist y x),
      ∃ v : Space n, ‖v‖ ≤ C ∧ B i y = z + profile u • v

private def Chain (K : OMA.S_arxiv_2611_16672_c2.Complex n)
    (S : Finset (Finset (Space n))) (N : ℕ) (A B : ℕ → Space n → Space n) : Prop :=
  A 0 = id ∧ (∀ i ≤ N, ContDiff ℝ ∞ (A i)) ∧
    (∀ i < N, A (i + 1) = A i ∘ B i ∧ Step K (B i)) ∧
    Lip (A N) ∧ Prepared K S (A N) ∧
    ∀ q ∈ S, ∀ x ∈ hull q \ rim K q, Covered N B q x

private lemma appendTube (pull : H2) (fin : K.faces.Finite) (hs : s ∈ K.faces)
    (prior : ∀ q ∈ K.faces, q ⊂ s → q ∈ S)
    (before : ∀ q ∈ S, q ∈ K.faces ∧ ¬s ⊆ q)
    (tube : Tube K s P G) {N : ℕ} {A B : ℕ → Space n → Space n}
    (chain : Chain K S N A B) :
    ∃ M U V, Chain K (insert s S) M U V := by
  obtain ⟨base, smooth, steps, lip, ready, cover⟩ := chain
  have diff := smoothNext pull fin ready prior (smooth N le_rfl) tube
  have updated := prepareNext hs ready before lip tube
  obtain ⟨_, _, _, fixG, _, _, ray, step⟩ := tube
  let U := fun i : ℕ => if i = N + 1 then A N ∘ G else A i
  let V := fun i : ℕ => if i = N then G else B i
  have u (i) (hi : i ≤ N) : U i = A i := if_neg (show i ≠ N + 1 by omega)
  have v (i) (hi : i < N) : V i = B i := if_neg hi.ne
  have last : U (N + 1) = A N ∘ G := if_pos rfl
  have endV : V N = G := if_pos rfl
  refine ⟨N + 1, U, V, (u 0 (Nat.zero_le _)).trans base, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = N + 1
    · rw [h, last]
      exact diff
    have le : i ≤ N := by omega
    rw [u i le]
    exact smooth i le
  · intro i hi
    by_cases h : i = N
    · rw [h, last, u N le_rfl, endV]
      exact ⟨rfl, step⟩
    have lt : i < N := by omega
    rw [u (i + 1) lt, u i lt.le, v i lt]
    exact steps i lt
  · rw [last]
    exact lipComp lip step.2.1
  · rw [last]
    exact updated
  intro q hq x hx
  rcases Finset.mem_insert.mp hq with rfl | mem
  · obtain ⟨C, hc, b⟩ := ray x hx
    refine ⟨N, Nat.lt_succ_self _, ?_, C, hc, ?_⟩
    · intro j hj lt
      omega
    filter_upwards [b] with y hy
    rw [endV]
    exact ⟨P y, hy.1, hy.2⟩
  obtain ⟨i, hi, fixed, C, hc, b⟩ := cover q mem x hx
  refine ⟨i, by omega, ?_, C, hc, ?_⟩
  · intro j hj lt
    by_cases h : j = N
    · rw [h, endV]
      exact (fixG q (before q mem).1 (before q mem).2 x hx.1).1
    have l : j < N := by omega
    rw [v j l]
    exact fixed j hj l
  · rw [v i hi]
    exact b

private lemma build (one : H1) (pull : H2) (fin : K.faces.Finite)
    (d : ℕ) (size : S.card ≤ d) (faces : ∀ q ∈ S, q ∈ K.faces)
    (down : ∀ a ∈ S, ∀ b ∈ K.faces, b ⊂ a → b ∈ S) :
    ∃ N A B, Chain K S N A B := by
  induction d generalizing S with
  | zero =>
    have emp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst S
    refine ⟨0, fun _ => id, fun _ => id, rfl, fun _ _ => contDiff_id, ?_,
      ⟨1, zero_le_one, by simp⟩, ?_, ?_⟩
    · intro i hi
      omega
    · intro q hq
      exact (Finset.notMem_empty q hq).elim
    · intro q hq
      exact (Finset.notMem_empty q hq).elim
  | succ d ih =>
    by_cases h : S.Nonempty
    · obtain ⟨s, hs, largest⟩ := S.exists_max_image Finset.card h
      have before : ∀ q ∈ S.erase s, q ∈ K.faces ∧ ¬s ⊆ q := by
        intro q hq
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hq
        refine ⟨faces q mem, ?_⟩
        intro sub
        have lt : s.card < q.card := Finset.card_lt_card
          ⟨sub, fun rev => ne (Finset.ext fun _ => ⟨fun hx => rev hx, fun hx => sub hx⟩)⟩
        exact lt.not_ge (largest q mem)
      have smaller : ∀ a ∈ S, ∀ b ∈ K.faces, b ⊂ a → b ∈ S.erase s := by
        intro a ha b hb sub
        refine Finset.mem_erase.mpr ⟨?_, down a ha b hb sub⟩
        intro e
        subst b
        exact (Finset.card_lt_card sub).not_ge (largest a ha)
      have bound : (S.erase s).card ≤ d := by
        rw [Finset.card_erase_of_mem hs]
        omega
      obtain ⟨N, A, B, chain⟩ := ih (S := S.erase s) bound (fun q hq => (before q hq).1)
        (fun a ha => smaller a (Finset.mem_erase.mp ha).2)
      obtain ⟨P, G, tube⟩ := selectTube one fin (faces s hs)
      rw [← Finset.insert_erase hs]
      exact appendTube pull fin (faces s hs) (smaller s hs) before tube chain
    · refine ih (S := S) ?_ faces down
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _

end Helpers

theorem main : H1 → H2 → OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1.H2 := by
  intro one pull n K fin t ht
  let S := fin.toFinset.filter fun s => s ⊆ t
  have mem (s) : s ∈ S ↔ s ∈ K.faces ∧ s ⊆ t := by
    unfold S
    rw [Finset.mem_filter, fin.mem_toFinset]
  have down : ∀ a ∈ S, ∀ b ∈ K.faces, b ⊂ a → b ∈ S := by
    intro a ha b hb sub
    exact (mem b).mpr ⟨hb, sub.1.trans ((mem a).mp ha).2⟩
  obtain ⟨N, A, B, base, smooth, steps, _, _, cover⟩ :=
    build (S := S) one pull fin S.card le_rfl (fun s hs => ((mem s).mp hs).1) down
  refine ⟨N, A, B, base, ?_, smooth, steps, ?_⟩
  · rw [base]
    obtain ⟨P, G, _, _, _, _, _, _, _, step⟩ := selectTube one fin ht
    exact diagonal step
  intro x hx
  obtain ⟨q, hq, sub, u⟩ := carrier ht hx
  obtain ⟨i, hi, fixed, C, hc, ray⟩ := cover q ((mem q).mpr ⟨hq, sub⟩) x u
  refine ⟨i, hi, fixed, C, hc, ?_⟩
  filter_upwards [ray] with y hy
  obtain ⟨z, hz, r⟩ := hy
  exact ⟨z, hullSubset sub hz, r⟩

end OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1
