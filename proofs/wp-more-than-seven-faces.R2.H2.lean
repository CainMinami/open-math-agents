import OMAReductions.R_wp_more_than_seven_faces_R2
import Mathlib

-- Step wp-more-than-seven-faces.R2.H2
-- Credit: @ywb10150011

/-!
Reconstruct the faces from the support of the local Boolean differences.
The values on unrealizable chambers are never used.
-/

noncomputable section
namespace ChamberSurface
open OMA.S_wp_more_than_seven_faces
open Finset Set Filter Topology
open scoped Classical

abbrev Sign (n : ℕ) := Fin n → Bool
abbrev Lab (n : ℕ) := Sign n → ℤ
def diff {n : ℕ} (i : Fin n) (P : Lab n) (s : Sign n) : ℤ :=
  P (Function.update s i true) - P (Function.update s i false)

variable {n : ℕ}

structure Data (n : ℕ) where
  size : 7 < n
  A : Fin n → E3 →ₗ[ℝ] ℝ
  b : Fin n → ℝ
  T : Finset (Finset (Fin n))
  P : Lab n
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∃! x : E3, b i - A i x = 0 ∧ b j - A j x = 0 ∧ b k - A k x = 0
  bound : ∀ x : E3, (Finset.univ.filter fun i => b i - A i x = 0).card ≤ 3
  sizes : ∀ t ∈ T, t.card = 1 ∨ t.card = 3
  two : ∀ i j, i ≠ j → (T.filter fun t => i ∈ t ∧ j ∈ t).card = 2
  chain : ∀ i j k, i ≠ j → i ≠ k →
    Relation.ReflTransGen (fun u v => u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ {i,u,v} ∈ T) j k
  binary : ∀ s : Sign n, (∃ x : E3, ∀ i, if s i then 0 < b i - A i x else b i - A i x < 0) →
    P s = 0 ∨ P s = 8
  mono : ∀ s t : Sign n, (∃ x : E3, ∀ i, if s i then 0 < b i - A i x else b i - A i x < 0) →
    (∃ x : E3, ∀ i, if t i then 0 < b i - A i x else b i - A i x < 0) → s ≤ t → P s ≤ P t
  opp : ∀ s : Sign n, (∃ x : E3, ∀ i, if s i then 0 < b i - A i x else b i - A i x < 0) →
    (∃ x : E3, ∀ i, if !(s i) then 0 < b i - A i x else b i - A i x < 0) → P s = 0
  corner : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ (x : E3) (s : Sign n),
    b i - A i x = 0 → b j - A j x = 0 → b k - A k x = 0 →
    (∀ a, a ≠ i → a ≠ j → a ≠ k → if s a then 0 < b a - A a x else b a - A a x < 0) →
    |diff i (diff j (diff k P)) s| = if {i,j,k} ∈ T then 8 else 0

namespace Data

variable (d : Data n) {i j k : Fin n} {x y : E3} {s t : Sign n}

def h (i : Fin n) (x : E3) := d.b i - d.A i x
def H (i : Fin n) := {x | d.h i x = 0}
def zeros (x : E3) := Finset.univ.filter fun i => d.h i x = 0
def matchAt (x : E3) (s : Sign n) : Prop :=
  ∀ i, d.h i x ≠ 0 → (s i = true ↔ 0 < d.h i x)
def realSign (s : Sign n) := ∃ x : E3, ∀ i, if s i then 0 < d.h i x else d.h i x < 0

@[simp] theorem mem_zeros : i ∈ d.zeros x ↔ d.h i x = 0 := by simp [zeros]
@[simp] theorem mem_H : x ∈ d.H i ↔ d.h i x = 0 := Iff.rfl

theorem cont_h (i : Fin n) : Continuous (d.h i) :=
  continuous_const.sub ((d.A i).continuous_of_finiteDimensional)

theorem count (x : E3) : (d.zeros x).card ≤ 3 := d.bound x

def form (i j k : Fin n) : E3 →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi ![d.A i, d.A j, d.A k]

theorem form_inj (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (d.form i j k) := by
  obtain ⟨p, ⟨a,b,c⟩, hp⟩ := d.triple i j k hij hik hjk
  intro u v huv
  have ai : d.A i u = d.A i v := congrFun huv 0
  have aj : d.A j u = d.A j v := congrFun huv 1
  have ak : d.A k u = d.A k v := congrFun huv 2
  have e : p + (u - v) = p := hp _ (by simp [map_add, map_sub, ai, aj, ak, a, b, c])
  exact sub_eq_zero.mp (add_left_cancel (e.trans (add_zero p).symm))

theorem cover (x : E3) : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ a, d.h a x = 0 → a = i ∨ a = j ∨ a = k := by
  obtain ⟨u,hu,hc⟩ := Finset.exists_superset_card_eq (d.count x)
    (by rw [Fintype.card_fin]; have := d.size; omega)
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hc
  refine ⟨i,j,k,hij,hik,hjk,fun a ha => ?_⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hu ((d.mem_zeros).mpr ha)

theorem prescribe (x : E3) (f : Fin n → ℝ) :
    ∃ v, ∀ i, d.h i x = 0 → d.A i v = f i := by
  obtain ⟨i,j,k,hij,hik,hjk,hc⟩ := d.cover x
  have hs : Function.Surjective (d.form i j k) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace, Module.finrank_pi])).mp (d.form_inj hij hik hjk)
  obtain ⟨v,hv⟩ := hs ![f i, f j, f k]
  refine ⟨v, fun a ha => ?_⟩
  rcases hc a ha with rfl|rfl|rfl
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2

theorem stable (x : E3) :
    ∀ᶠ y in 𝓝 x, ∀ i, d.h i x ≠ 0 → d.h i y ≠ 0 ∧
      (0 < d.h i y ↔ 0 < d.h i x) := by
  rw [eventually_all]
  intro i
  rcases lt_trichotomy 0 (d.h i x) with h|h|h
  · filter_upwards [(d.cont_h i).continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact fun _ => ⟨ne_of_gt hy, iff_of_true hy h⟩
  · exact Eventually.of_forall fun _ he => (he h.symm).elim
  · filter_upwards [(d.cont_h i).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact fun _ => ⟨ne_of_lt hy, iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr h.le)⟩

theorem restrict (x : E3) :
    ∀ᶠ y in 𝓝 x, ∀ s, d.matchAt y s → d.matchAt x s := by
  filter_upwards [d.stable x] with y hy
  exact fun s hs i hi => (hs i (hy i hi).1).trans (hy i hi).2

theorem h_add (i : Fin n) (x v : E3) (r : ℝ) :
    d.h i (x + r • v) = d.h i x - r * d.A i v := by
  simp [h, sub_sub, map_add, map_smul]

theorem strict (hs : d.matchAt x s) (i : Fin n) (hi : d.h i x ≠ 0) :
    if s i then 0 < d.h i x else d.h i x < 0 := by
  split
  · exact (hs i hi).mp ‹_›
  · exact lt_of_le_of_ne (not_lt.mp (mt (hs i hi).mpr ‹_›)) hi

theorem signs (x : E3) : ∃ s, d.matchAt x s :=
  ⟨fun i => decide (0 < d.h i x), by intro i _; simp⟩

theorem match_upd (hs : d.matchAt x s) (hi : d.h i x = 0) (b : Bool) :
    d.matchAt x (Function.update s i b) := by
  intro a ha
  rw [Function.update_of_ne (show a ≠ i from by rintro rfl; contradiction)]
  exact hs a ha

theorem near (hs : d.matchAt x s) (K : Set (Fin n)) (hk : ∀ i ∈ K, d.h i x = 0)
    {W : Set E3} (hw : W ∈ 𝓝 x) :
    ∃ y ∈ W, ∀ i, (i ∈ K → d.h i y = 0) ∧
      (i ∉ K → if s i then 0 < d.h i y else d.h i y < 0) := by
  obtain ⟨v,hv⟩ := d.prescribe x (fun i => if i ∈ K then 0 else if s i then -1 else 1)
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => x + r • v) by fun_prop).tendsto 0
  obtain ⟨r,hr,hw',ha⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((ht.eventually hw).and (ht.eventually (d.stable x)))).exists
  refine ⟨_, hw', fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [d.h_add,hv i (hk i hi),if_pos hi,hk i hi]; simp
  · by_cases hz : d.h i x = 0
    · rw [d.h_add,hv i hz,if_neg hi,hz]
      cases s i <;> simp [hr]
    · have hiff := (hs i hz).trans (ha i hz).2.symm
      split
      · exact hiff.mp ‹_›
      · exact lt_of_le_of_ne (not_lt.mp (mt hiff.mpr ‹_›)) (ha i hz).1

theorem realized (hs : d.matchAt x s) : d.realSign s := by
  obtain ⟨y,_,hy⟩ := d.near hs ∅ (by simp) (univ_mem : (Set.univ : Set E3) ∈ 𝓝 x)
  exact ⟨y,fun i => (hy i).2 (by simp)⟩

theorem label (hs : d.matchAt x s) : d.P s = 0 ∨ d.P s = 8 :=
  d.binary _ (d.realized hs)

theorem ordered (hs : d.matchAt x s) (ht : d.matchAt x t) (hle : s ≤ t) : d.P s ≤ d.P t :=
  d.mono _ _ (d.realized hs) (d.realized ht) hle

open Function (update)

theorem fixed (hs : d.matchAt x s) (ht : d.matchAt x t) {a : Fin n} (ha : d.h a x ≠ 0) :
    s a = t a := by
  exact Bool.eq_iff_iff.mpr ((hs a ha).trans (ht a ha).symm)

theorem no_four {a : Fin n} (hi : d.h i x = 0) (hj : d.h j x = 0) (hk : d.h k x = 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hai : a ≠ i) (haj : a ≠ j) (hak : a ≠ k) :
    d.h a x ≠ 0 := by
  intro ha
  have sub : ({i,j,k,a} : Finset _) ⊆ d.zeros x := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [d.mem_zeros]
    rcases hu with rfl|rfl|rfl|rfl <;> assumption
  have hcard := (Finset.card_le_card sub).trans (d.count x)
  simp [hij,hik,hjk,hai.symm,haj.symm,hak.symm] at hcard

theorem outside_cmp (hi : d.h i x = 0) (hj : d.h j x = 0) (hij : i ≠ j)
    (hs : d.matchAt x s) (ht : d.matchAt x t) :
    (∀ a, a ≠ i → a ≠ j → s a ≤ t a) ∨ (∀ a, a ≠ j → a ≠ i → t a ≤ s a) := by
  by_cases ex : ∃ k, k ≠ i ∧ k ≠ j ∧ d.h k x = 0
  · obtain ⟨k,hki,hkj,hk⟩ := ex
    have he (a) (hai : a ≠ i) (haj : a ≠ j) (hak : a ≠ k) :=
      d.fixed hs ht (d.no_four hi hj hk hij hki.symm hkj.symm hai haj hak)
    rcases le_total (s k) (t k) with hl|hl
    · left
      intro a hai haj
      by_cases e : a = k
      · exact e.symm ▸ hl
      · exact (he _ hai haj e).le
    · right
      intro a haj hai
      by_cases e : a = k
      · exact e.symm ▸ hl
      · exact (he _ hai haj e).symm.le
  · left
    exact fun a hai haj => (d.fixed hs ht (fun ha => ex ⟨a,hai,haj,ha⟩)).le

theorem diff_comm (hij : i ≠ j) (P : Lab n) : diff i (diff j P) = diff j (diff i P) := by
  funext s
  simp only [diff, Function.update_comm hij]
  ring

theorem diff_congr (P : Lab n) (he : ∀ a, a ≠ i → s a = t a) : diff i P s = diff i P t := by
  have h (b : Bool) : update s i b = update t i b := by
    funext a
    by_cases hai : a = i
    · simp [hai]
    · simp [hai, he a hai]
  simp only [diff, h]

theorem mixed_congr (P : Lab n) (he : ∀ a, a ≠ i → a ≠ j → s a = t a) :
    diff i (diff j P) s = diff i (diff j P) t := by
  have h (b : Bool) : diff j P (update s i b) = diff j P (update t i b) := by
    apply diff_congr
    intro a haj
    by_cases hai : a = i
    · simp [hai]
    · simp [hai, he a hai haj]
  exact congrArg₂ (· - ·) (h true) (h false)

theorem diff_values (hs : d.matchAt x s) (hi : d.h i x = 0) :
    diff i d.P s = 0 ∨ (diff i d.P s = 8 ∧ d.P (update s i true) = 8 ∧
      d.P (update s i false) = 0) := by
  have h0 := d.match_upd hs hi false
  have h1 := d.match_upd hs hi true
  have hle := d.ordered h0 h1 (by
    intro a
    by_cases e : a = i
    · simp [e]
    · simp [e])
  have := d.label h0
  have := d.label h1
  unfold diff
  omega

def face (i : Fin n) : Set E3 := {x | d.h i x = 0 ∧ ∃ s, d.matchAt x s ∧ diff i d.P s ≠ 0}

theorem diff_range (hs : d.matchAt x s) (hi : d.h i x = 0) :
    diff i d.P s = 0 ∨ diff i d.P s = 8 :=
  (d.diff_values hs hi).imp_right And.left

theorem mixed_range (hs : d.matchAt x s) (hi : d.h i x = 0) (hj : d.h j x = 0) :
    diff i (diff j d.P) s = 0 ∨ |diff i (diff j d.P) s| = 8 := by
  have := d.diff_range (d.match_upd hs hi true) hj
  have := d.diff_range (d.match_upd hs hi false) hj
  rw [diff, abs_eq (by norm_num : (0:ℤ) ≤ 8)]
  omega

theorem mixed_to_face (hi : d.h i x = 0) (hj : d.h j x = 0)
    (hs : d.matchAt x s) (hm : diff i (diff j d.P) s ≠ 0) : x ∈ d.face j := by
  refine ⟨hj,?_⟩
  by_contra hn
  exact hm (sub_eq_zero.mpr
    ((show diff j d.P (update s i true) = 0 from
      by_contra fun h => hn ⟨_,d.match_upd hs hi true,h⟩).trans
      (show diff j d.P (update s i false) = 0 from
        by_contra fun h => hn ⟨_,d.match_upd hs hi false,h⟩).symm))

theorem diff_indep (h : diff j (diff i d.P) s = 0) (b : Bool) :
    diff i d.P (update s j b) = diff i d.P s := by
  have e := sub_eq_zero.mp h
  calc
    _ = diff i d.P (update s j (s j)) := by cases b <;> cases s j <;> first | rfl | exact e | exact e.symm
    _ = _ := by rw [Function.update_eq_self]

theorem both_force (hi : d.h i x = 0) (hj : d.h j x = 0) (hij : i ≠ j)
    (hs : d.matchAt x s) (ht : d.matchAt x t)
    (hsi : diff i d.P s ≠ 0) (htj : diff j d.P t ≠ 0)
    (hle : ∀ a, a ≠ i → a ≠ j → s a ≤ t a)
    (hms : diff j (diff i d.P) s = 0) (hmt : diff i (diff j d.P) t = 0) : False := by
  have hs' := d.match_upd hs hj false
  have ht' := d.match_upd ht hi true
  have h1 := ((d.diff_values hs' hi).resolve_left
    (by rw [d.diff_indep hms false]; exact hsi)).2.1
  have h0 := ((d.diff_values ht' hj).resolve_left
    (by rw [d.diff_indep hmt true]; exact htj)).2.2
  have hh := d.ordered (d.match_upd hs' hi true) (d.match_upd ht' hj false) (by
    intro a
    by_cases hai : a = i
    · simp [hai,hij]
    by_cases haj : a = j
    · simp [haj,hij.symm]
    simpa [hai,haj] using hle _ hai haj)
  omega

theorem shared (hij : i ≠ j) :
    x ∈ d.face i ∩ d.face j ↔ d.h i x = 0 ∧ d.h j x = 0 ∧
      ∃ s, d.matchAt x s ∧ diff i (diff j d.P) s ≠ 0 := by
  constructor
  · rintro ⟨⟨hi,s,hs,hsi⟩,hj,t,ht,htj⟩
    refine ⟨hi,hj,?_⟩
    by_contra! hz
    have hms := hz s hs
    rw [diff_comm hij] at hms
    rcases d.outside_cmp hi hj hij hs ht with hle|hle
    · exact d.both_force hi hj hij hs ht hsi htj hle hms (hz _ ht)
    · exact d.both_force hj hi hij.symm ht hs htj hsi hle (hz _ ht) hms
  · rintro ⟨hi,hj,s,hs,hm⟩
    exact ⟨d.mixed_to_face hj hi hs (by rw [diff_comm hij.symm]; exact hm),
      d.mixed_to_face hi hj hs hm⟩

theorem closed_face (i : Fin n) : IsClosed (d.face i) := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨y,⟨hy,s,hs,hsi⟩,hc,hr⟩ := (hx.and_eventually ((d.stable x).and (d.restrict x))).exists
  exact ⟨by_contra fun hi => (hc i hi).1 hy, s, hr _ hs, hsi⟩

/- On each double line, there are precisely two marked nodes. -/

def mark (i j : Fin n) (x : E3) : Prop :=
  d.h i x = 0 ∧ d.h j x = 0 ∧
    ∃ k, i ≠ k ∧ j ≠ k ∧ d.h k x = 0 ∧ {i,j,k} ∈ d.T

theorem h_unique (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ei : d.h i x = d.h i y) (ej : d.h j x = d.h j y) (ek : d.h k x = d.h k y) :
    x = y := by
  have aux (a : Fin n) (ha : d.h a x = d.h a y) : d.A a x = d.A a y := by unfold h at ha; linarith
  apply d.form_inj hij hik hjk
  funext a
  fin_cases a
  · exact aux _ ei
  · exact aux _ ej
  · exact aux _ ek

theorem pair_repr {u : Finset (Fin n)} (hij : i ≠ j) (hu : u ∈ d.T)
    (hi : i ∈ u) (hj : j ∈ u) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ u = {i,j,k} := by
  have sub : ({i,j} : Finset _) ⊆ u := by simp [Finset.insert_subset_iff,hi,hj]
  have h2 : ({i,j} : Finset _).card = 2 := by simp [hij]
  have hc := Finset.card_le_card sub
  have hd : (u \ {i,j}).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub]
    rcases d.sizes u hu with h|h <;> omega
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hd
  have hm : k ∈ u \ {i,j} := by rw [hk]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have hik : i ≠ k := Ne.symm hm.2.1
  have hjk : j ≠ k := Ne.symm hm.2.2
  refine ⟨k,hik,hjk,?_⟩
  have ht : ({i,j,k} : Finset _).card = 3 := by simp [hij,hik,hjk]
  exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hi,hj,hm.1]) (by rcases d.sizes u hu with e|e <;> omega)).symm

set_option maxHeartbeats 800000 in
theorem two_marks (hij : i ≠ j) :
    ∃ p q, p ≠ q ∧ d.mark i j p ∧ d.mark i j q ∧ ∀ x, d.mark i j x → x = p ∨ x = q := by
  obtain ⟨u,v,huv,hpair⟩ := Finset.card_eq_two.mp (d.two i j hij)
  have eq (w : Finset (Fin n)) : w ∈ d.T ∧ i ∈ w ∧ j ∈ w ↔ w = u ∨ w = v := by
    rw [← Finset.mem_filter (p := fun t => i ∈ t ∧ j ∈ t), hpair, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨hu,hui,huj⟩ := (eq u).mpr (Or.inl rfl)
  obtain ⟨hv,hvi,hvj⟩ := (eq v).mpr (Or.inr rfl)
  obtain ⟨k,hik,hjk,rfl⟩ := d.pair_repr hij hu hui huj
  obtain ⟨l,hil,hjl,rfl⟩ := d.pair_repr hij hv hvi hvj
  have hlk : l ≠ k := by rintro rfl; contradiction
  obtain ⟨p,⟨pi,pj,pk⟩,_⟩ := d.triple i j k hij hik hjk
  obtain ⟨q,⟨qi,qj,ql⟩,_⟩ := d.triple i j l hij hil hjl
  refine ⟨p,q,?_,⟨pi,pj,k,hik,hjk,pk,hu⟩,⟨qi,qj,l,hil,hjl,ql,hv⟩,?_⟩
  · rintro rfl
    exact d.no_four pi pj pk hij hik hjk hil.symm hjl.symm hlk ql
  · rintro x ⟨xi,xj,a,hia,hja,xa,ha⟩
    have ma : a ∈ ({i,j,a} : Finset _) := by simp
    rcases (eq _).mp ⟨ha,by simp,by simp⟩ with h|h
    · rw [h] at ma
      have e : a = k := by simpa [hia.symm,hja.symm] using ma
      subst a
      exact Or.inl (d.h_unique hij hik hjk (xi.trans pi.symm) (xj.trans pj.symm) (xa.trans pk.symm))
    · rw [h] at ma
      have e : a = l := by simpa [hia.symm,hja.symm] using ma
      subst a
      exact Or.inr (d.h_unique hij hil hjl (xi.trans qi.symm) (xj.trans qj.symm) (xa.trans ql.symm))

theorem corner_at (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : d.h i x = 0) (hj : d.h j x = 0) (hk : d.h k x = 0)
    (hs : d.matchAt x s) :
    |diff k (diff i (diff j d.P)) s| = if {i,j,k} ∈ d.T then 8 else 0 := by
  rw [diff_comm hik.symm, diff_comm hjk.symm]
  exact d.corner i j k hij hik hjk x s hi hj hk fun a hai haj hak =>
    d.strict hs a (d.no_four hi hj hk hij hik hjk hai haj hak)

theorem mixed_fixed (hij : i ≠ j) (hi : d.h i x = 0) (hj : d.h j x = 0)
    (hx : ¬ d.mark i j x) (hs : d.matchAt x s) (ht : d.matchAt x t) :
    diff i (diff j d.P) s = diff i (diff j d.P) t := by
  by_cases ex : ∃ k, k ≠ i ∧ k ≠ j ∧ d.h k x = 0
  · obtain ⟨k,hki,hkj,hk⟩ := ex
    have hh := d.corner_at hij hki.symm hkj.symm hi hj hk hs
    rw [if_neg (fun hm => hx ⟨hi,hj,k,hki.symm,hkj.symm,hk,hm⟩),abs_eq_zero,diff,sub_eq_zero] at hh
    have e : diff i (diff j d.P) (update s k (s k)) =
        diff i (diff j d.P) (update s k (t k)) := by
      cases s k <;> cases t k <;> first | rfl | exact hh | exact hh.symm
    rw [Function.update_eq_self] at e
    apply e.trans
    apply mixed_congr
    intro a hai haj
    by_cases hak : a = k
    · simp [hak]
    rw [Function.update_of_ne hak]
    exact d.fixed hs ht (d.no_four hi hj hk hij hki.symm hkj.symm hai haj hak)
  · exact mixed_congr _ fun a hai haj => d.fixed hs ht (fun ha => ex ⟨a,hai,haj,ha⟩)

theorem mark_shared (hij : i ≠ j) (hx : d.mark i j x) : x ∈ d.face i ∩ d.face j := by
  obtain ⟨hi,hj,k,hik,hjk,hk,hm⟩ := hx
  obtain ⟨s,hs⟩ := d.signs x
  have hh := d.corner_at hij hik hjk hi hj hk hs
  rw [if_pos hm, diff] at hh
  rw [d.shared hij]
  refine ⟨hi,hj,?_⟩
  by_contra! hz
  rw [hz _ (d.match_upd hs hk true),hz _ (d.match_upd hs hk false)] at hh
  norm_num at hh

theorem locally_shared (hij : i ≠ j) (hi : d.h i x = 0) (hj : d.h j x = 0)
    (hx : ¬ d.mark i j x) :
    ∀ᶠ y in 𝓝 x, d.h i y = 0 → d.h j y = 0 →
      (x ∈ d.face i ∩ d.face j ↔ y ∈ d.face i ∩ d.face j) := by
  filter_upwards [d.restrict x] with y h yi yj
  simp only [d.shared hij,hi,hj,yi,yj,true_and]
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨t,ht⟩ := d.signs y
    exact ⟨t,ht,by rw [← d.mixed_fixed hij hi hj hx hs (h t ht)]; exact hm⟩
  · rintro ⟨s,hs,hm⟩
    exact ⟨s,h s hs,hm⟩

theorem nonnode_shared (hij : i ≠ j) (hx : x ∈ d.face i ∩ d.face j) :
    ∃ y, y ∈ d.face i ∩ d.face j ∧ ∀ k, k ≠ i → k ≠ j → d.h k y ≠ 0 := by
  obtain ⟨hi,hj,s,hs,hm⟩ := (d.shared hij).mp hx
  obtain ⟨y,_,hy⟩ := d.near hs {i,j} (by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> assumption) (univ_mem : (Set.univ : Set E3) ∈ 𝓝 x)
  have he (a : Fin n) (ha : a ∉ ({i,j} : Set _)) := (hy a).2 ha
  refine ⟨y,(d.shared hij).mpr ⟨(hy i).1 (by simp),(hy j).1 (by simp),s,?_,hm⟩,?_⟩
  · intro a ha
    have h' := he a (fun e => ha ((hy a).1 e))
    split at h'
    · exact iff_of_true ‹_› h'
    · exact iff_of_false ‹_› (not_lt.mpr h'.le)
  · intro a hai haj
    have h' := he a (by simp [hai,haj])
    split at h'
    · exact h'.ne'
    · exact h'.ne

/- Parametrize the double line, with its two nodes at 0 and 1. -/

variable {p q : E3}

def lin (p q : E3) (r : ℝ) := p + r • (q - p)

@[simp] theorem lin_zero (p q : E3) : lin p q 0 = p := by simp [lin]
@[simp] theorem lin_one (p q : E3) : lin p q 1 = q := by simp [lin]
theorem lin_cont (p q : E3) : Continuous (lin p q) := by unfold lin; fun_prop
theorem lin_inj (hpq : p ≠ q) : Function.Injective (lin p q) := by
  intro r s h
  exact smul_left_injective ℝ (sub_ne_zero.mpr hpq.symm) (add_left_cancel h)

theorem h_lin (i : Fin n) (p q : E3) (r : ℝ) :
    d.h i (lin p q r) = d.h i p + r * (d.h i q - d.h i p) := by
  rw [lin,d.h_add]
  unfold h
  rw [map_sub]
  ring

theorem h_lin_zero (hp : d.h i p = 0) (hq : d.h i q = 0) (r : ℝ) :
    d.h i (lin p q r) = 0 := by simp [h_lin,hp,hq]

theorem on_double (hij : i ≠ j) (hpq : p ≠ q) (hp : d.mark i j p) (hq : d.mark i j q)
    (hi : d.h i x = 0) (hj : d.h j x = 0) : ∃ r, lin p q r = x := by
  obtain ⟨pi,pj,k,hik,hjk,pk,_⟩ := hp
  have hk : d.h k q ≠ 0 := fun h => hpq
    (d.h_unique hij hik hjk (pi.trans hq.1.symm) (pj.trans hq.2.1.symm) (pk.trans h.symm))
  refine ⟨d.h k x / d.h k q,d.h_unique hij hik hjk
    ((d.h_lin_zero pi hq.1 _).trans hi.symm) ((d.h_lin_zero pj hq.2.1 _).trans hj.symm) ?_⟩
  rw [d.h_lin,pk,sub_zero,zero_add,div_mul_cancel₀ _ hk]

theorem vanishes (hi : d.h i x = 0) (hf : ∀ a, d.h a y ≠ 0 → d.h a x * d.h a y < 0) :
    x ∉ d.face i := by
  rintro ⟨_,s,hs,hne⟩
  have zero (t : Sign n) (ht : d.matchAt x t) : d.P t = 0 := by
    apply d.opp t (d.realized ht)
    apply d.realized (x := y) (s := fun a => !(t a))
    intro a ha
    have h := hf a ha
    have hx : d.h a x ≠ 0 := by intro he; rw [he,zero_mul] at h; exact lt_irrefl _ h
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    change (¬ t a = true) ↔ _
    rw [ht a hx]
    rcases mul_neg_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> constructor <;> intro <;> linarith
  exact hne (sub_eq_zero.mpr
    ((zero _ (d.match_upd hs hi true)).trans (zero _ (d.match_upd hs hi false)).symm))

theorem farMore (M : ℝ) (hij : i ≠ j) (hpq : p ≠ q) (hp : d.mark i j p) (hq : d.mark i j q) :
    ∃ r : ℝ, M < r ∧ lin p q r ∉ d.face i ∧ lin p q (-r) ∉ d.face i := by
  have ev : ∀ᶠ r : ℝ in atTop, ∀ a, a ≠ i → a ≠ j →
      d.h a (lin p q r) * d.h a (lin p q (-r)) < 0 := by
    rw [eventually_all]
    intro a
    by_cases haa : a ≠ i ∧ a ≠ j
    · have hb : d.h a q - d.h a p ≠ 0 := sub_ne_zero.mpr fun he =>
        hpq (d.h_unique hij haa.1.symm haa.2.symm
          (hp.1.trans hq.1.symm) (hp.2.1.trans hq.2.1.symm) he.symm)
      filter_upwards [eventually_gt_atTop (|d.h a p| / |d.h a q - d.h a p|)] with r hr
      intro _ _
      have hf := (div_lt_iff₀ (abs_pos.mpr hb)).mp hr
      have hpos : 0 < r := lt_of_le_of_lt (by positivity) hr
      rw [← abs_of_pos hpos, ← abs_mul] at hf
      have hsq := sq_lt_sq.mpr hf
      rw [d.h_lin,d.h_lin]
      nlinarith
    · exact Eventually.of_forall fun _ hai haj => (haa ⟨hai,haj⟩).elim
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop M).and ev).exists
  have hi := d.h_lin_zero hp.1 hq.1
  have hj := d.h_lin_zero hp.2.1 hq.2.1
  refine ⟨r,hr,d.vanishes (y := lin p q (-r)) (hi _) ?_,d.vanishes (y := lin p q r) (hi _) ?_⟩
  · intro a ha
    exact hr' _ (by rintro rfl; exact ha (hi _)) (by rintro rfl; exact ha (hj _))
  · intro a ha
    rw [mul_comm]
    exact hr' _ (by rintro rfl; exact ha (hi _)) (by rintro rfl; exact ha (hj _))

theorem in_interval {I : Set ℝ} (hij : i ≠ j) (hpq : p ≠ q)
    (hp : d.mark i j p) (hq : d.mark i j q)
    (he : ∀ x, d.mark i j x → x = p ∨ x = q)
    (hc : IsPreconnected I) (h0 : 0 ∉ I) (h1 : 1 ∉ I)
    {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) :
    lin p q r ∈ d.face i ∩ d.face j ↔ lin p q s ∈ d.face i ∩ d.face j := by
  refine hc.induction₂ (fun a b => lin p q a ∈ d.face i ∩ d.face j ↔
    lin p q b ∈ d.face i ∩ d.face j) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hr hs
  intro a ha
  have hn : ¬ d.mark i j (lin p q a) := by
    intro hm
    rcases he _ hm with eq|eq
    · exact h0 ((lin_inj hpq (eq.trans (lin_zero p q).symm)) ▸ ha)
    · exact h1 ((lin_inj hpq (eq.trans (lin_one p q).symm)) ▸ ha)
  have hi := d.h_lin_zero hp.1 hq.1
  have hj := d.h_lin_zero hp.2.1 hq.2.1
  filter_upwards [((lin_cont p q).continuousWithinAt (x := a) (s := I)).eventually
    (d.locally_shared hij (hi a) (hj a) hn)] with b hb
  exact hb (hi b) (hj b)

set_option maxHeartbeats 800000 in
theorem edge_eq (hij : i ≠ j) (hpq : p ≠ q) (hp : d.mark i j p) (hq : d.mark i j q)
    (he : ∀ x, d.mark i j x → x = p ∨ x = q) :
    d.face i ∩ d.face j = segment ℝ p q := by
  obtain ⟨r,hr,hf,hf'⟩ := d.farMore 1 hij hpq hp hq
  have bound (a : ℝ) (ha : lin p q a ∈ d.face i ∩ d.face j) : a ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · by_contra! hn
      exact hf' ((d.in_interval hij hpq hp hq he
        (isPreconnected_Iio (a := (0 : ℝ))) (by simp) (by simp)
        (show a < 0 from hn) (show -r < 0 by linarith)).mp ha).1
    · by_contra! hn
      exact hf ((d.in_interval hij hpq hp hq he
        (isPreconnected_Ioi (a := (1 : ℝ))) (by simp) (by simp)
        (show 1 < a from hn) hr).mp ha).1
  rw [segment_eq_image']
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨a,rfl⟩ := d.on_double hij hpq hp hq hx.1.1 hx.2.1
    exact ⟨a,bound a hx,rfl⟩
  · rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    change lin p q a ∈ _
    rcases ha.eq_or_lt with rfl|ha
    · rw [lin_zero]; exact d.mark_shared hij hp
    rcases hb.eq_or_lt with rfl|hb
    · rw [lin_one]; exact d.mark_shared hij hq
    obtain ⟨y,hy,hn⟩ := d.nonnode_shared hij (d.mark_shared hij hp)
    obtain ⟨b,rfl⟩ := d.on_double hij hpq hp hq hy.1.1 hy.2.1
    have hm : ¬ d.mark i j (lin p q b) := by
      rintro ⟨_,_,k,hik,hjk,hk,_⟩
      exact hn _ hik.symm hjk.symm hk
    have b0 : b ≠ 0 := by intro e; rw [e,lin_zero] at hm; contradiction
    have b1 : b ≠ 1 := by intro e; rw [e,lin_one] at hm; contradiction
    have bi := bound b hy
    exact (d.in_interval hij hpq hp hq he (isPreconnected_Ioo (a := (0:ℝ)) (b := 1))
      (by simp) (by simp) ⟨lt_of_le_of_ne bi.1 b0.symm,lt_of_le_of_ne bi.2 b1⟩
      ⟨ha,hb⟩).mp hy

theorem edge (hij : i ≠ j) :
    ∃ p q, p ≠ q ∧ d.mark i j p ∧ d.mark i j q ∧
      (∀ x, d.mark i j x → x = p ∨ x = q) ∧ d.face i ∩ d.face j = segment ℝ p q := by
  obtain ⟨p,q,hpq,hp,hq,he⟩ := d.two_marks hij
  exact ⟨p,q,hpq,hp,hq,he,d.edge_eq hij hpq hp hq he⟩

theorem forced_diff (hij : i ≠ j) (hx : x ∈ d.face i ∩ d.face j) (hm : ¬ d.mark i j x)
    (hs : d.matchAt x s) (ht : d.matchAt x t) (he : s j = t j) :
    diff i d.P s = diff i d.P t := by
  obtain ⟨hi,hj,u,hu,hne⟩ := (d.shared hij).mp hx
  have hs' := d.mixed_fixed hij hi hj hm hu hs
  have ht' := d.mixed_fixed hij hi hj hm hu ht
  rw [diff_comm hij] at hne hs' ht'
  have hst : ∀ b, diff i d.P (update s j b) = diff i d.P (update t j b) := by
    have v1 := d.diff_range (d.match_upd hs hj true) hi
    have v2 := d.diff_range (d.match_upd hs hj false) hi
    have v3 := d.diff_range (d.match_upd ht hj true) hi
    have v4 := d.diff_range (d.match_upd ht hj false) hi
    simp only [diff] at hne hs' ht' v1 v2 v3 v4 ⊢
    intro b
    cases b <;> omega
  have e := hst (s j)
  rw [Function.update_eq_self,he,Function.update_eq_self] at e
  exact e

theorem third_mark (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x ∈ d.face i) (hj : x ∈ d.face j) (hk : x ∈ d.face k) :
    {i,j,k} ∈ d.T := by
  have hm : d.mark i j x := by
    by_contra hn
    obtain ⟨_,_,s,hs,hne⟩ := (d.shared hik.symm).mp ⟨hk,hi⟩
    apply hne
    exact sub_eq_zero.mpr (d.forced_diff hij ⟨hi,hj⟩ hn
      (d.match_upd hs hk.1 true) (d.match_upd hs hk.1 false) (by simp [hjk]))
  obtain ⟨_,_,a,hia,hja,ha,ht⟩ := hm
  by_cases e : a = k
  · exact e ▸ ht
  · exact (d.no_four hi.1 hj.1 hk.1 hij hik hjk hia.symm hja.symm e ha).elim

theorem mark_third (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : d.h i x = 0) (hj : d.h j x = 0) (hk : d.h k x = 0)
    (ht : {i,j,k} ∈ d.T) : x ∈ d.face k := by
  apply (d.mark_shared hik (x := x) ?_).2
  exact ⟨hi,hk,j,hij,hjk.symm,hj,by rw [Finset.pair_comm]; exact ht⟩

/- Relative interior and boundary. -/

def full (i : Fin n) (x : E3) : Prop := ∀ s, d.matchAt x s → diff i d.P s ≠ 0

theorem interior_near (hi : d.h i x = 0) (hs : d.matchAt x s)
    {U : Set E3} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, d.h i y = 0 ∧ ∀ᶠ z in 𝓝 y, ∀ t, d.matchAt z t → diff i d.P t = diff i d.P s := by
  obtain ⟨y,hy,h⟩ := d.near hs {i} (by simpa) hu
  refine ⟨y,hy,(h i).1 rfl,?_⟩
  filter_upwards [d.restrict y] with z hz
  intro t ht
  apply diff_congr
  intro a hai
  have ha := (h a).2 hai
  split at ha
  · exact ((hz t ht a ha.ne').mpr ha).trans (Eq.symm ‹s a = true›)
  · exact Bool.eq_iff_iff.mpr (iff_of_false
      (mt (hz t ht a ha.ne).mp (not_lt.mpr ha.le)) ‹_›)

theorem mem_of_full (hi : d.h i x = 0) (hf : d.full i x) : x ∈ d.face i := by
  obtain ⟨s,hs⟩ := d.signs x
  exact ⟨hi,s,hs,hf _ hs⟩

theorem full_iff (hi : d.h i x = 0) :
    d.full i x ↔ ∀ᶠ y in 𝓝 x, d.h i y = 0 → y ∈ d.face i := by
  constructor
  · intro hf
    filter_upwards [d.restrict x] with y hy
    exact fun h => d.mem_of_full h (fun s hs => hf _ (hy s hs))
  · intro hev s hs hz
    obtain ⟨y,hy,yi,he⟩ := d.interior_near hi hs hev
    obtain ⟨_,t,ht,hne⟩ := hy yi
    exact hne ((he.self_of_nhds t ht).trans hz)

theorem full_near (hx : x ∈ d.face i) {U : Set E3} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, d.h i y = 0 ∧ d.full i y := by
  obtain ⟨hi,s,hs,hne⟩ := hx
  obtain ⟨y,hy,yi,he⟩ := d.interior_near hi hs hu
  exact ⟨y,hy,yi, fun t ht => by rw [he.self_of_nhds t ht]; exact hne⟩

theorem full_not_shared (hij : i ≠ j) (hx : x ∈ d.face i ∩ d.face j) : ¬ d.full i x := by
  obtain ⟨hi,hj,s,hs,hm⟩ := (d.shared hij).mp hx
  intro hf
  rw [diff_comm hij,diff] at hm
  have val (b : Bool) :=
    (d.diff_range (d.match_upd hs hj b) hi).resolve_left (hf _ (d.match_upd hs hj b))
  exact hm (sub_eq_zero.mpr ((val true).trans (val false).symm))

theorem agree_label (hs : d.matchAt x s) (ht : d.matchAt x t)
    (hh : ∀ i, x ∈ d.face i → s i = t i) : d.P s = d.P t := by
  suffices aux : ∀ u : Finset (Fin n), (∀ a, a ∉ u → s a = t a) → d.P s = d.P t from
    aux Finset.univ (by simp)
  intro u
  induction u using Finset.induction_on generalizing s with
  | empty =>
    intro h
    rw [show s = t from funext fun a => h a (by simp)]
  | @insert a u ha ih =>
    intro h
    by_cases he : s a = t a
    · apply ih hs hh
      intro b hb
      by_cases e : b = a
      · exact e.symm ▸ he
      exact h b (by simp [e,hb])
    have hz : d.h a x = 0 := by_contra fun h' => he (d.fixed hs ht h')
    have hzero : diff a d.P s = 0 := by_contra fun h' => he (hh a ⟨hz,s,hs,h'⟩)
    have step : d.P s = d.P (update s a (t a)) := by
      have aux : d.P (update s a (s a)) = d.P (update s a (t a)) := by
        have eq := sub_eq_zero.mp hzero
        cases s a <;> cases t a <;> first | rfl | exact eq | exact eq.symm
      rwa [Function.update_eq_self] at aux
    refine step.trans (ih (d.match_upd hs hz _) ?_ ?_)
    · intro b hb
      by_cases e : b = a
      · simp [e]
      rw [Function.update_of_ne e]
      exact hh b hb
    · intro b hb
      by_cases e : b = a
      · simp [e]
      rw [Function.update_of_ne e]
      exact h b (by simp [e,hb])

theorem boundary_iff (hx : x ∈ d.face i) :
    ¬ d.full i x ↔ ∃ j, i ≠ j ∧ x ∈ d.face j := by
  constructor
  · intro hn
    by_contra! hn'
    obtain ⟨hi,s,hs,hne⟩ := hx
    apply hn
    intro t ht
    have hh (b : Bool) : d.P (update t i b) = d.P (update s i b) := by
      apply d.agree_label (d.match_upd ht hi b) (d.match_upd hs hi b)
      intro j hj
      have eq : i = j := by_contra fun hij => hn' j hij hj
      simp [eq]
    simpa only [diff,hh] using hne
  · rintro ⟨j,hij,hj⟩
    exact d.full_not_shared hij ⟨hx,hj⟩

include d in
theorem other (i : Fin n) : ∃ j, i ≠ j := by
  have h : 7 < n := d.size
  by_cases he : i = ⟨0,by omega⟩
  · exact ⟨⟨1,by omega⟩, by rw [he]; exact fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩
  · exact ⟨_,he⟩

theorem has_face (i : Fin n) : (d.face i).Nonempty := by
  obtain ⟨j,hij⟩ := d.other i
  obtain ⟨p,_,_,hp,_⟩ := d.two_marks hij
  exact ⟨p,(d.mark_shared hij hp).1⟩

def anchor (i : Fin n) : E3 := (d.has_face i).choose
theorem anchor_h (i : Fin n) : d.h i (d.anchor i) = 0 := (d.has_face i).choose_spec.1
def plane (i : Fin n) := AffineSubspace.mk' (d.anchor i) (d.A i).ker

@[simp] theorem plane_mem : x ∈ d.plane i ↔ d.h i x = 0 := by
  have hh := d.anchor_h i
  rw [plane,AffineSubspace.mem_mk',vsub_eq_sub,LinearMap.mem_ker,map_sub]
  unfold h at *
  constructor <;> intro <;> linarith

theorem plane_rank (i : Fin n) : Module.finrank ℝ (d.plane i).direction = 2 := by
  have surj : Function.Surjective (d.A i) := by
    intro a
    obtain ⟨v,hv⟩ := d.prescribe (d.anchor i) (fun _ => a)
    exact ⟨v,hv i (d.anchor_h i)⟩
  have ht := (d.A i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_euclideanSpace] at ht
  rw [plane,AffineSubspace.direction_mk']
  simp at ht
  omega

theorem span (i : Fin n) : affineSpan ℝ (d.face i) = d.plane i := by
  apply le_antisymm
  · exact affineSpan_le.mpr fun _ hx => d.plane_mem.mpr hx.1
  obtain ⟨x,hx⟩ := d.has_face i
  obtain ⟨p,_,hp,hf⟩ := d.full_near hx (univ_mem : Set.univ ∈ 𝓝 x)
  have hp' := subset_affineSpan ℝ (d.face i) (d.mem_of_full hp hf)
  intro q hq
  have ht : Tendsto (lin p q) (𝓝[>] 0) (𝓝 p) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (lin_cont p q).tendsto 0)
  obtain ⟨r,hr,hh⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (ht.eventually ((d.full_iff hp).mp hf))).exists
  have hm := subset_affineSpan ℝ (d.face i) (hh (d.h_lin_zero hp (d.plane_mem.mp hq) r))
  have he := (affineSpan ℝ (d.face i)).smul_vsub_vadd_mem r⁻¹ hm hp' hp'
  rw [vsub_eq_sub,vadd_eq_add,lin,add_sub_cancel_left,inv_smul_smul₀ hr.ne',sub_add_cancel] at he
  exact he

theorem coplanar (i : Fin n) : Coplanar ℝ (d.face i) := by
  rw [coplanar_iff_finrank_le_two,← direction_affineSpan,d.span,d.plane_rank]

set_option maxHeartbeats 800000 in
theorem not_coplanar (hij : i ≠ j) : ¬ Coplanar ℝ (d.face i ∪ d.face j) := by
  intro hc
  let Q := affineSpan ℝ (d.face i ∪ d.face j)
  have hq : Module.finrank ℝ Q.direction ≤ 2 := by
    rw [show Q = _ from rfl,direction_affineSpan]
    exact coplanar_iff_finrank_le_two.mp hc
  have hi : d.plane i ≤ Q := by
    rw [← d.span]; exact affineSpan_mono ℝ Set.subset_union_left
  have hj : d.plane j ≤ Q := by
    rw [← d.span]; exact affineSpan_mono ℝ Set.subset_union_right
  have eq (k : Fin n) (hk : d.plane k ≤ Q) : (d.A k).ker = Q.direction := by
    have e := Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hk)
      (by rw [d.plane_rank]; exact hq)
    rwa [plane,AffineSubspace.direction_mk'] at e
  obtain ⟨p,_,_,hp,_⟩ := d.two_marks hij
  obtain ⟨v,hv⟩ := d.prescribe p (fun a => if a = i then 0 else 1)
  have hh : v ∈ (d.A i).ker := by rw [LinearMap.mem_ker,hv _ hp.1,if_pos rfl]
  rw [eq i hi,← eq j hj,LinearMap.mem_ker,hv _ hp.2.1,if_neg hij.symm] at hh
  exact one_ne_zero hh

theorem face_front (i : Fin n) (x : E3) :
    x ∈ intrinsicFrontier ℝ (d.face i) ↔ x ∈ d.face i ∧ ¬ d.full i x := by
  have aux (y : affineSpan ℝ (d.face i)) :
      y ∈ frontier (Subtype.val ⁻¹' d.face i) ↔ y.val ∈ d.face i ∧ ¬ d.full i y.val := by
    have hplane (p : E3) (h : p ∈ affineSpan ℝ (d.face i)) : d.h i p = 0 := by
      rwa [d.span,d.plane_mem] at h
    have hy := hplane y.val y.property
    rw [frontier,((d.closed_face i).preimage continuous_subtype_val).closure_eq,
      Set.mem_sdiff,Set.mem_preimage,mem_interior_iff_mem_nhds,nhds_subtype,mem_comap,
      d.full_iff hy]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨U,hU,hu⟩
      filter_upwards [hU] with z hz
      intro he
      have he' : z ∈ affineSpan ℝ (d.face i) := by rw [d.span,d.plane_mem]; exact he
      exact hu (show (⟨z,he'⟩ : affineSpan ℝ (d.face i)) ∈ Subtype.val ⁻¹' U from hz)
    · intro he
      refine ⟨_,he,?_⟩
      intro z hz
      exact hz (hplane z.val z.property)
  rw [mem_intrinsicFrontier]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (aux y).mp hy
  · rintro h
    exact ⟨⟨x,subset_affineSpan ℝ _ h.1⟩,(aux _).mpr h,rfl⟩

theorem whole (hij : i ≠ j) : IsWholeSide (d.face i) (d.face i ∩ d.face j) := by
  obtain ⟨p,q,hpq,hp,_,_,he⟩ := d.edge hij
  refine ⟨⟨fun x hx => (d.face_front i x).mpr ⟨hx.1,d.full_not_shared hij hx⟩,
    p,q,hpq,he⟩,?_⟩
  rintro _ ⟨hf,a,b,_,rfl⟩ hsub x hx
  obtain ⟨z,hz,hreg⟩ := d.nonnode_shared hij (d.mark_shared hij hp)
  have ht : Tendsto (lin x z) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (lin_cont x z).tendsto 0)
  refine ⟨((d.face_front _ _).mp (hf hx)).1,(d.closed_face j).mem_of_tendsto ht ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)), ht.eventually (d.stable x)] with r hr hr' hs
  have hr0 : 0 < r := hr
  have hr1 : r < 1 := hr'
  have hm : lin x z r ∈ segment ℝ a b := by
    apply (convex_segment a b).segment_subset hx (hsub hz)
    rw [segment_eq_image']
    exact ⟨r,⟨hr0.le,hr1.le⟩,rfl⟩
  obtain ⟨hi,hn⟩ := (d.face_front i _).mp (hf hm)
  obtain ⟨k,hik,hk⟩ := (d.boundary_iff hi).mp hn
  by_cases hkj : k = j
  · exact hkj ▸ hk
  have zero : d.h k x = 0 := by_contra fun he => (hs k he).1 hk.1
  have h := hk.1
  rw [d.h_lin,zero,sub_zero,zero_add] at h
  exact (mul_ne_zero hr0.ne' (hreg k hik.symm hkj) h).elim

theorem shares (hij : i ≠ j) : SharesExactlyOneEdge (d.face i) (d.face j) :=
  ⟨d.whole hij,by rw [Set.inter_comm]; exact d.whole hij.symm⟩

/- Local surface coordinates. The two open sides are defined on all of space. -/

def surface := ⋃ i, d.face i
def shade (a : ℤ) := {x : E3 | ∀ s, d.matchAt x s → d.P s = a}

theorem shade_open (a : ℤ) : IsOpen (d.shade a) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [d.restrict x] with y hy
  exact fun s hs => hx s (hy _ hs)

theorem shade_disj : Disjoint (d.shade 0) (d.shade 8) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨s,hs⟩ := d.signs x
  exact (by norm_num : (0:ℤ) ≠ 8) ((hx s hs).symm.trans (hy s hs))

theorem no_shade (hx : x ∈ d.surface) (a : ℤ) : x ∉ d.shade a := by
  obtain ⟨i,hi,s,hs,hne⟩ := Set.mem_iUnion.mp hx
  intro h
  exact hne (sub_eq_zero.mpr ((h _ (d.match_upd hs hi true)).trans
      (h _ (d.match_upd hs hi false)).symm))

theorem shaded (hx : x ∉ d.surface) : x ∈ d.shade 0 ∪ d.shade 8 := by
  obtain ⟨s,hs⟩ := d.signs x
  have he : x ∈ d.shade (d.P s) :=
    fun t ht => d.agree_label ht hs (fun k hk => (hx (Set.mem_iUnion.mpr ⟨k,hk⟩)).elim)
  rcases d.label hs with h|h <;> rw [h] at he
  · exact Or.inl he
  · exact Or.inr he

theorem winning (hx : x ∈ d.surface) : ∃ s, d.matchAt x s ∧ d.P s = 8 := by
  obtain ⟨i,hi,s,hs,hne⟩ := Set.mem_iUnion.mp hx
  exact ⟨_,d.match_upd hs hi true,((d.diff_values hs hi).resolve_left hne).2.1⟩

theorem losing (hx : x ∈ d.surface) : ∃ s, d.matchAt x s ∧ d.P s = 0 := by
  obtain ⟨i,hi,s,hs,hne⟩ := Set.mem_iUnion.mp hx
  exact ⟨_,d.match_upd hs hi false,((d.diff_values hs hi).resolve_left hne).2.2⟩

def room (p v : E3) := {x : E3 | ∀ i, d.A i v ≠ -1 →
  d.h i x ≠ 0 ∧ (0 < d.h i x ↔ 0 < d.h i p)}

variable {v : E3}

theorem room_open (p v : E3) : IsOpen (d.room p v) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [d.stable x] with y hy
  intro i hi
  exact ⟨(hy i (hx i hi).1).1, (hy i (hx i hi).1).2.trans (hx i hi).2⟩

theorem forward (hx : x ∈ d.room p v) (hy : y ∈ d.room p v)
    {r : ℝ} (hr : 0 < r) (he : x + r • v = y)
    (hs : d.matchAt x s) (ht : d.matchAt y t) : s ≤ t := by
  intro i
  rw [Bool.le_iff_imp]
  intro hsi
  by_cases hv : d.A i v = -1
  · have h0 : 0 ≤ d.h i x := by
      by_cases hz : d.h i x = 0
      · exact hz.ge
      · exact ((hs i hz).mp hsi).le
    have h1 : 0 < d.h i y := by rw [← he,d.h_add,hv]; linarith
    exact (ht _ h1.ne').mpr h1
  · exact (ht i (hy i hv).1).mpr ((hy i hv).2.mpr ((hx i hv).2.mp
      ((hs i (hx i hv).1).mp hsi)))

theorem upper (hx : x ∈ d.room p v) (hy : y ∈ d.room p v)
    {r : ℝ} (hr : 0 < r) (he : x + r • v = y) (hs : x ∈ d.surface) :
    y ∈ d.shade 8 := by
  obtain ⟨s,h,w⟩ := d.winning hs
  intro t ht
  have := d.mono _ _ (d.realized h) (d.realized ht) (d.forward hx hy hr he h ht)
  have := d.label ht
  omega

theorem lower (hx : x ∈ d.room p v) (hy : y ∈ d.room p v)
    {r : ℝ} (hr : 0 < r) (he : x + r • v = y) (hs : y ∈ d.surface) :
    x ∈ d.shade 0 := by
  obtain ⟨s,h,w⟩ := d.losing hs
  intro t ht
  have := d.mono _ _ (d.realized ht) (d.realized h) (d.forward hx hy hr he ht h)
  have := d.label ht
  omega

theorem meets (hx : x ∈ d.shade 0) (hy : y ∈ d.shade 8) :
    ∃ z ∈ segment ℝ x y, z ∈ d.surface := by
  by_contra! hn
  obtain ⟨z,_,hz,hz'⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected
    _ _ (d.shade_open 0) (d.shade_open 8) (fun _ h => d.shaded (hn _ h))
    ⟨x,left_mem_segment _ _ _,hx⟩ ⟨y,right_mem_segment _ _ _,hy⟩
  exact Set.disjoint_left.mp d.shade_disj hz hz'

abbrev E2 := EuclideanSpace ℝ (Fin 2)

structure Proj (v : E3) where
  L : E3 →ₗ[ℝ] E2
  lift : E2 →ₗ[ℝ] E3
  onto : ∀ y, L (lift y) = y
  kill : L v = 0
  fiber : ∀ x y, L x = L y → ∃ r : ℝ, x + r • v = y

set_option maxHeartbeats 800000 in
theorem projection (hi : d.A i v = -1) : Nonempty (Proj v) := by
  have hr := d.plane_rank i
  rw [plane,AffineSubspace.direction_mk'] at hr
  let e := LinearEquiv.ofFinrankEq (d.A i).ker E2 (R := ℝ) (by
    rw [hr,finrank_euclideanSpace,Fintype.card_fin])
  let f : E3 →ₗ[ℝ] E3 := LinearMap.id + (d.A i).smulRight v
  have ff (x : E3) : f x = x + d.A i x • v := rfl
  let g := f.codRestrict (d.A i).ker (fun x => by
    rw [LinearMap.mem_ker,ff,map_add,map_smul,hi]; simp)
  refine ⟨⟨e.toLinearMap.comp g, (d.A i).ker.subtype.comp e.symm.toLinearMap, ?_, ?_, ?_⟩⟩
  · intro y
    change e (g (e.symm y).val) = y
    have eg : g (e.symm y).val = e.symm y := by
      apply Subtype.ext
      change f _ = _
      rw [ff,LinearMap.mem_ker.mp (e.symm y).property,zero_smul,add_zero]
    rw [eg,e.apply_symm_apply]
  · change e (g v) = 0
    rw [← map_zero e]
    apply congrArg e
    apply Subtype.ext
    change f v = 0
    rw [ff,hi,neg_one_smul,add_neg_cancel]
  · intro x y h
    have h' : f x = f y := congrArg Subtype.val (e.injective h)
    rw [ff,ff] at h'
    exact ⟨d.A i x - d.A i y,by rw [sub_smul,← add_sub_assoc,h',add_sub_cancel_right]⟩

theorem proj_inj (f : Proj v) (p : E3) : Set.InjOn f.L (d.surface ∩ d.room p v) := by
  rintro x ⟨hx,hm⟩ y ⟨hy,hn⟩ he
  obtain ⟨r,hr⟩ := f.fiber x y he
  rcases lt_trichotomy 0 r with h|h|h
  · exact (d.no_shade hy 8 (d.upper hm hn h hr hx)).elim
  · simpa [← h] using hr
  · have e : y + (-r) • v = x := by rw [← hr,neg_smul,add_neg_cancel_right]
    exact (d.no_shade hx 8 (d.upper hn hm (neg_pos.mpr h) e hy)).elim

set_option maxHeartbeats 800000 in
theorem proj_open (f : Proj v) {U : Set E3} (hu : IsOpen U) (hsub : U ⊆ d.room p v) :
    IsOpen (f.L '' (d.surface ∩ U)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,⟨hx,hU⟩,rfl⟩
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hu x hU
  let B := Metric.ball x ε
  have hB : B ∈ 𝓝 x := Metric.ball_mem_nhds _ hε
  have ht (w : E3) : Tendsto (fun r : ℝ => x + r • w) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => x + r • w) by fun_prop).tendsto 0
  obtain ⟨r,hr,h1,h0⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (((ht v).eventually hB).and ((ht (-v)).eventually hB))).exists
  have ha := d.lower (hsub (hb h0)) (hsub hU) hr (by rw [smul_neg]; abel) hx
  have hc := d.upper (hsub hU) (hsub (hb h1)) hr rfl hx
  let shift (a : E3) (w : E2) := a + f.lift (w - f.L x)
  have near' (a : E3) (k : ℤ) (ha : a ∈ B) (h : a ∈ d.shade k) :
      ∀ᶠ w in 𝓝 (f.L x), shift a w ∈ B ∩ d.shade k := by
    have hs : Continuous (shift a) := continuous_const.add
      (f.lift.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    apply hs.continuousAt.eventually
    apply (Metric.isOpen_ball.inter (d.shade_open k)).mem_nhds
    simpa [shift,B] using (show a ∈ B ∩ d.shade k from ⟨ha,h⟩)
  filter_upwards [near' _ _ h0 ha,near' _ _ h1 hc] with w hw hw'
  obtain ⟨z,hz,hzs⟩ := d.meets hw.2 hw'.2
  refine ⟨z,⟨hzs,hb ((convex_ball x ε).segment_subset hw.1 hw'.1 hz)⟩,?_⟩
  rw [segment_eq_image'] at hz
  obtain ⟨a,_,rfl⟩ := hz
  simp [shift,map_smul,f.onto,f.kill]

theorem ballHomeo (c : E2) {r : ℝ} (hr : 0 < r) : Nonempty (↥(Metric.ball c r) ≃ₜ E2) := by
  have eq := (OpenPartialHomeomorph.unitBallBall (E := E2) c r hr).toHomeomorphSourceTarget
  change ↥(Metric.ball (0:E2) 1) ≃ₜ ↥(Metric.ball c r) at eq
  exact ⟨eq.symm.trans Homeomorph.unitBall.symm⟩

theorem on_patch (p : E3) (f : Proj v) {U : Set E3} (hu : IsOpen U)
    (hs : U ⊆ d.room p v) :
    IsOpenMap (fun z : ↥(d.surface ∩ U) => f.L z.val) := by
  intro s h
  obtain ⟨W,hw,rfl⟩ := (isOpen_induced_iff (f := (Subtype.val : ↥(d.surface ∩ U) → E3))).mp h
  have eq : (fun z : ↥(d.surface ∩ U) => f.L z.val) '' (Subtype.val ⁻¹' W) =
      f.L '' (d.surface ∩ (U ∩ W)) := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨z.property.1,z.property.2,hz⟩,rfl⟩
    · rintro ⟨z,⟨hz,hz',hz''⟩,rfl⟩
      exact ⟨⟨z,hz,hz'⟩,hz'',rfl⟩
  rw [eq]
  exact d.proj_open (p := p) f (hu.inter hw) (fun z hz => hs hz.1)

theorem sub_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} {B : Set Y} (c : Continuous f) (h : Set.BijOn f S B)
    (ho : IsOpenMap (fun a : S => f a)) : Nonempty (S ≃ₜ B) := by
  let g : S → Y := fun z => f z
  have hB (z : S) : g z ∈ B := h.mapsTo z.property
  have hb : Function.Bijective (Set.codRestrict g B hB) := by
    constructor
    · intro a b he
      exact Subtype.ext (h.injOn a.property b.property (congrArg Subtype.val he))
    · rintro ⟨w,hw⟩
      obtain ⟨z,hz,rfl⟩ := h.surjOn hw
      exact ⟨⟨z,hz⟩,rfl⟩
  have hc : Continuous g := c.comp continuous_subtype_val
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen
    (hc.codRestrict hB) (ho.codRestrict hB)⟩

theorem local_data (p : E3) (hp : p ∈ d.surface) :
    ∃ v, Nonempty (Proj v) ∧ p ∈ d.room p v := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show p ∈ ⋃ i, d.face i from hp)
  obtain ⟨v,hv⟩ := d.prescribe p (fun _ => -1)
  exact ⟨v,d.projection (i := i) (v := v) (hv i hi.1),fun j hj => ⟨mt (hv j) hj,Iff.rfl⟩⟩

theorem chart_ball (p : E3) (hp : p ∈ d.surface) (f : Proj v) (hroom : p ∈ d.room p v) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (f.L p) r ⊆ f.L '' (d.surface ∩ d.room p v) := by
  have hopen := d.proj_open (p := p) f (d.room_open p v) (Set.Subset.refl (d.room p v))
  have him : f.L p ∈ f.L '' (d.surface ∩ d.room p v) := ⟨p,⟨hp,hroom⟩,rfl⟩
  exact Metric.isOpen_iff.mp hopen _ him

theorem chart_bij (p : E3) (f : Proj v) (B : Set E2)
    (hb : B ⊆ f.L '' (d.surface ∩ d.room p v)) :
    Set.BijOn f.L (d.surface ∩ (d.room p v ∩ f.L ⁻¹' B)) B := by
  refine ⟨fun x hx => hx.2.2,?_,?_⟩
  · intro a ha b hb' he
    exact d.proj_inj f p (x₁ := a) (x₂ := b) ⟨ha.1,ha.2.1⟩ ⟨hb'.1,hb'.2.1⟩ he
  · intro w hw
    obtain ⟨z,⟨hz,hz'⟩,rfl⟩ := hb hw
    exact ⟨z,⟨hz,hz',hw⟩,rfl⟩

theorem patch_homeo (p : E3) (f : Proj v) (B : Set E2) (hB : IsOpen B)
    (hb : B ⊆ f.L '' (d.surface ∩ d.room p v)) :
    Nonempty (↥(d.surface ∩ (d.room p v ∩ f.L ⁻¹' B)) ≃ₜ B) := by
  have hu := (d.room_open p v).inter (hB.preimage f.L.continuous_of_finiteDimensional)
  exact sub_homeo f.L.continuous_of_finiteDimensional (d.chart_bij p f B hb)
    (d.on_patch p f hu (fun _ hz => hz.1))

set_option maxHeartbeats 800000 in
theorem surface_ok : IsClosedSurface d.surface := by
  intro p hp
  obtain ⟨v,⟨f⟩,hroom⟩ := d.local_data p hp
  obtain ⟨r,hr,hb⟩ := d.chart_ball p hp f hroom
  let B := Metric.ball (f.L p) r
  have hB : IsOpen B := Metric.isOpen_ball
  obtain ⟨e⟩ := d.patch_homeo p f B hB hb
  obtain ⟨E⟩ := ballHomeo (f.L p) hr
  have hmem : f.L p ∈ Metric.ball (f.L p) r := Metric.mem_ball_self hr
  let U := d.room p v ∩ f.L ⁻¹' B
  have hu : IsOpen U := (d.room_open p v).inter (hB.preimage f.L.continuous_of_finiteDimensional)
  have hpu : p ∈ U := ⟨hroom,hmem⟩
  have he : Nonempty (↥(d.surface ∩ U) ≃ₜ E2) := ⟨e.trans E⟩
  exact ⟨U,hu,hpu,he⟩

end Data

/- We use the product plane for the polygon argument. -/
namespace Poly

abbrev Pt := ℝ × ℝ
abbrev seg (p q : Pt) := segment ℝ p q
abbrev op (p q : Pt) := openSegment ℝ p q

def atR (p q : Pt) (r : ℝ) := p + r • (q - p)

def det (p q x : Pt) := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

variable {p q a b c x y z : Pt} {s t r : ℝ}

@[simp] theorem atR_zero (p q : Pt) : atR p q 0 = p := by simp [atR]
@[simp] theorem atR_one (p q : Pt) : atR p q 1 = q := by simp [atR]
theorem atR_cont (p q : Pt) : Continuous (atR p q) := by unfold atR; fun_prop

theorem atR_inj (h : p ≠ q) : Function.Injective (atR p q) :=
  fun _ _ he => smul_left_injective ℝ (sub_ne_zero.mpr h.symm) (add_left_cancel he)

theorem atR_rev (p q : Pt) (r : ℝ) : atR p q r = atR q p (1-r) := by
  unfold atR
  module

theorem seg_image (p q : Pt) : seg p q = atR p q '' Set.Icc 0 1 := segment_eq_image' ℝ p q

theorem op_image (p q : Pt) : op p q = atR p q '' Set.Ioo 0 1 := openSegment_eq_image' ℝ p q

@[simp] theorem det_self (p q : Pt) : det p q p = 0 := by simp [det]
@[simp] theorem det_self' (p q : Pt) : det p q q = 0 := by unfold det; ring
@[simp] theorem det_same (p q : Pt) : det p p q = 0 := by simp [det]
theorem det_cyc (a b c : Pt) : det a b c = det b c a := by unfold det; ring
theorem det_neg (a b c : Pt) : det a b c = -det a c b := by unfold det; ring
theorem det_swap (a b c : Pt) : det a b c = -det b a c := by unfold det; ring

theorem det_at (a b p q : Pt) (t : ℝ) :
    det a b (atR p q t) = (1-t) * det a b p + t * det a b q := by
  simp [atR,det]
  ring

theorem det_cont (p q : Pt) : Continuous (det p q) := by unfold det; fun_prop

theorem at_seg (p q : Pt) (h0 : 0 ≤ t) (h1 : t ≤ 1) : atR p q t ∈ seg p q := by
  rw [seg_image]; exact ⟨_,⟨h0,h1⟩,rfl⟩

theorem at_op (p q : Pt) (h0 : 0 < t) (h1 : t < 1) : atR p q t ∈ op p q := by
  rw [op_image]; exact ⟨_,⟨h0,h1⟩,rfl⟩

theorem seg_cases (hx : x ∈ seg p q) : x = p ∨ x = q ∨ x ∈ op p q := by
  rw [seg_image] at hx
  obtain ⟨t,⟨h0,h1⟩,rfl⟩ := hx
  rcases h0.eq_or_lt with h|h
  · left; rw [← h, atR_zero]
  rcases h1.eq_or_lt with h'|h'
  · right; left; rw [h', atR_one]
  exact Or.inr (Or.inr (at_op _ _ h h'))

theorem op_ne (h : p ≠ q) (hx : x ∈ op p q) : x ≠ p ∧ x ≠ q := by
  rw [op_image] at hx
  obtain ⟨t,⟨h0,h1⟩,rfl⟩ := hx
  exact ⟨fun e => h0.ne' (atR_inj h (e.trans (atR_zero _ _).symm)),
    fun e => h1.ne (atR_inj h (e.trans (atR_one _ _).symm))⟩

theorem seg_det (hx : x ∈ seg p q) : det p q x = 0 := by
  rw [seg_image] at hx
  obtain ⟨t,_,rfl⟩ := hx
  simp [det_at]

theorem det_eq (hpq : p ≠ q) (h : det p q x = 0) : ∃ t, x = atR p q t := by
  unfold det at h
  by_cases ha : q.1 - p.1 = 0
  · have hb : q.2 - p.2 ≠ 0 := fun hb => hpq (Prod.ext (sub_eq_zero.mp ha).symm (sub_eq_zero.mp hb).symm)
    rw [ha,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
    refine ⟨(x.2 - p.2) / (q.2 - p.2),Prod.ext ?_ ?_⟩
    · simp [atR,ha,sub_eq_zero.mp (h.resolve_left hb)]
    · simp [atR,div_mul_cancel₀ _ hb]
  · refine ⟨(x.1 - p.1) / (q.1 - p.1),Prod.ext ?_ ?_⟩
    · simp [atR,div_mul_cancel₀ _ ha]
    · simp [atR]
      field_simp
      linarith

theorem along (p q : Pt) (u w t : ℝ) :
    atR (atR p q u) (atR p q w) t = atR p q ((1-t)*u + t*w) := by
  unfold atR; module

theorem closer {V : Set Pt} (hv : V ∈ 𝓝 p) (q : Pt) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ atR p q t ∈ V := by
  have ht : Tendsto (atR p q) (𝓝[>] 0) (𝓝 p) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (atR_cont p q).tendsto 0)
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (ht'.and (ht.eventually hv))).exists

theorem step_in_seg (hp : p ≠ q) (hx : x ∈ op p q) {y : Pt} (hy : det p q y = 0) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), atR x y t ∈ op p q := by
  obtain ⟨v,rfl⟩ := det_eq hp hy
  rw [op_image] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  have c : Continuous (fun r : ℝ => (1-r)*u + r*v) := by fun_prop
  have h := c.continuousAt (x := 0)
  filter_upwards [h.eventually (isOpen_Ioo.mem_nhds (show (1-(0:ℝ))*u + 0*v ∈ Set.Ioo (0:ℝ) 1 by
    simpa using hu))] with t ht
  rw [along]
  exact at_op _ _ ht.1 ht.2

theorem seg_compact (p q : Pt) : IsCompact (seg p q) := by
  rw [seg_image]
  exact isCompact_Icc.image (atR_cont p q)

def Straight (f : Pt → ℝ) : Prop := ∀ p q t, f (atR p q t) = (1-t)*f p + t*f q

theorem Straight.convex_ge {f : Pt → ℝ} (hf : Straight f) (r : ℝ) :
    Convex ℝ {x | r ≤ f x} := by
  rw [convex_iff_segment_subset]
  intro p hp q hq x hx
  change x ∈ seg p q at hx
  rw [seg_image] at hx
  obtain ⟨t,⟨h0,h1⟩,rfl⟩ := hx
  change r ≤ f (atR p q t)
  rw [hf p q t]
  have ha := mul_le_mul_of_nonneg_left (show r ≤ f p from hp) (sub_nonneg.mpr h1)
  have hb := mul_le_mul_of_nonneg_left (show r ≤ f q from hq) h0
  linarith

theorem Straight.convex_gt {f : Pt → ℝ} (hf : Straight f) (r : ℝ) :
    Convex ℝ {x | r < f x} := by
  rw [convex_iff_segment_subset]
  intro p hp q hq x hx
  change x ∈ seg p q at hx
  rw [seg_image] at hx
  obtain ⟨t,⟨h0,h1⟩,rfl⟩ := hx
  change r < f (atR p q t)
  rw [hf p q t]
  rcases h0.eq_or_lt with h|h
  · simpa [← h] using (show r < f p from hp)
  have ha := mul_le_mul_of_nonneg_left (show r < f p from hp).le (sub_nonneg.mpr h1)
  have hb := mul_lt_mul_of_pos_left (show r < f q from hq) h
  linarith

theorem Straight.neg {f : Pt → ℝ} (hf : Straight f) : Straight (fun x => -f x) := by
  intro p q t
  dsimp only
  rw [hf p q t]; ring

theorem det_straight (p q : Pt) : Straight (det p q) := det_at p q

def w (a b c x : Pt) := det b c x / det a b c

theorem w_straight (a b c : Pt) : Straight (w a b c) := by
  intro p q t
  unfold w
  rw [det_at]
  ring

theorem w_cont (a b c : Pt) : Continuous (w a b c) :=
  (det_cont b c).div_const _

theorem rot (h : det a b c ≠ 0) : det b c a ≠ 0 := by rwa [← det_cyc]
theorem w_self (h : det a b c ≠ 0) : w a b c a = 1 := by rw [w,← det_cyc,div_self h]
@[simp] theorem w_zero (a b c : Pt) : w a b c b = 0 := by simp [w]
@[simp] theorem w_zero' (a b c : Pt) : w a b c c = 0 := by simp [w]

set_option maxHeartbeats 800000 in
theorem w_sum (h : det a b c ≠ 0) (x : Pt) :
    w a b c x + w b c a x + w c a b x = 1 := by
  unfold w
  rw [← det_cyc a b c,det_cyc c a b]
  field_simp
  unfold det
  ring

set_option maxHeartbeats 800000 in
theorem split_pt (h : det a b c ≠ 0) (x : Pt) :
    w a b c x • a + w b c a x • b + w c a b x • c = x := by
  unfold w
  rw [← det_cyc a b c,det_cyc c a b]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> unfold det <;> ring

def tri (a b c : Pt) := convexHull ℝ ({a,b,c} : Set Pt)

theorem tri_rot (a b c : Pt) : tri a b c = tri b c a := by
  unfold tri
  congr 1
  ext
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem tri_convex (a b c : Pt) : Convex ℝ (tri a b c) := convex_convexHull _ _

theorem tri_compact (a b c : Pt) : IsCompact (tri a b c) :=
  Set.Finite.isCompact_convexHull ℝ (by simp)

theorem w_nonneg (h : det a b c ≠ 0) (hx : x ∈ tri a b c) : 0 ≤ w a b c x := by
  apply convexHull_min (t := {y | 0 ≤ w a b c y}) _ ((w_straight a b c).convex_ge 0) hx
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl <;> simp [w_self h]

theorem mix {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : u+v+t=1)
    (a b c : Pt) : u • a + v • b + t • c ∈ tri a b c := by
  have hh := (tri_convex a b c).sum_mem (t := Finset.univ) (w := ![u,v,t])
    (z := ![a,b,c]) (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using hs)
    (by
      intro i _
      apply subset_convexHull ℝ ({a,b,c} : Set Pt)
      fin_cases i <;> simp)
  simpa [Fin.sum_univ_three] using hh

theorem tri_iff (h : det a b c ≠ 0) :
    x ∈ tri a b c ↔ 0 ≤ w a b c x ∧ 0 ≤ w b c a x ∧ 0 ≤ w c a b x := by
  constructor
  · intro hx
    refine ⟨w_nonneg h hx,?_,?_⟩
    · rw [tri_rot] at hx; exact w_nonneg (rot h) hx
    · rw [← tri_rot] at hx; exact w_nonneg (rot (rot h)) hx
  · rintro ⟨hu,hv,ht⟩
    exact (split_pt h x) ▸ mix hu hv ht (w_sum h x) a b c

theorem zero_side (h : det a b c ≠ 0) (hx : x ∈ tri a b c) (hw : w a b c x = 0) :
    x ∈ seg b c := by
  obtain ⟨_,hy,hz⟩ := (tri_iff h).mp hx
  have hs := w_sum h x
  have ht := split_pt h x
  rw [hw,zero_smul,zero_add] at ht
  exact ⟨_,_,hy,hz,by linarith,ht⟩

set_option maxHeartbeats 800000 in
theorem interior_tri (h : det a b c ≠ 0) :
    x ∈ interior (tri a b c) ↔ 0 < w a b c x ∧ 0 < w b c a x ∧ 0 < w c a b x := by
  have pos {p q r : Pt} (hp : det p q r ≠ 0) (hx : x ∈ interior (tri p q r)) :
      0 < w p q r x := by
    have he := w_nonneg hp (interior_subset hx)
    by_contra! hn
    obtain ⟨t,ht,_,ht'⟩ := closer (mem_interior_iff_mem_nhds.mp hx) (atR x p (-1))
    have h' := w_nonneg hp ht'
    rw [w_straight p q r x _ t, w_straight p q r x p (-1),w_self hp,le_antisymm hn he] at h'
    linarith
  constructor
  · intro hx
    exact ⟨pos h hx,pos (rot h) (by rwa [← tri_rot]),pos (rot (rot h)) (by rwa [tri_rot])⟩
  · rintro ⟨ha,hb,hc⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(w_cont a b c).continuousAt.eventually (lt_mem_nhds ha),
      (w_cont b c a).continuousAt.eventually (lt_mem_nhds hb),
      (w_cont c a b).continuousAt.eventually (lt_mem_nhds hc)] with z ha' hb' hc'
    exact (tri_iff h).mpr ⟨le_of_lt ha',le_of_lt hb',le_of_lt hc'⟩

theorem tri_thick (h : det a b c ≠ 0) : (interior (tri a b c)).Nonempty := by
  refine ⟨atR a (atR b c (1/2)) (1/2),(interior_tri h).mpr ?_⟩
  simp only [w_straight a b c _ _ _,w_straight b c a _ _ _,w_straight c a b _ _ _,
    w_self h,w_self (rot h),w_self (rot (rot h)),w_zero,w_zero']
  norm_num

theorem side_front (h : det a b c ≠ 0) (hx : x ∈ seg b c) : x ∈ frontier (tri a b c) := by
  rw [frontier, (tri_compact a b c).isClosed.closure_eq]
  refine ⟨segment_subset_convexHull (by simp : b ∈ ({a,b,c} : Set Pt)) (by simp) hx,fun hi => ?_⟩
  have hw := ((interior_tri h).mp hi).1
  rw [w,seg_det hx,zero_div] at hw
  exact lt_irrefl _ hw

theorem front_tri (h : det a b c ≠ 0) :
    frontier (tri a b c) = seg b c ∪ seg c a ∪ seg a b := by
  ext x
  constructor
  · rw [frontier,(tri_compact a b c).isClosed.closure_eq]
    rintro ⟨hx,hn⟩
    obtain ⟨ha,hb,hc⟩ := (tri_iff h).mp hx
    rcases ha.eq_or_lt with ha|ha
    · exact Or.inl (Or.inl (zero_side h hx ha.symm))
    rcases hb.eq_or_lt with hb|hb
    · exact Or.inl (Or.inr (zero_side (rot h) (by rwa [← tri_rot]) hb.symm))
    rcases hc.eq_or_lt with hc|hc
    · exact Or.inr (zero_side (rot (rot h)) (by rwa [tri_rot]) hc.symm)
    exact (hn ((interior_tri h).mpr ⟨ha,hb,hc⟩)).elim
  · rintro ((hx|hx)|hx)
    · exact side_front h hx
    · rw [tri_rot]; exact side_front (rot h) hx
    · rw [← tri_rot]; exact side_front (rot (rot h)) hx

def LinOnLines (f : Pt → Pt) := ∀ p q t, f (atR p q t) = atR (f p) (f q) t

variable {f g : Pt → Pt}

theorem LinOnLines.comp (hf : LinOnLines f) (hg : LinOnLines g) : LinOnLines (g ∘ f) := by
  intro p q t
  simp only [Function.comp_apply,hf p q t,hg (f p) (f q) t]

theorem LinOnLines.convex_preimage (hf : LinOnLines f) {D : Set Pt} (hd : Convex ℝ D) :
    Convex ℝ (f ⁻¹' D) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  change z ∈ seg x y at hz
  rw [seg_image x y] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rw [Set.mem_preimage,hf x y t]
  exact hd.add_smul_sub_mem hx hy ht

theorem LinOnLines.convex_fixed (hf : LinOnLines f) : Convex ℝ {x | f x = x} := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  change z ∈ seg x y at hz
  rw [seg_image] at hz
  obtain ⟨t,_,rfl⟩ := hz
  change f _ = _
  rw [hf x y t,show f x = x from hx,show f y = y from hy]

def comb (a b c A B C x : Pt) :=
  w a b c x • A + w b c a x • B + w c a b x • C

variable {A B C : Pt}

theorem comb_cont (a b c A B C : Pt) : Continuous (comb a b c A B C) := by
  exact (((w_cont a b c).smul (continuous_const (y := A))).add
    ((w_cont b c a).smul (continuous_const (y := B)))).add
      ((w_cont c a b).smul (continuous_const (y := C)))

theorem comb_lin (a b c A B C : Pt) : LinOnLines (comb a b c A B C) := by
  intro x y t
  unfold comb
  rw [w_straight a b c x y t,w_straight b c a x y t,w_straight c a b x y t]
  unfold atR
  module

theorem comb_l (h : det a b c ≠ 0) : comb a b c A B C a = A := by simp [comb,w_self h]
theorem comb_m (h : det a b c ≠ 0) : comb a b c A B C b = B := by simp [comb,w_self (rot h)]
theorem comb_r (h : det a b c ≠ 0) : comb a b c A B C c = C := by simp [comb,w_self (rot (rot h))]

theorem comb_maps (h : det a b c ≠ 0) (A B C : Pt) :
    Set.MapsTo (comb a b c A B C) (tri a b c) (tri A B C) := by
  apply Set.mapsTo_iff_subset_preimage.mpr
  apply convexHull_min _ ((comb_lin _ _ _ _ _ _).convex_preimage (tri_convex A B C))
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rw [Set.mem_preimage]
  apply subset_convexHull ℝ ({A,B,C} : Set Pt)
  rcases hx with rfl|rfl|rfl <;> simp [comb_l h,comb_m h,comb_r h]

theorem comb_inv (h : det a b c ≠ 0) (h' : det A B C ≠ 0) (hx : x ∈ tri a b c) :
    comb A B C a b c (comb a b c A B C x) = x := by
  have hl := (comb_lin a b c A B C).comp (comb_lin A B C a b c)
  apply convexHull_min (s := ({a,b,c} : Set Pt)) _ hl.convex_fixed hx
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl <;> simp [comb_l h,comb_m h,comb_r h,comb_l h',comb_m h',comb_r h']

theorem comb_bij (h : det a b c ≠ 0) (h' : det A B C ≠ 0) :
    Set.BijOn (comb a b c A B C) (tri a b c) (tri A B C) := by
  refine ⟨comb_maps h _ _ _,?_,?_⟩
  · intro x hx y hy he
    exact (comb_inv h h' hx).symm.trans (by rw [he,comb_inv h h' hy])
  · intro y hy
    exact ⟨_,comb_maps h' _ _ _ hy,comb_inv h' h hy⟩

/- Regular regions and local separation by a line. -/

structure Region (D : Set Pt) : Prop where
  compact : IsCompact D
  reg : closure (interior D) = D
  thick : (interior D).Nonempty
  conn : IsPreconnected (interior D)

variable {D E G U W : Set Pt}

theorem reg_tri (h : det a b c ≠ 0) : Region (tri a b c) := by
  have hc := tri_convex a b c
  have hk := tri_compact a b c
  exact ⟨hk,(hc.closure_interior_eq_closure_of_nonempty_interior (tri_thick h)).trans
    hk.isClosed.closure_eq,tri_thick h,hc.interior.isPreconnected⟩

theorem Region.closed (h : Region D) : IsClosed D := h.compact.isClosed

theorem on_front (h : IsClosed D) : x ∈ frontier D ↔ x ∈ D ∧ x ∉ interior D := by
  rw [frontier,h.closure_eq]; rfl

theorem avoids (hc : IsPreconnected G) (hd : IsClosed D)
    (hf : ∀ x ∈ G, x ∉ frontier D) : G ⊆ interior D ∨ G ⊆ Dᶜ := by
  apply hc.subset_or_subset isOpen_interior hd.isOpen_compl
    (Set.disjoint_left.mpr fun _ hx hy => hy (interior_subset hx))
  intro x hx
  by_cases hm : x ∈ D
  · exact Or.inl (by_contra fun hn => hf x hx ((on_front hd).mpr ⟨hm,hn⟩))
  · exact Or.inr hm

theorem exterior (hc : IsPreconnected G) (hd : IsClosed D)
    (hf : ∀ x ∈ G, x ∉ frontier D) (hx : x ∈ G) (hn : x ∉ D) : G ⊆ Dᶜ :=
  (avoids hc hd hf).resolve_left fun hs => hn (interior_subset (hs hx))

theorem stay_in (hc : IsPreconnected G) (hd : IsClosed D)
    (hf : ∀ x ∈ G, x ∉ frontier D) (hx : x ∈ G) (hm : x ∈ D) : G ⊆ interior D :=
  (avoids hc hd hf).resolve_right fun hs => hs hx hm

theorem line_witness (h : p ≠ q) : ∃ y, det p q y ≠ 0 := by
  by_cases hx : p.1 = q.1
  · have hn : p.2 ≠ q.2 := fun e => h (Prod.ext hx e)
    exact ⟨(p.1+1,p.2),by simp [det]; exact sub_ne_zero.mpr hn⟩
  · exact ⟨(p.1,p.2+1),by simp [det]; exact sub_ne_zero.mpr (Ne.symm hx)⟩

theorem off_line (h : p ≠ q) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, det p q y ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  by_cases hn : det p q x = 0
  · obtain ⟨a,ha⟩ := line_witness h
    obtain ⟨t,ht,_,hm⟩ := closer (hu.mem_nhds hx) a
    exact ⟨_,hm,by rw [det_at,hn,mul_zero,zero_add]; exact mul_ne_zero ht.ne' ha⟩
  · exact ⟨_,hx,hn⟩

theorem approach {B : Set Pt} (hr : closure (interior D) = D) (hx : x ∈ D)
    (ho : IsOpen B) (hb : x ∈ B) : (B ∩ interior D).Nonempty := by
  rw [← hr] at hx
  exact mem_closure_iff.mp hx _ ho hb

def Flat (D U : Set Pt) (p q : Pt) := ∀ x ∈ U, x ∈ frontier D → det p q x = 0

theorem side_contained (h : IsClosed D) (hu : Convex ℝ U) (hf : Flat D U p q)
    (hx : x ∈ U) (hy : y ∈ U) (hx' : 0 < det p q x) (hy' : 0 < det p q y)
    (hm : x ∈ D) : y ∈ interior D := by
  have hc := (hu.inter ((det_straight p q).convex_gt 0)).isPreconnected
  exact stay_in hc h (fun z hz f => ne_of_gt (show 0 < det p q z from hz.2) (hf _ hz.1 f))
    ⟨hx,hx'⟩ hm ⟨hy,hy'⟩

theorem side_diff (h : IsClosed D) (hu : Convex ℝ U) (hf : Flat D U p q)
    (hx : x ∈ U) (hy : y ∈ U) (hx' : det p q x ≠ 0) (hy' : det p q y ≠ 0)
    (hm : x ∈ D) (hn : y ∉ D) : (0 < det p q x ↔ ¬ 0 < det p q y) := by
  constructor
  · exact fun h1 h2 => hn (interior_subset (side_contained h hu hf hx hy h1 h2 hm))
  · intro h2
    by_contra h1
    have hrev : Flat D U q p := fun z hz f => by rw [det_swap,hf z hz f,neg_zero]
    exact hn (interior_subset (side_contained h hu hrev hx hy
      (by rw [det_swap]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) hx'))
      (by rw [det_swap]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h2) hy')) hm))

theorem no_three (hd : Region D) (he : Region E) (hpq : p ≠ q)
    (ho : IsOpen U) (hu : Convex ℝ U) (hf : Flat D U p q) (hg : Flat E U p q)
    (hx : x ∈ U) (hx' : x ∈ D ∩ E) (hde : D ∩ E ⊆ frontier D ∩ frontier E) :
    U ⊆ D ∪ E := by
  obtain ⟨a,⟨ha,hai⟩,ha'⟩ := off_line hpq (ho.inter isOpen_interior) (approach hd.reg hx'.1 ho hx)
  obtain ⟨b,⟨hb,hbi⟩,hb'⟩ := off_line hpq (ho.inter isOpen_interior) (approach he.reg hx'.2 ho hx)
  have hn : b ∉ D := fun h => ((on_front he.closed).mp
    (hde ⟨h,interior_subset hbi⟩).2).2 hbi
  intro z hz
  by_contra hnz
  obtain ⟨c,⟨hc,hco⟩,hc'⟩ := off_line hpq (ho.inter (hd.closed.union he.closed).isOpen_compl)
    ⟨z,hz,hnz⟩
  have h1 := side_diff hd.closed hu hf ha hb ha' hb' (interior_subset hai) hn
  have h2 := side_diff hd.closed hu hf ha hc ha' hc' (interior_subset hai)
    (fun h => hco (Or.inl h))
  have h3 := side_diff he.closed hu hg hb hc hb' hc' (interior_subset hbi)
    (fun h => hco (Or.inr h))
  tauto

theorem outside_interior (hd : Region D) (he : Region E)
    (hf : ∀ x ∈ frontier E, x ∉ interior D) (hx : x ∈ D) (hn : x ∉ E) : interior D ⊆ Eᶜ := by
  obtain ⟨a,ha,hai⟩ := approach hd.reg hx he.closed.isOpen_compl hn
  exact exterior hd.conn he.closed (fun y hy h => hf _ h hy) hai ha

theorem join_inter (hd : Region D) (he : Region E) (K : Set Pt)
    (hk : K ⊆ frontier D ∩ frontier E)
    (a : frontier D \ K ⊆ Eᶜ) (b : frontier E \ K ⊆ Dᶜ)
    (hne : (frontier D \ K).Nonempty) : D ∩ E = K := by
  obtain ⟨x,hx⟩ := hne
  have hf : ∀ y ∈ frontier E, y ∉ interior D := by
    intro y hy hi
    by_cases h : y ∈ K
    · exact ((on_front hd.closed).mp (hk h).1).2 hi
    · exact b ⟨hy,h⟩ (interior_subset hi)
  have hout := outside_interior hd he hf ((on_front hd.closed).mp hx.1).1 (a hx)
  apply Set.Subset.antisymm
  · rintro y ⟨hy,hy'⟩
    by_contra hn
    have hfy := (on_front hd.closed).mpr ⟨hy,fun hi => hout hi hy'⟩
    exact a ⟨hfy,hn⟩ hy'
  · exact fun _ h => ⟨((on_front hd.closed).mp (hk h).1).1,((on_front he.closed).mp (hk h).2).1⟩

theorem outer_front (hd : IsClosed D) (he : IsClosed E)
    (hx : x ∈ frontier D) (hn : x ∉ E) : x ∈ frontier (D ∪ E) := by
  obtain ⟨hm,hni⟩ := (on_front hd).mp hx
  refine (on_front (hd.union he)).mpr ⟨Or.inl hm,fun h => hni ?_⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [mem_interior_iff_mem_nhds.mp h,he.isOpen_compl.mem_nhds hn] with y hy hy'
  exact hy.resolve_right hy'

set_option maxHeartbeats 800000 in
theorem union_frontier (hd : Region D) (he : Region E) (hpq : p ≠ q)
    (hk : seg p q ⊆ frontier D ∩ frontier E) (hi : D ∩ E = seg p q)
    (hw : IsClosed W) (hfo : frontier D ∪ frontier E ⊆ W ∪ seg p q)
    (hn : ∀ x ∈ op p q, x ∉ W) (hp : p ∈ W) (hq : q ∈ W)
    (ha : W ⊆ closure ((frontier D \ seg p q) ∪ (frontier E \ seg p q))) :
    frontier (D ∪ E) = W := by
  have hcl := hd.closed.union he.closed
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hx',hni⟩ := (on_front hcl).mp hx
    have hfe : x ∈ frontier D ∪ frontier E := by
      rcases hx' with h|h
      · exact Or.inl ((on_front hd.closed).mpr ⟨h,fun hi => hni (subset_interior_union (Or.inl hi))⟩)
      · exact Or.inr ((on_front he.closed).mpr ⟨h,fun hi => hni (subset_interior_union (Or.inr hi))⟩)
    rcases hfo hfe with h|h
    · exact h
    rcases seg_cases h with rfl|rfl|hop
    · exact hp
    · exact hq
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hw.isOpen_compl x (hn _ hop)
    have aux : ∀ z ∈ Metric.ball x r, z ∈ frontier D ∪ frontier E → det p q z = 0 :=
      fun z hz hz' => seg_det ((hfo hz').resolve_left (hb hz))
    exact (hni (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.ball_mem_nhds _ hr) (no_three hd he hpq Metric.isOpen_ball (convex_ball x r)
        (fun z hz hz' => aux z hz (Or.inl hz')) (fun z hz hz' => aux z hz (Or.inr hz'))
        (Metric.mem_ball_self hr) (by rw [hi]; exact h) (by rw [hi]; exact hk))))).elim
  · apply ha.trans
    apply closure_minimal _ isClosed_frontier
    rintro x (⟨hx,hn⟩|⟨hx,hn⟩)
    · exact outer_front hd.closed he.closed hx
        (fun h => hn (by rw [← hi]; exact ⟨((on_front hd.closed).mp hx).1,h⟩))
    · rw [Set.union_comm]
      exact outer_front he.closed hd.closed hx
        (fun h => hn (by rw [← hi]; exact ⟨h,((on_front he.closed).mp hx).1⟩))

theorem union_region (hd : Region D) (he : Region E)
    (hx : x ∈ D ∩ E) (hi : x ∈ interior (D ∪ E)) : Region (D ∪ E) := by
  have hD : interior D ⊆ interior (D ∪ E) := interior_mono Set.subset_union_left
  have hE : interior E ⊆ interior (D ∪ E) := interior_mono Set.subset_union_right
  refine ⟨hd.compact.union he.compact,?_,hd.thick.mono hD,?_⟩
  · apply Set.Subset.antisymm (closure_minimal interior_subset (hd.closed.union he.closed))
    have h1 := closure_mono hD
    have h2 := closure_mono hE
    rw [hd.reg] at h1
    rw [he.reg] at h2
    exact Set.union_subset h1 h2
  · have hc (G : Set Pt) (hg : Region G) (hm : x ∈ G) : IsPreconnected (insert x (interior G)) := by
      apply hg.conn.subset_closure (Set.subset_insert _ _)
      rw [hg.reg]
      exact Set.insert_subset hm interior_subset
    have h := (hc _ hd hx.1).union x (Set.mem_insert _ _) (Set.mem_insert _ _) (hc _ he hx.2)
    apply h.subset_closure (Set.union_subset (Set.insert_subset hi hD) (Set.insert_subset hi hE))
    rw [closure_union]
    have aux (G : Set Pt) (hg : Region G) : G ⊆ closure (insert x (interior G)) := by
      have hs := closure_mono (Set.subset_insert x (interior G))
      rwa [hg.reg] at hs
    exact interior_subset.trans (Set.union_subset_union (aux _ hd) (aux _ he))

theorem glued_region (hd : Region D) (he : Region E)
    (hi : D ∩ E = seg p q) (hw : frontier (D ∪ E) = W)
    (hn : ∀ x ∈ op p q, x ∉ W) : Region (D ∪ E) := by
  have hx := at_op p q (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hm : atR p q (1/2) ∈ D ∩ E := by rw [hi]; exact openSegment_subset_segment _ _ _ hx
  apply union_region hd he hm
  by_contra hc
  exact hn _ hx (by rw [← hw]; exact (on_front (hd.closed.union he.closed)).mpr ⟨Or.inl hm.1,hc⟩)

/- Cyclic order. Cutting two nonconsecutive vertices gives two shorter cycles. -/

def cyc (i j k : ℝ) : Prop := i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j

def key (i j : ℝ) := toLex (decide (j < i), j)

variable {i j k l m u : ℝ} {S T : Finset ℝ} {v : ℝ → Pt}

theorem cyc0 (h : cyc i j k) : i ≠ j ∧ j ≠ k ∧ i ≠ k := by unfold cyc at h; grind
theorem cyc_rot (h : cyc i j k) : cyc j k i := by unfold cyc at *; tauto
theorem cyc_rev (h : cyc i j k) : ¬ cyc k j i := by unfold cyc at *; grind
theorem cyc_or (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) : cyc i j k ∨ cyc i k j := by
  unfold cyc; grind

theorem key_lt (h : cyc i j k) : key i j < key i k := by
  unfold cyc at h
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  by_cases e : j < i <;> by_cases e' : k < i <;> simp [e,e'] <;> grind

structure Next (S : Finset ℝ) (i j : ℝ) : Prop where
  left : i ∈ S
  right : j ∈ S
  ne : i ≠ j
  gap : ∀ k ∈ S, ¬ cyc i k j

def Adj (S : Finset ℝ) (i j : ℝ) := Next S i j ∨ Next S j i

theorem Adj.symm (h : Adj S i j) : Adj S j i := Or.symm h
theorem Adj.left (h : Adj S i j) : i ∈ S := h.elim Next.left Next.right
theorem Adj.right (h : Adj S i j) : j ∈ S := h.symm.left
theorem Adj.ne (h : Adj S i j) : i ≠ j := h.elim Next.ne fun e => e.ne.symm

theorem Next.unique (h : Next S i j) (h' : Next S i k) : j = k := by
  by_contra hn
  rcases cyc_or h.ne hn h'.ne with e|e
  · exact h'.gap _ h.right e
  · exact h.gap _ h'.right e

theorem Next.unique_left (h : Next S j i) (h' : Next S k i) : j = k := by
  by_contra hn
  rcases cyc_or h.ne.symm hn h'.ne.symm with e|e
  · exact h.gap _ h'.left (cyc_rot e)
  · exact h'.gap _ h.left (cyc_rot e)

theorem third (h : 2 < S.card) (i j : ℝ) : ∃ k ∈ S, k ≠ i ∧ k ≠ j := by
  by_contra! hh
  have hs : S ⊆ ({i,j} : Finset ℝ) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (hh a ha)
  have h' := Finset.card_le_card hs
  have h2 := Finset.card_insert_le i ({j} : Finset ℝ)
  rw [Finset.card_singleton] at h2
  omega

theorem Next.asymm (h : Next S i j) (hc : 2 < S.card) : ¬ Next S j i := by
  intro h'
  obtain ⟨k,hk,hki,hkj⟩ := third hc i j
  rcases cyc_or h.ne hkj.symm hki.symm with e|e
  · exact h'.gap _ hk (cyc_rot e)
  · exact h.gap _ hk e

theorem neighbors (h : 2 < S.card) (hi : i ∈ S) :
    ∃ j k, Next S j i ∧ Next S i k ∧ j ≠ k := by
  obtain ⟨a,ha,hai⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
  have hn : (S.erase i).Nonempty := ⟨a,Finset.mem_erase.mpr ⟨hai,ha⟩⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image _ (key i) hn
  obtain ⟨k,hk,hk'⟩ := Finset.exists_min_image _ (key i) hn
  obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hj
  obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
  have ep : Next S j i := by
    refine ⟨hjs,hi,hji,fun b hb e => ?_⟩
    have e' := cyc_rot (cyc_rot e)
    exact (key_lt e').not_ge (hj' b (Finset.mem_erase.mpr ⟨(cyc0 e).2.1,hb⟩))
  have en : Next S i k := by
    refine ⟨hi,hks,hki.symm,fun b hb e => ?_⟩
    exact (key_lt e).not_ge (hk' b (Finset.mem_erase.mpr ⟨(cyc0 e).1.symm,hb⟩))
  exact ⟨j,k,ep,en,by rintro rfl; exact ep.asymm h en⟩

theorem adj_next_cases (hp : Next S j i) (hn : Next S i k) (h : Adj S i l) :
    l = j ∨ l = k :=
  h.elim (fun e => Or.inr (e.unique hn)) fun e => Or.inl (e.unique_left hp)

def cut (S : Finset ℝ) (i j : ℝ) := S.filter fun t => t = i ∨ t = j ∨ cyc i t j

theorem cut_mem : k ∈ cut S i j ↔ k ∈ S ∧ (k = i ∨ k = j ∨ cyc i k j) := Finset.mem_filter

theorem cut_sub (S : Finset ℝ) (i j : ℝ) : cut S i j ⊆ S := Finset.filter_subset _ _

theorem cut_l (hi : i ∈ S) (j : ℝ) : i ∈ cut S i j := cut_mem.mpr ⟨hi,Or.inl rfl⟩
theorem cut_r (hj : j ∈ S) (i : ℝ) : j ∈ cut S i j := cut_mem.mpr ⟨hj,Or.inr (Or.inl rfl)⟩

structure Chord (S : Finset ℝ) (i j : ℝ) : Prop where
  left : i ∈ S
  right : j ∈ S
  ne : i ≠ j
  far : ¬ Adj S i j

theorem Chord.symm (h : Chord S i j) : Chord S j i :=
  ⟨h.right,h.left,h.ne.symm,fun e => h.far e.symm⟩

theorem Chord.between (h : Chord S i j) : ∃ k ∈ S, cyc i k j := by
  by_contra! he
  exact h.far (Or.inl ⟨h.left,h.right,h.ne,he⟩)

theorem Chord.count (h : Chord S i j) : 2 < (cut S i j).card ∧ (cut S i j).card < S.card := by
  constructor
  · obtain ⟨k,hk,e⟩ := h.between
    exact Finset.two_lt_card.mpr ⟨i,cut_l h.left j,j,cut_r h.right i,k,
      cut_mem.mpr ⟨hk,Or.inr (Or.inr e)⟩,h.ne,(cyc0 e).1,(cyc0 e).2.1.symm⟩
  · obtain ⟨k,hk,e⟩ := h.symm.between
    apply Finset.card_lt_card
    refine ⟨cut_sub _ _ _,fun hh => ?_⟩
    rcases (cut_mem.mp (hh hk)).2 with he|he|he
    · exact (cyc0 e).2.1 he
    · exact (cyc0 e).1 he.symm
    · exact cyc_rev e he

theorem Chord.cap (h : Chord S i j) : Next (cut S i j) j i := by
  refine ⟨cut_r h.right i,cut_l h.left j,h.ne.symm,fun k hk e => ?_⟩
  rcases (cut_mem.mp hk).2 with he|he|he
  · exact (cyc0 e).2.1 he
  · exact (cyc0 e).1 he.symm
  · exact cyc_rev e he

theorem in_cut_next (h : Chord S i j) (hk : Next S k l) (hki : k = i ∨ cyc i k j) :
    Next (cut S i j) k l := by
  have e := hk.gap j h.right
  have he : l = j ∨ cyc i l j := by
    have := h.ne
    have := hk.ne
    unfold cyc at *
    grind
  exact ⟨cut_mem.mpr ⟨hk.left,hki.imp_right Or.inr⟩,
    cut_mem.mpr ⟨hk.right,Or.inr he⟩,hk.ne,fun _ hx => hk.gap _ (cut_sub _ _ _ hx)⟩

theorem next_split (h : Chord S i j) (hk : Next S k l) :
    Next (cut S i j) k l ∨ Next (cut S j i) k l := by
  by_cases hi : k = i
  · exact Or.inl (in_cut_next h hk (Or.inl hi))
  by_cases hj : k = j
  · exact Or.inr (in_cut_next h.symm hk (Or.inl hj))
  rcases cyc_or (Ne.symm hi) hj h.ne with he|he
  · exact Or.inl (in_cut_next h hk (Or.inr he))
  · exact Or.inr (in_cut_next h.symm hk (Or.inr (cyc_rot he)))

set_option maxHeartbeats 800000 in
theorem cut_next (h : Chord S i j) (hk : Next (cut S i j) k l) :
    (k = j ∧ l = i) ∨ Next S k l := by
  by_cases hkj : k = j
  · subst k; exact Or.inl ⟨rfl,hk.unique h.cap⟩
  by_cases hli : l = i
  · subst l; exact (hkj (hk.unique_left h.cap)).elim
  right
  refine ⟨cut_sub _ _ _ hk.left,cut_sub _ _ _ hk.right,hk.ne,fun u hu e => ?_⟩
  apply hk.gap u _ e
  apply cut_mem.mpr
  have h1 := (cut_mem.mp hk.left).2
  have h2 := (cut_mem.mp hk.right).2
  have h3 := hk.gap i (cut_l h.left j)
  have h4 := h.ne
  refine ⟨hu,?_⟩
  unfold cyc at *
  grind

theorem split_vertex (h : Chord S i j) (hk : k ∈ S) : k ∈ cut S i j ∨ k ∈ cut S j i := by
  rw [cut_mem,cut_mem]
  have := h.ne
  unfold cyc
  grind

theorem split_cross (hk : k ∈ cut S i j) (hk' : k ∈ cut S j i) : k = i ∨ k = j := by
  have h1 := (cut_mem.mp hk).2
  have h2 := (cut_mem.mp hk').2
  exact h1.elim Or.inl fun e => e.elim Or.inr fun h => h2.elim Or.inr
    fun e => e.elim Or.inl fun h' => (cyc_rev h h').elim

def wire (S : Finset ℝ) (v : ℝ → Pt) : Set Pt :=
  {x | ∃ i j, Next S i j ∧ x ∈ seg (v i) (v j)}

theorem wire_compact (S : Finset ℝ) (v : ℝ → Pt) : IsCompact (wire S v) := by
  have eq : wire S v = ⋃ i ∈ S, ⋃ j ∈ S, ⋃ _ : Next S i j, seg (v i) (v j) := by
    ext x
    simp only [wire,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    constructor
    · rintro ⟨i,j,h,hx⟩
      exact ⟨i,h.left,j,h.right,h,hx⟩
    · rintro ⟨i,_,j,_,h,hx⟩
      exact ⟨i,j,h,hx⟩
  rw [eq]
  exact S.finite_toSet.isCompact_biUnion fun _ _ => S.finite_toSet.isCompact_biUnion
    fun _ _ => isCompact_iUnion fun _ => seg_compact _ _

structure Simple (S : Finset ℝ) (v : ℝ → Pt) : Prop where
  size : 2 < S.card
  inj : Set.InjOn v ↑S
  avoid : ∀ ⦃i j⦄, Next S i j → ∀ k ∈ S, v k ∉ op (v i) (v j)
  disj : ∀ ⦃i j k l⦄, Next S i j → Next S k l → ∀ ⦃x⦄,
    x ∈ op (v i) (v j) → x ∈ op (v k) (v l) → i = k

theorem flip_seg (p q : Pt) : seg p q = seg q p := segment_symm _ _ _
theorem flip_op (p q : Pt) : op p q = op q p := openSegment_symm _ _ _

theorem Simple.ne (h : Simple S v) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    v i ≠ v j := fun he => hne (h.inj hi hj he)

theorem Simple.endpoints (h : Simple S v) (e : Adj S i j) (hk : k ∈ S)
    (hm : v k ∈ seg (v i) (v j)) : k = i ∨ k = j := by
  rcases seg_cases hm with he|he|he
  · exact Or.inl (h.inj hk e.left he)
  · exact Or.inr (h.inj hk e.right he)
  · rcases e with e|e
    · exact (h.avoid e k hk he).elim
    · exact (h.avoid e k hk (by rw [flip_op]; exact he)).elim

theorem Simple.inter (h : Simple S v) (e : Next S i j) (e' : Next S k l)
    (hx : x ∈ op (v i) (v j)) (hy : x ∈ seg (v k) (v l)) : i = k ∧ j = l := by
  rcases seg_cases hy with rfl|rfl|hy
  · exact (h.avoid e _ e'.left hx).elim
  · exact (h.avoid e _ e'.right hx).elim
  · have he := h.disj e e' hx hy
    subst k
    exact ⟨rfl,e.unique e'⟩

theorem Simple.vertex (h : Simple S v) (hi : i ∈ S) : v i ∈ wire S v := by
  obtain ⟨_,j,_,he,_⟩ := neighbors h.size hi
  exact ⟨_,_,he,left_mem_segment _ _ _⟩

theorem Next.sub_wire (h : Next S i j) (v : ℝ → Pt) :
    seg (v i) (v j) ⊆ wire S v := fun _ hx => ⟨_,_,h,hx⟩

theorem Adj.sub_wire (h : Adj S i j) (v : ℝ → Pt) :
    seg (v i) (v j) ⊆ wire S v := by
  rcases h with h|h
  · exact h.sub_wire v
  · rw [flip_seg]; exact h.sub_wire v

structure Clean (S : Finset ℝ) (v : ℝ → Pt) (i j : ℝ)  : Prop extends Chord S i j where
  miss : ∀ x ∈ op (v i) (v j), x ∉ wire S v

theorem Clean.symm (h : Clean S v i j) : Clean S v j i :=
  ⟨h.toChord.symm,by rw [flip_op]; exact h.miss⟩

theorem Simple.cut (h : Simple S v) (c : Clean S v i j) : Simple (cut S i j) v := by
  refine ⟨c.toChord.count.1,h.inj.mono (cut_sub _ _ _),?_,?_⟩
  · intro k l e a ha hm
    rcases cut_next c.toChord e with ⟨rfl,rfl⟩|he
    · exact c.symm.miss _ hm (h.vertex (cut_sub _ _ _ ha))
    · exact h.avoid he _ (cut_sub _ _ _ ha) hm
  · intro k l m u e e' x hx hx'
    rcases cut_next c.toChord e with ⟨rfl,rfl⟩|he <;>
      rcases cut_next c.toChord e' with ⟨e1,e2⟩|he'
    · exact e1.symm
    · exact (c.symm.miss _ hx (he'.sub_wire v (openSegment_subset_segment _ _ _ hx'))).elim
    · subst m; subst u
      exact (c.symm.miss _ hx' (he.sub_wire v (openSegment_subset_segment _ _ _ hx))).elim
    · exact h.disj he he' hx hx'

def arc (S : Finset ℝ) (v : ℝ → Pt) (i j : ℝ) :=
  wire (cut S i j) v \ seg (v i) (v j)

theorem Clean.on_seg (c : Clean S v i j) (hx : x ∈ wire S v) (hx' : x ∈ seg (v i) (v j)) :
    x = v i ∨ x = v j :=
  (seg_cases hx').imp_right fun he => he.resolve_right fun h => c.miss _ h hx

theorem Clean.mid (c : Clean S v i j) (h : Simple S v) (hk : k ∈ S) (he : cyc i k j) :
    v k ∈ arc S v i j := by
  refine ⟨(h.cut c).vertex (cut_mem.mpr ⟨hk,Or.inr (Or.inr he)⟩),fun hs => ?_⟩
  rcases c.on_seg (h.vertex hk) hs with heq|heq
  · exact (cyc0 he).1 (h.inj c.left hk heq.symm)
  · exact (cyc0 he).2.1 (h.inj hk c.right heq)

theorem Clean.nonempty (c : Clean S v i j) (h : Simple S v) : (arc S v i j).Nonempty := by
  obtain ⟨k,hk,e⟩ := c.toChord.between
  exact ⟨_,c.mid h hk e⟩

theorem arc_edge (c : Chord S i j) (hx : x ∈ arc S v i j) :
    ∃ k l, Next S k l ∧ k ∈ cut S i j ∧ l ∈ cut S i j ∧ x ∈ seg (v k) (v l) := by
  obtain ⟨⟨k,l,he,hm⟩,hn⟩ := hx
  rcases cut_next c he with ⟨rfl,rfl⟩|h
  · rw [flip_seg] at hn; contradiction
  · exact ⟨k,l,h,he.left,he.right,hm⟩

set_option maxHeartbeats 800000 in
theorem Clean.arc_out (c : Clean S v i j) (h : Simple S v) :
    arc S v i j ⊆ (wire (cut S j i) v)ᶜ := by
  intro x hx hx'
  obtain ⟨k,l,e,hk,hl,hm⟩ := arc_edge c.toChord hx
  rcases seg_cases hm with rfl|rfl|hm'
  · obtain ⟨u,w,he,ha⟩ := hx'
    rcases cut_next c.toChord.symm he with ⟨rfl,rfl⟩|he'
    · exact hx.2 ha
    have heq := h.endpoints (Or.inl he') e.left ha
    have hk' : k ∈ cut S j i := heq.elim (fun eq => eq.symm ▸ he.left) (fun eq => eq.symm ▸ he.right)
    rcases split_cross hk hk' with rfl|rfl
    · exact hx.2 (left_mem_segment _ _ _)
    · exact hx.2 (right_mem_segment _ _ _)
  · obtain ⟨u,w,he,ha⟩ := hx'
    rcases cut_next c.toChord.symm he with ⟨rfl,rfl⟩|he'
    · exact hx.2 ha
    have heq := h.endpoints (Or.inl he') e.right ha
    have hl' : l ∈ cut S j i := heq.elim (fun eq => eq.symm ▸ he.left) (fun eq => eq.symm ▸ he.right)
    rcases split_cross hl hl' with rfl|rfl
    · exact hx.2 (left_mem_segment _ _ _)
    · exact hx.2 (right_mem_segment _ _ _)
  · obtain ⟨u,w,he,ha⟩ := hx'
    rcases cut_next c.toChord.symm he with ⟨rfl,rfl⟩|he'
    · exact hx.2 ha
    obtain ⟨rfl,rfl⟩ := h.inter e he' hm' ha
    have ek := split_cross hk he.left
    have el := split_cross hl he.right
    rcases ek with rfl|rfl <;> rcases el with rfl|rfl
    · exact e.ne rfl
    · exact c.far (Or.inl e)
    · exact c.far (Or.inr e)
    · exact e.ne rfl

theorem key_cyc (hi : k ≠ i) (hj : l ≠ i) (he : key i k < key i l) : cyc i k l := by
  have hn : k ≠ l := fun h => he.ne (congrArg (key i) h)
  exact (cyc_or hi.symm hn hj.symm).resolve_right fun e => he.not_ge (key_lt e).le

theorem progress_next (h : Next S k m) (hl : l ∈ S) (e : cyc i k l) :
    cyc i k m ∧ key i m ≤ key i l := by
  by_cases he : m = l
  · subst m; exact ⟨e,le_rfl⟩
  have h1 := h.gap l hl
  have h2 := h.ne
  have aux : cyc i k m ∧ cyc i m l := by
    unfold cyc at *
    grind
  exact ⟨aux.1,(key_lt aux.2).le⟩

set_option maxHeartbeats 800000 in
theorem propagate {P : ℝ → Prop} (h : 2 < S.card)
    (step : ∀ a b, Next S a b → cyc i a j → cyc i b j → (P a ↔ P b))
    (hk : k ∈ S) (hl : l ∈ S) (e : cyc i k j) (e' : cyc i l j) :
    P k ↔ P l := by
  have one (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (ea : cyc i a j) (eb : cyc i b j)
      (hle : key i a ≤ key i b) : P a ↔ P b := by
    let V := S.filter (fun t => cyc i t j ∧ key i t ≤ key i b ∧ (P a ↔ P t))
    have ha' : a ∈ V := Finset.mem_filter.mpr ⟨ha,ea,hle,Iff.rfl⟩
    obtain ⟨u,hu,hu'⟩ := Finset.exists_max_image V (key i) ⟨a,ha'⟩
    obtain ⟨hu1,hu2,hu3,hu4⟩ := Finset.mem_filter.mp hu
    rcases hu3.eq_or_lt with he|he
    · have eq : u = b := congrArg (fun w : Lex (Bool × ℝ) => (ofLex w).2) he
      exact eq ▸ hu4
    obtain ⟨_,m,_,en,_⟩ := neighbors h hu1
    obtain ⟨em,hle'⟩ := progress_next en hb (key_cyc (cyc0 hu2).1.symm (cyc0 eb).1.symm he)
    have hm : cyc i m j := key_cyc (cyc0 em).2.2.symm (cyc0 eb).2.2.symm
      (lt_of_le_of_lt hle' (key_lt eb))
    exact ((key_lt em).not_ge (hu' m (Finset.mem_filter.mpr
      ⟨en.right,hm,hle',hu4.trans (step u m en hu2 hm)⟩))).elim
  rcases le_total (key i k) (key i l) with e1|e1
  · exact one k l hk hl e e' e1
  · exact (one l k hl hk e' e e1).symm

def piece (v : ℝ → Pt) (i j k l : ℝ) := seg (v k) (v l) \ seg (v i) (v j)

theorem Clean.piece_conn (c : Clean S v i j) (h : Simple S v) (e : Next S k l) :
    IsPreconnected (piece v i j k l) := by
  apply (convex_openSegment (𝕜 := ℝ) (v k) (v l)).isPreconnected.subset_closure
  · intro x hx
    have hm := openSegment_subset_segment ℝ _ _ hx
    refine ⟨hm,fun hs => ?_⟩
    rcases c.on_seg (e.sub_wire v hm) hs with rfl|rfl
    · exact h.avoid e i c.left hx
    · exact h.avoid e j c.right hx
  · rw [closure_openSegment]
    exact Set.sdiff_subset

theorem piece_sub (e : Next S k l) (hk : k ∈ cut S i j) (hl : l ∈ cut S i j) :
    piece v i j k l ⊆ arc S v i j := by
  have ee : Next (cut S i j) k l :=
    ⟨hk,hl,e.ne, fun _ hm => e.gap _ (cut_sub _ _ _ hm)⟩
  exact fun _ hx => ⟨ee.sub_wire v hx.1,hx.2⟩

theorem Clean.reach (c : Clean S v i j) (h : Simple S v) (hx : x ∈ arc S v i j) :
    ∃ k ∈ S, cyc i k j ∧ ∃ U ⊆ arc S v i j, IsPreconnected U ∧ x ∈ U ∧ v k ∈ U := by
  obtain ⟨k,l,e,hk,hl,hm⟩ := arc_edge c.toChord hx
  have one : cyc i k j ∨ cyc i l j := by
    have h1 := (cut_mem.mp hk).2
    have h2 := (cut_mem.mp hl).2
    by_contra! hn
    have ek : k = i ∨ k = j := h1.imp_right fun h' => h'.resolve_right hn.1
    have el : l = i ∨ l = j := h2.imp_right fun h' => h'.resolve_right hn.2
    rcases ek with rfl|rfl <;> rcases el with rfl|rfl
    · exact e.ne rfl
    · exact c.far (Or.inl e)
    · exact c.far (Or.inr e)
    · exact e.ne rfl
  rcases one with he|he
  · exact ⟨k,e.left,he,_,piece_sub e hk hl,c.piece_conn h e,⟨hm,hx.2⟩,
      ⟨left_mem_segment _ _ _,(c.mid h e.left he).2⟩⟩
  · exact ⟨l,e.right,he,_,piece_sub e hk hl,c.piece_conn h e,⟨hm,hx.2⟩,
      ⟨right_mem_segment _ _ _,(c.mid h e.right he).2⟩⟩

theorem Clean.outside (c : Clean S v i j) (h : Simple S v) (hd : Region D)
    (hf : frontier D = wire (cut S j i) v) (hx : x ∈ arc S v i j) (hn : x ∉ D) :
    arc S v i j ⊆ Dᶜ := by
  have local_eq {U : Set Pt} (hs : U ⊆ arc S v i j) (hc : IsPreconnected U)
      {a b : Pt} (ha : a ∈ U) (hb : b ∈ U) : a ∈ D ↔ b ∈ D := by
    have hav : ∀ u ∈ U, u ∉ frontier D := fun u hu => by
      rw [hf]; exact c.arc_out h (hs hu)
    rcases avoids hc hd.closed hav with h'|h'
    · exact iff_of_true (interior_subset (h' ha)) (interior_subset (h' hb))
    · exact iff_of_false (h' ha) (h' hb)
  have step (a b : ℝ) (e : Next S a b) (ea : cyc i a j) (eb : cyc i b j) :
      v a ∈ D ↔ v b ∈ D := by
    apply local_eq (piece_sub e (cut_mem.mpr ⟨e.left,Or.inr (Or.inr ea)⟩)
      (cut_mem.mpr ⟨e.right,Or.inr (Or.inr eb)⟩)) (c.piece_conn h e)
    · exact ⟨left_mem_segment _ _ _,(c.mid h e.left ea).2⟩
    · exact ⟨right_mem_segment _ _ _,(c.mid h e.right eb).2⟩
  obtain ⟨k,hk,ek,U,hU,hc,hx',ha⟩ := c.reach h hx
  intro y hy
  obtain ⟨l,hl,el,V,hV,hc',hy',hb⟩ := c.reach h hy
  have eq := propagate (P := fun a => v a ∈ D) h.size step hk hl ek el
  exact mt ((local_eq hU hc hx' ha).trans (eq.trans (local_eq hV hc' hb hy'))).mpr hn

theorem Clean.wire_sub (c : Clean S v i j) :
    wire (cut S i j) v ⊆ wire S v ∪ seg (v i) (v j) := by
  rintro x ⟨k,l,e,hx⟩
  rcases cut_next c.toChord e with ⟨rfl,rfl⟩|e'
  · right; rw [flip_seg]; exact hx
  · exact Or.inl (e'.sub_wire v hx)

theorem Clean.wire_cl (c : Clean S v i j) (h : Simple S v) :
    wire S v ⊆ closure (arc S v i j ∪ arc S v j i) := by
  rintro x ⟨k,l,e,hx⟩
  have hs : op (v k) (v l) ⊆ arc S v i j ∪ arc S v j i := by
    intro y hy
    have hm := openSegment_subset_segment ℝ _ _ hy
    have hn : y ∉ seg (v i) (v j) := by
      intro he
      rcases c.on_seg (e.sub_wire v hm) he with rfl|rfl
      · exact h.avoid e i c.left hy
      · exact h.avoid e j c.right hy
    rcases next_split c.toChord e with en|en
    · exact Or.inl ⟨en.sub_wire v hm,hn⟩
    · exact Or.inr ⟨en.sub_wire v hm,by rwa [flip_seg]⟩
  apply closure_mono hs
  rw [closure_openSegment]
  exact hx

theorem Clean.join (c : Clean S v i j) (h : Simple S v) (hd : Region D) (he : Region E)
    (hf : frontier D = wire (cut S i j) v) (hg : frontier E = wire (cut S j i) v)
    (ha : ∃ x ∈ arc S v i j, x ∉ E) (hb : ∃ x ∈ arc S v j i, x ∉ D) :
    D ∩ E = seg (v i) (v j) ∧ Region (D ∪ E) ∧ frontier (D ∪ E) = wire S v := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  have hk : seg (v i) (v j) ⊆ frontier D ∩ frontier E := by
    rw [hf,hg]
    exact Set.subset_inter (by rw [flip_seg]; exact c.toChord.cap.sub_wire v) (c.toChord.symm.cap.sub_wire v)
  have hi : D ∩ E = seg (v i) (v j) := by
    apply join_inter hd he _ hk
    · rw [hf]; exact c.outside h he hg hx hx'
    · rw [hg,flip_seg]; exact c.symm.outside h hd hf hy hy'
    · rw [hf]; exact c.nonempty h
  have hu : frontier (D ∪ E) = wire S v := by
    refine union_frontier hd he (h.ne c.left c.right c.ne) hk hi (wire_compact _ _).isClosed
      ?_ c.miss (h.vertex c.left) (h.vertex c.right) ?_
    · rw [hf,hg]
      have hsub := c.symm.wire_sub
      rw [flip_seg] at hsub
      exact Set.union_subset c.wire_sub hsub
    · rw [hf,hg]
      simpa only [arc, flip_seg (v j) (v i)] using c.wire_cl h
  exact ⟨hi,glued_region hd he hi hu c.miss,hu⟩

/- At an exposed vertex, the two incident edges determine a triangle. -/

structure Low (S : Finset ℝ) (v : ℝ → Pt) (i : ℝ) (F : Pt → ℝ) : Prop where
  lin : Straight F
  center : F (v i) = 0
  pos : ∀ j ∈ S, j ≠ i → 0 < F (v j)

variable {F : Pt → ℝ}

set_option maxHeartbeats 800000 in
theorem Simple.low (h : Simple S v) : ∃ i ∈ S, ∃ F, Low S v i F := by
  let g (x : Pt) := x.1^2 + x.2^2
  obtain ⟨i,hi,hg⟩ := Finset.exists_max_image S (fun j => g (v j))
    (Finset.card_pos.mp (by have := h.size; omega))
  let F (x : Pt) := (v i).1 * ((v i).1 - x.1) + (v i).2 * ((v i).2 - x.2)
  refine ⟨i,hi,F,?_,by simp [F],?_⟩
  · intro p q t
    simp [F,atR]
    ring
  · intro j hj hji
    have he := h.ne hi hj hji.symm
    have aux : 0 < ((v i).1 - (v j).1)^2 + ((v i).2 - (v j).2)^2 := by
      by_cases hx : (v i).1 = (v j).1
      · have hy : (v i).2 ≠ (v j).2 := fun e => he (Prod.ext hx e)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
    have hh : g (v j) ≤ g (v i) := hg j hj
    unfold F
    unfold g at hh
    linarith

theorem Low.hull (h : Low S v i F) : convexHull ℝ (v '' (S : Set ℝ)) ⊆ {x | 0 ≤ F x} := by
  apply convexHull_min _ (h.lin.convex_ge _)
  rintro _ ⟨j,hj,rfl⟩
  by_cases hji : j = i
  · subst j; exact h.center.ge
  · exact (h.pos j hj hji).le

theorem reverse_at (p q : Pt) (ht : t ≠ 0) : atR p (atR p q t) t⁻¹ = q := by
  unfold atR
  rw [add_sub_cancel_left,inv_smul_smul₀ ht,add_sub_cancel]

theorem Low.angle (hf : Low S v i F) (h : Simple S v)
    (hp : Next S j i) (hn : Next S i k) (hjk : j ≠ k) :
    det (v i) (v j) (v k) ≠ 0 := by
  intro he
  obtain ⟨t,ht⟩ := det_eq (h.ne hp.right hp.left hp.ne.symm) he
  have h1 := hf.pos j hp.left hp.ne
  have h2 := hf.pos k hn.right hn.ne.symm
  rw [ht,hf.lin _ _ _,hf.center, mul_zero,zero_add] at h2
  have h0 : 0 < t := pos_of_mul_pos_left h2 h1.le
  rcases lt_trichotomy t 1 with hlt|heq|hgt
  · apply h.avoid hp k hn.right
    rw [ht,flip_op]
    exact at_op _ _ h0 hlt
  · rw [heq,atR_one] at ht
    exact hjk (h.inj hp.left hn.right ht.symm)
  · apply h.avoid hn j hp.left
    rw [ht]
    have ho := at_op (v i) (atR (v i) (v j) t) (inv_pos.mpr h0) (inv_lt_one_of_one_lt₀ hgt)
    rwa [reverse_at _ _ h0.ne'] at ho

theorem Simple.wedge (h : Simple S v) (hp : Next S j i) (hn : Next S i k)
    (hdet : det (v i) (v j) (v k) ≠ 0) (hu : u ∈ S) (hui : u ≠ i) (huj : u ≠ j)
    (huk : u ≠ k) (hx : v u ∈ tri (v i) (v j) (v k)) :
    0 < w (v j) (v k) (v i) (v u) ∧ 0 < w (v k) (v i) (v j) (v u) := by
  obtain ⟨_,hb,hc⟩ := (tri_iff hdet).mp hx
  constructor
  · apply lt_of_le_of_ne hb
    intro e
    have hm := zero_side (rot hdet) (by rwa [← tri_rot]) e.symm
    exact (h.endpoints (Or.inr hn) hu hm).elim huk hui
  · apply lt_of_le_of_ne hc
    intro e
    have hm := zero_side (rot (rot hdet)) (by rwa [tri_rot]) e.symm
    exact (h.endpoints (Or.inr hp) hu hm).elim hui huj

theorem sub_open (hx : x ∈ op a b) (hy : y ∈ seg a b) (ht : 0 ≤ t) (ht' : t < 1) :
    atR x y t ∈ op a b := by
  rw [op_image] at hx
  rw [seg_image] at hy
  obtain ⟨r,⟨hr,hr'⟩,rfl⟩ := hx
  obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := hy
  rw [along]
  apply at_op
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hr) (mul_nonneg ht hs)
  · have h1 := mul_lt_mul_of_pos_left hr' (sub_pos.mpr ht')
    have h2 := mul_le_mul_of_nonneg_left hs' ht
    linarith

theorem exit_side (h : det a b c ≠ 0)
    (ha : 0 ≤ w a b c x) (hb : 0 < w b c a x) (hc : 0 < w c a b x)
    (hy : w a b c x ≤ w a b c y) (hy' : y ∉ tri a b c) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (atR x y t ∈ seg c a ∨ atR x y t ∈ seg a b) := by
  let P t := min (w b c a (atR x y t)) (w c a b (atR x y t))
  have h0 : 0 < P 0 := by simpa [P] using (lt_min hb hc)
  have h1 : P 1 < 0 := by
    by_contra! he
    simp only [P,atR_one,le_min_iff] at he
    exact hy' ((tri_iff h).mpr ⟨ha.trans hy,he⟩)
  have ht : Continuous P := ((w_cont b c a).comp (atR_cont x y)).min
    ((w_cont c a b).comp (atR_cont x y))
  obtain ⟨t,⟨ht0,ht1⟩,he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    ht.continuousOn (show (0:ℝ) ∈ Set.Icc (P 1) (P 0) from ⟨h1.le,h0.le⟩)
  refine ⟨t,ht0,lt_of_le_of_ne ht1 (by rintro rfl; exact h1.ne he),?_⟩
  have hbc : 0 ≤ w b c a (atR x y t) ∧ 0 ≤ w c a b (atR x y t) :=
    le_min_iff.mp (show 0 ≤ P t from he.ge)
  have hm : atR x y t ∈ tri a b c := by
    refine (tri_iff h).mpr ⟨?_,hbc⟩
    rw [w_straight _ _ _ _ _ _]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha) (mul_nonneg ht0 (ha.trans hy))
  unfold P at he
  rcases le_total (w b c a (atR x y t)) (w c a b (atR x y t)) with e|e
  · rw [min_eq_left e] at he
    exact Or.inl (zero_side (rot h) (by rwa [← tri_rot]) he)
  · rw [min_eq_right e] at he
    exact Or.inr (zero_side (rot (rot h)) (by rwa [tri_rot]) he)

theorem Simple.edge_high (h : Simple S v) (hp : Next S j i) (hn : Next S i k)
    (hdet : det (v i) (v j) (v k) ≠ 0) (he : Next S l m)
    (hx : x ∈ op (v l) (v m)) (hy : y ∈ seg (v l) (v m))
    (ha : 0 ≤ w (v i) (v j) (v k) x) (hb : 0 < w (v j) (v k) (v i) x)
    (hc : 0 < w (v k) (v i) (v j) x)
    (hy' : w (v i) (v j) (v k) x ≤ w (v i) (v j) (v k) y) :
    y ∈ tri (v i) (v j) (v k) := by
  by_contra ho
  obtain ⟨t,ht,ht',hz⟩ := exit_side hdet ha hb hc hy' ho
  have hz' := sub_open hx hy ht ht'
  rcases hz with hz|hz
  · rw [flip_seg] at hz
    obtain ⟨rfl,rfl⟩ := h.inter he hn hz' hz
    have he' := seg_det (openSegment_subset_segment ℝ _ _ hx)
    rw [w,det_swap,he',neg_zero,zero_div] at hb
    exact lt_irrefl _ hb
  · rw [flip_seg] at hz
    obtain ⟨rfl,rfl⟩ := h.inter he hp hz' hz
    have he' := seg_det (openSegment_subset_segment ℝ _ _ hx)
    rw [w,det_swap,he',neg_zero,zero_div] at hc
    exact lt_irrefl _ hc

def inTri (S : Finset ℝ) (v : ℝ → Pt) (i j k : ℝ) :=
  S.filter (fun a => a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ v a ∈ tri (v i) (v j) (v k))

set_option maxHeartbeats 800000 in
theorem obstruction (h : Simple S v) (hp : Next S j i) (hn : Next S i k)
    (hdet : det (v i) (v j) (v k) ≠ 0) (hj : ¬ Adj S j k)
    (hw : x ∈ wire S v) (ha : 0 ≤ w (v i) (v j) (v k) x)
    (hb : 0 < w (v j) (v k) (v i) x) (hc : 0 < w (v k) (v i) (v j) x) :
    ∃ a ∈ inTri S v i j k, w (v i) (v j) (v k) x ≤ w (v i) (v j) (v k) (v a) := by
  let f := w (v i) (v j) (v k)
  by_contra! no
  have hx (a : ℝ) (hma : a ∈ S) (he : x = v a) : False := by
    subst x
    have ai : a ≠ i := by intro e; rw [e,w_zero'] at hb; exact lt_irrefl _ hb
    have aj : a ≠ j := by intro e; rw [e,w_zero'] at hc; exact lt_irrefl _ hc
    have ak : a ≠ k := by intro e; rw [e,w_zero] at hb; exact lt_irrefl _ hb
    exact lt_irrefl _ (no a (Finset.mem_filter.mpr ⟨hma,ai,aj,ak,(tri_iff hdet).mpr ⟨ha,hb.le,hc.le⟩⟩))
  obtain ⟨l,m,e,hm⟩ := hw
  rcases seg_cases hm with he|he|he
  · exact hx l e.left he
  · exact hx m e.right he
  have hl : l ≠ i := by
    rintro rfl
    have eq := e.unique hn
    subst m
    rw [w,det_swap,seg_det hm,neg_zero,zero_div] at hb
    exact lt_irrefl _ hb
  have hm' : m ≠ i := by
    rintro rfl
    have eq := e.unique_left hp
    subst l
    rw [w,det_swap,seg_det hm,neg_zero,zero_div] at hc
    exact lt_irrefl _ hc
  have high (a) (h1 : a ∈ S) (h2 : a ≠ i) (h3 : v a ∈ seg (v l) (v m))
      (h4 : f x ≤ f (v a)) : f (v a) = 0 ∧ (a = j ∨ a = k) := by
    by_cases e1 : a = j
    · exact ⟨by rw [e1]; exact w_zero _ _ _,Or.inl e1⟩
    by_cases e2 : a = k
    · exact ⟨by rw [e2]; exact w_zero' _ _ _,Or.inr e2⟩
    exact (h4.not_gt (no a (Finset.mem_filter.mpr
      ⟨h1,h2,e1,e2,h.edge_high hp hn hdet e he h3 ha hb hc h4⟩))).elim
  have ha' : 0 ≤ f x := ha
  have L := high l e.left hl (left_mem_segment _ _ _)
  have R := high m e.right hm' (right_mem_segment _ _ _)
  have hL : f (v l) ≤ f x := le_of_not_gt (fun t => t.not_ge ((L t.le).1.le.trans ha'))
  have hR : f (v m) ≤ f x := le_of_not_gt (fun t => t.not_ge ((R t.le).1.le.trans ha'))
  rw [op_image] at he
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := he
  have eq : f x = (1-t)*f (v l) + t*f (v m) := by
    rw [← he]; exact w_straight _ _ _ _ _ _
  have aL : f x ≤ f (v l) := by
    by_contra! hh
    linarith [mul_lt_mul_of_pos_left hh (sub_pos.mpr ht'),mul_le_mul_of_nonneg_left hR ht.le]
  have aR : f x ≤ f (v m) := by
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht'.le),mul_lt_mul_of_pos_left hh ht]
  rcases (L aL).2 with rfl|rfl <;> rcases (R aR).2 with rfl|rfl
  · exact e.ne rfl
  · exact hj (Or.inl e)
  · exact hj (Or.inr e)
  · exact e.ne rfl

theorem clean_ear (h : Simple S v) (hp : Next S j i) (hn : Next S i k)
    (hdet : det (v i) (v j) (v k) ≠ 0) (hj : ¬ Adj S j k)
    (hem : inTri S v i j k = ∅) (hjk : j ≠ k) : Clean S v j k := by
  refine ⟨⟨hp.left,hn.right,hjk,hj⟩,?_⟩
  intro x hx hw
  rw [op_image] at hx
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hx
  have foo := obstruction h hp hn hdet hj hw
  have he1 := w_straight (v i) (v j) (v k) (v j) (v k) t
  have he2 := w_straight (v j) (v k) (v i) (v j) (v k) t
  have he3 := w_straight (v k) (v i) (v j) (v j) (v k) t
  simp only [w_zero,w_zero',w_self (rot hdet),w_self (rot (rot hdet))] at he1 he2 he3
  obtain ⟨a,ha,_⟩ := foo (by linarith) (by linarith) (by linarith)
  rw [hem] at ha
  exact Finset.notMem_empty _ ha

set_option maxHeartbeats 800000 in
theorem clean_diagonal (h : Simple S v) (hp : Next S j i) (hn : Next S i k)
    (hdet : det (v i) (v j) (v k) ≠ 0) (hj : ¬ Adj S j k)
    (hne : (inTri S v i j k).Nonempty) :
    ∃ l, Clean S v i l ∧ v l ∈ tri (v i) (v j) (v k) ∧
      0 < w (v j) (v k) (v i) (v l) ∧ 0 < w (v k) (v i) (v j) (v l) := by
  obtain ⟨l,hl,high⟩ := Finset.exists_max_image _ (fun a => w (v i) (v j) (v k) (v a)) hne
  obtain ⟨h1,li,lj,lk,ht⟩ := Finset.mem_filter.mp hl
  obtain ⟨ha,hb⟩ := h.wedge hp hn hdet h1 li lj lk ht
  have hc := w_nonneg hdet ht
  have hd := w_sum hdet (v l)
  refine ⟨l,⟨⟨hp.right,h1,li.symm,fun he => (adj_next_cases hp hn he).elim lj lk⟩,?_⟩,ht,ha,hb⟩
  intro x hx hw
  rw [op_image] at hx
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hx
  have eq := w_straight (v i) (v j) (v k) (v i) (v l) t
  rw [w_self hdet] at eq
  have hgt : w (v i) (v j) (v k) (v l) < w (v i) (v j) (v k) (atR (v i) (v l) t) := by
    have he : 0 < 1 - w (v i) (v j) (v k) (v l) := by linarith
    linarith [mul_pos (sub_pos.mpr ht') he]
  have h1' : 0 < w (v j) (v k) (v i) (atR (v i) (v l) t) := by
    rw [w_straight _ _ _ _ _ _,w_zero',mul_zero,zero_add]
    exact mul_pos ht ha
  have h2' : 0 < w (v k) (v i) (v j) (atR (v i) (v l) t) := by
    rw [w_straight _ _ _ _ _ _,w_zero,mul_zero,zero_add]
    exact mul_pos ht hb
  obtain ⟨u,hu,hge⟩ := obstruction h hp hn hdet hj hw (hc.trans hgt.le) h1' h2'
  exact hgt.not_ge (hge.trans (high u hu))

theorem ear_order (hp : Next S j i) (hn : Next S i k) (hjk : j ≠ k) :
    cyc j i k := by
  rcases cyc_or hp.ne hn.ne hjk with he|he
  · exact he
  · exact (hp.gap _ hn.right he).elim

theorem ear_cut (hp : Next S j i) (hn : Next S i k) (hjk : j ≠ k) :
    cut S j k = {j,i,k} := by
  ext u
  rw [cut_mem,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  have hc := ear_order hp hn hjk
  constructor
  · rintro ⟨hu,he|he|he⟩
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
    have a := hp.gap _ hu
    have b := hn.gap _ hu
    unfold cyc at *
    grind
  · rintro (rfl|rfl|rfl)
    · exact ⟨hp.left,Or.inl rfl⟩
    · exact ⟨hp.right,Or.inr (Or.inr hc)⟩
    · exact ⟨hn.right,Or.inr (Or.inl rfl)⟩

theorem three_cycle (hp : Next S j i) (hn : Next S i k) (hk : Next S k j) :
    S = {j,i,k} := by
  rw [← ear_cut hp hn hk.ne.symm]
  apply Finset.Subset.antisymm _ (cut_sub _ _ _)
  intro u hu
  apply cut_mem.mpr
  refine ⟨hu,?_⟩
  by_cases e : u = j
  · exact Or.inl e
  by_cases e' : u = k
  · exact Or.inr (Or.inl e')
  have hc := cyc_or (Ne.symm e) e' hk.ne.symm
  exact Or.inr (Or.inr (hc.resolve_right (fun h => hk.gap u hu (cyc_rot h))))

theorem three_adj (hp : Next S j i) (hn : Next S i k) (hadj : Adj S j k) :
    Next S k j := by
  exact hadj.resolve_left fun e => hn.ne (hp.unique e)

theorem opposite_sides (hdet : det a b c ≠ 0) (hb : 0 < w b c a q)
    (hc : 0 < w c a b q) : det a q b * det a q c < 0 := by
  have he : det a q b = -w c a b q * det a b c := by
    rw [w,det_cyc c a b,det_neg a q b,neg_mul,div_mul_cancel₀ _ hdet]
  have hf : det a q c = w b c a q * det a b c := by
    rw [w,← det_cyc a b c,div_mul_cancel₀ _ hdet,det_cyc c a q]
  rw [he,hf]
  have ht := mul_pos (mul_pos hc hb) (sq_pos_of_ne_zero hdet)
  linarith

theorem diag_neighbors (hp : Next S j i) (hn : Next S i k) (c : Chord S i l) :
    cyc i k l ∧ cyc l j i := by
  have h1 : k ≠ l := by rintro rfl; exact c.far (Or.inl hn)
  have h2 : j ≠ l := by rintro rfl; exact c.far (Or.inr hp)
  refine ⟨(cyc_or hn.ne h1 c.ne).resolve_right (hn.gap _ c.right),?_⟩
  exact (cyc_or h2.symm hp.ne c.ne.symm).resolve_right (fun he => hp.gap _ c.right (cyc_rot (cyc_rot he)))

/- Near a vertex no nonincident edge contributes to the boundary. -/
theorem Simple.incident (h : Simple S v) (hp : Next S j i) (hn : Next S i k) :
    ∀ᶠ x in 𝓝 (v i), x ∈ wire S v → x ∈ seg (v j) (v i) ∨ x ∈ seg (v i) (v k) := by
  have ev : ∀ᶠ x in 𝓝 (v i), ∀ a b : ↥S, Next S a b → x ∈ seg (v a) (v b) →
      v i ∈ seg (v a) (v b) := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    by_cases he : v i ∈ seg (v a) (v b)
    · exact Eventually.of_forall fun _ _ _ => he
    · filter_upwards [(seg_compact (v a) (v b)).isClosed.isOpen_compl.mem_nhds he] with y hy
      exact fun _ hm => (hy hm).elim
  filter_upwards [ev] with y hy
  rintro ⟨l,m,e,hm⟩
  have hv := hy ⟨l,e.left⟩ ⟨m,e.right⟩ e hm
  rcases h.endpoints (Or.inl e) hp.right hv with rfl|rfl
  · have eq := e.unique hn
    exact Or.inr (by rwa [← eq])
  · have eq := e.unique_left hp
    exact Or.inl (by rwa [← eq])

theorem sign_near (h : Simple S v) (hp : Next S j i) (hn : Next S i k)
    (hf : Straight F) (hi : F (v i) = 0) (hj : F (v j) ≤ 0) (hk : F (v k) ≤ 0) :
    ∀ᶠ x in 𝓝 (v i), x ∈ wire S v → F x ≤ 0 := by
  have hc := hf.neg.convex_ge 0
  have hm (x : Pt) (hx : F x ≤ 0) : x ∈ {y | 0 ≤ -F y} := neg_nonneg.mpr hx
  filter_upwards [h.incident hp hn] with x he
  intro hw
  apply neg_nonneg.mp
  exact (he hw).elim (fun h => hc.segment_subset (hm _ hj) (hm _ hi.le) h)
    (fun h => hc.segment_subset (hm _ hi.le) (hm _ hk) h)

theorem escape {L : Pt → ℝ} (hL : Straight L) (hf : Straight F)
    (ha : F a = 0) (hb : 0 < F b) (hc : 0 < F c)
    (hla : L a = 0) (hlb : L b = 0) (hlc : 0 < L c) :
    ∃ z, F z < 0 ∧ 0 < L z := by
  let y := atR a b (-1)
  have hy : F y < 0 := by unfold y; rw [hf _ _ _,ha]; linarith
  have ly : L y = 0 := by unfold y; rw [hL _ _ _,hla,hlb]; ring
  let t := (-F y) / (2 * (F c - F y))
  have hpos : 0 < F c - F y := by linarith
  have ht : 0 < t := div_pos (neg_pos.mpr hy) (by positivity)
  have he : t * (2 * (F c - F y)) = -F y := div_mul_cancel₀ _ (by positivity)
  exact ⟨atR y c t,by rw [hf y c t]; linarith,by rw [hL y c t,ly,mul_zero,zero_add]; exact mul_pos ht hlc⟩

theorem exposed_outside {L : Pt → ℝ} (hL : Straight L) (hf : Straight F)
    (ha : F a = 0) (hb : 0 < F b) (hc : 0 < F c)
    (hla : L a = 0) (hlb : L b = 0) (hlc : 0 < L c)
    (hd : Region D) (hsub : D ⊆ {x | 0 ≤ F x})
    (he : ∀ᶠ x in 𝓝 a, x ∈ frontier D → L x ≤ 0) :
    ∃ x ∈ op a c, x ∉ D := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let B := Metric.ball a ε
  have hB : B ∈ 𝓝 a := Metric.ball_mem_nhds _ hε
  obtain ⟨z,hz,hz'⟩ := escape hL hf ha hb hc hla hlb hlc
  obtain ⟨r,hr,_,hr'⟩ := closer hB z
  have nn : atR a z r ∉ D := by
    intro hm
    have h : 0 ≤ F (atR a z r) := hsub hm
    rw [hf _ _ _,ha,mul_zero,zero_add] at h
    exact (mul_neg_of_pos_of_neg hr hz).not_ge h
  have cv := ((convex_ball a ε).inter (hL.convex_gt 0)).isPreconnected
  have h0 : 0 < L (atR a z r) := by rw [hL _ _ _,hla,mul_zero,zero_add]; exact mul_pos hr hz'
  have hout := exterior cv hd.closed (fun x hx h => not_lt.mpr (hball hx.1 h) hx.2)
    ⟨hr',h0⟩ nn
  obtain ⟨t,ht,ht',htb⟩ := closer hB c
  exact ⟨_,at_op a c ht ht',hout ⟨htb,by
    change 0 < L (atR a c t)
    rw [hL _ _ _,hla,mul_zero,zero_add]
    exact mul_pos ht hlc⟩⟩

def hull (S : Finset ℝ) (v : ℝ → Pt) := convexHull ℝ (v '' (S : Set ℝ))

theorem hull_mono (h : T ⊆ S) (v : ℝ → Pt) : hull T v ⊆ hull S v :=
  convexHull_mono (Set.image_mono h)

structure Nice (S : Finset ℝ) (v : ℝ → Pt) (i j : ℝ) : Prop extends Clean S v i j where
  first : ∀ D, Region D → D ⊆ hull (cut S j i) v → frontier D = wire (cut S j i) v →
    ∃ x ∈ arc S v i j, x ∉ D
  second : ∀ D, Region D → D ⊆ hull (cut S i j) v → frontier D = wire (cut S i j) v →
    ∃ x ∈ arc S v j i, x ∉ D

theorem arc_open (c : Clean S v i j) (h : Simple S v) (e : Next S k l)
    (hk : k ∈ cut S i j) (hl : l ∈ cut S i j) : op (v k) (v l) ⊆ arc S v i j := by
  intro x hx
  have he := openSegment_subset_segment ℝ _ _ hx
  apply piece_sub e hk hl
  refine ⟨he,fun hh => ?_⟩
  rcases c.on_seg (e.sub_wire v he) hh with rfl|rfl
  · exact h.avoid e _ c.left hx
  · exact h.avoid e _ c.right hx

theorem diag_out (hf : Low S v i F) (h : Simple T v) (hp : Next T j i) (hn : Next T i k)
    (hl : l ∈ S) (hm : m ∈ S) (he : i ≠ l) (he' : i ≠ m)
    (hs : det (v i) (v l) (v j) * det (v i) (v l) (v m) ≤ 0)
    (ht : det (v i) (v l) (v k) * det (v i) (v l) (v m) ≤ 0)
    (h0 : det (v i) (v l) (v m) ≠ 0) (hd : Region D) (hsub : D ⊆ hull S v)
    (hh : frontier D = wire T v) :
    ∃ x ∈ op (v i) (v m), x ∉ D := by
  let L x := det (v i) (v l) x * det (v i) (v l) (v m)
  have hL : Straight L := by intro p q t; unfold L; rw [det_at]; ring
  have hi : L (v i) = 0 := by simp [L]
  refine exposed_outside hL hf.lin hf.center (hf.pos _ hl he.symm) (hf.pos _ hm he'.symm)
    hi (by simp [L]) (mul_self_pos.mpr h0) hd (hsub.trans hf.hull) ?_
  rw [hh]
  exact sign_near h hp hn hL hi hs ht

set_option maxHeartbeats 800000 in
theorem nice_diag (h : Simple S v) (hf : Low S v i F) (hp : Next S j i) (hn : Next S i k)
    (c : Clean S v i l) (hs : det (v i) (v l) (v j) * det (v i) (v l) (v k) < 0) :
    Nice S v i l := by
  obtain ⟨hk,hj⟩ := diag_neighbors hp hn c.toChord
  have h1 := in_cut_next c.toChord hn (Or.inl rfl)
  have h2 := in_cut_next c.toChord.symm hp (Or.inr hj)
  refine ⟨c,?_,?_⟩
  · intro D hd hsub he
    obtain ⟨x,hx,hn'⟩ := diag_out hf (h.cut c.symm) h2 c.toChord.symm.cap c.right hn.right
      c.ne hn.ne hs.le (by simp) (fun e => by rw [e,mul_zero] at hs; exact lt_irrefl _ hs)
      hd (hsub.trans (hull_mono (cut_sub _ _ _) _)) he
    exact ⟨x,arc_open c h hn h1.left h1.right hx,hn'⟩
  · intro D hd hsub he
    obtain ⟨x,hx,hn'⟩ := diag_out hf (h.cut c) c.toChord.cap h1 c.right hp.left
      c.ne hp.ne.symm (by simp) (by rw [mul_comm]; exact hs.le)
      (fun e => by rw [e,zero_mul] at hs; exact lt_irrefl _ hs)
      hd (hsub.trans (hull_mono (cut_sub _ _ _) _)) he
    rw [flip_op] at hx
    exact ⟨x,arc_open c.symm h hp h2.left h2.right hx,hn'⟩

theorem hull_eq_tri (v : ℝ → Pt) (i j k : ℝ) : hull {i,j,k} v = tri (v i) (v j) (v k) := by
  simp [hull,tri,Set.image_insert_eq]

theorem nice_ear (h : Simple S v) (hf : Low S v i F) (hp : Next S j i) (hn : Next S i k)
    (c : Clean S v j k) (hem : inTri S v i j k = ∅) : Nice S v j k := by
  have eo := ear_order hp hn c.ne
  refine ⟨c,?_,?_⟩
  · intro D _ hsub _
    refine ⟨v i,c.mid h hp.right eo,fun hm => ?_⟩
    have hs : hull (cut S k j) v ⊆ {x | 0 < F x} := by
      apply convexHull_min _ (hf.lin.convex_gt 0)
      rintro _ ⟨u,hu,rfl⟩
      refine hf.pos _ (cut_sub _ _ _ hu) ?_
      rintro rfl
      rcases (cut_mem.mp hu).2 with he|he|he
      · exact hn.ne he
      · exact hp.ne he.symm
      · exact cyc_rev eo he
    exact hf.center.not_gt (hs (hsub hm))
  · intro D _ hsub _
    obtain ⟨l,hl,el⟩ := c.toChord.symm.between
    have hli : l ≠ i := by rintro rfl; exact cyc_rev eo el
    refine ⟨v l,c.symm.mid h hl el,fun hm => ?_⟩
    rw [ear_cut hp hn c.ne,hull_eq_tri] at hsub
    have ht : v l ∈ tri (v i) (v j) (v k) := by
      have ht' := hsub hm
      unfold tri at *
      rwa [Set.insert_comm]
    have hu : l ∈ inTri S v i j k :=
      Finset.mem_filter.mpr ⟨hl,hli,(cyc0 el).2.1,(cyc0 el).1.symm,ht⟩
    rw [hem] at hu
    exact Finset.notMem_empty _ hu

set_option maxHeartbeats 800000 in
theorem tri_or_nice (h : Simple S v) :
    (∃ i j k, Next S i j ∧ Next S j k ∧ Next S k i ∧ det (v i) (v j) (v k) ≠ 0) ∨
    ∃ i j, Nice S v i j := by
  obtain ⟨i,hi,F,hf⟩ := h.low
  obtain ⟨j,k,hp,hn,hjk⟩ := neighbors h.size hi
  have hdet := hf.angle h hp hn hjk
  by_cases hadj : Adj S j k
  · left
    exact ⟨j,i,k,hp,hn,three_adj hp hn hadj,by rw [det_swap]; exact neg_ne_zero.mpr hdet⟩
  right
  rcases (inTri S v i j k).eq_empty_or_nonempty with he|he
  · exact ⟨j,k,nice_ear h hf hp hn (clean_ear h hp hn hdet hadj he hjk) he⟩
  · obtain ⟨l,c,_,ha,hb⟩ := clean_diagonal h hp hn hdet hadj he
    exact ⟨i,l,nice_diag h hf hp hn c (opposite_sides hdet ha hb)⟩

/- Model vertices on the parabola. -/
def model (u : ℝ) : Pt := (u,u^2)
def M (S : Finset ℝ) := hull S model

theorem model_inj : Function.Injective model := fun _ _ he => congrArg Prod.fst he

theorem model_det (i j k : ℝ) :
    det (model i) (model j) (model k) = (j-i)*(k-i)*(k-j) := by simp [det,model]; ring

theorem model_ne (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    det (model i) (model j) (model k) ≠ 0 := by
  rw [model_det]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hi.symm) (sub_ne_zero.mpr hj.symm))
    (sub_ne_zero.mpr hk.symm)

theorem model_pos (he : cyc i j k) : 0 < det (model i) (model j) (model k) := by
  have increasing (a b c : ℝ) (h : a < b) (h' : b < c) :
      0 < det (model a) (model b) (model c) := by
    rw [model_det]
    exact mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans h'))) (sub_pos.mpr h')
  rcases he with ⟨e,e'⟩|⟨e,e'⟩|⟨e,e'⟩
  · exact increasing _ _ _ e e'
  · rw [det_cyc]; exact increasing _ _ _ e e'
  · rw [← det_cyc]; exact increasing _ _ _ e e'

theorem model_le (i j : ℝ) (S : Finset ℝ) :
    M (cut S i j) ⊆ {x | 0 ≤ -det (model i) (model j) x} := by
  apply convexHull_min _ ((det_straight (model i) (model j)).neg.convex_ge 0)
  rintro _ ⟨k,hk,rfl⟩
  change 0 ≤ -det _ _ _
  rcases (cut_mem.mp hk).2 with rfl|rfl|he
  · simp
  · simp
  · rw [det_neg,neg_neg]; exact (model_pos he).le

def tangent (i : ℝ) (x : Pt) := x.2 - 2*i*x.1 + i^2

theorem tan_straight (i : ℝ) : Straight (tangent i) := by
  intro p q t
  simp [tangent,atR]
  ring

theorem tan_value (i j : ℝ) : tangent i (model j) = (j-i)^2 := by simp [tangent,model]; ring

theorem tan_nonneg (i : ℝ) (S : Finset ℝ) : M S ⊆ {x | 0 ≤ tangent i x} := by
  apply convexHull_min _ ((tan_straight i).convex_ge 0)
  rintro _ ⟨j,_,rfl⟩
  change 0 ≤ tangent i (model j)
  rw [tan_value]
  exact sq_nonneg _

theorem model_line (hi : i ≠ j) (hx : x ∈ M S) (he : det (model i) (model j) x = 0) :
    x ∈ seg (model i) (model j) := by
  obtain ⟨t,rfl⟩ := det_eq (model_inj.ne hi) he
  have h1 : 0 ≤ tangent i (atR (model i) (model j) t) := tan_nonneg i S hx
  have h2 : 0 ≤ tangent j (atR (model i) (model j) t) := tan_nonneg j S hx
  rw [tan_straight _ _ _ _,tan_value,tan_value,sub_self,zero_pow (by decide),mul_zero,zero_add] at h1
  rw [tan_straight _ _ _ _,tan_value,tan_value,sub_self,zero_pow (by decide),mul_zero,add_zero] at h2
  exact at_seg _ _ (nonneg_of_mul_nonneg_left h1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm)))
    (sub_nonneg.mp (nonneg_of_mul_nonneg_left h2 (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))))

theorem Msegment (hi : i ∈ S) (hj : j ∈ S) : seg (model i) (model j) ⊆ M S :=
  segment_subset_convexHull (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj)

theorem model_inter (h : Chord S i j) :
    M (cut S i j) ∩ M (cut S j i) = seg (model i) (model j) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hy⟩
    have hf : 0 ≤ -det (model i) (model j) x := model_le i j S hx
    have hg : 0 ≤ -det (model j) (model i) x := model_le j i S hy
    rw [det_swap] at hg
    exact model_line h.ne (hull_mono (cut_sub _ _ _) model hx) (by linarith)
  · exact Set.subset_inter (Msegment (cut_l h.left j) (cut_r h.right i))
      (Msegment (cut_r h.left j) (cut_l h.right i))

theorem follow (hd : Convex ℝ D) (ha : a ∈ D) (hb : atR a b t ∈ D)
    (hs : 0 ≤ s) (hle : s ≤ t) : atR a b s ∈ D := by
  rcases (hs.trans hle).eq_or_lt with he|he
  · have h0 : s = 0 := by linarith
    rwa [h0,atR_zero]
  have hm : atR a (atR a b t) (s/t) ∈ D := hd.add_smul_sub_mem ha hb
    ⟨div_nonneg hs he.le, (div_le_one he).mpr hle⟩
  unfold atR at *
  rwa [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ he.ne'] at hm

theorem bridge (hd : Convex ℝ D) (he : Convex ℝ E) (ha : a ∈ D) (hb : b ∈ E)
    (hx : x ∈ seg a b) (hx' : x ∈ D ∩ E) : seg a b ⊆ D ∪ E := by
  rw [seg_image] at hx ⊢
  obtain ⟨t,ht,rfl⟩ := hx
  rintro _ ⟨s,hs,rfl⟩
  rcases le_total s t with h|h
  · exact Or.inl (follow hd ha hx'.1 hs.1 h)
  · right
    have hm := hx'.2
    rw [atR_rev] at hm ⊢
    exact follow he hb hm (sub_nonneg.mpr hs.2) (by linarith)

theorem Mhull (S : Finset ℝ) : Convex ℝ (M S) := convex_convexHull _ _
theorem Mcompact (S : Finset ℝ) : IsCompact (M S) :=
  (S.finite_toSet.image model).isCompact_convexHull ℝ

theorem model_bridge (h : Chord S i j)
    (ha : a ∈ M (cut S i j)) (hb : b ∈ M (cut S j i)) :
    seg a b ⊆ M (cut S i j) ∪ M (cut S j i) := by
  have hf : 0 ≤ -det (model i) (model j) a := model_le i j S ha
  have hg : 0 ≤ -det (model j) (model i) b := model_le j i S hb
  rw [det_swap] at hg
  have hh : (0:ℝ) ∈ Set.Icc (det (model i) (model j) a) (det (model i) (model j) b) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x,hx,he⟩ := (convex_segment (𝕜 := ℝ) a b).isPreconnected.intermediate_value
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) (det_cont _ _).continuousOn hh
  have hm := (Mhull S).segment_subset (hull_mono (cut_sub _ _ _) model ha)
    (hull_mono (cut_sub _ _ _) model hb) hx
  exact bridge (Mhull _) (Mhull _) ha hb hx (by rw [model_inter h]; exact model_line h.ne hm he)

theorem model_union (h : Chord S i j) : M (cut S i j) ∪ M (cut S j i) = M S := by
  apply Set.Subset.antisymm (Set.union_subset (hull_mono (cut_sub _ _ _) model) (hull_mono (cut_sub _ _ _) model))
  apply convexHull_min
  · rintro _ ⟨k,hk,rfl⟩
    rcases split_vertex h hk with he|he
    · exact Or.inl (subset_convexHull ℝ _ (Set.mem_image_of_mem model he))
    · exact Or.inr (subset_convexHull ℝ _ (Set.mem_image_of_mem model he))
  · rw [convex_iff_segment_subset]
    rintro x (hx|hx) y (hy|hy)
    · exact ((Mhull _).segment_subset hx hy).trans Set.subset_union_left
    · exact model_bridge h hx hy
    · rw [segment_symm]; exact model_bridge h hy hx
    · exact ((Mhull _).segment_subset hx hy).trans Set.subset_union_right

theorem Mthick (h : 2 < S.card) : (interior (M S)).Nonempty := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp h
  have ht : ({i,j,k} : Finset ℝ) ⊆ S := by simp [Finset.insert_subset_iff,hi,hj,hk]
  have hsub := hull_mono ht model
  rw [hull_eq_tri] at hsub
  exact (tri_thick (model_ne hij hik hjk)).mono (interior_mono hsub)

def Tiles (D : Set Pt) : Prop :=
  ∃ T : Finset (Fin 3 → Pt), D = ⋃ t ∈ T, convexHull ℝ (Set.range t)

theorem tiles_triangle (a b c : Pt) : Tiles (tri a b c) := by
  have hr : Set.range ![a,b,c] = ({a,b,c} : Set Pt) := by
    ext x
    rw [Set.mem_range]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨u,rfl⟩
      fin_cases u <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  exact ⟨{![a,b,c]},by simp [tri,hr]⟩

theorem Tiles.union (h : Tiles D) (h' : Tiles E) : Tiles (D ∪ E) := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨T',rfl⟩ := h'
  refine ⟨T ∪ T',?_⟩
  ext x
  simp only [Set.mem_iUnion,exists_prop,Set.mem_union,Finset.mem_union]
  grind

structure Filled (S : Finset ℝ) (v : ℝ → Pt) (D : Set Pt) (f : Pt → Pt) : Prop where
  region : Region D
  tiling : Tiles D
  sub : D ⊆ hull S v
  front : frontier D = wire S v
  cont : ContinuousOn f (M S)
  bij : Set.BijOn f (M S) D
  linear : ∀ ⦃i j⦄, Next S i j → ∀ t ∈ Set.Icc (0:ℝ) 1,
    f (atR (model i) (model j) t) = atR (v i) (v j) t

def Fill (S : Finset ℝ) (v : ℝ → Pt) := ∃ D f, Filled S v D f

theorem three_edges (e : Next S i j) (e' : Next S j k) (e'' : Next S k i)
    (h : Next S l m) : l = i ∧ m = j ∨ l = j ∧ m = k ∨ l = k ∧ m = i := by
  have hl := h.left
  rw [three_cycle e e' e'',Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,h.unique e⟩
  · exact Or.inr (Or.inl ⟨rfl,h.unique e'⟩)
  · exact Or.inr (Or.inr ⟨rfl,h.unique e''⟩)

theorem fill_three (e : Next S i j) (e' : Next S j k) (e'' : Next S k i)
    (hdet : det (v i) (v j) (v k) ≠ 0) : Fill S v := by
  have hs := three_cycle e e' e''
  have he : M S = tri (model i) (model j) (model k) := by
    unfold M; rw [hs,hull_eq_tri]
  have hd := model_ne e.ne e''.ne.symm e'.ne
  let f := comb (model i) (model j) (model k) (v i) (v j) (v k)
  have hf : LinOnLines f := comb_lin _ _ _ _ _ _
  refine ⟨tri (v i) (v j) (v k),f,reg_tri hdet,tiles_triangle _ _ _,?_,?_,
    (comb_cont _ _ _ _ _ _).continuousOn,?_,?_⟩
  · rw [hs,hull_eq_tri]
  · rw [front_tri hdet]
    apply Set.Subset.antisymm
    · exact Set.union_subset (Set.union_subset (e'.sub_wire v) (e''.sub_wire v)) (e.sub_wire v)
    · rintro x ⟨l,m,h,hm⟩
      rcases three_edges e e' e'' h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr hm
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr hm)
  · rw [he]
    exact comb_bij hd hdet
  · intro l m h t _
    rw [hf _ _ _]
    rcases three_edges e e' e'' h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [f,comb_l hd,comb_m hd,comb_r hd]

theorem bij_glue {K L : Set Pt} (hd : Set.BijOn f K D) (he : Set.BijOn f L E)
    (hc : D ∩ E ⊆ f '' (K ∩ L)) : Set.BijOn f (K ∪ L) (D ∪ E) := by
  have cross (a b : Pt) (ha : a ∈ K) (hb : b ∈ L) (heq : f a = f b) : a = b := by
    obtain ⟨x,⟨hx,hy⟩,hh⟩ := hc (show f a ∈ D ∩ E from
      ⟨hd.mapsTo ha,heq.symm ▸ he.mapsTo hb⟩)
    exact (hd.injOn hx ha hh).symm.trans (he.injOn hy hb (hh.trans heq))
  refine ⟨?_,?_,?_⟩
  · rintro a (ha|ha)
    · exact Or.inl (hd.mapsTo ha)
    · exact Or.inr (he.mapsTo ha)
  · rintro a (ha|ha) b (hb|hb) h
    · exact hd.injOn ha hb h
    · exact cross a b ha hb h
    · exact (cross b a hb ha h.symm).symm
    · exact he.injOn ha hb h
  · rw [Set.SurjOn,Set.image_union,hd.image_eq,he.image_eq]

theorem Filled.flip (h : Filled S v D f) (e : Next S j i) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (atR (model i) (model j) t) = atR (v i) (v j) t := by
  rw [atR_rev,atR_rev (v i),h.linear e _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩]

set_option maxHeartbeats 800000 in
theorem fill_join (h : Simple S v) (c : Nice S v i j)
    (h1 : Fill (cut S i j) v) (h2 : Fill (cut S j i) v) : Fill S v := by
  obtain ⟨D,f,hd⟩ := h1
  obtain ⟨E,g,he⟩ := h2
  obtain ⟨hinter,hreg,hfront⟩ := c.toClean.join h hd.region he.region hd.front he.front
    (c.first E he.region he.sub he.front) (c.second D hd.region hd.sub hd.front)
  let F := fun x => if x ∈ M (cut S i j) then f x else g x
  have left : Set.EqOn F f (M (cut S i j)) := fun x hx => if_pos hx
  have right : Set.EqOn F g (M (cut S j i)) := by
    intro x hx
    by_cases hm : x ∈ M (cut S i j)
    · rw [left hm]
      have hs : x ∈ seg (model i) (model j) := by
        rw [← model_inter c.toChord]
        exact ⟨hm,hx⟩
      rw [seg_image] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      rw [hd.flip c.toChord.cap t ht, he.linear c.toChord.symm.cap t ht]
    · exact if_neg hm
  refine ⟨D ∪ E,F,hreg,hd.tiling.union he.tiling,
    Set.union_subset (hd.sub.trans (hull_mono (cut_sub _ _ _) _))
      (he.sub.trans (hull_mono (cut_sub _ _ _) _)),hfront,?_,?_,?_⟩

  · rw [← model_union c.toChord]
    exact (hd.cont.congr left).union_of_isClosed (he.cont.congr right)
      (Mcompact _).isClosed (Mcompact _).isClosed
  · rw [← model_union c.toChord]
    refine bij_glue (hd.bij.congr left.symm) (he.bij.congr right.symm) ?_
    rw [hinter,model_inter c.toChord,seg_image (v i) (v j)]
    rintro _ ⟨t,ht,rfl⟩
    have hm := at_seg (model i) (model j) ht.1 ht.2
    exact ⟨_,hm,(left (Msegment (cut_l c.left j) (cut_r c.right i) hm)).trans
      (hd.flip c.toChord.cap t ht)⟩
  · intro k l e t ht
    have hm := at_seg (model k) (model l) ht.1 ht.2
    rcases next_split c.toChord e with e'|e'
    · exact (left (Msegment e'.left e'.right hm)).trans (hd.linear e' _ ht)
    · exact (right (Msegment e'.left e'.right hm)).trans (he.linear e' _ ht)

theorem fill (h : Simple S v) : Fill S v := by
  induction S using WellFounded.induction (measure fun S : Finset ℝ => S.card).wf with
  | h S ih =>
    rcases tri_or_nice h with ⟨i,j,k,e,e',e'',hd⟩|⟨i,j,c⟩
    · exact fill_three e e' e'' hd
    · exact fill_join h c (ih _ c.toChord.count.2 (h.cut c.toClean))
        (ih _ c.toChord.symm.count.2 (h.cut c.toClean.symm))

theorem compact_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {S : Set X} {T : Set Y} {f : X → Y} (hs : IsCompact S) (hc : ContinuousOn f S)
    (hb : Set.BijOn f S T) : Nonempty (S ≃ₜ T) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let e := hb.equiv f
  have h : Continuous e := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  exact ⟨h.homeoOfEquivCompactToT2⟩

abbrev Ball2 := Metric.closedBall (0 : Data.E2) 1

theorem dim_plane : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]

set_option maxHeartbeats 800000 in
theorem model_homeo (h : 2 < S.card) : Nonempty (↥(M S) ≃ₜ Ball2) := by
  let e := LinearEquiv.ofFinrankEq Pt Data.E2 (R := ℝ)
    (by rw [dim_plane,finrank_euclideanSpace,Fintype.card_fin])
  let g := e.toContinuousLinearEquiv.toHomeomorph
  let K := g '' M S
  have hc : Convex ℝ K := (Mhull S).linear_image e.toLinearMap
  have hk : IsCompact K := (Mcompact S).image g.continuous
  have hn : (interior K).Nonempty := by
    rw [show K = g '' M S from rfl, ← g.image_interior]
    exact (Mthick h).image _
  obtain ⟨f,_,he,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hn hk.isBounded
  rw [hk.isClosed.closure_eq] at he
  exact ⟨((g.image (M S)).trans (f.image K)).trans (Homeomorph.setCongr he)⟩

theorem polygon_disk (h : Simple S v) :
    ∃ D, Region D ∧ frontier D = wire S v ∧ Tiles D ∧ Nonempty (D ≃ₜ Ball2) := by
  obtain ⟨D,f,H⟩ := fill h
  obtain ⟨e⟩ := compact_homeo (Mcompact S) H.cont H.bij
  obtain ⟨g⟩ := model_homeo h.size
  exact ⟨D,H.region,H.front,H.tiling,⟨e.symm.trans g⟩⟩

/- A regular closed set with this boundary agrees with the constructed disk,
   provided the two have a common exterior point. -/
theorem side_pattern (hd : IsClosed D) (hr : closure (interior D) = D)
    (hpq : p ≠ q) (hu : IsOpen U) (hc : Convex ℝ U) (hf : Flat D U p q)
    (hz : z ∈ frontier D) (hz' : z ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (h1 : det p q x ≠ 0) (h2 : det p q y ≠ 0) :
    (x ∈ D ↔ y ∈ D) ↔ (0 < det p q x ↔ 0 < det p q y) := by
  obtain ⟨hm,hn⟩ := (on_front hd).mp hz
  have he : (U ∩ Dᶜ).Nonempty := by
    by_contra h
    apply hn
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hu.mem_nhds hz'] with a ha
    exact by_contra fun hb => h ⟨a,ha,hb⟩
  obtain ⟨a,⟨ha,ha'⟩,h0⟩ := off_line hpq (hu.inter hd.isOpen_compl) he
  obtain ⟨b,⟨hb,hb'⟩,h3⟩ := off_line hpq (hu.inter isOpen_interior) (approach hr hm hu hz')
  by_cases xd : x ∈ D <;> by_cases yd : y ∈ D
  · have e1 := side_diff hd hc hf hx ha h1 h0 xd ha'
    have e2 := side_diff hd hc hf hy ha h2 h0 yd ha'
    tauto
  · have e := side_diff hd hc hf hx hy h1 h2 xd yd
    tauto
  · have e := side_diff hd hc hf hy hx h2 h1 yd xd
    tauto
  · have e1 := side_diff hd hc hf hb hx h3 h1 (interior_subset hb') xd
    have e2 := side_diff hd hc hf hb hy h3 h2 (interior_subset hb') yd
    tauto

theorem agreed_inside (hr : closure (interior D) = D) (he : IsClosed E) (hpq : p ≠ q)
    (hu : IsOpen U) (hh : ∀ y ∈ U, det p q y ≠ 0 → y ∈ D → y ∈ E)
    (hx : x ∈ U) (hm : x ∈ D) : x ∈ E := by
  by_contra hn
  have h := hu.inter he.isOpen_compl
  obtain ⟨a,⟨⟨ha,ha'⟩,hi⟩,h0⟩ := off_line hpq (h.inter isOpen_interior) (approach hr hm h ⟨hx,hn⟩)
  exact ha' (hh _ ha h0 (interior_subset hi))

def same (D E : Set Pt) (x : Pt) := ∀ᶠ z in 𝓝 x, z ∈ D ↔ z ∈ E

theorem same_at (h : same D E x) : x ∈ D ↔ x ∈ E := by
  unfold same at h
  exact h.self_of_nhds

theorem same_open (h : same D E x) : ∀ᶠ y in 𝓝 x, same D E y := by
  exact eventually_eventually_nhds.mpr h

theorem same_point (hd : IsClosed D) (he : IsClosed E) (hx : x ∉ frontier D) (hy : x ∉ frontier E)
    (eq : x ∈ D ↔ x ∈ E) : same D E x := by
  by_cases h : x ∈ D
  · have hi : x ∈ interior D := by_contra fun hn => hx ((on_front hd).mpr ⟨h,hn⟩)
    have hi' : x ∈ interior E := by_contra fun hn => hy ((on_front he).mpr ⟨eq.mp h,hn⟩)
    filter_upwards [mem_interior_iff_mem_nhds.mp hi,mem_interior_iff_mem_nhds.mp hi'] with z hz hz'
    exact iff_of_true hz hz'
  · filter_upwards [hd.isOpen_compl.mem_nhds h,
      he.isOpen_compl.mem_nhds (mt eq.mpr h)] with z hz hz'
    exact iff_of_false hz hz'

set_option maxHeartbeats 800000 in
theorem transfer (hd : IsClosed D) (hr : closure (interior D) = D) (he : Region E)
    (hpq : p ≠ q) (hu : IsOpen U) (hc : Convex ℝ U) (hf : Flat D U p q)
    (hfe : frontier D = frontier E) (hz : z ∈ frontier D) (hz' : z ∈ U)
    (hx : x ∈ U) (hy : y ∈ U) (hs : same D E x) : same D E y := by
  have he' : Flat E U p q := fun a ha h => hf a ha (hfe.symm ▸ h)
  have hz'' : z ∈ frontier E := hfe ▸ hz
  obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp hs
  obtain ⟨a,⟨ha,ha'⟩,h0⟩ := off_line hpq (hu.inter hvo) ⟨x,hx,hxv⟩
  have heq : a ∈ D ↔ a ∈ E := hv ha'
  have both (b : Pt) (hb : b ∈ U) (hb' : det p q b ≠ 0) : b ∈ D ↔ b ∈ E := by
    have a1 := side_pattern hd hr hpq hu hc hf hz hz' ha hb h0 hb'
    have a2 := side_pattern he.closed he.reg hpq hu hc he' hz'' hz' ha hb h0 hb'
    tauto
  unfold same
  filter_upwards [hu.mem_nhds hy] with b hb
  exact ⟨agreed_inside hr he.closed hpq hu (fun z hz hn => (both _ hz hn).mp) hb,
    agreed_inside he.reg hd hpq hu (fun z hz hn => (both _ hz hn).mpr) hb⟩

theorem Simple.locally_flat (h : Simple S v) (hx : x ∈ wire S v) (hn : x ∉ v '' (S : Set ℝ)) :
    ∃ p q, p ≠ q ∧ ∀ᶠ z in 𝓝 x, z ∈ wire S v → det p q z = 0 := by
  obtain ⟨i,j,e,hm⟩ := hx
  have hop : x ∈ op (v i) (v j) := by
    rcases seg_cases hm with he|he|he
    · exact (hn ⟨i,e.left,he.symm⟩).elim
    · exact (hn ⟨j,e.right,he.symm⟩).elim
    · exact he
  have ev : ∀ᶠ z in 𝓝 x, ∀ a b : ↥S, z ∈ seg (v a) (v b) → x ∈ seg (v a) (v b) := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    by_cases hb : x ∈ seg (v a) (v b)
    · exact Eventually.of_forall fun _ _ => hb
    filter_upwards [(seg_compact (v a) (v b)).isClosed.isOpen_compl.mem_nhds hb] with z hz
    exact fun he => (hz he).elim
  refine ⟨v i,v j,h.ne e.left e.right e.ne,?_⟩
  filter_upwards [ev] with z hz
  rintro ⟨a,b,he,hy⟩
  obtain ⟨rfl,rfl⟩ := h.inter e he hop (hz ⟨a,he.left⟩ ⟨b,he.right⟩ hy)
  exact seg_det hy

theorem punctured (S : Finset ℝ) (v : ℝ → Pt) : IsPreconnected (v '' (S : Set ℝ))ᶜ := by
  have hr : 1 < Module.rank ℝ Pt := by rw [← Module.finrank_eq_rank,dim_plane]; norm_num
  exact ((S.finite_toSet.image v).countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected

set_option maxHeartbeats 800000 in
theorem agree_around (h : Simple S v) (hd : IsClosed D) (hr : closure (interior D) = D)
    (he : Region E) (hf : frontier D = wire S v) (hg : frontier E = wire S v)
    (hn : x ∉ v '' (S : Set ℝ)) : ∀ᶠ y in 𝓝 x, (same D E x ↔ same D E y) := by
  have hfe := hf.trans hg.symm
  by_cases heq : same D E x
  · filter_upwards [same_open heq] with y hy
    exact iff_of_true heq hy
  by_cases hx : x ∈ frontier D
  · obtain ⟨p,q,hpq,h0⟩ := h.locally_flat (hf ▸ hx) hn
    obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp h0
    have fl : Flat D (Metric.ball x r) p q := fun z hz hh => hb hz (hf ▸ hh)
    filter_upwards [Metric.ball_mem_nhds _ hr'] with y hy
    exact iff_of_false heq (fun hh => heq (transfer hd hr he hpq Metric.isOpen_ball
      (convex_ball x r) fl hfe hx (Metric.mem_ball_self hr') hy (Metric.mem_ball_self hr') hh))
  · have ev (A : Set Pt) (ha : IsClosed A) (hh : x ∉ frontier A) :
        ∀ᶠ z in 𝓝 x, z ∈ A ↔ x ∈ A := by
      by_cases hm : x ∈ A
      · have hi : x ∈ interior A := by_contra fun h' => hh ((on_front ha).mpr ⟨hm,h'⟩)
        filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz
        exact iff_of_true hz hm
      · filter_upwards [ha.isOpen_compl.mem_nhds hm] with z hz
        exact iff_of_false hz hm
    have hx' : x ∉ frontier E := by rwa [← hfe]
    filter_upwards [ev D hd hx,ev E he.closed hx'] with z hz hz'
    exact iff_of_false heq fun hh => heq (same_point hd he.closed hx hx'
      (hz.symm.trans ((same_at hh).trans hz')))

theorem unique_disk (h : Simple S v) (hd : IsClosed D) (hr : closure (interior D) = D)
    (he : Region E) (hf : frontier D = wire S v) (hg : frontier E = wire S v)
    (hx : x ∉ D) (hx' : x ∉ E) : D = E := by
  have vert : v '' (S : Set ℝ) ⊆ D ∩ E := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨((on_front hd).mp (by rw [hf]; exact h.vertex hi)).1,
      ((on_front he.closed).mp (by rw [hg]; exact h.vertex hi)).1⟩
  have ho : same D E x := by
    unfold same
    filter_upwards [hd.isOpen_compl.mem_nhds hx,he.closed.isOpen_compl.mem_nhds hx'] with z hz hz'
    exact iff_of_false hz hz'
  have h0 : x ∈ (v '' (S : Set ℝ))ᶜ := fun hh => hx (vert hh).1
  ext y
  by_cases hy : y ∈ v '' (S : Set ℝ)
  · exact iff_of_true (vert hy).1 (vert hy).2
  have aux := (punctured S v).induction₂ (fun a b => same D E a ↔ same D E b)
    (fun a ha => (agree_around h hd hr he hf hg ha).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) h0 hy
  exact same_at (aux.mp ho)

end Poly
end ChamberSurface
end

noncomputable section
namespace ChamberSurface
open OMA.S_wp_more_than_seven_faces
open Finset Set Filter Topology
open scoped Classical
namespace Poly
variable {p q a b c x y z : Pt} {s t r : ℝ}
variable {D E G U W : Set Pt}
variable {i j k l m u : ℝ} {S T : Finset ℝ} {v : ℝ → Pt}

/- Enumerate an unlabelled cycle by taking a longest simple walk. -/

def vertices (R : Pt → Pt → Prop) := {a | ∃ b, R a b}
def drawing (R : Pt → Pt → Prop) := {x | ∃ a b, R a b ∧ x ∈ seg a b}

structure Cycle (R : Pt → Pt → Prop) : Prop where
  finite : (vertices R).Finite
  some : (vertices R).Nonempty
  flip : ∀ ⦃a b⦄, R a b → R b a
  ne : ∀ ⦃a b⦄, R a b → a ≠ b
  another : ∀ ⦃a b⦄, R a b → ∃ c, R a c ∧ b ≠ c
  two : ∀ ⦃a b c d⦄, R a b → R a c → R a d → b ≠ c → d = b ∨ d = c
  connected : ∀ U : Set Pt, (U ∩ vertices R).Nonempty →
    (∀ a b, a ∈ U → R a b → b ∈ U) → vertices R ⊆ U
  avoids : ∀ ⦃a b c⦄, R a b → c ∈ vertices R → c ∉ op a b
  meets : ∀ ⦃a b c d x⦄, R a b → R c d → x ∈ op a b → x ∈ op c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

variable {R : Pt → Pt → Prop} {P : ℕ → Pt} {N : ℕ}

structure Track (R : Pt → Pt → Prop) (P : ℕ → Pt) (n : ℕ) : Prop where
  pos : 0 < n
  step : ∀ a < n, R (P a) (P (a+1))
  inj : ∀ a ≤ n, ∀ b ≤ n, P a = P b → a = b

theorem Track.vertex (h : Cycle R) (t : Track R P N) (a : ℕ) (ha : a ≤ N) :
    P a ∈ vertices R := by
  by_cases e : a = 0
  · subst a; exact ⟨_,t.step 0 t.pos⟩
  have he := h.flip (t.step (a-1) (by omega))
  rw [show a - 1 + 1 = a by omega] at he
  exact ⟨_,he⟩

theorem Track.extend (t : Track R P N) (e : R (P N) x) (hn : ∀ k ≤ N, P k ≠ x) :
    ∃ Q, Track R Q (N+1) := by
  let Q k := if k ≤ N then P k else x
  refine ⟨Q,by omega,?_,?_⟩
  · intro a ha
    rcases (Nat.le_of_lt_succ ha).eq_or_lt with h|h
    · subst a
      simpa [Q] using e
    · simpa [Q,h.le,Nat.succ_le_of_lt h] using t.step a h
  · intro a ha b hb he
    unfold Q at he
    split at he <;> split at he
    · exact t.inj a ‹_› b ‹_› he
    · exact (hn a ‹_› he).elim
    · exact (hn b ‹_› he.symm).elim
    · omega

theorem Track.bound (h : Cycle R) (t : Track R P N) : N < h.finite.toFinset.card := by
  have e := Finset.card_le_card_of_injOn P (s := Finset.range (N+1)) (t := h.finite.toFinset)
    (by
      intro k hk
      exact h.finite.mem_toFinset.mpr (t.vertex h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
    (by
      intro a ha b hb he
      exact t.inj a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) b
        (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) he)
  rw [Finset.card_range] at e
  omega

theorem Cycle.longest (h : Cycle R) :
    ∃ N P, Track R P N ∧ ∀ Q, ¬ Track R Q (N+1) := by
  obtain ⟨a,b,e⟩ := h.some
  let P (k : ℕ) := if k = 0 then a else b
  have t : Track R P 1 := by
    refine ⟨by decide,?_,?_⟩
    · intro k hk
      have hk' : k = 0 := by omega
      subst k; exact e
    · intro i hi j hj he
      have h1 := h.ne e
      unfold P at he
      split at he <;> split at he <;> first | omega | contradiction | exact (h1 he.symm).elim
  let A := (Finset.range h.finite.toFinset.card).filter fun k => ∃ Q, Track R Q k
  have ha : 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (t.bound h),P,t⟩
  obtain ⟨N,hN,hm⟩ := Finset.exists_max_image A id ⟨1,ha⟩
  obtain ⟨_,P',t'⟩ := Finset.mem_filter.mp hN
  refine ⟨N,P',t',fun Q hQ => ?_⟩
  have e : N + 1 ≤ N := hm (N+1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hQ.bound h),Q,hQ⟩)
  omega

theorem Track.prev (h : Cycle R) (t : Track R P N) {a : ℕ} (ha : a ≤ N) (ha' : 0 < a) :
    R (P a) (P (a-1)) := by
  have e := h.flip (t.step (a-1) (by omega))
  rwa [show a - 1 + 1 = a by omega] at e

theorem Cycle.ring (h : Cycle R) : ∃ N P, Track R P N ∧ 2 ≤ N ∧ R (P N) (P 0) := by
  obtain ⟨N,P,t,hm⟩ := h.longest
  have hp := t.pos
  obtain ⟨x,hx,hne⟩ := h.another (t.prev h le_rfl hp)
  have hh : ∃ a ≤ N, P a = x := by
    by_contra! hn
    obtain ⟨Q,hQ⟩ := t.extend hx hn
    exact hm Q hQ
  obtain ⟨a,ha,rfl⟩ := hh
  have e1 : a ≠ N := by rintro rfl; exact h.ne hx rfl
  have e2 : a ≠ N-1 := fun e => hne (congrArg P e.symm)
  refine ⟨N,P,t,by omega,?_⟩
  by_cases hz : a = 0
  · rwa [← hz]
  · have ne : P (a-1) ≠ P (a+1) := fun e => by
      have := t.inj (a-1) (by omega) (a+1) (by omega) e
      omega
    rcases h.two (t.prev h ha (by omega)) (t.step a (by omega)) (h.flip hx) ne with e|e
    · have := t.inj N le_rfl (a-1) (by omega) e
      omega
    · have := t.inj N le_rfl (a+1) (by omega) e
      omega

def tags (N : ℕ) : Finset ℝ := (Finset.range (N+1)).image Nat.cast
def readTag (P : ℕ → Pt) (r : ℝ) : Pt := P ⌊r⌋₊

theorem tag_mem {a : ℕ} (h : a ≤ N) : (a:ℝ) ∈ tags N :=
  Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (by omega),rfl⟩

theorem untag (h : i ∈ tags N) : ∃ a ≤ N, (a:ℝ) = i := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact ⟨a,Nat.le_of_lt_succ (Finset.mem_range.mp ha),rfl⟩

@[simp] theorem readTag_nat (P : ℕ → Pt) (a : ℕ) : readTag P (a:ℝ) = P a := by
  simp [readTag]

theorem tag_next {a : ℕ} (h : a < N) : Next (tags N) (a:ℝ) (↑(a+1 : ℕ)) := by
  refine ⟨tag_mem h.le,tag_mem h,by exact_mod_cast Nat.ne_of_lt a.lt_succ_self,?_⟩
  intro r hr
  obtain ⟨b,hb,rfl⟩ := untag hr
  simp only [cyc,Nat.cast_lt]
  omega

theorem tag_end (h : 2 ≤ N) : Next (tags N) (N:ℝ) (↑(0 : ℕ)) := by
  refine ⟨tag_mem le_rfl,tag_mem (Nat.zero_le N),by exact_mod_cast (by omega : N ≠ 0),?_⟩
  intro r hr
  obtain ⟨b,hb,rfl⟩ := untag hr
  simp only [cyc,Nat.cast_lt]
  omega

theorem Cycle.order (h : Cycle R) :
    ∃ S v, 2 < Finset.card S ∧ Set.InjOn v (S : Set ℝ) ∧ ∀ ⦃i j⦄, Next S i j → R (v i) (v j) := by
  obtain ⟨N,P,t,hN,h0⟩ := h.ring
  refine ⟨tags N,readTag P,?_,?_,?_⟩
  · exact Finset.two_lt_card.mpr ⟨(↑(0:ℕ) : ℝ),tag_mem (by omega),↑(1:ℕ),tag_mem (by omega),
      ↑(2:ℕ),tag_mem hN,by norm_num,by norm_num,by norm_num⟩
  · intro i hi j hj he
    obtain ⟨a,ha,rfl⟩ := untag hi
    obtain ⟨b,hb,rfl⟩ := untag hj
    rw [readTag_nat,readTag_nat] at he
    rw [t.inj a ha b hb he]
  · intro i j e
    obtain ⟨a,ha,rfl⟩ := untag e.left
    rcases ha.eq_or_lt with he|he
    · subst a
      rw [e.unique (tag_end hN),readTag_nat,readTag_nat]
      exact h0
    · rw [e.unique (tag_next he),readTag_nat,readTag_nat]
      exact t.step a he

set_option maxHeartbeats 800000 in
theorem Cycle.enumerate (h : Cycle R) : ∃ S v, Simple S v ∧ drawing R = wire S v := by
  obtain ⟨S,v,hs,hi,he⟩ := h.order
  have vertex (i : ℝ) (hi : i ∈ S) : v i ∈ vertices R := by
    obtain ⟨_,_,_,e,_⟩ := neighbors hs hi
    exact ⟨_,he e⟩
  have all (i : ℝ) (hh : i ∈ S) (b : Pt) (hb : R (v i) b) :
      ∃ j, Adj S i j ∧ b = v j := by
    obtain ⟨j,k,hp,hn,hjk⟩ := neighbors hs hh
    have n : v j ≠ v k := fun h' => hjk (hi hp.left hn.right h')
    rcases h.two (h.flip (he hp)) (he hn) hb n with e|e
    · exact ⟨j,Or.inr hp,e⟩
    · exact ⟨k,Or.inl hn,e⟩
  have cover : vertices R ⊆ v '' (S : Set ℝ) := by
    apply h.connected
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨v i,Set.mem_image_of_mem _ hi,vertex i hi⟩
    · rintro _ b ⟨i,hi,rfl⟩ hb
      obtain ⟨j,hj,rfl⟩ := all i hi b hb
      exact Set.mem_image_of_mem _ hj.right
  refine ⟨S,v,⟨hs,hi,?_,?_⟩,?_⟩
  · intro i j h' k hk
    exact h.avoids (he h') (vertex k hk)
  · intro i j k l e e' x hx hy
    rcases h.meets (he e) (he e') hx hy with ⟨eq,_⟩|⟨eq,eq'⟩
    · exact hi e.left e'.left eq
    · have a := hi e.left e'.right eq
      have b := hi e.right e'.left eq'
      subst l; subst k
      exact (e.asymm hs e').elim
  · ext x
    constructor
    · rintro ⟨a,b,e,hm⟩
      obtain ⟨i,hmi,rfl⟩ := cover (show a ∈ vertices R from ⟨b,e⟩)
      obtain ⟨j,hj,rfl⟩ := all i hmi b e
      exact hj.sub_wire v hm
    · rintro ⟨i,j,e,hm⟩
      exact ⟨_,_,he e,hm⟩

theorem Cycle.disk (h : Cycle R) (hd : IsClosed D) (hr : closure (interior D) = D)
    (hf : frontier D = drawing R)
    (ho : ∀ K : Set Pt, IsCompact K → ∃ x, x ∉ D ∧ x ∉ K) : Tiles D ∧ Nonempty (D ≃ₜ Ball2) := by
  obtain ⟨S,v,hs,hw⟩ := h.enumerate
  obtain ⟨K,hk,hfront,ht,hh⟩ := polygon_disk hs
  obtain ⟨x,hx,hk'⟩ := ho K hk.compact
  have eq := unique_disk hs hd hr hk (hf.trans hw) hfront hx hk'
  exact eq.symm ▸ (show Tiles K ∧ Nonempty (K ≃ₜ Ball2) from ⟨ht,hh⟩)

end Poly

namespace Data
open _root_.ChamberSurface.Poly
variable {n : ℕ} (d : Data n) {i j k l : Fin n} {x y z : E3} {p q r u w : Pt}

structure Param (i : Fin n) where
  f : Pt →ᵃ[ℝ] E3
  emb : IsEmbedding f
  onto : Set.range f = d.H i

theorem get_param (i : Fin n) : Nonempty (d.Param i) := by
  have hr := d.plane_rank i
  rw [plane,AffineSubspace.direction_mk'] at hr
  let e := LinearEquiv.ofFinrankEq Pt (d.A i).ker (R := ℝ) (dim_plane.trans hr.symm)
  let f : Pt →ₗ[ℝ] E3 := (d.A i).ker.subtype.comp e.toLinearMap
  have he : IsEmbedding f := IsEmbedding.subtypeVal.comp e.toContinuousLinearEquiv.toHomeomorph.isEmbedding
  let g : Pt →ᵃ[ℝ] E3 := ⟨fun p => f p + d.anchor i,f,fun p q => by
    rw [vadd_eq_add,map_add,vadd_eq_add,add_assoc]⟩
  refine ⟨g, (Homeomorph.addRight (d.anchor i)).isEmbedding.comp he,?_⟩
  ext x
  rw [d.mem_H,← d.plane_mem,plane,AffineSubspace.mem_mk',vsub_eq_sub]
  constructor
  · rintro ⟨p,rfl⟩
    change f p + d.anchor i - d.anchor i ∈ _
    rw [add_sub_cancel_right]
    exact (e p).property
  · intro hx
    refine ⟨e.symm ⟨x - d.anchor i,hx⟩,?_⟩
    change (e (e.symm ⟨x - d.anchor i,hx⟩)).val + d.anchor i = x
    rw [e.apply_symm_apply,sub_add_cancel]

namespace Param

variable {d : Data n} (α : d.Param i)
def region := α.f ⁻¹' d.face i

theorem coord (p : Pt) : d.h i (α.f p) = 0 :=
  d.mem_H.mp (α.onto ▸ (show α.f p ∈ Set.range α.f from ⟨p,rfl⟩))

theorem pre (h : d.h i x = 0) : ∃ p, α.f p = x := by
  change x ∈ Set.range α.f
  rwa [α.onto,d.mem_H]

theorem closed : IsClosed α.region := (d.closed_face i).preimage α.emb.continuous

theorem inner (p : Pt) : p ∈ interior α.region ↔ d.full i (α.f p) := by
  rw [mem_interior_iff_mem_nhds,d.full_iff (α.coord p)]
  change (∀ᶠ q in 𝓝 p, α.f q ∈ d.face i) ↔ _
  rw [← eventually_map,α.emb.map_nhds_eq,α.onto,eventually_nhdsWithin_iff]
  rfl

theorem regular : closure (interior α.region) = α.region := by
  apply Set.Subset.antisymm (closure_minimal interior_subset α.closed)
  intro p hp
  rw [mem_closure_iff]
  intro U hu hpu
  obtain ⟨V,hv,rfl⟩ := α.emb.isInducing.isOpen_iff.mp hu
  obtain ⟨x,hx,hi,hf⟩ := d.full_near (show α.f p ∈ d.face i from hp) (hv.mem_nhds hpu)
  obtain ⟨q,rfl⟩ := α.pre hi
  exact ⟨q,hx,(α.inner q).mpr hf⟩

theorem rim (p : Pt) :
    p ∈ frontier α.region ↔ ∃ j, i ≠ j ∧ α.f p ∈ d.face i ∩ d.face j := by
  rw [on_front α.closed,α.inner]
  constructor
  · rintro ⟨hp,hn⟩
    obtain ⟨j,hij,hj⟩ := (d.boundary_iff (show α.f p ∈ d.face i from hp)).mp hn
    exact ⟨j,hij,hp,hj⟩
  · rintro ⟨j,hij,hp⟩
    exact ⟨hp.1,d.full_not_shared hij hp⟩

theorem exterior (K : Set Pt) (hk : IsCompact K) : ∃ p, p ∉ α.region ∧ p ∉ K := by
  obtain ⟨j,hij⟩ := d.other i
  obtain ⟨a,b,hab,ha,hb,_⟩ := d.two_marks hij
  obtain ⟨k,hik,hjk,hka,_⟩ := ha.2.2
  have hkb : d.h k b ≠ 0 := fun h' => hab (d.h_unique hij hik hjk
    (ha.1.trans hb.1.symm) (ha.2.1.trans hb.2.1.symm) (hka.trans h'.symm))
  have hcont : Continuous (fun p : Pt => d.h k (α.f p) / d.h k b) :=
    ((d.cont_h k).comp α.emb.continuous).div_const _
  obtain ⟨M,hM⟩ := hk.bddAbove_image hcont.continuousOn
  obtain ⟨t,ht,hn,_⟩ := d.farMore M hij hab ha hb
  obtain ⟨p,hp⟩ := α.pre (d.h_lin_zero ha.1 hb.1 t)
  refine ⟨p,fun h => hn (hp ▸ (show α.f p ∈ d.face i from h)),fun h => ?_⟩
  have h' : d.h k (α.f p) / d.h k b ≤ M := hM ⟨p,h,rfl⟩
  rw [hp,d.h_lin,hka,sub_zero,zero_add,mul_div_cancel_right₀ _ hkb] at h'
  exact ht.not_ge h'

/- The endpoints for each other plane form a pair. -/

def pole (j : Fin n) (p : Pt) : Prop := i ≠ j ∧ d.mark i j (α.f p)
def link (p q : Pt) : Prop := p ≠ q ∧ ∃ j, α.pole j p ∧ α.pole j q

theorem pair (hij : i ≠ j) :
    ∃ p q, p ≠ q ∧ ∀ u, α.pole j u ↔ u = p ∨ u = q := by
  obtain ⟨a,b,hab,ha,hb,he⟩ := d.two_marks hij
  obtain ⟨p,rfl⟩ := α.pre ha.1
  obtain ⟨q,rfl⟩ := α.pre hb.1
  refine ⟨p,q,fun h => hab (congrArg α.f h),fun u => ?_⟩
  constructor
  · rintro ⟨_,hu⟩
    exact (he _ hu).imp (fun e => α.emb.injective e) (fun e => α.emb.injective e)
  · rintro (rfl|rfl)
    · exact ⟨hij,ha⟩
    · exact ⟨hij,hb⟩

theorem pole_pair (h : α.pole j p) : ∃ q, p ≠ q ∧ α.pole j q := by
  obtain ⟨a,b,hab,he⟩ := α.pair h.1
  rcases (he _).mp h with rfl|rfl
  · exact ⟨b,hab,(he b).mpr (Or.inr rfl)⟩
  · exact ⟨a,hab.symm,(he a).mpr (Or.inl rfl)⟩

theorem pole_two (hp : α.pole j p) (hq : α.pole j q) (hne : p ≠ q) (hr : α.pole j r) :
    r = p ∨ r = q := by
  obtain ⟨a,b,_,he⟩ := α.pair hp.1
  have e := (he _).mp hp
  have e' := (he _).mp hq
  have e'' := (he _).mp hr
  grind

theorem pole_neighbors (hp : α.pole j p) :
    ∃ k, j ≠ k ∧ α.pole k p ∧ ∀ l, α.pole l p → l = j ∨ l = k := by
  obtain ⟨hij,hi,hj,k,hik,hjk,hk,ht⟩ := hp
  refine ⟨k,hjk,⟨hik,hi,hk,j,hij,hjk.symm,hj,by rw [Finset.pair_comm]; exact ht⟩,?_⟩
  intro l hl
  by_cases elj : l = j
  · exact Or.inl elj
  right
  by_contra elk
  exact d.no_four hi hj hk hij hik hjk hl.1.symm elj elk hl.2.2.1

theorem common_pole (hjk : j ≠ k) (hp : α.pole j p) (hp' : α.pole k p)
    (hq : α.pole j q) (hq' : α.pole k q) : p = q := by
  apply α.emb.injective
  exact d.h_unique hp.1 hp'.1 hjk (hp.2.1.trans hq.2.1.symm)
    (hp.2.2.1.trans hq.2.2.1.symm) (hp'.2.2.1.trans hq'.2.2.1.symm)

theorem live_iff : p ∈ vertices α.link ↔ ∃ j, α.pole j p := by
  constructor
  · rintro ⟨_,_,j,hj,_⟩
    exact ⟨_,hj⟩
  · rintro ⟨j,hj⟩
    obtain ⟨q,hn,hq⟩ := α.pole_pair hj
    exact ⟨q,hn,j,hj,hq⟩

theorem finite : (vertices α.link).Finite := by
  have he : vertices α.link = ⋃ j, {p | α.pole j p} := by
    ext p
    rw [Set.mem_iUnion,α.live_iff]
    rfl
  rw [he]
  apply Set.finite_iUnion
  intro j
  by_cases e : i = j
  · subst j
    exact Set.finite_empty.subset fun p hp => (hp.1 rfl).elim
  obtain ⟨p,q,_,h⟩ := α.pair e
  exact (Set.finite_singleton q).insert p |>.subset fun r hr => (h r).mp hr

theorem flip_link (h : α.link p q) : α.link q p := by
  obtain ⟨hn,j,hp,hq⟩ := h
  exact ⟨hn.symm,j,hq,hp⟩

theorem other_link (h : α.link p q) : ∃ r, α.link p r ∧ q ≠ r := by
  obtain ⟨hn,j,hp,hq⟩ := h
  obtain ⟨k,hjk,hk,_⟩ := α.pole_neighbors hp
  obtain ⟨r,hr,hr'⟩ := α.pole_pair hk
  exact ⟨r,⟨hr,k,hk,hr'⟩,by rintro rfl; exact hn (α.common_pole hjk hp hk hq hr')⟩

theorem two_link (h : α.link p q) (h' : α.link p r) (h'' : α.link p u)
    (hne : q ≠ r) : u = q ∨ u = r := by
  obtain ⟨hn,j,hp,hq⟩ := h
  obtain ⟨hn',k,hp',hr⟩ := h'
  obtain ⟨hn'',l,hp'',hu⟩ := h''
  have hjk : j ≠ k := by
    rintro rfl
    exact hne ((α.pole_two hp hq hn hr).resolve_left hn'.symm).symm
  obtain ⟨a,_,_,he⟩ := α.pole_neighbors hp
  have ha : k = a := (he k hp').resolve_left hjk.symm
  subst a
  rcases he l hp'' with rfl|rfl
  · exact Or.inl ((α.pole_two hp hq hn hu).resolve_left hn''.symm)
  · exact Or.inr ((α.pole_two hp' hr hn' hu).resolve_left hn''.symm)

theorem segment_map (p q : Pt) :
    α.f '' seg p q = segment ℝ (α.f p) (α.f q) := by
  unfold seg
  rw [← convexHull_pair,α.f.image_convexHull,Set.image_insert_eq,Set.image_singleton,convexHull_pair]

theorem edge_map (hn : p ≠ q) (hp : α.pole j p) (hq : α.pole j q) :
    d.face i ∩ d.face j = α.f '' seg p q := by
  rw [α.segment_map]
  apply d.edge_eq hp.1 (α.emb.injective.ne hn) hp.2 hq.2
  intro x hx
  obtain ⟨r,rfl⟩ := α.pre hx.1
  exact (α.pole_two hp hq hn (show α.pole j r from ⟨hp.1,hx⟩)).imp
    (congrArg α.f) (congrArg α.f)

theorem region_front : frontier α.region = drawing α.link := by
  ext p
  rw [α.rim]
  constructor
  · rintro ⟨j,hij,hp⟩
    obtain ⟨a,b,hab,e⟩ := α.pair hij
    have ha := (e a).mpr (Or.inl rfl)
    have hb := (e b).mpr (Or.inr rfl)
    rw [α.edge_map hab ha hb] at hp
    obtain ⟨x,hx,he⟩ := hp
    exact ⟨a,b,⟨hab,j,ha,hb⟩,α.emb.injective he ▸ hx⟩
  · rintro ⟨a,b,⟨hn,j,ha,hb⟩,hp⟩
    exact ⟨j,ha.1,by rw [α.edge_map hn ha hb]; exact ⟨_,hp,rfl⟩⟩

theorem own_edge (hn : p ≠ q) (hp : α.pole j p) (hq : α.pole j q)
    (hx : r ∈ op p q) (hik : i ≠ k) (hk : α.f r ∈ d.face k) : j = k := by
  have hpair : α.f r ∈ d.face i ∩ d.face j := by
    rw [α.edge_map hn hp hq]
    exact ⟨_,openSegment_subset_segment _ _ _ hx,rfl⟩
  by_contra hjk
  have ht := d.third_mark hp.1 hik hjk hpair.1 hpair.2 hk
  have hv : α.pole j r :=
    ⟨hp.1,hpair.1.1,hpair.2.1,k,hik,hjk,hk.1,ht⟩
  exact (α.pole_two hp hq hn hv).elim (op_ne hn hx).1 (op_ne hn hx).2

theorem no_interior (he : α.link p q) (hv : r ∈ vertices α.link) : r ∉ op p q := by
  obtain ⟨hn,j,hp,hq⟩ := he
  obtain ⟨k,hk⟩ := α.live_iff.mp hv
  obtain ⟨l,hkl,hl,_⟩ := α.pole_neighbors hk
  intro hx
  have a := α.own_edge hn hp hq hx hk.1 (d.mark_shared hk.1 hk.2).2
  have b := α.own_edge hn hp hq hx hl.1 (d.mark_shared hl.1 hl.2).2
  exact hkl (a.symm.trans b)

theorem meet_link {a : Pt} (he : α.link p q) (he' : α.link r u)
    (hx : a ∈ op p q) (hy : a ∈ op r u) : p = r ∧ q = u ∨ p = u ∧ q = r := by
  obtain ⟨hn,j,hp,hq⟩ := he
  obtain ⟨hn',k,hr,hu⟩ := he'
  have hk : α.f a ∈ d.face i ∩ d.face k := by
    rw [α.edge_map hn' hr hu]
    exact ⟨_,openSegment_subset_segment _ _ _ hy,rfl⟩
  have e := α.own_edge hn hp hq hx hr.1 hk.2
  subst k
  have h1 := α.pole_two hp hq hn hr
  have h2 := α.pole_two hp hq hn hu
  grind

theorem share_pole (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k) (ht : {i,j,k} ∈ d.T) :
    ∃ p, α.pole j p ∧ α.pole k p := by
  obtain ⟨a,⟨hi,hj,hk⟩,_⟩ := d.triple i j k hij hik hjk
  obtain ⟨p,rfl⟩ := α.pre hi
  exact ⟨p,⟨hij,hi,hj,k,hik,hjk,hk,ht⟩,⟨hik,hi,hk,j,hij,hjk.symm,hj,
    by rw [Finset.pair_comm]; exact ht⟩⟩

theorem connected (U : Set Pt) (hu : (U ∩ vertices α.link).Nonempty)
    (hs : ∀ a b, a ∈ U → α.link a b → b ∈ U) : vertices α.link ⊆ U := by
  have same_edge {j : Fin n} {p : Pt} (h : α.pole j p) (hp : p ∈ U) :
      ∀ q, α.pole j q → q ∈ U := by
    intro q hq
    by_cases hn : p = q
    · exact hn ▸ hp
    exact hs _ _ hp ⟨hn,j,h,hq⟩
  obtain ⟨a,ha,hv⟩ := hu
  obtain ⟨j,hj⟩ := α.live_iff.mp hv
  intro b hb
  obtain ⟨k,hk⟩ := α.live_iff.mp hb
  suffices aux : ∀ l, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ {i,u,v} ∈ d.T) j l →
      ∀ p, α.pole l p → p ∈ U from aux _ (d.chain i j k hj.1 hk.1) b hk
  intro l he
  induction he with
  | refl => exact same_edge hj ha
  | tail _ e ih =>
    obtain ⟨a,ha,ha'⟩ := α.share_pole e.1 e.2.1 e.2.2.1 e.2.2.2
    exact same_edge ha' (ih _ ha)

theorem cycle : Cycle α.link := by
  refine ⟨α.finite,?_,fun _ _ => α.flip_link,fun _ _ e => e.1,fun _ _ => α.other_link,
    fun _ _ _ _ => α.two_link,α.connected,fun _ _ _ => α.no_interior,fun _ _ _ _ _ => α.meet_link⟩
  obtain ⟨j,hij⟩ := d.other i
  obtain ⟨p,_,_,he⟩ := α.pair hij
  exact ⟨p,α.live_iff.mpr ⟨j,(he p).mpr (Or.inl rfl)⟩⟩

theorem bij : Set.BijOn α.f α.region (d.face i) := by
  refine ⟨fun _ hx => hx,α.emb.injective.injOn,?_⟩
  intro x hx
  obtain ⟨p,rfl⟩ := α.pre hx.1
  exact ⟨p,hx,rfl⟩

theorem triangles (ht : Tiles α.region) :
    ∃ T : Finset (Fin 3 → E3), d.face i = ⋃ t ∈ T, convexHull ℝ (Set.range t) := by
  obtain ⟨T,ht⟩ := ht
  refine ⟨T.image (fun t => α.f ∘ t),?_⟩
  rw [← α.bij.image_eq,ht]
  simp only [Set.image_iUnion,α.f.image_convexHull,Set.range_comp,Finset.set_biUnion_finset_image]

include α in
theorem disk : IsPolygonalDisk (d.face i) := by
  obtain ⟨ht,⟨e⟩⟩ := α.cycle.disk α.closed α.regular α.region_front α.exterior
  have hk : IsCompact α.region := by
    obtain ⟨T,ht⟩ := ht
    rw [ht]
    exact T.finite_toSet.isCompact_biUnion fun t _ => (Set.finite_range t).isCompact_convexHull ℝ
  obtain ⟨g⟩ := compact_homeo hk α.emb.continuous.continuousOn α.bij
  exact ⟨d.coplanar i,α.triangles ht,⟨g.symm.trans e⟩⟩

end Param

include d in
theorem build : ∃ D : Fin n → Set E3, IsMutuallyAdjacentPolyhedron D := by
  refine ⟨d.face,?_,fun _ _ hij => d.not_coplanar hij,fun _ _ hij => d.shares hij,d.surface_ok⟩
  intro i
  obtain ⟨α⟩ := d.get_param i
  exact α.disk

end Data
end ChamberSurface
end

theorem OMA.solution : OMA.R_wp_more_than_seven_faces_R2.H2 := by
  unfold OMA.R_wp_more_than_seven_faces_R2.H2
  intro n hn A b T P
  dsimp only
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9
  let d : ChamberSurface.Data n := ⟨hn,A,b,T,P,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  exact d.build
