import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1

-- Reduction truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4.R1.H3.R1 of step truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4.R1.H3
-- Credit: @0thomas
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Conjecture 2)
-- Source: https://arxiv.org/abs/1209.6043 (Hales, on packings with kissing number twelve)

/-!
Split infinite rigidity from finite boundary comparison. The first
hypothesis is the finite-pattern consequence of the classification
of regular packings into hexagonal layers. This external result is
a hypothesis, not a quoted theorem in the proof.

For each fixed size of observation window, sufficiently deep interiors
have contact graphs admitting an exact realization on sheets within
a prescribed coordinate error. The required depth is independent of
population. Enumerate the sites in nested cubes, take a diagonal limit
and use the uniform gap at full sites to preserve both contacts and
coincidences. A finite list in a slightly larger cube captures all
twelve neighbors through the limit.

Independently, the strict fragment inequality is equivalent to an
allocation of distinguishable copies of bonds, by Hall's theorem.
The finite problem therefore only needs this one certificate and
the local sheet condition. There is no global choice of direction.
-/

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1
open Finset Filter Topology Classical OMA.S_truncated_octahedron_clusters_most_contacts

/-- Finitary consequence of the classification of packings with
twelve contacts per site. The common stacking direction is only
requested on one finite subcollection at a time. -/
def H1 : Prop :=
  ∀ S : Set (Fin 3 → ℝ), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ sqDist x y) →
    (∀ x ∈ S, ∃ N : Finset (Fin 3 → ℝ), N.card = 12 ∧ ∀ z, z ∈ N ↔ z ∈ S ∧ sqDist x z = 1) →
    ∀ B : Finset (Fin 3 → ℝ), ↑B ⊆ S →
    ∃ u : (Fin 3 → ℝ), sqDist u 0 = 1 ∧ ∀ x ∈ B, ∀ y ∈ B,
      (∃ m : ℤ, ∑ d, u d * (x d-y d) = m * Real.sqrt (2/3)) ∧
      (∃ b : ℕ, 3 * sqDist x y = b) ∧ (1 < sqDist x y → 2 ≤ sqDist x y)

/-- Boundary comparison for near-crystalline finite clusters.
The function K is arbitrary but fixed before the large scale r.
Every occupied cube free of defects up to K l admits an exact copy
of its smaller contact graph on parallel sheets, arbitrarily close
to its original coordinates at large l. The map and its axis are local.
A single matching of contacts replaces the tests on all fragments. -/
def H2 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2+(p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1:ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    S P ∧ S Q ∧ (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q)
  let J := fun P Q => E P P 1 / 2 + E P Q (1/3)
  let test := fun (m q : ℕ) (u : ℝ) =>
    ∃ P Q : Finset (ℝ × ℝ), P.card = m ∧ Q.card = q ∧ V P Q ∧ u ≤ J P Q
  let box := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) (k : ℕ) =>
    univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let deg := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) =>
    (univ.filter fun j => sqDist (x i) (x j) = 1).card
  ∀ K : ℕ → ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ n ≤ nk (r+1), 43*r^3 < 54*n →
    ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    (∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y ≤ contacts x) →
    (∃ f : Fin n × Fin ((6*r-3)*n+1) → (Fin n × Fin n) × Fin (r*n),
      Function.Injective f ∧ ∀ i, (f i).1.1 < (f i).1.2 ∧ sqDist (x (f i).1.1) (x (f i).1.2) = 1 ∧
        (i.1 = (f i).1.1 ∨ i.1 = (f i).1.2)) →
    (∀ l i, (∀ j ∈ box x i (K l), deg x j = 12) →
      ∃ (u : (Fin 3 → ℝ)) (y : Fin n → (Fin 3 → ℝ)), sqDist u 0 = 1 ∧
        (∀ j ∈ box x i l, ∀ d, |x j d-x i d-y j d| < 1 / ((l:ℝ)+1)) ∧
        ∀ j ∈ box x i l, ∀ k ∈ box x i l,
          (j ≠ k → 1 ≤ sqDist (y j) (y k)) ∧
          (sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1) ∧
          (∃ m : ℤ, ∑ d, u d * (y j d-y k d) = m * Real.sqrt (2/3)) ∧
          (∃ b : ℕ, 3 * sqDist (y j) (y k) = b) ∧
          (1 < sqDist (y j) (y k) → 2 ≤ sqDist (y j) (y k))) →
    ∃ (h : ℕ) (m : ℕ → ℕ) (u v : ℕ → ℝ), m 0 = 0 ∧ m (h+1) = 0 ∧
      (∀ i < h, 0 < m (i+1)) ∧ (∑ i ∈ range h, m (i+1)) = n ∧
      (∀ i < h, test (m (i+1)) (m (i+2)) (u i) ∧ test (m (i+1)) (m i) (v i)) ∧
      2*(contacts x:ℝ) ≤ ∑ i ∈ range h, (u i+v i)

/-- Enumerate each integral cube about i. Pad the enumeration with i. -/
lemma numbering {n : ℕ} (x : Fin n → (Fin 3 → ℝ)) (hp : Packing x) (i : Fin n) :
    ∃ g : (ℕ × ℕ) → Fin n,
      (∀ a d, |x (g a) d-x i d| ≤ (a.1:ℝ)) ∧
      ∀ (l : ℕ) (j : Fin n), (∀ d, |x j d-x i d| ≤ (l:ℝ)) →
        ∃ m < (4*l+1)^3, g (l,m) = j := by
  let S := fun k : ℕ => univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let g : (ℕ × ℕ) → Fin n := fun a =>
    if h : a.2 < (S a.1).card then (S a.1).orderEmbOfFin rfl ⟨a.2,h⟩ else i
  refine ⟨g,?_,?_⟩
  · intro a d
    unfold g
    split
    · exact (mem_filter.mp ((S a.1).orderEmbOfFin_mem rfl _)).2 d
    · simp
  · intro l j hj
    have hu : j ∈ Set.range ((S l).orderEmbOfFin rfl) := by simpa [S] using hj
    obtain ⟨m,hm⟩ := hu
    have hc : (S l).card ≤ (4*l+1)^3 := OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.cube_upper x hp i l
    exact ⟨m.val,m.isLt.trans_le hc,by simpa only [g,dif_pos m.isLt] using hm⟩

lemma relative {n : ℕ} (x : Fin n → (Fin 3 → ℝ)) (i j k : Fin n) :
    sqDist (x j-x i) (x k-x i) = sqDist (x j) (x k) := by
  simp [sqDist]

lemma distinguish {n : ℕ} (x : Fin n → (Fin 3 → ℝ)) (hp : Packing x) (i : Fin n) :
    Function.Injective (fun j => x j-x i) := by
  intro j k h
  by_contra hn
  have hh := hp j k hn
  rw [sub_left_inj.mp h] at hh
  norm_num [sqDist] at hh

/-- All neighbors of an entry from cube l occur in the enumeration of cube l+1. -/
lemma full_list {n : ℕ} (x : Fin n → (Fin 3 → ℝ)) (hp : Packing x) (i : Fin n)
    (g : (ℕ × ℕ) → Fin n) (hb : ∀ a d, |x (g a) d-x i d| ≤ (a.1:ℝ))
    (hg : ∀ (l : ℕ) (j : Fin n), (∀ d, |x j d-x i d| ≤ (l:ℝ)) →
      ∃ m < (4*l+1)^3, g (l,m) = j)
    (a : (ℕ × ℕ)) (hd : (univ.filter fun j => sqDist (x (g a)) (x j) = 1).card = 12) :
    let A : ((ℕ × ℕ) → (Fin 3 → ℝ)) := fun u => x (g u)-x i
    let B : Finset (ℕ × ℕ) := {a.1+1} ×ˢ range ((4*(a.1+1)+1)^3)
    ((B.filter fun p => sqDist (A a) (A p) = 1).image A).card = 12 ∧
    ∀ q, sqDist (A a) (A q) = 1 → ∃ p ∈ B, A q = A p := by
  intro A B
  let S := univ.filter fun j => sqDist (x (g a)) (x j) = 1
  have hv (j : Fin n) (hj : j ∈ S) : ∃ p ∈ B, g p = j := by
    have ht (d : Fin 3) : |x j d-x i d| ≤ ((a.1+1:ℕ):ℝ) := by
      have hh := OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.edge_step (mem_filter.mp hj).2 d
      have he := (abs_sub_le (x j d) (x (g a) d) (x i d)).trans (add_le_add hh (hb a d))
      push_cast
      linarith
    obtain ⟨m,hm,hm'⟩ := hg _ _ ht
    exact ⟨(a.1+1,m),mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr hm⟩,hm'⟩
  have hq (p : (ℕ × ℕ)) : sqDist (A a) (A p) = 1 ↔ g p ∈ S := by
    simp [A,relative,S]
  constructor
  · have he : (B.filter fun p => sqDist (A a) (A p) = 1).image A = S.image (fun j => x j-x i) := by
      ext z
      constructor
      · intro hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨g p,(hq p).mp (mem_filter.mp hp).2,rfl⟩
      · intro hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        obtain ⟨p,hp,rfl⟩ := hv j hj
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(hq p).mpr hj⟩,rfl⟩
    rw [he,card_image_of_injective _ (distinguish x hp i)]
    exact hd
  · intro q hq'
    obtain ⟨p,hm,he⟩ := hv _ ((hq q).mp hq')
    exact ⟨p,hm,by simp [A,he]⟩

lemma identical {x y : (Fin 3 → ℝ)} : sqDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext d
    have hh : (x d-y d)^2 ≤ sqDist x y :=
      single_le_sum (f:=fun a => (x a-y a)^2) (fun _ _ => sq_nonneg _) (mem_univ d)
    nlinarith
  · rintro rfl
    simp [sqDist]

lemma regular : IsClosed {d : ℝ | d = 0 ∨ d = 1 ∨ 5001/5000 ≤ d} := by
  change IsClosed (({0} : Set ℝ) ∪ (({1} : Set ℝ) ∪ Set.Ici (5001/5000)))
  exact isClosed_singleton.union (isClosed_singleton.union isClosed_Ici)

lemma gap_stable {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a))
    (hf : ∀ᶠ n in atTop, f n = 0 ∨ f n = 1 ∨ 5001/5000 ≤ f n) :
    ∀ᶠ n in atTop, (f n = 0 ↔ a = 0) ∧ (f n = 1 ↔ a = 1) := by
  have ha : a = 0 ∨ a = 1 ∨ 5001/5000 ≤ a := regular.mem_of_tendsto h hf
  rcases ha with ha|ha|ha
  · subst a
    filter_upwards [hf,h.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with n hn h'
    rcases hn with h0|h1|h2
    · simp [h0]
    · linarith
    · linarith
  · subst a
    filter_upwards [hf,h.eventually_const_lt (by norm_num : (0:ℝ) < 1),
      h.eventually_lt_const (by norm_num : (1:ℝ) < 5001/5000)] with n hn hl hu
    rcases hn with h0|h1|h2
    · linarith
    · simp [h1]
    · linarith
  · filter_upwards [h.eventually_const_lt (by linarith : 1 < a)] with n hn
    simp [show f n ≠ 0 by linarith,show f n ≠ 1 by linarith,show a ≠ 0 by linarith,
      show a ≠ 1 by linarith]


lemma compact_boxes (F : ℕ → ((ℕ × ℕ) → (Fin 3 → ℝ))) (hf : ∀ k (p : (ℕ × ℕ)) d, |F k p d| ≤ p.1) :
    ∃ (Y : ((ℕ × ℕ) → (Fin 3 → ℝ))) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 Y) := by
  let W : ((ℕ × ℕ) → (Fin 3 → ℝ)) := fun p _ => p.1
  have hh (k) : F k ∈ Set.Icc (-W) W :=
    ⟨fun p d => (abs_le.mp (hf k p d)).1,fun p d => (abs_le.mp (hf k p d)).2⟩
  obtain ⟨Y,_,φ,hφ,ht⟩ := (isCompact_Icc (a:=-W) (b:=W)).tendsto_subseq hh
  exact ⟨Y,φ,hφ,ht⟩

lemma discrete {F : ℕ → ((ℕ × ℕ) → (Fin 3 → ℝ))} {Y : ((ℕ × ℕ) → (Fin 3 → ℝ))} (ht : Tendsto F atTop (𝓝 Y))
    (p q : (ℕ × ℕ)) (hf : ∀ᶠ n in atTop,
      sqDist (F n p) (F n q) = 0 ∨ sqDist (F n p) (F n q) = 1 ∨
      5001/5000 ≤ sqDist (F n p) (F n q)) :
    ∀ᶠ n in atTop, (F n p = F n q ↔ Y p = Y q) ∧
      (sqDist (F n p) (F n q) = 1 ↔ sqDist (Y p) (Y q) = 1) := by
  simp only [← identical]
  refine gap_stable (f:=fun n => sqDist (F n p) (F n q)) ?_ hf
  unfold sqDist
  apply tendsto_finsetSum
  intro d _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht p) d).sub
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht q) d)).pow 2

lemma image_match (B : Finset (ℕ × ℕ)) (X Y : ((ℕ × ℕ) → (Fin 3 → ℝ)))
    (h : ∀ i ∈ B, ∀ j ∈ B, X i = X j ↔ Y i = Y j) :
    (B.image X).card = (B.image Y).card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    have he := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hm : X a ∈ B.image X ↔ Y a ∈ B.image Y := by
      simp only [mem_image]
      exact exists_congr fun j => and_congr_right fun hj =>
        h j (mem_insert_of_mem hj) a (mem_insert_self _ _)
    rw [image_insert,image_insert]
    by_cases hz : X a ∈ B.image X
    · rw [insert_eq_of_mem hz,insert_eq_of_mem (hm.mp hz),he]
    rw [card_insert_of_notMem hz,card_insert_of_notMem (mt hm.mpr hz),he]

/-- Twelve distinct images in a finite row cover every unit neighbor
in the limit, including images of entries in other rows. -/
lemma limiting_neighbors {F : ℕ → ((ℕ × ℕ) → (Fin 3 → ℝ))} {Y : ((ℕ × ℕ) → (Fin 3 → ℝ))}
    (h : ∀ i j, ∀ᶠ n in atTop, (F n i = F n j ↔ Y i = Y j) ∧
      (sqDist (F n i) (F n j) = 1 ↔ sqDist (Y i) (Y j) = 1))
    (a : (ℕ × ℕ)) (B : Finset (ℕ × ℕ))
    (hc : ∀ᶠ n in atTop, ((B.filter fun p => sqDist (F n a) (F n p) = 1).image (F n)).card = 12 ∧
      ∀ q, sqDist (F n a) (F n q) = 1 → ∃ p ∈ B, F n q = F n p) :
    ∃ S : Finset (Fin 3 → ℝ), S.card = 12 ∧ ∀ z, z ∈ S ↔ z ∈ Set.range Y ∧ sqDist (Y a) z = 1 := by
  let T := B.filter fun p => sqDist (Y a) (Y p) = 1
  refine ⟨T.image Y,?_,?_⟩
  · have hh : ∀ᶠ n in atTop, ∀ i ∈ T, ∀ j ∈ T, F n i = F n j ↔ Y i = Y j := by
      apply T.finite_toSet.eventually_all.mpr
      intro i _
      apply T.finite_toSet.eventually_all.mpr
      exact fun j _ => (h i j).mono (fun _ hw => hw.1)
    have he : ∀ᶠ n in atTop, ∀ i ∈ B, sqDist (F n a) (F n i) = 1 ↔ sqDist (Y a) (Y i) = 1 :=
      B.finite_toSet.eventually_all.mpr (fun i _ => (h a i).mono fun _ hw => hw.2)
    obtain ⟨n,⟨hn,hs⟩,ht⟩ := ((hc.and hh).and he).exists
    have hu : B.filter (fun p => sqDist (F n a) (F n p) = 1) = T := filter_congr ht
    rw [← image_match T _ _ hs,← hu]
    exact hn.1
  · intro z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact ⟨⟨p,rfl⟩,(mem_filter.mp hp).2⟩
    · rintro ⟨⟨q,rfl⟩,hq⟩
      have hh : ∀ᶠ n in atTop, ∀ p ∈ B, F n q = F n p ↔ Y q = Y p :=
        B.finite_toSet.eventually_all.mpr (fun p _ => (h q p).mono fun _ hw => hw.1)
      obtain ⟨n,⟨hn,he⟩,ht⟩ := ((hc.and hh).and (h a q)).exists
      obtain ⟨p,hp,hm⟩ := hn.2 q (ht.2.mpr hq)
      have hy := (he p hp).mp hm
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by rwa [← hy]⟩,hy.symm⟩

lemma limiting_separation {F : ℕ → ((ℕ × ℕ) → (Fin 3 → ℝ))} {Y : ((ℕ × ℕ) → (Fin 3 → ℝ))} (ht : Tendsto F atTop (𝓝 Y))
    (h : ∀ i j, ∀ᶠ n in atTop,
      sqDist (F n i) (F n j) = 0 ∨ sqDist (F n i) (F n j) = 1 ∨
      5001/5000 ≤ sqDist (F n i) (F n j)) :
    ∀ x ∈ Set.range Y, ∀ y ∈ Set.range Y, x ≠ y → 1 ≤ sqDist x y := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ hn
  have hh : Tendsto (fun n => sqDist (F n p) (F n q)) atTop (𝓝 (sqDist (Y p) (Y q))) := by
    unfold sqDist
    apply tendsto_finsetSum
    intro d _
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht p) d).sub
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht q) d)).pow 2
  rcases regular.mem_of_tendsto hh (h p q) with ha|ha|ha
  · exact False.elim (hn (identical.mp ha))
  · exact ha.ge
  · linarith only [ha]

lemma transport (h : H1) (Y : ((ℕ × ℕ) → (Fin 3 → ℝ)))
    (hs : ∀ u ∈ Set.range Y, ∀ v ∈ Set.range Y, u ≠ v → 1 ≤ sqDist u v)
    (hn : ∀ u ∈ Set.range Y, ∃ N : Finset (Fin 3 → ℝ), N.card = 12 ∧
      ∀ v, v ∈ N ↔ v ∈ Set.range Y ∧ sqDist u v = 1)
    (l : ℕ) {n : ℕ} (x : Fin n → (Fin 3 → ℝ)) (hp : Packing x) (i : Fin n) (S : Finset (Fin n))
    (g : (ℕ × ℕ) → Fin n) (B : Finset (ℕ × ℕ))
    (hg : ∀ j ∈ S, ∃ a ∈ B, g a = j)
    (F : ((ℕ × ℕ) → (Fin 3 → ℝ))) (hf : ∀ a, F a = x (g a)-x i)
    (hb : ∀ a ∈ B, (∀ d, |F a d-Y a d| < 1 / ((l:ℝ)+1)) ∧ ∀ b ∈ B,
      (F a = F b ↔ Y a = Y b) ∧ (sqDist (F a) (F b) = 1 ↔ sqDist (Y a) (Y b) = 1)) :
      ∃ (u : (Fin 3 → ℝ)) (y : Fin n → (Fin 3 → ℝ)), sqDist u 0 = 1 ∧
        (∀ j ∈ S, ∀ d, |x j d-x i d-y j d| < 1 / ((l:ℝ)+1)) ∧
        ∀ j ∈ S, ∀ k ∈ S,
          (j ≠ k → 1 ≤ sqDist (y j) (y k)) ∧
          (sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1) ∧
          (∃ m : ℤ, ∑ d, u d * (y j d-y k d) = m * Real.sqrt (2/3)) ∧
          (∃ b : ℕ, 3 * sqDist (y j) (y k) = b) ∧
          (1 < sqDist (y j) (y k) → 2 ≤ sqDist (y j) (y k)) := by
  obtain ⟨u,hu,hh⟩ := h (Set.range Y) hs hn (B.image Y) (by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact ⟨a,rfl⟩)
  have he (j) : ∃ a : (ℕ × ℕ), j ∈ S → a ∈ B ∧ g a = j := by
    by_cases hj : j ∈ S
    · obtain ⟨a,ha⟩ := hg j hj
      exact ⟨a,fun _ => ha⟩
    exact ⟨(0,0),fun h => False.elim (hj h)⟩
  choose t ht using he
  have hc (j) (hj : j ∈ S) : F (t j) = x j-x i := by rw [hf,(ht j hj).2]
  refine ⟨u,fun j => Y (t j),hu,?_,?_⟩
  · intro j hj d
    have hu := (hb _ (ht j hj).1).1 d
    rw [hc _ hj] at hu
    exact hu
  · intro j hj k hk
    have hj' := (ht j hj).1
    have hk' := (ht k hk).1
    obtain ⟨ha,hc'⟩ := (hb _ hj').2 _ hk'
    rw [hc _ hj,hc _ hk] at ha hc'
    rw [relative] at hc'
    refine ⟨?_,hc',hh _ (mem_image_of_mem _ hj') _ (mem_image_of_mem _ hk')⟩
    intro hne
    exact hs _ ⟨t j,rfl⟩ _ ⟨t k,rfl⟩ fun h => hne (distinguish x hp i (ha.mpr h))

lemma simultaneous {F : ℕ → ((ℕ × ℕ) → (Fin 3 → ℝ))} {Y : ((ℕ × ℕ) → (Fin 3 → ℝ))} (ht : Tendsto F atTop (𝓝 Y))
    (hm : ∀ i j, ∀ᶠ n in atTop, (F n i = F n j ↔ Y i = Y j) ∧
      (sqDist (F n i) (F n j) = 1 ↔ sqDist (Y i) (Y j) = 1))
    (l : ℕ) (B : Finset (ℕ × ℕ)) :
    ∀ᶠ n in atTop, ∀ a ∈ B, (∀ d, |F n a d-Y a d| < 1 / ((l:ℝ)+1)) ∧ ∀ b ∈ B,
      (F n a = F n b ↔ Y a = Y b) ∧ (sqDist (F n a) (F n b) = 1 ↔ sqDist (Y a) (Y b) = 1) := by
  apply B.finite_toSet.eventually_all.mpr
  intro a _
  apply Eventually.and
  · apply eventually_all.mpr
    intro d
    have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht a) d
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp he (1 / ((l:ℝ)+1)) (by positivity))
  · exact B.finite_toSet.eventually_all.mpr (fun b _ => hm a b)

/- A modulus uniform in the population, the packing and the chosen site.
The tolerance tends to zero, while the list of exact contacts is fixed. -/
set_option maxHeartbeats 800000 in
lemma deep (h : H1) (l : ℕ) :
  let box := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) (k : ℕ) =>
    univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let deg := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) =>
    (univ.filter fun j => sqDist (x i) (x j) = 1).card
  ∃ k : ℕ, ∀ n : ℕ, ∀ x : Fin n → (Fin 3 → ℝ), Packing x →
    (∀ i, deg x i = 12 → ∀ j, 1 < sqDist (x i) (x j) → 5001/5000 < sqDist (x i) (x j)) →
    ∀ i, (∀ j ∈ box x i k, deg x j = 12) →
      ∃ (u : (Fin 3 → ℝ)) (y : Fin n → (Fin 3 → ℝ)), sqDist u 0 = 1 ∧
        (∀ j ∈ box x i l, ∀ d, |x j d-x i d-y j d| < 1 / ((l:ℝ)+1)) ∧
        ∀ j ∈ box x i l, ∀ k ∈ box x i l,
          (j ≠ k → 1 ≤ sqDist (y j) (y k)) ∧
          (sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1) ∧
          (∃ m : ℤ, ∑ d, u d * (y j d-y k d) = m * Real.sqrt (2/3)) ∧
          (∃ b : ℕ, 3 * sqDist (y j) (y k) = b) ∧
          (1 < sqDist (y j) (y k) → 2 ≤ sqDist (y j) (y k)) := by
  intro box deg
  let P := fun {n : ℕ} (x : Fin n → (Fin 3 → ℝ)) (i : Fin n) =>
      ∃ (u : (Fin 3 → ℝ)) (y : Fin n → (Fin 3 → ℝ)), sqDist u 0 = 1 ∧
        (∀ j ∈ box x i l, ∀ d, |x j d-x i d-y j d| < 1 / ((l:ℝ)+1)) ∧
        ∀ j ∈ box x i l, ∀ k ∈ box x i l,
          (j ≠ k → 1 ≤ sqDist (y j) (y k)) ∧
          (sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1) ∧
          (∃ m : ℤ, ∑ d, u d * (y j d-y k d) = m * Real.sqrt (2/3)) ∧
          (∃ b : ℕ, 3 * sqDist (y j) (y k) = b) ∧
          (1 < sqDist (y j) (y k) → 2 ≤ sqDist (y j) (y k))
  by_contra hno
  have counter (k : ℕ) : ∃ (n : ℕ) (x : Fin n → (Fin 3 → ℝ)) (i : Fin n), Packing x ∧
      (∀ a, deg x a = 12 → ∀ j, 1 < sqDist (x a) (x j) → 5001/5000 < sqDist (x a) (x j)) ∧
      (∀ j ∈ box x i k, deg x j = 12) ∧ ¬ P x i := by
    by_contra hh
    apply hno
    refine ⟨k,?_⟩
    intro n x hp hd i hi
    by_contra he
    exact hh ⟨n,x,i,hp,hd,hi,he⟩
  choose n x i hp hd hi he using counter
  choose g hb hg using fun k => numbering (x k) (hp k) (i k)
  let F : ℕ → ((ℕ × ℕ) → (Fin 3 → ℝ)) := fun k a => x k (g k a)-x k (i k)
  obtain ⟨Y,φ,hφ,ht⟩ := compact_boxes F hb
  have full (a : (ℕ × ℕ)) : ∀ᶠ k in atTop, deg (x (φ k)) (g (φ k) a) = 12 := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop a.1)] with k hk
    exact hi _ _ (mem_filter.mpr ⟨mem_univ _,fun d =>
      (hb (φ k) a d).trans (Nat.cast_le.mpr hk)⟩)
  have gaps (a b : (ℕ × ℕ)) : ∀ᶠ k in atTop,
      sqDist ((F ∘ φ) k a) ((F ∘ φ) k b) = 0 ∨
      sqDist ((F ∘ φ) k a) ((F ∘ φ) k b) = 1 ∨
      5001/5000 ≤ sqDist ((F ∘ φ) k a) ((F ∘ φ) k b) := by
    filter_upwards [full a] with k hk
    simp only [Function.comp_apply,F,relative]
    by_cases hab : g (φ k) a = g (φ k) b
    · exact Or.inl (identical.mpr (congrArg (x (φ k)) hab))
    rcases (hp (φ k) _ _ hab).eq_or_lt with hc|hc
    · exact Or.inr (Or.inl hc.symm)
    exact Or.inr (Or.inr (hd (φ k) _ hk _ hc).le)
  have hm := fun a b => discrete ht a b (gaps a b)
  have hs := limiting_separation ht gaps
  have hn : ∀ y ∈ Set.range Y, ∃ N : Finset (Fin 3 → ℝ), N.card = 12 ∧
      ∀ z, z ∈ N ↔ z ∈ Set.range Y ∧ sqDist y z = 1 := by
    rintro _ ⟨a,rfl⟩
    apply limiting_neighbors hm a ({a.1+1} ×ˢ range ((4*(a.1+1)+1)^3))
    filter_upwards [full a] with k hk
    exact full_list (x (φ k)) (hp _) (i _) (g _) (hb _) (hg _) a hk
  let B : Finset (ℕ × ℕ) := {l} ×ˢ range ((4*l+1)^3)
  obtain ⟨k,hk⟩ := (simultaneous ht hm l B).exists
  apply he (φ k)
  refine transport h Y hs hn l _ (hp _) (i (φ k)) _ (g (φ k)) B ?_
    ((F ∘ φ) k) (fun _ => rfl) hk
  intro j hj
  obtain ⟨m,hm,he'⟩ := hg (φ k) l j (mem_filter.mp hj).2
  exact ⟨(l,m),mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr hm⟩,he'⟩

/-- Scaling each bond capacity by n leaves room for one additional
request at every site. Hall now gives a single allocation. -/
lemma amplify {a b k r n : ℕ} (ha : a ≤ n) (h : k*a < r*b) :
    (k*n+1)*a ≤ r*n*b := by
  calc
    _ = (k*a)*n+a := by ring
    _ ≤ (k*a)*n+n := Nat.add_le_add_left ha _
    _ = (k*a+1)*n := by ring
    _ ≤ r*b*n := Nat.mul_le_mul_right _ h
    _ = _ := by ring

lemma reduce {a b k r n : ℕ} (ha : 0 < a) (h : (k*n+1)*a ≤ r*n*b) :
    k*a < r*b := by
  by_contra! hh
  have ht := Nat.mul_le_mul_right n hh
  nlinarith only [ha,h,ht]

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

theorem certificate (t : α → Finset β) (k r : ℕ) :
    (∀ s : Finset α, 0 < s.card → k*s.card < r*(s.biUnion t).card) ↔
    ∃ f : α × Fin (k*Fintype.card α+1) → β × Fin (r*Fintype.card α),
      Function.Injective f ∧ ∀ i, (f i).1 ∈ t i.1 := by
  let K := k*Fintype.card α+1
  let R := r*Fintype.card α
  let g : α × Fin K → Finset (β × Fin R) := fun i => t i.1 ×ˢ univ
  have he : (∃ f : α × Fin K → β × Fin R, Function.Injective f ∧ ∀ i, (f i).1 ∈ t i.1) ↔
      ∀ s : Finset (α × Fin K), s.card ≤ (s.biUnion g).card := by
    rw [all_card_le_biUnion_card_iff_existsInjective' g]
    simp only [g,mem_product,mem_univ,and_true]
  rw [he]
  constructor
  · intro h s
    by_cases hz : s = ∅
    · simp [hz]
    let T := s.image Prod.fst
    have hu : s ⊆ T ×ˢ (univ : Finset (Fin K)) :=
      fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
    have hv : (T.biUnion t) ×ˢ (univ : Finset (Fin R)) ⊆ s.biUnion g := by
      intro z hz
      obtain ⟨x,hx,hb⟩ := mem_biUnion.mp (mem_product.mp hz).1
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨hb,mem_univ _⟩⟩
    refine (card_le_card hu).trans (le_trans ?_ (card_le_card hv))
    rw [card_product,card_product,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      mul_comm _ K,mul_comm _ R]
    exact amplify (card_le_univ T) (h T (card_pos.mpr
      ((nonempty_iff_ne_empty.mpr hz).image _)))
  · intro h s hs
    let V := s ×ˢ (univ : Finset (Fin K))
    have ht : V.biUnion g ⊆ (s.biUnion t) ×ˢ (univ : Finset (Fin R)) := by
      intro z hz
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hz
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨i.1,(mem_product.mp hi).1,(mem_product.mp hb).1⟩,
        mem_univ _⟩
    have hb := (h V).trans (card_le_card ht)
    rw [show V = s ×ˢ (univ : Finset (Fin K)) by rfl,card_product,card_product,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,mul_comm _ K,mul_comm _ R] at hb
    exact reduce hs hb

open OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1 (partition_contacts sum_index)

lemma contact_sum (n : ℕ) (x : Fin n → Fin 3 → ℝ) :
    contacts x = ∑ i, ∑ j, if i < j ∧ sqDist (x i) (x j) = 1 then 1 else 0 := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1
  have he : contacts x = E.card := by
    rw [contacts, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [E]
  rw [he]
  unfold E
  rw [card_filter,Fintype.sum_prod_type]

lemma incident_count {n : ℕ} (x : Fin n → Fin 3 → ℝ) (s : Finset (Fin n)) :
    (s.biUnion (fun (i : Fin n) => (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ (i = p.1 ∨ i = p.2))).card =
      contacts (fun i : Fin s.card => x (s.orderEmbOfFin rfl i)) +
      ∑ i ∈ s, (sᶜ.filter fun j => sqDist (x i) (x j) = 1).card := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1
  let T := sᶜ
  let D := (T ×ˢ T).filter fun p => p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1
  have he : contacts x = E.card := by
    rw [contacts, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [E]
  have hd : contacts (fun i : Fin T.card => x (T.orderEmbOfFin rfl i)) = D.card := by
    let a (i j : Fin n) : ℕ := if i < j ∧ sqDist (x i) (x j) = 1 then 1 else 0
    rw [contact_sum]
    unfold D
    rw [card_filter,sum_product]
    have hi (i j : Fin T.card) :
        (if i < j ∧ sqDist (x (T.orderEmbOfFin rfl i)) (x (T.orderEmbOfFin rfl j)) = 1
          then 1 else 0 : ℕ) = a (T.orderEmbOfFin rfl i) (T.orderEmbOfFin rfl j) := by
      simp [a]
    simp_rw [hi,sum_index T (a _)]
    exact sum_index T (fun i => ∑ j ∈ T, a i j)
  have hue : E = s.biUnion (fun (i : Fin n) => (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ (i = p.1 ∨ i = p.2)) ∪ D := by
    ext ⟨i,j⟩
    simp only [E,D,mem_union,mem_biUnion,mem_filter,mem_product,mem_univ,true_and,
      T,mem_compl]
    constructor
    · rintro ⟨hl,hh⟩
      by_cases hi : i ∈ s
      · exact Or.inl ⟨i,hi,hl,hh,Or.inl rfl⟩
      by_cases hj : j ∈ s
      · exact Or.inl ⟨j,hj,hl,hh,Or.inr rfl⟩
      exact Or.inr ⟨⟨hi,hj⟩,hl,hh⟩
    · rintro (⟨_,_,hl,hh,_⟩|⟨_,hl,hh⟩) <;> exact ⟨hl,hh⟩
  have hdis : Disjoint (s.biUnion (fun (i : Fin n) => (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ (i = p.1 ∨ i = p.2))) D := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hp
    have hh := mem_product.mp (mem_filter.mp hq).1
    rcases (mem_filter.mp hb).2.2.2 with rfl|rfl
    · exact (mem_compl.mp hh.1) hi
    · exact (mem_compl.mp hh.2) hi
  have h := partition_contacts x s
  rw [he,hue,card_union_of_disjoint hdis] at h
  change contacts (fun i : Fin sᶜ.card => x (sᶜ.orderEmbOfFin rfl i)) = D.card at hd
  rw [hd] at h
  omega


theorem allocation {n : ℕ} (x : Fin n → Fin 3 → ℝ) (r : ℕ) :
    (∀ s : Finset (Fin n), 0 < s.card →
      (6*r-3)*s.card < r*(contacts (fun i : Fin s.card => x (s.orderEmbOfFin rfl i)) +
        ∑ i ∈ s, (sᶜ.filter fun j => sqDist (x i) (x j) = 1).card)) ↔
    ∃ f : Fin n × Fin ((6*r-3)*n+1) → (Fin n × Fin n) × Fin (r*n),
      Function.Injective f ∧ ∀ i, (f i).1.1 < (f i).1.2 ∧ sqDist (x (f i).1.1) (x (f i).1.2) = 1 ∧
        (i.1 = (f i).1.1 ∨ i.1 = (f i).1.2) := by
  have hh := certificate (fun (i : Fin n) => (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ (i = p.1 ∨ i = p.2)) (6*r-3) r
  simp only [incident_count] at hh
  rw [Fintype.card_fin] at hh
  simpa only [mem_filter,mem_univ,true_and] using hh

theorem main : H1 → H2 → OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.H3 := by
  intro a b
  choose K hK using deep a
  unfold OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.H3
  intro D E S V J test box deg
  obtain ⟨R,hR⟩ := b K
  refine ⟨R,?_⟩
  intro r hr n hn hl x hp hm hd hc _ _ _
  apply hR r hr n hn hl x hp hm
  · exact (allocation x r).mp (fun T hT => (hc T hT).1)
  · intro l i hi
    exact hK l n x hp (fun j => (hd j).2.2) i hi

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1
