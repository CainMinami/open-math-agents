import OMAStatements.S_wp_strongly_regular

-- Reduction wp-strongly-regular.R2 of Strongly regular geodetic graphs
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_strongly_regular_R2

open Matrix Finset

/- We start with only a packing inequality and a weighted size threshold.
Saturation recovers a 4-net of order 18. Each fibre has a missing set of
36 points. The order-six obstruction shows that these sets are unions of
parallel fibres. We can then add one vertex for each of the 72 fibres and
one for each of the four coordinates. The resulting graph has parameters
(400, 21, 2, 1). All common-neighbour counts follow from its matrix square. -/

/-- A weighted packing on 324 points. Each point has four labels, each from
an alphabet of size 18. For a distinct pair, common neighbours and coordinate
agreements together use at most two places on an edge and one on a nonedge.
An edge earns one unit plus its number of agreements. The sum counts each
edge twice. No regularity, balance of the labels, or lower bound on any
individual pair is stipulated. -/
def H1 : Prop :=
  ∃ (G : SimpleGraph (Fin 324)) (_ : DecidableRel G.Adj) (f : (Fin 4) → (Fin 324) → (Fin 18)),
    8100 ≤ ∑ x, (G.degree x + ∑ i, ((G.neighborFinset x).filter fun y => f i y = f i x).card) ∧
    ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (Finset.univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1)

/-- Tarry's 36 officers theorem in orthogonal array form. Pairwise injective
projections of 36 words onto alphabets of size at most six would be bijective,
giving a pair of orthogonal Latin squares of order six.
See D. R. Stinson, A short proof of the nonexistence of a pair of orthogonal
Latin squares of order six, J. Combin. Theory Ser. A 36 (1984), 373–376. -/
def H2 : Prop :=
  ∀ (s : Finset (Fin 324)) (f : (Fin 4) → (Fin 324) → (Fin 18)), s.card = 36 →
    (∀ i, (s.image (f i)).card ≤ 6) →
    (∀ i j, i ≠ j → ∀ x ∈ s, ∀ y ∈ s,
      f i x = f i y → f j x = f j y → x = y) → False

/- D records the edges. M is the point by label incidence matrix. The two
Gram matrices count common neighbours and agreements. Summing the packing
inequalities forces equality via the squared deviations of the degrees
from 17 and the sizes of the label fibres from 18. -/

lemma adj_square {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) x y = (Fintype.card (G.commonNeighbors x y) : ℤ) := by
  classical
  have he : (G.commonNeighbors x y).toFinset = univ.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
    ext z
    simp [SimpleGraph.mem_commonNeighbors]
  rw [mul_apply, ← Set.toFinset_card, he]
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm y, mul_ite, ← ite_and, and_comm]

lemma adj_row {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ y, G.adjMatrix ℤ x y = (G.degree x : ℤ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp [SimpleGraph.adjMatrix_apply]

lemma gram_total {V W : Type} [Fintype V] [Fintype W]
    (A : Matrix V W ℤ) :
    ∑ x, ∑ y, (A * Aᵀ) x y = ∑ i, (∑ x, A x i)^2 := by
  simp only [mul_apply, transpose_apply]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]

set_option maxHeartbeats 600000 in
lemma totals
    (D : Matrix (Fin 324) (Fin 324) ℤ) (M : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ)
    (d : (Fin 324) → ℤ) (s : (Fin 4 × Fin 18) → ℤ)
    (dd : ∀ x, ∑ y, D x y = d x) (hs : Dᵀ = D)
    (hm : ∀ x, ∑ p, M x p = 4) (hc : ∀ p, ∑ x, M x p = s p)
    (mass : 5508 ≤ ∑ x, d x)
    (bound : ∀ x y, (D * D + M * Mᵀ) x y ≤ (if x = y then d x + 3 else 0) + D x y + 1) :
    (∀ x, d x = 17) ∧ (∀ p, s p = 18) ∧
    D * D + M * Mᵀ = (20 : ℤ) • (1 : Matrix (Fin 324) (Fin 324) ℤ) + D + (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) := by
  have tr : ∑ p, s p = 1296 := by
    simp_rw [← hc]
    rw [Finset.sum_comm]
    simp [hm]
  have hi := Finset.sum_le_sum (s := univ) (fun x _ =>
    Finset.sum_le_sum (s := univ) (fun y _ => bound x y))
  have gd : ∑ x, ∑ y, (D * D) x y = ∑ x, d x ^ 2 := by
    have h := gram_total D
    rw [hs] at h
    have hh (x : (Fin 324)) : ∑ z, D z x = d x := by
      have h' (z : (Fin 324)) : D z x = D x z := congrArg (fun A : Matrix (Fin 324) (Fin 324) ℤ => A x z) hs
      simp_rw [h',dd]
    simpa only [hh] using h
  have gm := gram_total M
  simp only [hc] at gm
  simp only [Matrix.add_apply, sum_add_distrib, gd, gm, sum_ite_eq, mem_univ, if_true, dd,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hi
  have eq (a b : ℤ) : (a - b)^2 = a^2 - 2*b*a + b^2 := by ring
  have zd : (∑ x, (d x - 17)^2) + (∑ p, (s p - 18)^2) ≤ 0 := by
    simp only [eq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ,
      Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have ed (x : (Fin 324)) : d x = 17 := by
    have h := single_le_sum (f := fun z => (d z - 17)^2) (fun i _ => sq_nonneg _) (mem_univ x)
    have h' : 0 ≤ ∑ p, (s p - 18)^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have es (p : (Fin 4 × Fin 18)) : s p = 18 := by
    have h := single_le_sum (f := fun z => (s z - 18)^2) (fun i _ => sq_nonneg _) (mem_univ p)
    have h' : 0 ≤ ∑ x, (d x - 17)^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  refine ⟨ed, es, ?_⟩
  have tight : (∑ x, ∑ y, (D * D + M * Mᵀ) x y) =
      ∑ x, ∑ y, ((if x = y then d x + 3 else 0) + D x y + 1) := by
    simp only [Matrix.add_apply, sum_add_distrib, gd, gm, sum_ite_eq, mem_univ, if_true,
      dd, ed, es]
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    norm_num
  ext x y
  have h := (sum_eq_sum_iff_of_le (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => bound i j))).mp tight x (mem_univ x)
  have h' := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => bound x j)).mp h y (mem_univ y)
  rw [h', Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply, ed]
  split <;> simp

lemma graph_totals (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (M : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ)
    (hm : ∀ x p, M x p = if f p.1 x = p.2 then 1 else 0)
    (mass : 5508 ≤ ∑ x, G.degree x)
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1)) :
    (∀ i a, (univ.filter fun x => f i x = a).card = 18) ∧
    (∀ x, ∑ y, G.adjMatrix ℤ x y = 17) ∧
    G.adjMatrix ℤ * G.adjMatrix ℤ + M * Mᵀ =
      (20 : ℤ) • (1 : Matrix (Fin 324) (Fin 324) ℤ) + G.adjMatrix ℤ + (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) := by
  have hsym : (G.adjMatrix ℤ)ᵀ = G.adjMatrix ℤ := by
    ext x y
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm x y]
  have m (x : (Fin 324)) : ∑ p, M x p = 4 := by rw [Fintype.sum_prod_type]; simp [hm]
  have c (p : (Fin 4 × Fin 18)) : ∑ x, M x p = ((univ.filter fun x => f p.1 x = p.2).card : ℤ) := by
    simp [hm]
  have bound (x y : (Fin 324)) : (G.adjMatrix ℤ * G.adjMatrix ℤ + M * Mᵀ) x y ≤
      (if x = y then (G.degree x : ℤ) + 3 else 0) + G.adjMatrix ℤ x y + 1 := by
    have e : (M * Mᵀ) x y = ((univ.filter fun i => f i x = f i y).card : ℤ) := by
      rw [mul_apply, Fintype.sum_prod_type]
      simp [hm, mul_ite]
    rw [Matrix.add_apply, e]
    by_cases h : x = y
    · subst y
      rw [G.adjMatrix_mul_self_apply_self]
      simp [SimpleGraph.adjMatrix_apply]
      omega
    · have hh := pack x y h
      rw [adj_square, if_neg h, SimpleGraph.adjMatrix_apply]
      split <;> rename_i ha <;> simp only [ha, if_true, if_false] at hh <;> omega
  have hh : (5508 : ℤ) ≤ ∑ x, (G.degree x : ℤ) := by exact_mod_cast mass
  obtain ⟨reg,sz,eqn⟩ := totals _ _ _ _ (adj_row G) hsym m c hh bound
  refine ⟨fun i a => ?_, fun x => (adj_row G x).trans (reg x), eqn⟩
  exact_mod_cast sz (i,a)

lemma same_pair (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1))
    (x y z : (Fin 324)) (i : (Fin 4)) (ne : y ≠ z) (hy : G.Adj x y) (hz : G.Adj x z)
    (he : f i y = f i z) :
    G.Adj y z ∧ (∀ w, G.Adj w y → G.Adj w z → w = x) ∧
      ∀ j, f j y = f j z → j = i := by
  have hp : x ∈ (G.commonNeighbors y z).toFinset :=
    Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hy.symm,hz.symm⟩)
  have hq : i ∈ univ.filter (fun j => f j y = f j z) := mem_filter.mpr ⟨mem_univ _, he⟩
  have c := card_pos.mpr ⟨x, hp⟩
  have d := card_pos.mpr ⟨i, hq⟩
  have h := pack y z ne
  rw [← Set.toFinset_card] at h
  split at h
  · rename_i ha
    refine ⟨ha, ?_, ?_⟩
    · intro w a b
      exact Finset.card_le_one.mp (show (G.commonNeighbors y z).toFinset.card ≤ 1 by omega)
        w (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨a.symm,b.symm⟩)) x hp
    · intro j hj
      exact Finset.card_le_one.mp
        (show (univ.filter fun j => f j y = f j z).card ≤ 1 by omega)
        j (mem_filter.mpr ⟨mem_univ _,hj⟩) i hq
  omega

/- Three neighbours of one point in a single fibre would be mutually
adjacent and give a pair too many common neighbours. At equality the
edges inside each fibre therefore form six disjoint triangles. -/

lemma inside_bound (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1)) :
    ∀ x i, ((G.neighborFinset x).filter fun y => f i y = f i x).card ≤ 2 := by
  intro x i
  by_contra! e
  obtain ⟨y,hy,z,hz,w,hw,yz,yw,zw⟩ := Finset.two_lt_card.mp e
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hy hz hw
  have a := same_pair G f pack x y z i yz hy.1 hz.1 (hy.2.trans hz.2.symm)
  have b := same_pair G f pack x w y i yw.symm hw.1 hy.1 (hw.2.trans hy.2.symm)
  have c := same_pair G f pack x w z i zw.symm hw.1 hz.1 (hw.2.trans hz.2.symm)
  exact hw.1.ne' (a.2.1 w b.1 c.1)

lemma inside_two (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (inside : 2592 ≤ ∑ x, ∑ i, ((G.neighborFinset x).filter fun y => f i y = f i x).card)
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1)) :
    ∀ x i, ((G.neighborFinset x).filter fun y => f i y = f i x).card = 2 := by
  let d (x : (Fin 324)) (i : (Fin 4)) := ((G.neighborFinset x).filter fun y => f i y = f i x).card
  have le := inside_bound G f pack
  have hi (x : (Fin 324)) (_ : x ∈ univ) : (∑ i, d x i) ≤ ∑ _ : (Fin 4), 2 :=
    sum_le_sum fun i _ => le x i
  have eq : (∑ x, ∑ i, d x i) = ∑ _ : (Fin 324), ∑ _ : (Fin 4), 2 :=
    le_antisymm (sum_le_sum hi) (by simpa [d] using inside)
  intro x i
  have hx := (sum_eq_sum_iff_of_le hi).mp eq x (mem_univ _)
  exact (sum_eq_sum_iff_of_le (s := univ) (fun j _ => le x j)).mp hx i (mem_univ _)

lemma triangle_in_fibre (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1))
    (two : ∀ x i, ((G.neighborFinset x).filter fun y => f i y = f i x).card = 2)
    (y z : (Fin 324)) (i : (Fin 4)) (a : G.Adj y z) (e : f i y = f i z) :
    ∃ w, G.Adj w y ∧ G.Adj w z ∧ f i w = f i y := by
  obtain ⟨w,hw,ne⟩ := Finset.exists_mem_ne
    (show 1 < ((G.neighborFinset y).filter fun v => f i v = f i y).card by
      rw [two]; decide) z
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
  have b := same_pair G f pack y w z i ne hw.1 a (hw.2.trans e)
  exact ⟨w,hw.1.symm,b.1,hw.2⟩

lemma outside_one (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1))
    (two : ∀ x i, ((G.neighborFinset x).filter fun y => f i y = f i x).card = 2)
    (x : (Fin 324)) (i : (Fin 4)) (a : (Fin 18)) (hne : f i x ≠ a) :
    ((G.neighborFinset x).filter fun y => f i y = a).card ≤ 1 := by
  by_contra! h
  obtain ⟨y,hy,z,hz,ne⟩ := Finset.one_lt_card.mp h
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hy hz
  have e := hy.2.trans hz.2.symm
  have b := same_pair G f pack x y z i ne hy.1 hz.1 e
  obtain ⟨w,hwy,hwz,hw⟩ := triangle_in_fibre G f pack two y z i b.1 e
  rw [b.2.1 w hwy hwz] at hw
  exact hne (hw.trans hy.2)

lemma orthogonal (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1))
    (two : ∀ x i, ((G.neighborFinset x).filter fun y => f i y = f i x).card = 2)
    (sz : ∀ i a, (univ.filter fun x => f i x = a).card = 18)
    (i j : (Fin 4)) (ne : i ≠ j) (a b : (Fin 18)) :
    (univ.filter fun x => f i x = a ∧ f j x = b).card = 1 := by
  let t := univ.filter fun x => f i x = a
  have le (c : (Fin 18)) (_ : c ∈ univ) : (t.filter fun x => f j x = c).card ≤ 1 := by
    by_contra! h
    obtain ⟨y,hy,z,hz,he⟩ := Finset.one_lt_card.mp h
    simp only [t, mem_filter, mem_univ, true_and] at hy hz
    have ei := hy.1.trans hz.1.symm
    have ej := hy.2.trans hz.2.symm
    have h2 : 1 < (univ.filter fun r => f r y = f r z).card :=
      Finset.one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,ei⟩,
        j, mem_filter.mpr ⟨mem_univ _,ej⟩,ne⟩
    have ad : G.Adj y z := by
      have hh := pack y z he
      split at hh <;> first | assumption | omega
    obtain ⟨w,hw,hz',_⟩ := triangle_in_fibre G f pack two y z i ad ei
    exact ne ((same_pair G f pack w y z i he hw hz' ei).2.2 j ej).symm
  have eq : (∑ c, (t.filter fun x => f j x = c).card) = ∑ _ : (Fin 18), 1 := by
    rw [← card_eq_sum_card_fiberwise (f := f j) (s := t) (t := univ)
      (fun x _ => mem_univ _)]
    simp [t, sz]
  simpa only [t, Finset.filter_filter] using
    (sum_eq_sum_iff_of_le le).mp eq b (mem_univ _)

lemma hole_values (G : SimpleGraph (Fin 324)) [DecidableRel G.Adj] (f : (Fin 4) → (Fin 324) → (Fin 18))
    (pack : ∀ x y, x ≠ y → Fintype.card (G.commonNeighbors x y) +
      (univ.filter fun i => f i x = f i y).card ≤ (if G.Adj x y then 2 else 1))
    (two : ∀ x i, ((G.neighborFinset x).filter fun y => f i y = f i x).card = 2)
    (M U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (hm : ∀ x p, M x p = if f p.1 x = p.2 then 1 else 0)
    (hu : U = (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - G.adjMatrix ℤ * M) :
    (∀ x p, U x p = 0 ∨ U x p = 1) ∧ (∀ x p, f p.1 x = p.2 → U x p = 0) := by
  have holes (x : (Fin 324)) (p : (Fin 4 × Fin 18)) : U x p = 1 + (if f p.1 x = p.2 then 1 else 0) -
      (((G.neighborFinset x).filter fun y => f p.1 y = p.2).card : ℤ) := by
    rw [hu, Matrix.sub_apply, Matrix.add_apply, of_apply, hm, mul_apply,
      G.neighborFinset_eq_filter, Finset.filter_filter]
    simp [hm, SimpleGraph.adjMatrix_apply, mul_ite, ← ite_and, and_comm]
  have zero (x : (Fin 324)) (p : (Fin 4 × Fin 18)) (he : f p.1 x = p.2) : U x p = 0 := by
    rw [holes, if_pos he, ← he, two]
    norm_num
  refine ⟨fun x p => ?_, zero⟩
  by_cases h : f p.1 x = p.2
  · exact Or.inl (zero x p h)
  have e := outside_one G f pack two x p.1 p.2 h
  rw [holes, if_neg h]
  omega

/- The four systems of fibres form a net. N assigns each of the 72 fibres
to one of the four coordinates. -/

lemma net_gram
    (f : (Fin 4) → (Fin 324) → (Fin 18))
    (sz : ∀ i a, (univ.filter fun x => f i x = a).card = 18)
    (cross : ∀ i j, i ≠ j → ∀ a b, (univ.filter fun x => f i x = a ∧ f j x = b).card = 1)
    (M : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ)
    (hm : ∀ x p, M x p = if f p.1 x = p.2 then 1 else 0)
    (hn : ∀ p i, N p i = if p.1 = i then 1 else 0) :
    Mᵀ * M + N * Nᵀ = (18 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)) ∧
    M * N = (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) ∧ Nᵀ * N = (18 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i,a⟩ ⟨j,b⟩
    have hs : (∑ x, M x (i,a) * M x (j,b)) =
        ((univ.filter fun x => f i x = a ∧ f j x = b).card : ℤ) := by
      simp [hm, mul_ite, ← ite_and, and_comm]
    simp only [Matrix.add_apply, mul_apply, transpose_apply, hs, hn, Matrix.smul_apply, smul_eq_mul,
      one_apply, of_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, mem_univ, if_true,
      Prod.mk.injEq]
    by_cases h : i = j
    · subst j
      by_cases e : a = b
      · subst b
        simp [sz]
      · have he : ∀ x, ¬(f i x = a ∧ f i x = b) := fun _ h => e (h.1.symm.trans h.2)
        simp [he,e]
    · simp [cross i j h, h, Ne.symm h]
  · ext x i
    simp [mul_apply, Fintype.sum_prod_type, hm, hn, mul_ite]
  · ext i j
    by_cases e : i = j <;> simp [mul_apply, Fintype.sum_prod_type, hn, one_apply, e, eq_comm]

/- U = J + M - DM marks missing incidences. Each column has weight 36
and the sum of its four fibre counts at a point is 6 or 24. -/

lemma layer_defect (D : Matrix (Fin 324) (Fin 324) ℤ) (M : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ)
    (N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ) (U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ)
    (hgram : Mᵀ * M + N * Nᵀ = (18 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (hmn : M * N = (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)))
    (hn : ∀ p i, N p i = if p.1 = i then 1 else 0)
    (hm : ∀ x, ∑ p, M x p = 4) (hc : ∀ p, ∑ x, M x p = 18)
    (hs : Dᵀ = D) (reg : ∀ x, ∑ y, D x y = 17)
    (eqn : D * D + M * Mᵀ = (20 : ℤ) • (1 : Matrix (Fin 324) (Fin 324) ℤ) + D + (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)))
    (hu : U = (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - D * M) :
    D * U = (2 : ℤ) • ((Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) - M) ∧
    U * N = (2 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) ∧
    M * (Mᵀ * U) = (18 : ℤ) • U + (6 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) ∧
    ∀ p, ∑ x, U x p = 36 := by
  have hj : D * (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) = (17 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext x p; simp [mul_apply, reg]
  have hj' : D * (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) = (17 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) := by ext x i; simp [mul_apply, reg]
  have h1 : M * (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)) = (4 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext x p; simp [mul_apply, hm]
  have h2 : (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) * M = (18 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext x p; simp [mul_apply, hc]
  have h3 : (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) * Nᵀ = (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext x p; simp [mul_apply, hn]
  have h4 : (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) * N = (18 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) := by
    ext x i
    rw [mul_apply, Fintype.sum_prod_type]
    simp [hn]
  have h5 : (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) * D = (17 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) := by
    ext x y
    have hsy (z : (Fin 324)) : D z y = D y z := congrArg (fun A : Matrix (Fin 324) (Fin 324) ℤ => A y z) hs
    simp [mul_apply, hsy, reg]
  have hdu : D * U = (2 : ℤ) • ((Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) - M) := by
    rw [hu, Matrix.mul_sub, Matrix.mul_add, hj, ← Matrix.mul_assoc,
      eq_sub_of_add_eq eqn, Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.one_mul, h2, Matrix.mul_assoc,
      eq_sub_of_add_eq hgram, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, h1, ← Matrix.mul_assoc, hmn, h3]
    module
  have ht : (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) * U = (36 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by
    have h6 : (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)) * (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) = (324 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext x p; simp [mul_apply]
    rw [hu, Matrix.mul_sub, Matrix.mul_add, h6, h2, ← Matrix.mul_assoc, h5,
      Matrix.smul_mul, h2]
    module
  refine ⟨hdu, ?_, ?_, ?_⟩
  · rw [hu, Matrix.sub_mul, Matrix.add_mul, h4, Matrix.mul_assoc, hmn, hj']
    module
  · rw [← Matrix.mul_assoc, eq_sub_of_add_eq' eqn, Matrix.sub_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ht, Matrix.mul_assoc, hdu,
      Matrix.mul_smul, Matrix.mul_sub, hj, hu]
    module
  · intro p
    simpa [mul_apply] using congrArg (fun A : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ => A 0 p) ht

lemma fibre_sums
    (f : (Fin 4) → (Fin 324) → (Fin 18))
    (M U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (hm : ∀ x p, M x p = if f p.1 x = p.2 then 1 else 0)
    (hu : ∀ x p, U x p = 0 ∨ U x p = 1)
    (eqn : M * (Mᵀ * U) = (18 : ℤ) • U + (6 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (mass : ∀ p, ∑ x, U x p = 36) (p : (Fin 4 × Fin 18)) :
    let s := univ.filter fun x => U x p = 1
    s.card = 36 ∧ ∀ x, (∑ i, (s.filter fun y => f i y = f i x).card) =
      if x ∈ s then 24 else 6 := by
  intro s
  have hu' (x : (Fin 324)) : U x p = if x ∈ s then 1 else 0 := by
    rcases hu x p with h|h <;> simp [s,h]
  have htot := mass p
  simp_rw [hu'] at htot
  constructor
  · simp [s] at htot ⊢
    exact_mod_cast htot
  intro x
  have he := congrArg (fun A : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ => A x p) eqn
  have hcol (i : (Fin 4)) : (Mᵀ * U) (i, f i x) p =
      ((s.filter fun y => f i y = f i x).card : ℤ) := by
    rw [mul_apply]
    simp only [transpose_apply, hm, hu', ite_mul, one_mul, zero_mul, ← ite_and]
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z
    simp [and_comm]
  simp only [mul_apply (M := M) (N := Mᵀ * U), Fintype.sum_prod_type, hm, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true, hcol, Matrix.add_apply, Matrix.smul_apply,
    of_apply, smul_eq_mul, hu'] at he
  split <;> rename_i h <;> simp [h, ← Nat.cast_sum] at he <;> omega

/- A missing set avoids one entire fibre. If another parallel fibre is
mixed, its six marked points force an empty transverse fibre through each
unmarked point of that parallel fibre. Every nonempty fibre intersection
then has size six, contradicting the order-six obstruction. -/

lemma missing_constant (tarry : H2)
    (f : (Fin 4) → (Fin 324) → (Fin 18))
    (cross : ∀ i j, i ≠ j → ∀ a b, (univ.filter fun x => f i x = a ∧ f j x = b).card = 1)
    (s : Finset (Fin 324)) (hs : s.card = 36)
    (h : ∀ x, (∑ i, (s.filter fun y => f i y = f i x).card) = if x ∈ s then 24 else 6)
    (k : (Fin 4)) (a : (Fin 18)) (disj : ∀ x, f k x = a → x ∉ s)
    (x y : (Fin 324)) (he : f k x = f k y) (hx : x ∈ s) (hy : y ∉ s) : False := by
  let q (i : (Fin 4)) (b : (Fin 18)) := (s.filter fun z => f i z = b).card
  have atp (z : (Fin 324)) : ∑ i, q i (f i z) = if z ∈ s then 24 else 6 := h z
  have bound (z : (Fin 324)) (hz : z ∉ s) (i : (Fin 4)) : q i (f i z) ≤ 6 := by
    have r := atp z
    rw [if_neg hz] at r
    exact (single_le_sum (f := fun j => q j (f j z)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq r
  have meet (i j : (Fin 4)) (ne : i ≠ j) (b c : (Fin 18)) : ∃ z, f i z = b ∧ f j z = c := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ.filter fun z => f i z = b ∧ f j z = c).card
      from (cross i j ne b c).symm ▸ Nat.zero_lt_one)
    exact ⟨z, (mem_filter.mp hz).2⟩
  have transv (j : (Fin 4)) (hj : j ≠ k) (b : (Fin 18)) : q j b ≤ 6 := by
    obtain ⟨z, hz, ha⟩ := meet j k hj b a
    rw [← hz]
    exact bound z (disj z ha) j
  have full (z : (Fin 324)) (hz : z ∈ s) (hb : ∀ i, q i (f i z) ≤ 6) (i : (Fin 4)) :
      q i (f i z) = 6 := by
    apply (sum_eq_sum_iff_of_le (s := univ) (fun j _ => hb j)).mp _ i (mem_univ i)
    rw [atp, if_pos hz]
    simp
  have six : q k (f k y) = 6 := by
    rw [← he]
    apply full x hx
    intro j
    by_cases hj : j = k
    · subst j
      rw [he]
      exact bound y hy k
    exact transv j hj _
  obtain ⟨j,_,hj⟩ := exists_mem_ne (s := (univ : Finset (Fin 4))) (by simp) k
  have empty : q j (f j y) = 0 := by
    have r := atp y
    rw [if_neg hy, ← sum_erase_add _ _ (mem_univ k), six] at r
    have le := single_le_sum (f := fun i => q i (f i y)) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hj, mem_univ j⟩)
    omega
  have allsix (i : (Fin 4)) (b : (Fin 18)) : q i b ≤ 6 := by
    by_cases hi : i = k
    · subst i
      obtain ⟨z, hz, hb⟩ := meet j k hj (f j y) b
      have hn : z ∉ s := by
        intro hzs
        have hp : 0 < q j (f j y) := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzs,hz⟩⟩
        omega
      rw [← hb]
      exact bound z hn k
    exact transv i hi b
  refine tarry s f hs ?_ ?_
  · intro i
    have e := card_eq_sum_card_fiberwise (s := s) (t := s.image (f i))
      (f := f i) (fun z hz => mem_image_of_mem _ hz)
    have c : s.card = ∑ _ ∈ s.image (f i), 6 := by
      refine e.trans (Finset.sum_congr rfl ?_)
      intro b hb
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
      exact full z hz (fun r => allsix r _) i
    rw [sum_const, smul_eq_mul] at c
    omega
  · intro i l hil u _ v _ hei hel
    apply Finset.card_le_one.mp (cross i l hil (f i v) (f l v)).le u
      (mem_filter.mpr ⟨mem_univ _, hei, hel⟩) v (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)

lemma recover_lines (tarry : H2)
    (f : (Fin 4) → (Fin 324) → (Fin 18))
    (sz : ∀ i a, (univ.filter fun x => f i x = a).card = 18)
    (cross : ∀ i j, i ≠ j → ∀ a b, (univ.filter fun x => f i x = a ∧ f j x = b).card = 1)
    (M U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (hm : ∀ x p, M x p = if f p.1 x = p.2 then 1 else 0)
    (hu : ∀ x p, U x p = 0 ∨ U x p = 1)
    (hzero : ∀ x p, f p.1 x = p.2 → U x p = 0)
    (eqn : M * (Mᵀ * U) = (18 : ℤ) • U + (6 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (mass : ∀ p, ∑ x, U x p = 36) :
    ∃ T : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ, M * T = U ∧ (∀ p, T p p = 0) ∧
      (∀ p q, T p q = 0 ∨ T p q = 1) ∧ (∀ p q, p.1 ≠ q.1 → T p q = 0) := by
  have rep (p : (Fin 4 × Fin 18)) : ∃ x, f p.1 x = p.2 := by
    have e := sz p.1 p.2
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_eq (by decide : 0 < 18) e.symm)
    exact ⟨x, (mem_filter.mp hx).2⟩
  choose r hr using rep
  have constant (p : (Fin 4 × Fin 18)) (x y : (Fin 324)) (he : f p.1 x = f p.1 y) : U x p = U y p := by
    let s := univ.filter fun z => U z p = 1
    obtain ⟨hs,hat⟩ := fibre_sums f M U hm hu eqn mass p
    have hd (z : (Fin 324)) (hz : f p.1 z = p.2) : z ∉ s := by simp [s, hzero z p hz]
    have ht := missing_constant tarry f cross s hs hat p.1 p.2 hd
    rcases hu x p with h|h <;> rcases hu y p with g|g
    · exact h.trans g.symm
    · exact (ht y x he.symm (by simp [s,g]) (by simp [s,h])).elim
    · exact (ht x y he (by simp [s,h]) (by simp [s,g])).elim
    · exact h.trans g.symm
  refine ⟨Matrix.of fun p q => if p.1 = q.1 then U (r p) q else 0, ?_, ?_, ?_, ?_⟩
  · ext x ⟨i,a⟩
    rw [mul_apply, Fintype.sum_prod_type]
    simp only [hm, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
      sum_ite_eq']
    exact constant (i,a) _ _ (hr (i,f i x))
  · intro p
    simp [hzero (r p) p (hr p)]
  · intro p q
    by_cases e : p.1 = q.1 <;> simp [e, hu]
  · intro p q h
    simp [h]

/- Recover a graph T on the fibres. Its edges stay within each coordinate.
The matrix identities force T to be symmetric with T² = T + 2I. -/

lemma parallel_entry (M : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ)
    (gram : Mᵀ * M + N * Nᵀ = (18 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (hn : ∀ p i, N p i = if p.1 = i then 1 else 0)
    (T : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) (par : ∀ p q, p.1 ≠ q.1 → T p q = 0)
    (p q : (Fin 4 × Fin 18)) (h : p.1 = q.1) : (Mᵀ * (M * T)) p q = 18 * T p q := by
  rw [← Matrix.mul_assoc, mul_apply, Finset.sum_eq_single p]
  · have e := congrArg (fun A : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ => A p p) gram
    have z : (N * Nᵀ) p p = 1 := by simp [mul_apply, hn]
    simp only [Matrix.add_apply, z, Matrix.smul_apply, one_apply, if_true, of_apply,
      smul_eq_mul] at e
    rw [show (Mᵀ * M) p p = 18 by omega]
  · intro r _ hr
    by_cases e : r.1 = q.1
    · have g := congrArg (fun A : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ => A p r) gram
      have z : (N * Nᵀ) p r = 1 := by simp [mul_apply, hn, h, e]
      simp only [Matrix.add_apply, z, Matrix.smul_apply, one_apply, if_neg (Ne.symm hr),
        of_apply, smul_eq_mul] at g
      rw [show (Mᵀ * M) p r = 0 by omega, zero_mul]
    rw [par _ _ e, mul_zero]
  · simp

lemma line_square (D : Matrix (Fin 324) (Fin 324) ℤ) (M U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ)
    (T : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ)
    (gram : Mᵀ * M + N * Nᵀ = (18 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (hn : ∀ p i, N p i = if p.1 = i then 1 else 0)
    (hc : ∀ p, ∑ x, M x p = 18)
    (hs : Dᵀ = D) (hu : U = (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - D * M)
    (hdu : D * U = (2 : ℤ) • ((Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) - M))
    (mass : ∀ p, ∑ x, U x p = 36)
    (mt : M * T = U) (par : ∀ p q, p.1 ≠ q.1 → T p q = 0) :
    Tᵀ = T ∧ T * N = (2 : ℤ) • N ∧ T * T = T + (2 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) := by
  have hs' : (Mᵀ * U)ᵀ = Mᵀ * U := by
    have h1 : Mᵀ * (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) = (18 : ℤ) • (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext p q; simp [mul_apply, hc]
    rw [hu, Matrix.mul_sub, Matrix.mul_add, h1, transpose_sub, transpose_add, transpose_smul,
      transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hs,
      Matrix.mul_assoc]
    rfl
  have sym : Tᵀ = T := by
    ext p q
    rw [transpose_apply]
    by_cases e : p.1 = q.1
    · have h := congrArg (fun A : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ => A p q) hs'
      change (Mᵀ * U) q p = (Mᵀ * U) p q at h
      rw [← mt, parallel_entry M N gram hn T par q p e.symm,
        parallel_entry M N gram hn T par p q e] at h
      omega
    rw [par p q e, par q p (Ne.symm e)]
  have col (p : (Fin 4 × Fin 18)) : ∑ q, T q p = 2 := by
    have e := mass p
    rw [← mt] at e
    simp only [mul_apply] at e
    rw [Finset.sum_comm] at e
    simp only [← Finset.sum_mul, hc, ← Finset.mul_sum] at e
    omega
  have row (p : (Fin 4 × Fin 18)) : ∑ q, T p q = 2 := by
    have e (q : (Fin 4 × Fin 18)) : T p q = T q p := congrArg (fun A : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ => A q p) sym
    simp_rw [e]
    exact col p
  refine ⟨sym, ?_, ?_⟩
  · ext p i
    rw [mul_apply, Matrix.smul_apply, smul_eq_mul, hn]
    by_cases h : p.1 = i
    · rw [if_pos h, mul_one, ← row p]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases e : p.1 = q.1
      · simp [hn, ← e, h]
      simp [par _ _ e]
    · rw [if_neg h, mul_zero]
      apply Finset.sum_eq_zero
      intro q _
      by_cases e : p.1 = q.1
      · simp [hn, ← e, h]
      simp [par _ _ e]
  · have hJ : (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) * T = (2 : ℤ) • (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by ext x p; simp [mul_apply, col]
    have prod : M * (T * T) = M * T + (2 : ℤ) • M := by
      rw [← Matrix.mul_assoc, mt]
      calc
        U * T = ((Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - D * M) * T := by rw [← hu]
        _ = _ := by
          rw [Matrix.sub_mul, Matrix.add_mul, hJ, Matrix.mul_assoc, mt, hdu]
          module
    have par' (p q : (Fin 4 × Fin 18)) (h : p.1 ≠ q.1) : (T * T) p q = 0 := by
      rw [mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases e : p.1 = r.1
      · rw [par r q (e ▸ h), mul_zero]
      rw [par p r e, zero_mul]
    ext p q
    by_cases h : p.1 = q.1
    · have e := parallel_entry M N gram hn (T * T) par' p q h
      have g := parallel_entry M N gram hn (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ)
        (fun p q hn => by simp [one_apply, show p ≠ q from fun he => hn (he ▸ rfl)]) p q h
      rw [Matrix.mul_one] at g
      rw [prod, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        parallel_entry M N gram hn T par p q h, g, smul_eq_mul] at e
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      omega
    · have ne : p ≠ q := fun e => h (e ▸ rfl)
      rw [Matrix.add_apply, Matrix.smul_apply, one_apply, if_neg ne, par' _ _ h, par _ _ h]
      simp

/- Restore the 72 fibres and the four vertices of a clique. The three
diagonal blocks are D, T and J - I, with M and N between successive layers. -/

lemma block_square
    (D : Matrix (Fin 324) (Fin 324) ℤ) (M U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ) (T : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ)
    (gram : Mᵀ * M + N * Nᵀ = (18 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (mn : M * N = (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ))) (nn : Nᵀ * N = (18 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hn : ∀ p i, N p i = if p.1 = i then 1 else 0)
    (hs : Dᵀ = D) (st : Tᵀ = T)
    (eqn : D * D + M * Mᵀ = (20 : ℤ) • (1 : Matrix (Fin 324) (Fin 324) ℤ) + D + (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)))
    (hu : U = (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - D * M)
    (mt : M * T = U) (tn : T * N = (2 : ℤ) • N)
    (tt : T * T = T + (2 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ)) :
    let A := fromBlocks (fromBlocks D M Mᵀ T) (fromRows (0 : Matrix (Fin 324) (Fin 4) ℤ) N)
        (fromCols (0 : Matrix (Fin 4) (Fin 324) ℤ) Nᵀ) ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - (1 : Matrix (Fin 4) (Fin 4) ℤ))
    A * A = (20 : ℤ) • (1 : Matrix (((Fin 324) ⊕ (Fin 4 × Fin 18)) ⊕ (Fin 4)) (((Fin 324) ⊕ (Fin 4 × Fin 18)) ⊕ (Fin 4)) ℤ) + A +
      (Matrix.of fun (_ _ : ((Fin 324) ⊕ (Fin 4 × Fin 18)) ⊕ (Fin 4)) => (1 : ℤ)) := by
  intro A
  have jn : N * (Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) = (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4) => (1 : ℤ)) := by ext p i; simp [mul_apply, hn]
  have jj : (Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) * (Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) = (4 : ℤ) • (Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) := by ext i j; simp [mul_apply]
  have mx : D * M + M * T = M + (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by rw [mt, hu]; abel
  have xm : Mᵀ * D + T * Mᵀ = Mᵀ + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 324) => (1 : ℤ)) := by
    have e := congrArg Matrix.transpose mx
    rw [transpose_add, transpose_add, transpose_mul, transpose_mul, hs, st] at e
    exact e
  have nt : Nᵀ * T = (2 : ℤ) • Nᵀ := by
    have e := congrArg Matrix.transpose tn
    rw [transpose_mul, st, transpose_smul] at e
    exact e
  have nx : Nᵀ * Mᵀ = (Matrix.of fun (_ : Fin 4) (_ : Fin 324) => (1 : ℤ)) := by
    have e := congrArg Matrix.transpose mn
    rw [transpose_mul] at e
    exact e
  have nj : (Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) * Nᵀ = (Matrix.of fun (_ : Fin 4) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by
    have e := congrArg Matrix.transpose jn
    rw [transpose_mul] at e
    exact e
  dsimp only [A]
  rw [fromBlocks_multiply]
  rw [fromBlocks_multiply, fromRows_mul_fromCols, fromBlocks_add, fromBlocks_mul_fromRows,
    fromRows_mul, fromCols_mul_fromBlocks, mul_fromCols, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, mn, mx, xm, tn, nt, nx,
    nn, eqn]
  have hbb : Mᵀ * M + T * T + N * Nᵀ = (20 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + T + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by
    rw [tt, eq_sub_of_add_eq gram]
    module
  have hbi : (2 : ℤ) • N + N * ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1) = N + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4) => (1 : ℤ)) := by
    rw [Matrix.mul_sub, jn, Matrix.mul_one]
    module
  have hib : (2 : ℤ) • Nᵀ + ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1) * Nᵀ = Nᵀ + (Matrix.of fun (_ : Fin 4) (_ : Fin 4 × Fin 18) => (1 : ℤ)) := by
    rw [Matrix.sub_mul, nj, Matrix.one_mul]
    module
  have hii : (18 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) + ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1) * ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1) =
      (20 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) + ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1) + (Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, jj]
    module
  have hb : (fromRows (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) ((2 : ℤ) • N)) + fromRows 0 (N * ((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1)) =
      fromRows (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ)) (N + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4) => (1 : ℤ))) := by
    rw [← hbi]
    ext (x|p) i <;> simp
  have hc : (fromCols (Matrix.of fun (_ : Fin 4) (_ : Fin 324) => (1 : ℤ)) ((2 : ℤ) • Nᵀ)) + fromCols 0 (((Matrix.of fun (_ : Fin 4) (_ : Fin 4) => (1 : ℤ)) - 1) * Nᵀ) =
      fromCols (Matrix.of fun (_ : Fin 4) (_ : Fin 324) => (1 : ℤ)) (Nᵀ + (Matrix.of fun (_ : Fin 4) (_ : Fin 4 × Fin 18) => (1 : ℤ))) := by
    rw [← hib]
    ext i (x|p) <;> simp
  rw [hbb, hb, hc, hii]
  ext ((x|p)|i) ((y|q)|j) <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl,
      fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr, of_apply] <;> simp

lemma extract_graph {V : Type} [Fintype V] [DecidableEq V] (hv : Fintype.card V = 400)
    (A : Matrix V V ℤ) (hs : Aᵀ = A) (diag : ∀ x, A x x = 0)
    (bits : ∀ x y, A x y = 0 ∨ A x y = 1)
    (square : A * A = (20 : ℤ) • (1 : Matrix V V ℤ) + A +
      (Matrix.of fun (_ _ : V) => (1 : ℤ))) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.IsSRGWith 400 21 2 1 := by
  let G : SimpleGraph V := {
    Adj := fun x y => A x y = 1
    symm := ⟨fun x y h =>
      (show A y x = A x y from congrArg (fun D : Matrix V V ℤ => D x y) hs).trans h⟩
    loopless := ⟨fun x h => zero_ne_one ((diag x).symm.trans h)⟩ }
  let _ : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (A x y = 1))
  have had : G.adjMatrix ℤ = A := by
    ext x y
    rw [SimpleGraph.adjMatrix_apply]
    change (if A x y = 1 then (1 : ℤ) else 0) = _
    rcases bits x y with h|h <;> simp [h]
  refine ⟨G, inferInstance, hv, ?_, ?_, ?_⟩
  · intro x
    have e := G.adjMatrix_mul_self_apply_self (α := ℤ) x
    rw [had, square, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply, if_pos rfl, diag, of_apply] at e
    omega
  · intro x y h
    have e := adj_square G x y
    rw [had, square, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply, if_neg h.ne, show A x y = 1 from h, of_apply] at e
    omega
  · intro x y ne h
    have e := adj_square G x y
    have a : A x y = 0 := (bits x y).resolve_right h
    rw [had, square, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply, if_neg ne, a, of_apply] at e
    omega

lemma realize (D : Matrix (Fin 324) (Fin 324) ℤ) (M U : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ) (N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ) (T : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ)
    (gram : Mᵀ * M + N * Nᵀ = (18 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ) + (Matrix.of fun (_ : Fin 4 × Fin 18) (_ : Fin 4 × Fin 18) => (1 : ℤ)))
    (mn : M * N = (Matrix.of fun (_ : Fin 324) (_ : Fin 4) => (1 : ℤ))) (nn : Nᵀ * N = (18 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hn : ∀ p i, N p i = if p.1 = i then 1 else 0)
    (hs : Dᵀ = D) (st : Tᵀ = T)
    (eqn : D * D + M * Mᵀ = (20 : ℤ) • (1 : Matrix (Fin 324) (Fin 324) ℤ) + D + (Matrix.of fun (_ : Fin 324) (_ : Fin 324) => (1 : ℤ)))
    (hu : U = (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - D * M)
    (mt : M * T = U) (tn : T * N = (2 : ℤ) • N)
    (tt : T * T = T + (2 : ℤ) • (1 : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ))
    (d0 : ∀ x, D x x = 0) (t0 : ∀ p, T p p = 0)
    (db : ∀ x y, D x y = 0 ∨ D x y = 1)
    (mb : ∀ x p, M x p = 0 ∨ M x p = 1)
    (tb : ∀ p q, T p q = 0 ∨ T p q = 1) :
    ∃ (G : SimpleGraph (((Fin 324) ⊕ (Fin 4 × Fin 18)) ⊕ (Fin 4))) (_ : DecidableRel G.Adj), G.IsSRGWith 400 21 2 1 := by
  refine extract_graph (by simp) _ ?_ ?_ ?_ (block_square D M U N T gram mn nn hn hs st eqn hu mt tn tt)
  · ext ((x|p)|i) ((y|q)|j) <;>
      simp [one_apply, eq_comm]
    · exact congrArg (fun A : Matrix (Fin 324) (Fin 324) ℤ => A y x) hs
    · exact congrArg (fun A : Matrix (Fin 4 × Fin 18) (Fin 4 × Fin 18) ℤ => A q p) st
  · rintro ((x|p)|i) <;> simp [t0, d0]
  · rintro ((x|p)|i) ((y|q)|j) <;>
      simp [db, mb, tb, hn, one_apply] <;> first | tauto | (split <;> simp; assumption)

/- The weighted bound first forces at least 5508 directed edges, then
exactly that many and equality in every local count. -/

lemma complete_packing (packaged : H1) (tarry : H2) :
    ∃ (G : SimpleGraph (((Fin 324) ⊕ (Fin 4 × Fin 18)) ⊕ (Fin 4))) (_ : DecidableRel G.Adj), G.IsSRGWith 400 21 2 1 := by
  obtain ⟨G, inst, f, score, pack⟩ := packaged
  let D := G.adjMatrix ℤ
  let M : Matrix (Fin 324) (Fin 4 × Fin 18) ℤ := Matrix.of fun x p => if f p.1 x = p.2 then 1 else 0
  let N : Matrix (Fin 4 × Fin 18) (Fin 4) ℤ := Matrix.of fun p i => if p.1 = i then 1 else 0
  let U := (Matrix.of fun (_ : Fin 324) (_ : Fin 4 × Fin 18) => (1 : ℤ)) + M - D * M
  have hm (x : (Fin 324)) (p : (Fin 4 × Fin 18)) : M x p = if f p.1 x = p.2 then 1 else 0 := rfl
  have hn (p : (Fin 4 × Fin 18)) (i : (Fin 4)) : N p i = if p.1 = i then 1 else 0 := rfl
  have hs : Dᵀ = D := by ext x y; simp [D, SimpleGraph.adjMatrix_apply, G.adj_comm x y]
  let r (x : (Fin 324)) (i : (Fin 4)) := ((G.neighborFinset x).filter fun y => f i y = f i x).card
  have hcap : (∑ x, ∑ i, r x i) ≤ 2592 := by
    have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
      (fun i _ => inside_bound G f pack x i))
    simpa [r] using h
  rw [sum_add_distrib] at score
  change 8100 ≤ (∑ x, G.degree x) + ∑ x, ∑ i, r x i at score
  have mass : 5508 ≤ ∑ x, G.degree x := by omega
  obtain ⟨sz, reg, eqn⟩ := graph_totals G f M hm mass pack
  have exact_mass : (∑ x, G.degree x) = 5508 := by
    have dg (x : (Fin 324)) : G.degree x = 17 := by
      have e := reg x
      rw [adj_row] at e
      omega
    simp [dg]
  have inside : 2592 ≤ ∑ x, ∑ i, r x i := by omega
  have two := inside_two G f inside pack
  have cross := orthogonal G f pack two sz
  obtain ⟨hu,hu0⟩ := hole_values G f pack two M U hm rfl
  obtain ⟨gram,mn,nn⟩ := net_gram f sz cross M N hm hn
  have row (x : (Fin 324)) : ∑ p, M x p = 4 := by rw [Fintype.sum_prod_type]; simp [hm]
  have col (p : (Fin 4 × Fin 18)) : ∑ x, M x p = 18 := by simp [hm,sz]
  obtain ⟨du,_,spec,wt⟩ := layer_defect D M N U gram mn hn row col hs reg eqn rfl
  obtain ⟨T,mt,t0,tb,par⟩ := recover_lines tarry f sz cross M U hm hu hu0 spec wt
  obtain ⟨st,tn,tt⟩ := line_square D M U N T gram hn col hs rfl du wt mt par
  refine realize D M U N T gram mn nn hn hs st eqn rfl mt tn tt ?_ t0 ?_ ?_ tb
  · intro x; simp [D]
  · intro x y; unfold D; rw [SimpleGraph.adjMatrix_apply]; split <;> simp
  · intro x p; rw [hm]; split <;> simp

open SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/- Shortest walks have at most two edges. The unique common neighbour
settles the only case with a choice of intermediate vertex. -/

lemma reach_two (s : G.IsSRGWith 400 21 2 1) (u v : V) :
    ∃ p : G.Walk u v, p.length ≤ 2 := by
  by_cases h : u = v
  · subst v
    exact ⟨.nil, by simp⟩
  by_cases a : G.Adj u v
  · exact ⟨.cons a .nil, by simp⟩
  obtain ⟨⟨z, hz⟩, _⟩ := Fintype.card_eq_one_iff.mp (s.of_not_adj h a)
  obtain ⟨hu, hv⟩ := G.mem_commonNeighbors.mp hz
  exact ⟨.cons hu (.cons hv.symm .nil), by simp⟩

lemma two_walks {u v : V} (p q : G.Walk u v) (hp : p.length = 2)
    (hq : q.length = 2) (hc : Fintype.card (G.commonNeighbors u v) = 1) :
    p = q := by
  obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp hc
  cases p with
  | nil => simp at hp
  | @cons _ a _ ha p =>
    cases p with
    | nil => simp at hp
    | cons hb p =>
      cases p with
      | cons => simp at hp
      | nil =>
        cases q with
        | nil => simp at hq
        | @cons _ b _ hb' q =>
          cases q with
          | nil => simp at hq
          | cons ht q =>
            cases q with
            | cons => simp at hq
            | nil =>
              have h : a = b := congrArg Subtype.val
                ((hz ⟨a, G.mem_commonNeighbors.mpr ⟨ha, hb.symm⟩⟩).trans
                  (hz ⟨b, G.mem_commonNeighbors.mpr ⟨hb', ht.symm⟩⟩).symm)
              subst b
              rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma short_walks {u v : V} (p q : G.Walk u v)
    (hp : p.length ≤ 1) (hq : q.length = p.length) : p = q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons => simp at hq
  | cons h p =>
    cases p with
    | cons => simp at hp
    | nil =>
      cases q with
      | nil => simp at hq
      | cons h' q =>
        cases q with
        | nil => rfl
        | cons => simp at hq

lemma triangle_bound (s : G.IsSRGWith 400 21 2 1) (u : V) : G.girth ≤ 3 := by
  have hn : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree, s.regular u]
    decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hn
  have a := (G.mem_neighborFinset _ _).mp hv
  have hc : 0 < Fintype.card (G.commonNeighbors u v) := by rw [s.of_adj _ _ a]; decide
  obtain ⟨⟨z, hz⟩⟩ := Fintype.card_pos_iff.mp hc
  obtain ⟨b, c⟩ := G.mem_commonNeighbors.mp hz
  have cy : (Walk.cons a (.cons c (.cons b.symm .nil))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    simp [Walk.cons_isPath_iff, a.ne, b.ne, c.ne, a.ne', b.ne']
  simpa using SimpleGraph.girth_le_length cy

lemma exists_miss (s : G.IsSRGWith 400 21 2 1) (u : V) :
    ∃ v, u ≠ v ∧ ¬ G.Adj u v := by
  classical
  by_contra! hf
  have eq : G.neighborFinset u = univ.erase u := by
    ext v
    simp only [G.mem_neighborFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun h => h.ne', fun h => hf v h.symm⟩
  have hc := G.card_neighborFinset_eq_degree u
  rw [eq, card_erase_of_mem (mem_univ u), card_univ, s.card, s.regular u] at hc
  omega

lemma finish_graph (s : G.IsSRGWith 400 21 2 1) :
    G.Connected ∧ G ≠ ⊤ ∧
    (∀ (u v : V) (p q : G.Walk u v), p.length = G.dist u v →
      q.length = G.dist u v → p = q) ∧ G.girth ≠ ((2 * G.diam + 1 : ℕ) : ℕ∞) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [s.card]; decide)
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, hv, ha⟩ := exists_miss G s u
  have hc : G.Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, _⟩ := reach_two G s x y
    exact p.reachable
  refine ⟨hc, fun h => ha (h.symm ▸ (top_adj u v).mpr hv), ?_, ?_⟩
  · intro x y p q hp hq
    obtain ⟨r, hr⟩ := reach_two G s x y
    have hxy := (SimpleGraph.dist_le r).trans hr
    by_cases ht : G.dist x y = 2
    · have ne : x ≠ y := by rintro rfl; simp at ht
      have na : ¬G.Adj x y := fun h => by
        have e := SimpleGraph.dist_eq_one_iff_adj.mpr h
        omega
      exact two_walks G p q (hp.trans ht) (hq.trans ht) (s.of_not_adj ne na)
    exact short_walks G p q (by omega) (hq.trans hp.symm)
  · have hd := (hc u v).one_lt_dist_of_ne_of_not_adj hv ha
    have hd' : G.dist u v ≤ G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)
    have hl : 3 < ((2 * G.diam + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 3 < 2 * G.diam + 1 by omega)
    have ht : (G.girth : ℕ∞) ≤ 3 := by exact_mod_cast triangle_bound G s u
    exact ne_of_lt (lt_of_le_of_lt ht hl)

theorem main : H1 → H2 → type_of% @OMA.S_wp_strongly_regular.main := by
  intro h t
  obtain ⟨G, inst, hs⟩ := complete_packing h t
  exact ⟨_, inferInstance, G, inst, 400, 21, 2, 1, hs, finish_graph G hs⟩

end OMA.R_wp_strongly_regular_R2
