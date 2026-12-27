import OMAReductions.R_oeis_a326410_R1_H1_R1

open OMA.S_oeis_a326410
namespace A326410Geometry

-- Last step in leg j and bottom-right label of the square of radius r.
private def edge (j : ℕ) := (j + 1)^2 / 4
private def corner (r : ℕ) := 4 * (r*r) + 4*r + 1

private theorem edge_mono {j t : ℕ} (h : j ≤ t) : edge j ≤ edge t :=
  Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

private theorem edge_ge (j : ℕ) : j ≤ edge j := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  cases j with
  | zero => decide
  | succ j => nlinarith

private theorem leg_direction {j k : ℕ} (h : edge j < k) (h' : k ≤ edge (j+1)) :
    dir k = j % 4 := by
  have hj : j < k := lt_of_le_of_lt (edge_ge j) h
  have part : ((Finset.range k).filter (fun t => 1 ≤ t ∧ (t+1)^2 / 4 < k)) =
      Finset.Icc 1 j := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    change t < k ∧ 1 ≤ t ∧ edge t < k ↔ 1 ≤ t ∧ t ≤ j
    constructor
    · rintro ⟨_, ht, he⟩
      exact ⟨ht, Nat.le_of_not_gt (fun hgt => (he.not_ge (h'.trans (edge_mono hgt))))⟩
    · rintro ⟨ht, ht'⟩
      exact ⟨ht'.trans_lt hj, ht, (edge_mono ht').trans_lt h⟩
  unfold dir
  rw [part, Nat.card_Icc, Nat.add_sub_cancel]

private theorem pos_next {k : ℕ} (h : 1 ≤ k) :
    pos (k+1) = ((pos k).1 + (dirvec k).1, (pos k).2 + (dirvec k).2) := by
  have eq : Finset.Ico 1 (k+1) = insert k (Finset.Ico 1 k) := by
    rw [Finset.Ico_insert_right h]
    ext t
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hn : k ∉ Finset.Ico 1 k := by simp
  simp only [pos, eq, Finset.sum_insert hn, add_comm]

private theorem corner_next (r : ℕ) :
    corner (r+1) = corner r + 8*r + 8 := by unfold corner; ring

private theorem spiral_dirs (r : ℕ) :
    dirvec (corner r) = (1, 0) ∧
    (∀ k, corner r < k → k ≤ corner r + 2*r + 1 → dirvec k = (0, 1)) ∧
    (∀ k, corner r + 2*r + 1 < k → k ≤ corner r + 4*r + 3 → dirvec k = (-1, 0)) ∧
    (∀ k, corner r + 4*r + 3 < k → k ≤ corner r + 6*r + 5 → dirvec k = (0, -1)) ∧
    (∀ k, corner r + 6*r + 5 < k → k ≤ corner r + 8*r + 8 → dirvec k = (1, 0)) := by
  have h0 : edge (4*r) < corner r := by unfold edge corner; ring_nf; omega
  have h1 : edge (4*r+1) = corner r := by unfold edge corner; ring_nf; omega
  have h2 : edge (4*r+2) = corner r + 2*r + 1 := by unfold edge corner; ring_nf; omega
  have h3 : edge (4*r+3) = corner r + 4*r + 3 := by unfold edge corner; ring_nf; omega
  have h4 : edge (4*r+4) = corner r + 6*r + 5 := by unfold edge corner; ring_nf; omega
  have h5 : edge (4*r+5) = corner r + 8*r + 8 := by unfold edge corner; ring_nf; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : dir (corner r) = 0 := (leg_direction h0 h1.ge).trans (by omega)
    simp [dirvec, hd]
  · intro k lo hi
    have hd : dir k = 1 := (leg_direction (j := 4*r+1) (k := k)
      (h1.symm ▸ lo) (hi.trans h2.ge)).trans (by omega)
    simp [dirvec, hd]
  · intro k lo hi
    have hd : dir k = 2 := (leg_direction (j := 4*r+2) (k := k)
      (h2.symm ▸ lo) (hi.trans h3.ge)).trans (by omega)
    simp [dirvec, hd]
  · intro k lo hi
    have hd : dir k = 3 := (leg_direction (j := 4*r+3) (k := k)
      (h3.symm ▸ lo) (hi.trans h4.ge)).trans (by omega)
    simp [dirvec, hd]
  · intro k lo hi
    have hd : dir k = 0 := (leg_direction (j := 4*r+4) (k := k)
      (h4.symm ▸ lo) (hi.trans h5.ge)).trans (by omega)
    simp [dirvec, hd]

private theorem segment (k t : ℕ) (u : ℤ × ℤ) (hk : 1 ≤ k)
    (hu : ∀ i, k ≤ i → i < k+t → dirvec i = u) :
    pos (k+t) = ((pos k).1 + t * u.1, (pos k).2 + t * u.2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pos_next (by omega), hu (k+t) (by omega) (by omega),
      ih (fun i a b => hu i a (by omega))]
    push_cast
    apply Prod.ext <;> simp only <;> ring

-- The ring of radius r+1 starts immediately above the bottom-right corner
-- and ends at that corner, with each side contributing 2*r+2 labels.
private def ringPositions (r : ℕ) : Prop :=
  (∀ t, t < 2*r+2 → pos (corner r + 1 + t) = ((r:ℤ)+1, -(r:ℤ)+t)) ∧
  (∀ t, t < 2*r+2 → pos (corner r + 2*r + 3 + t) = ((r:ℤ)-t, (r:ℤ)+1)) ∧
  (∀ t, t < 2*r+2 → pos (corner r + 4*r + 5 + t) = (-(r:ℤ)-1, (r:ℤ)-t)) ∧
  (∀ t, t < 2*r+2 → pos (corner r + 6*r + 7 + t) = (-(r:ℤ)+t, -(r:ℤ)-1))

private theorem ring_step (r : ℕ) (hc : pos (corner r) = ((r:ℤ), -(r:ℤ))) :
    ringPositions r := by
  obtain ⟨de, dn, dw, ds, de'⟩ := spiral_dirs r
  have hp : 1 ≤ corner r := by unfold corner; omega
  have north : ∀ t, t ≤ 2*r+1 → pos (corner r + 1 + t) =
      ((r:ℤ)+1, -(r:ℤ)+t) := by
    intro t ht
    rw [segment _ _ (0, 1) (by omega) (fun i a b => dn i (by omega) (by omega)),
        pos_next hp, de, hc]
    simp [add_comm]
  have west : ∀ t, t ≤ 2*r+2 → pos (corner r + 2*r + 2 + t) =
      ((r:ℤ)+1-t, (r:ℤ)+1) := by
    intro t ht
    rw [segment _ _ (-1, 0) (by omega) (fun i a b => dw i (by omega) (by omega)),
      show corner r + 2*r + 2 = corner r + 1 + (2*r+1) by omega, north _ le_rfl]
    simp only [Prod.mk.injEq, mul_neg, mul_one, mul_zero]; constructor <;> first | trivial | omega
  have south : ∀ t, t ≤ 2*r+2 → pos (corner r + 4*r + 4 + t) =
      (-(r:ℤ)-1, (r:ℤ)+1-t) := by
    intro t ht
    rw [segment _ _ (0, -1) (by omega) (fun i a b => ds i (by omega) (by omega)),
      show corner r + 4*r + 4 = corner r + 2*r + 2 + (2*r+2) by omega, west _ le_rfl]
    simp only [Prod.mk.injEq, mul_neg, mul_one, mul_zero]; constructor <;> first | trivial | omega
  have east : ∀ t, t ≤ 2*r+2 → pos (corner r + 6*r + 6 + t) =
      (-(r:ℤ)-1+t, -(r:ℤ)-1) := by
    intro t ht
    rw [segment _ _ (1, 0) (by omega) (fun i a b => de' i (by omega) (by omega)),
      show corner r + 6*r + 6 = corner r + 4*r + 4 + (2*r+2) by omega, south _ le_rfl]
    simp only [Prod.mk.injEq, mul_one, mul_zero]; constructor <;> first | trivial | omega
  refine ⟨fun t ht => north t (by omega), ?_, ?_, ?_⟩
  · intro t ht
    rw [show corner r + 2*r + 3 + t = corner r + 2*r + 2 + (t+1) by omega,
      west _ (by omega), Prod.mk.injEq]
    constructor <;> first | trivial | omega
  · intro t ht
    rw [show corner r + 4*r + 5 + t = corner r + 4*r + 4 + (t+1) by omega,
      south _ (by omega), Prod.mk.injEq]
    constructor <;> first | trivial | omega
  · intro t ht
    rw [show corner r + 6*r + 7 + t = corner r + 6*r + 6 + (t+1) by omega,
      east _ (by omega), Prod.mk.injEq]
    constructor <;> first | trivial | omega

private theorem all_rings (r : ℕ) : ringPositions r := by
  induction r with
  | zero =>
    apply ring_step
    simp [pos, corner]
  | succ r ih =>
    apply ring_step
    rw [corner_next, show corner r + 8*r + 8 = corner r + 6*r + 7 + (2*r+1) by omega,
        ih.2.2.2 _ (by omega), Prod.mk.injEq]
    constructor <;> first | trivial | omega

private def radius (p : ℤ × ℤ) := max p.1.natAbs p.2.natAbs

-- Signed distances along the four sides give a two-sided inverse.
private def label (r : ℕ) (p : ℤ × ℤ) : ℕ :=
  if p.1 = (r:ℤ)+1 ∧ -(r:ℤ) ≤ p.2 then corner r + 1 + (p.2+r).toNat
  else if p.2 = (r:ℤ)+1 then corner r + 2*r + 3 + ((r:ℤ)-p.1).toNat
  else if p.1 = -(r:ℤ)-1 then corner r + 4*r + 5 + ((r:ℤ)-p.2).toNat
  else corner r + 6*r + 7 + (p.1+r).toNat

private theorem covers (n : ℕ) (h : 1 < n) :
    ∃ r : ℕ, corner r < n ∧ n ≤ corner (r+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 1 < n
    · obtain ⟨r, hr, hr'⟩ := ih hn
      by_cases he : n = corner (r+1)
      · exact ⟨r+1, by omega, by rw [corner_next (r+1)]; omega⟩
      · exact ⟨r, by omega, by omega⟩
    · have h2 : n = 1 := by omega
      subst n
      exact ⟨0, by decide, by decide⟩

private theorem position_code (n r : ℕ) (lo : corner r < n) (hi : n ≤ corner (r+1)) :
    radius (pos n) = r+1 ∧ label r (pos n) = n := by
  rw [corner_next] at hi
  obtain ⟨a, b, c, d⟩ := all_rings r
  by_cases ha : n ≤ corner r + 2*r + 2
  · have h := a (n - (corner r + 1)) (by omega)
    rw [show corner r + 1 + (n - (corner r + 1)) = n by omega] at h
    rw [h]
    simp only [radius, label]
    rw [if_pos ⟨True.intro, by omega⟩]
    constructor <;> omega
  by_cases hb : n ≤ corner r + 4*r + 4
  · have h := b (n - (corner r + 2*r + 3)) (by omega)
    rw [show corner r + 2*r + 3 + (n - (corner r + 2*r + 3)) = n by omega] at h
    rw [h]
    simp only [radius, label]
    rw [if_neg (by omega), if_pos True.intro]
    constructor <;> omega
  by_cases hc : n ≤ corner r + 6*r + 6
  · have h := c (n - (corner r + 4*r + 5)) (by omega)
    rw [show corner r + 4*r + 5 + (n - (corner r + 4*r + 5)) = n by omega] at h
    rw [h]
    simp only [radius, label]
    rw [if_neg (by omega), if_neg (by omega), if_pos True.intro]
    constructor <;> omega
  · have h := d (n - (corner r + 6*r + 7)) (by omega)
    rw [show corner r + 6*r + 7 + (n - (corner r + 6*r + 7)) = n by omega] at h
    rw [h]
    simp only [radius, label]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    constructor <;> omega

private theorem label_position (p : ℤ × ℤ) (r : ℕ) (h : radius p = r+1) :
    1 < label r p ∧ pos (label r p) = p := by
  obtain ⟨a, b, c, d⟩ := all_rings r
  have hp : 1 ≤ corner r := by unfold corner; omega
  unfold radius at h
  unfold label
  split
  · exact ⟨by omega, (a _ (by omega)).trans (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
  split
  · exact ⟨by omega, (b _ (by omega)).trans (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
  split
  · exact ⟨by omega, (c _ (by omega)).trans (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
  · exact ⟨by omega, (d _ (by omega)).trans (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩

private def inversePos (p : ℤ × ℤ) := label (radius p - 1) p

private theorem inverse_pos {m : ℕ} (hm : 1 < m) : inversePos (pos m) = m := by
  obtain ⟨s, lo, hi⟩ := covers _ hm
  obtain ⟨he, he'⟩ := position_code _ _ lo hi
  unfold inversePos
  rw [he, Nat.add_sub_cancel]
  exact he'

private theorem pos_inverse {p : ℤ × ℤ} (h : 0 < radius p) :
    1 < inversePos p ∧ pos (inversePos p) = p :=
  label_position p (radius p - 1) (by omega)

private theorem positive_radius {m : ℕ} (hm : 0 < radius (pos m)) : 1 < m := by
  by_contra h
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl <;> simp [radius, pos] at hm

private theorem far_radius {n : ℕ} (hn : 300 < n) : 1 < radius (pos n) := by
  obtain ⟨r, hr, hr'⟩ := covers n (by omega)
  rw [(position_code n r hr hr').1]
  by_cases h : r = 0
  · subst r
    have e : corner (0+1) = 9 := by decide
    omega
  · omega

private theorem near_bound {n m : ℕ} (hn : 300 < n) (hm : 1 < m)
    (h : radius (pos m) ≤ radius (pos n) + 1) : m < 4*n + 10 := by
  obtain ⟨r, hr, hr'⟩ := covers n (by omega)
  obtain ⟨s, hs, hs'⟩ := covers m hm
  have hfar := far_radius hn
  rw [(position_code n r hr hr').1] at hfar h
  rw [(position_code m s hs hs').1] at h
  have sr : s ≤ r + 1 := by omega
  have aux : corner (s+1) ≤ corner (r+2) := by
    have lt : s+1 ≤ r+2 := by omega
    unfold corner
    nlinarith [Nat.mul_self_le_mul_self lt]
  apply lt_of_le_of_lt (hs'.trans aux)
  have hr0 : 1 ≤ r := by omega
  unfold corner at hr ⊢
  nlinarith [Nat.mul_le_mul_right r hr0]

-- Row-major offsets in a 3-by-3 square, skipping its center.
private def neighbor (p : ℤ × ℤ) (i : Fin 8) : ℤ × ℤ :=
  let t := if i.val < 4 then i.val else i.val + 1
  (p.1 + (t % 3 : ℕ) - 1, p.2 + (t / 3 : ℕ) - 1)

private theorem neighbor_bounds (p : ℤ × ℤ) (i : Fin 8) :
    neighbor p i ≠ p ∧ |(neighbor p i).1 - p.1| ≤ 1 ∧ |(neighbor p i).2 - p.2| ≤ 1 := by
  obtain ⟨x, y⟩ := p
  simp only [neighbor, Ne, Prod.mk.injEq, abs_le]
  split <;> omega

private theorem neighbor_inj (p : ℤ × ℤ) : Function.Injective (neighbor p) := by
  intro i j h
  apply Fin.ext
  simp only [neighbor, Prod.mk.injEq] at h
  split at h <;> split at h <;> omega

private theorem neighbor_onto {p q : ℤ × ℤ} (hne : q ≠ p)
    (hx : |q.1 - p.1| ≤ 1) (hy : |q.2 - p.2| ≤ 1) : ∃ i : Fin 8, neighbor p i = q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  simp only [Ne, Prod.mk.injEq, abs_le] at *
  let t := ((u-x+1) + 3*(v-y+1)).toNat
  have ht : t < 9 ∧ t ≠ 4 := by unfold t; omega
  refine ⟨⟨if t < 4 then t else t-1, by split <;> omega⟩, ?_⟩
  have he : (if (if t < 4 then t else t-1) < 4 then (if t < 4 then t else t-1)
      else (if t < 4 then t else t-1) + 1) = t := by
    split
    · rfl
    · split <;> omega
  simp only [neighbor, he, Prod.mk.injEq]
  unfold t
  omega

private theorem nearby_radii {p q : ℤ × ℤ}
    (hx : |q.1 - p.1| ≤ 1) (hy : |q.2 - p.2| ≤ 1) :
    radius q ≤ radius p + 1 ∧ radius p ≤ radius q + 1 := by
  rw [abs_le] at hx hy
  unfold radius
  omega

private theorem geometry : OMA.R_oeis_a326410_R1_H1_R1.H2 := by
  intro n hn
  have far := far_radius hn
  let v (i : Fin 8) := inversePos (neighbor (pos n) i)
  have shape (i : Fin 8) : 1 < v i ∧ pos (v i) = neighbor (pos n) i := by
    obtain ⟨_, hx, hy⟩ := neighbor_bounds (pos n) i
    have := (nearby_radii hx hy).2
    exact pos_inverse (by omega)
  refine ⟨v, ?_, fun i => (shape i).1.le, ?_, ?_⟩
  · intro i j h
    apply neighbor_inj (pos n)
    rw [← (shape i).2, ← (shape j).2, h]
  · intro i
    obtain ⟨_, hx, hy⟩ := neighbor_bounds (pos n) i
    apply near_bound hn (shape i).1
    rw [(shape i).2]
    exact (nearby_radii hx hy).1
  · intro m
    constructor
    · rintro ⟨hmn, hx, hy⟩
      have hm : 1 < m := positive_radius (by have := (nearby_radii hx hy).2; omega)
      have ne : pos m ≠ pos n := by
        intro e
        apply hmn
        exact (inverse_pos hm).symm.trans ((congrArg inversePos e).trans (inverse_pos (by omega)))
      obtain ⟨i, hi⟩ := neighbor_onto ne hx hy
      exact ⟨i, (congrArg inversePos hi).trans (inverse_pos hm)⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨ne, hx, hy⟩ := neighbor_bounds (pos n) i
      have e := (shape i).2
      unfold adj
      rw [e]
      exact ⟨fun h => ne (e.symm.trans (congrArg pos h)), hx, hy⟩

end A326410Geometry

theorem OMA.solution : OMA.R_oeis_a326410_R1_H1_R1.H2 :=
  A326410Geometry.geometry
