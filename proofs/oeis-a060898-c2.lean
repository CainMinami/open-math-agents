import OMAStatements.S_oeis_a060898_c2

open Matrix Finset
namespace OMA.S_oeis_a060898_c2

lemma bin_step (k : ℕ) (d : ℤ) :
    bin (k+1) d = bin k (d-1) + bin k (d+1) := by
  unfold bin
  push_cast
  split_ifs <;> try omega
  · have h : ((k : ℤ) + 1 + d) = k + (d+1) := by omega
    rw [h, show (((k : ℤ) + (d+1)) / 2).toNat =
        (((k : ℤ) + (d-1)) / 2).toNat + 1 by omega, Nat.choose_succ_succ]
    push_cast
    ring
  · rw [show (((k : ℤ) + 1 + d) / 2).toNat = 0 by omega,
        show (((k : ℤ) + (d+1)) / 2).toNat = 0 by omega]
    simp

lemma bin_zero (d : ℤ) : bin 0 d = if d = 0 then 1 else 0 := by
  by_cases hd : d = 0
  · simp [hd, bin]
  simp only [bin, Nat.cast_zero, zero_add, if_neg hd]
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  · rfl

lemma kernel_zero (p q : Point) : kernel 0 p q = if p = q then 1 else 0 := by
  simp only [kernel, bin_zero, Prod.ext_iff]
  split_ifs <;> omega

lemma kernel_step (k : ℕ) (x y : ℤ) (q : Point) :
    kernel (k+1) (x,y) q =
      kernel k (x+1,y) q + kernel k (x-1,y) q +
      kernel k (x,y+1) q + kernel k (x,y-1) q := by
  simp only [kernel, bin_step]
  ring_nf

set_option maxHeartbeats 2000000 in
lemma initial : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 14 ∧ a 3 = 54 ∧ a 4 = 200 ∧
    a 5 = 776 ∧ a 6 = 2940 ∧ a 7 = 11466 := by decide +kernel

lemma no_ratio (u v r s : ℝ) (h : ∀ m : ℕ,
    (r * m + s) * a (2*m+1) = (u * m + v) * a (2*m)) :
    u = 0 ∧ v = 0 ∧ r = 0 ∧ s = 0 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := initial
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [e0,e1,e2,e3,e4,e5,e6,e7] at h0 h1 h2 h3
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

variable {n : ℕ}

lemma entry_vanish (p : Point) (j : Index n) (k : ℕ) (h : k ≤ j.1.val) :
    entry k p j = 0 := by
  unfold entry
  cases j.2 <;> simp [Nat.not_lt.mpr h]

/-- 按剩余步数从大到小排列后，对角块全是单位矩阵。 -/
lemma det_boundary (n : ℕ) : (boundary n).det = 1 := by
  let b : Index n → ℕ := fun i => n - i.1.val
  have tri : (boundary n).BlockTriangular b := by
    intro i j h
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    dsimp [b] at h
    simp only [boundary, Matrix.add_apply, Matrix.one_apply, if_neg hij,
      Matrix.of_apply, zero_add]
    exact entry_vanish _ _ _ (by omega)
  rw [tri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have hb : (boundary n).toSquareBlock b k = 1 := by
    ext i j
    have hi := i.property
    have hj := j.property
    dsimp [b] at hi hj
    change boundary n i.val j.val = _
    rw [boundary, Matrix.add_apply, Matrix.of_apply, entry_vanish _ _ _ (by omega), add_zero,
      Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [hb, Matrix.det_one]

noncomputable def coeff (n : ℕ) : Index n → ℤ :=
  (boundary n).cramer (fun i => (4 : ℤ) ^ i.1.val)

/-- 用边界数据将计数延拓到所有点，包括禁区内的点。 -/
noncomputable def extCount (n k : ℕ) (p : Point) : ℤ :=
  4^k - ∑ j : Index n, entry k p j * coeff n j

lemma ext_site (t : Fin (n+1)) (e : Option (Edge n)) :
    extCount n t.val (site e) = coeff n (t,e) := by
  have h : boundary n *ᵥ coeff n = fun i => (4 : ℤ) ^ i.1.val := by
    rw [coeff, Matrix.mulVec_cramer, det_boundary, one_smul]
  rw [boundary, Matrix.add_mulVec, Matrix.one_mulVec] at h
  have ht := congrFun h (t,e)
  change coeff n (t,e) + (∑ j : Index n, entry t.val (site e) j * coeff n j) = 4^t.val at ht
  exact sub_eq_of_eq_add ht.symm

def jump (t : Fin (n+1)) (p : Point) (j : Index n) : ℤ :=
  if j.1 = t then
    match j.2 with
    | none => 0
    | some e => if p = src e then 1 else 0
  else 0

lemma entry_step (t : Fin (n+1)) (x y : ℤ) (j : Index n) :
    entry (t.val+1) (x,y) j =
    entry t.val (x+1,y) j + entry t.val (x-1,y) j +
    entry t.val (x,y+1) j + entry t.val (x,y-1) j + jump t (x,y) j := by
  rcases j with ⟨s, _ | e⟩
  · simp [entry, jump]
  rcases lt_trichotomy s.val t.val with h | h | h
  · have hne : s ≠ t := by omega
    simp only [entry, jump, h, show s.val < t.val+1 by omega, if_true, if_neg hne,
      add_zero, show t.val+1-1-s.val = t.val-1-s.val+1 by omega, kernel_step]
  · have he : s = t := Fin.ext h
    subst s
    simp [entry, jump, kernel_zero]
  · have hne : s ≠ t := by omega
    simp [entry, jump, hne, show ¬ s.val < t.val+1 by omega, show ¬ s.val < t.val by omega]

lemma ext_step (t : Fin (n+1)) (x y : ℤ) :
    extCount n (t.val+1) (x,y) =
    extCount n t.val (x+1,y) + extCount n t.val (x-1,y) +
    extCount n t.val (x,y+1) + extCount n t.val (x,y-1) -
    ∑ j : Index n, jump t (x,y) j * coeff n j := by
  simp only [extCount, entry_step, add_mul, Finset.sum_add_distrib, pow_succ]
  ring

lemma jump_sum (t : Fin (n+1)) (p : Point) :
    (∑ j : Index n, jump t p j * coeff n j) =
    ∑ e : Edge n, if p = src e then extCount n t.val (site (some e)) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [jump, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_option]
  simp [ext_site]

/-- 在任一半轴上，给定起点至多有一条入边。 -/
lemma ray (d : ℤ) (hd : d ≤ n) (P : Prop) [Decidable P] (f : ℤ → ℤ) :
    (∑ i : Fin n, if P ∧ d = (i.val : ℤ)+1 then f ((i.val : ℤ)+1) else 0) =
    if P ∧ 0 < d then f d else 0 := by
  split
  next h =>
    let i : Fin n := ⟨(d-1).toNat, by omega⟩
    have hi : d = (i.val : ℤ)+1 := by dsimp [i]; omega
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [if_pos ⟨h.1, hi⟩, ← hi]
    · intro j _ hji
      exact if_neg (by rintro ⟨_,hj⟩; apply hji; ext; omega)
  next h =>
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨hp, he⟩
    exact h ⟨hp, by omega⟩

lemma exit_cost (t : Fin (n+1)) (x y : ℤ) (hx : x ≤ n) (hy : -y ≤ n)
    (hp : ¬ bad (x,y)) :
    (∑ j : Index n, jump t (x,y) j * coeff n j) =
      (if bad (x+1,y) then extCount n t.val (x+1,y) else 0) +
      (if bad (x,y-1) then extCount n t.val (x,y-1) else 0) := by
  rw [jump_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [bad] at hp ⊢
  have east : (0 < x+1 ∧ y < 0) ↔ (x = 0 ∧ 0 < -y) := by omega
  have south : (0 < x ∧ y-1 < 0) ↔ (y = 0 ∧ 0 < x) := by omega
  simp only [src, site, Bool.false_eq_true, if_true, if_false, Prod.mk.injEq]
  congr 1
  · have hr := ray (-y) hy (x = 0) (fun d => extCount n t.val (1,-d))
    simp only [neg_eq_iff_eq_neg, neg_neg] at hr
    rw [hr]
    by_cases h : 0 < x+1 ∧ y < 0
    · rw [if_pos h, if_pos (east.mp h), (east.mp h).1, zero_add]
    · rw [if_neg h, if_neg (mt east.mpr h)]
  · have hr := ray x hx (y = 0) (fun d => extCount n t.val (d,-1))
    have comm (d : ℤ) : (x = d ∧ y = 0) ↔ (y = 0 ∧ x = d) := and_comm
    simp only [comm]
    rw [hr]
    by_cases h : 0 < x ∧ y-1 < 0
    · rw [if_pos h, if_pos (south.mp h), (south.mp h).1, zero_sub]
    · rw [if_neg h, if_neg (mt south.mpr h)]

/-- 离原点至多 n-k 步的合法点，剩下 k 步只会碰到已列入矩阵的入边。 -/
lemma ext_walks (n k : ℕ) (hk : k ≤ n) (x y : ℤ)
    (hx : x + k ≤ n) (hy : -y + k ≤ n) (hp : ¬ bad (x,y)) :
    extCount n k (x,y) = (walks k (x,y) : ℤ) := by
  induction k generalizing x y with
  | zero =>
    simp [extCount, entry_vanish _ _ 0 (Nat.zero_le _), walks]
  | succ k ih =>
    let t : Fin (n+1) := ⟨k, by omega⟩
    have step := ext_step t x y
    rw [exit_cost t x y (by omega) (by omega) hp] at step
    dsimp only [t] at step
    rw [step, walks]
    have west : ¬ bad (x-1,y) := by simp only [bad] at hp ⊢; omega
    have north : ¬ bad (x,y+1) := by simp only [bad] at hp ⊢; omega
    have legal (u v : ℤ) (hu : u + k ≤ n) (hv : -v + k ≤ n) :
        extCount n k (u,v) - (if bad (u,v) then extCount n k (u,v) else 0) =
          ((if bad (u,v) then 0 else walks k (u,v) : ℕ) : ℤ) := by
      split
      · simp
      next h => simp [ih (by omega) u v hu hv h]
    have he := legal (x+1) y (by omega) (by omega)
    have hs := legal x (y-1) (by omega) (by omega)
    rw [if_neg west, if_neg north, ih (by omega) _ _ (by omega) (by omega) west,
      ih (by omega) _ _ (by omega) (by omega) north]
    simp only [Nat.cast_add]
    linarith

lemma all_lengths (n : ℕ) : (a n : ℤ) = formula n := by
  have h := ext_walks n n le_rfl 0 0 (by simp) (by simp) (by simp [bad])
  have h0 := ext_site (Fin.last n) none
  exact h.symm.trans h0

end OMA.S_oeis_a060898_c2

open OMA.S_oeis_a060898_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060898_c2.main := by
  exact ⟨all_lengths, no_ratio⟩
