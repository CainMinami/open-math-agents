import OMAStatements.S_mo_70812_c2

namespace OMA.S_mo_70812_c2
open Matrix
variable {d q : ℕ}

private theorem limits_iff (a : Vec d) (b : ℤ) (z : Vec d) :
    limits a b z ↔ a ⬝ᵥ z ≤ b := by
  have step (i : Fin d) (hi : a i ≠ 0) (hl : ∀ j, i < j → a j = 0) :
      (let t := b - ∑ j : Fin d, if j < i then a j * z j else 0
       if 0 < a i then z i ≤ t / a i else -(t / (-a i)) ≤ z i) ↔
        a ⬝ᵥ z ≤ b := by
    have splitRow : a ⬝ᵥ z =
        (∑ j : Fin d, if j < i then a j * z j else 0) + a i * z i := by
      calc
        _ = ∑ j : Fin d, ((if j < i then a j * z j else 0) +
            (if j = i then a j * z j else 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          rcases lt_trichotomy j i with h | h | h
          · simp [h, h.ne]
          · simp [h]
          · simp [hl j h]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [splitRow]
    dsimp only
    split
    · rename_i hp
      rw [Int.le_ediv_iff_mul_le hp, mul_comm (z i)]
      omega
    · rename_i hn
      rw [neg_le, Int.le_ediv_iff_mul_le (by omega : 0 < -a i), neg_mul_neg,
        mul_comm (z i)]
      omega
  constructor
  · intro h
    by_cases hz : ∀ j, a j = 0
    · simpa [dotProduct, hz] using h.1 hz
    · let s := Finset.univ.filter fun j => a j ≠ 0
      have hs : s.Nonempty := by
        push Not at hz
        obtain ⟨j, hj⟩ := hz
        exact ⟨j, by simp [s, hj]⟩
      have hi := (Finset.mem_filter.mp (s.max'_mem hs)).2
      have hl : ∀ j, s.max' hs < j → a j = 0 := by
        intro j hj
        by_contra hne
        exact (not_le.mpr hj) (Finset.le_max' s j (by simp [s, hne]))
      exact (step _ hi hl).mp (h.2 _ hi hl)
  · intro h
    exact ⟨fun hz => by simpa [dotProduct, hz] using h,
      fun i hi hl => (step i hi hl).mpr h⟩

private theorem forward (A : Sq d) (z : Vec d) :
    A *ᵥ (back A *ᵥ z) = stride A • z := by
  unfold back stride
  rw [mulVec_mulVec]
  split
  · rename_i h
    rw [mul_adjugate, smul_mulVec, one_mulVec, abs_of_nonneg h]
  · rename_i h
    rw [mul_neg, mul_adjugate, neg_mulVec, smul_mulVec, one_mulVec,
      abs_of_neg (lt_of_not_ge h), neg_smul]

private theorem inverse (A : Sq d) (z : Vec d) :
    back A *ᵥ (A *ᵥ z) = stride A • z := by
  unfold back stride
  rw [mulVec_mulVec]
  split
  · rename_i h
    rw [adjugate_mul, smul_mulVec, one_mulVec, abs_of_nonneg h]
  · rename_i h
    rw [neg_mul, adjugate_mul, neg_mulVec, smul_mulVec, one_mulVec,
      abs_of_neg (lt_of_not_ge h), neg_smul]

private theorem domain (A : Sq d) (C : Matrix (Fin q) (Fin d) ℤ) (b : Vec q)
    (r z : Vec d) :
    (∀ j, limits ((C * back A) j) (b j - (C *ᵥ offset A r) j) z) ↔
      C *ᵥ oldIndex A r z ≤ b := by
  rw [oldIndex, mulVec_add, mulVec_mulVec]
  apply forall_congr'
  intro j
  rw [limits_iff, le_sub_iff_add_le, add_comm]
  rfl

private theorem image_eq (A : Sq d) (r z : Vec d) (hr : A *ᵥ offset A r = r) :
    A *ᵥ oldIndex A r z = newIndex A r z := by
  rw [oldIndex, mulVec_add, hr, forward, newIndex]

private theorem unique_pair (A : Sq d) (hd : 0 < stride A)
    (r z s w : Vec d) (hr : ∀ i, 0 ≤ r i ∧ r i < stride A)
    (hs : ∀ i, 0 ≤ s i ∧ s i < stride A)
    (h : newIndex A r z = newIndex A s w) : (r,z) = (s,w) := by
  have eq (i : Fin d) : r i + stride A * z i = s i + stride A * w i :=
    congrFun h i
  have hrs : r = s := by
    funext i
    have hi := congrArg (fun t => t % stride A) (eq i)
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (hr i).1 (hr i).2, Int.emod_eq_of_lt (hs i).1 (hs i).2] at hi
  subst s
  have : z = w := by
    funext i
    exact mul_left_cancel₀ hd.ne' (add_left_cancel (eq i))
  rw [this]

private theorem cover (A : Sq d) (hd : 0 < stride A)
    (C : Matrix (Fin q) (Fin d) ℤ) (b : Vec q) (x : Vec d) (hx : C *ᵥ x ≤ b) :
    ∃ r z, ranges A C b r z ∧ oldIndex A r z = x := by
  let r : Vec d := fun i => (A *ᵥ x) i % stride A
  let z : Vec d := fun i => (A *ᵥ x) i / stride A
  have hy : r + stride A • z = A *ᵥ x := by
    funext i
    exact Int.emod_add_mul_ediv _ _
  have hr : A *ᵥ (x - back A *ᵥ z) = r := by
    rw [mulVec_sub, forward, ← hy, add_sub_cancel_right]
  have ho : offset A r = x - back A *ᵥ z := by
    unfold offset
    rw [← hr, inverse]
    funext i
    exact Int.mul_ediv_cancel_left _ hd.ne'
  have he : oldIndex A r z = x := by
    rw [oldIndex, ho, sub_add_cancel]
  refine ⟨r, z, ⟨?_, by rw [ho, hr], (domain A C b r z).mpr (by rwa [he])⟩, he⟩
  intro i
  exact ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩

end OMA.S_mo_70812_c2

open OMA.S_mo_70812_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_70812_c2.main := by
  intro d q A ha C b
  have hd : 0 < stride A := abs_pos.mpr ha
  let g : {p : Vec d × Vec d // ranges A C b p.1 p.2} →
      {x : Vec d // C *ᵥ x ≤ b} := fun p =>
    ⟨oldIndex A p.val.1 p.val.2, (domain A C b _ _).mp p.property.2.2⟩
  have inj : Function.Injective g := by
    intro p t h
    apply Subtype.ext
    apply unique_pair A hd _ _ _ _ p.property.1 t.property.1
    rw [← image_eq A _ _ p.property.2.1, ← image_eq A _ _ t.property.2.1]
    exact congrArg (fun x => A *ᵥ x) (congrArg Subtype.val h)
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨r,z,hr,he⟩ := cover A hd C b x.val x.property
    exact ⟨⟨(r,z),hr⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective g ⟨inj, surj⟩
  refine ⟨e, fun p => ⟨rfl, image_eq A _ _ p.property.2.1⟩, ?_⟩
  intro f
  rw [← e.tsum_eq (fun x => f x.val (A *ᵥ x.val))]
  apply tsum_congr
  intro p
  exact congrArg (f (oldIndex A p.val.1 p.val.2)) (image_eq A _ _ p.property.2.1)
