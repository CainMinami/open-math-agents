import OMAReductions.R_mse_100293_c2_R1_H2_R1

-- Reduction mse-100293-c2.R1.H2.R1.H2.R1
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/453eef3c431d13409b614c21b06aef92c05600f6/reductions/mse-100293-c2.R1.H2.R1.lean
-- Original statement credited to @Genbox. The first window formulation
-- in R1 is due to @minimumnz. Apache-2.0.
--
-- Three geometric problems from the linear relations among orientation
-- indicators. Each enlargement conclusion remains open. The action of
-- translation kernels is as in the companion step R1.H2.R1.H1.
-- Filters are finitely supported integer kernels on the translation lattice.
-- In H1 the exchange is in a rational linear span only. It need not be
-- the difference of two legal tilings, even on a single window.

open OMA.S_mse_100293_c2 Finset Function

namespace OMA.R_mse_100293_c2_R1_H2_R1_H2_R1

/-- A fixed pair of orientations admits the elementary exchange. On each
finite window one may add the j-mask in the i-column and subtract the i-mask
in the j-column, leaving the other two columns unchanged, in the rational
span of translates of the filtered array. The same pair works after every
nonzero filter, including every single directional difference. -/
def H1 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      let A := fun i x => if a i x then (1 : ℤ) else 0
      let F := fun (w : AddMonoidAlgebra ℤ (ℤ × ℤ)) (f : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) =>
        ∑ d ∈ w.coeff.support, w.coeff d * f (x-d)
      ∃ i j : Fin 4, i ≠ j ∧
        ∀ w : AddMonoidAlgebra ℤ (ℤ × ℤ), w ≠ 0 → ∀ D : Finset (ℤ × ℤ),
          let B := fun z : Fin 4 × ↥D =>
            ((if z.1 = i then (∑ p : ↥P, if z.2.val = rot90^[j.val] p.val then (1 : ℤ) else 0)
              else 0) -
            (if z.1 = j then (∑ p : ↥P, if z.2.val = rot90^[i.val] p.val then (1 : ℤ) else 0)
              else 0) : ℤ)
          (fun z => (B z : ℚ)) ∈ Submodule.span ℚ (Set.range
            (fun (x : ℤ × ℤ) (z : Fin 4 × ↥D) => (F w (A z.1) (x+z.2.val) : ℚ)))) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

/-- Every pair of columns has independent translates over the integers.
Each third column is nonetheless linked to each pair by a three-term
convolution equation, with all three filters nonzero. -/
def H2 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      let A := fun i x => if a i x then (1 : ℤ) else 0
      let F := fun (w : AddMonoidAlgebra ℤ (ℤ × ℤ)) (f : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) =>
        ∑ d ∈ w.coeff.support, w.coeff d * f (x-d)
      ∀ i j : Fin 4, i ≠ j →
        (∀ u v, F u (A i) = F v (A j) → u = 0 ∧ v = 0) ∧
        ∀ k, k ≠ i → k ≠ j → ∃ u v w, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
          F u (A k) = F v (A i) + F w (A j)) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

/-- One common image with independent translates. Nonzero filters take
at least three columns to this same image and any remaining column to zero. -/
def H3 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      let A := fun i x => if a i x then (1 : ℤ) else 0
      let F := fun (w : AddMonoidAlgebra ℤ (ℤ × ℤ)) (f : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) =>
        ∑ d ∈ w.coeff.support, w.coeff d * f (x-d)
      ∃ (b : (ℤ × ℤ) → ℤ) (c : Fin 4 → AddMonoidAlgebra ℤ (ℤ × ℤ)),
        (∀ w, w ≠ 0 → F w b ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
        (∀ i, F (c i) (A i) = b ∨ F (c i) (A i) = 0) ∧
        ∀ i j, i ≠ j → F (c i) (A i) = b ∨ F (c j) (A j) = b) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

/-! Separating a missing exchange by an integral linear statistic. -/

lemma integer_dot {I : Type} [Fintype I] (f : (I → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (n : ℕ) (c : I → ℤ), n ≠ 0 ∧ ∀ v : I → ℤ,
      (↑(∑ i, c i * v i) : ℚ) = n * f (fun i => (v i : ℚ)) := by
  classical
  let a := fun i : I => f (Pi.single i 1)
  let d := fun i => (a i).den
  let n := ∏ i, d i
  let c := fun i : I => ((∏ j ∈ univ.erase i, d j : ℕ) : ℤ) * (a i).num
  refine ⟨n,c,prod_ne_zero_iff.mpr (fun i _ => Rat.den_ne_zero _),?_⟩
  have coef (i : I) : (c i : ℚ) = n * a i := by
    have e : n = (∏ j ∈ univ.erase i, d j) * d i :=
      (prod_erase_mul _ _ (mem_univ i)).symm
    rw [e,Nat.cast_mul,mul_assoc]
    simp only [c,Int.cast_mul,Int.cast_natCast,d,Rat.den_mul_eq_num]
  intro v
  have h (w : I → ℚ) : f w = ∑ i, a i * w i := by
    calc
      _ = f (∑ i, w i • Pi.single i (1 : ℚ)) := by
        congr 1
        simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using (univ_sum_single w).symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,a,mul_comm]
  rw [h,Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul,coef,mul_assoc]

lemma separation {I X : Type} [Fintype I] (B : I → ℤ) (s : X → I → ℤ)
    (h : (fun z => (B z : ℚ)) ∉ Submodule.span ℚ
      (Set.range (fun x z => (s x z : ℚ)))) :
    ∃ c : I → ℤ, (∀ x, ∑ i, c i * s x i = 0) ∧ ∑ i, c i * B i ≠ 0 := by
  obtain ⟨f,nz,eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨n,c,hn,e⟩ := integer_dot f
  refine ⟨c,fun x => ?_,?_⟩
  · have h0 : f (fun z => (s x z : ℚ)) = 0 := by
      change f (fun z => (s x z : ℚ)) ∈ (⊥ : Submodule ℚ ℚ)
      rw [← eq]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self x))
    apply Int.cast_injective (α:=ℚ)
    rw [e,h0,mul_zero,Int.cast_zero]
  · intro he
    have neq := mul_ne_zero (Nat.cast_ne_zero (R:=ℚ) |>.mpr hn) nz
    rw [← e,he,Int.cast_zero] at neq
    exact neq rfl

/-! Elimination over an integral domain. We never divide a placement array. -/

section Elimination
variable {K V : Type} [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V]

lemma one_axis (a : Fin 4 → V)
    (gen : ∀ i j : Fin 4, i ≠ j → ∀ k, ∃ p q r : K, p ≠ 0 ∧
      p • a k = q • a i + r • a j)
    (i j : Fin 4) (ij : i ≠ j) (b d : K) (nb : b ≠ 0) (rel : b • a i = d • a j) :
    ∀ k, ∃ p q : K, p ≠ 0 ∧ p • a k = q • a j := by
  intro k
  obtain ⟨p,q,r,np,eq⟩ := gen i j ij k
  refine ⟨b*p,q*d+b*r,mul_ne_zero nb np,?_⟩
  rw [mul_smul,eq,smul_add,smul_comm b q,rel,add_smul,mul_smul,mul_smul]

/-- If every two columns have a witness row independent of the cover
row on those columns, then any two columns span all four after clearing
denominators. Eliminate the remaining fourth orientation first. -/
lemma determinant_rows (a : Fin 4 → V) (F : Fin 4 → K)
    (base : ∑ i, F i • a i = 0)
    (compare : ∀ i j : Fin 4, i ≠ j → ∃ C : Fin 4 → K,
      (∑ k, C k • a k) = 0 ∧ C i * F j ≠ C j * F i) :
    ∀ i j : Fin 4, i ≠ j → ∀ k, ∃ p q r : K, p ≠ 0 ∧
      p • a k = q • a i + r • a j := by
  intro i j ij k
  by_cases ki : k = i
  · subst k
    exact ⟨1,1,0,one_ne_zero,by simp⟩
  by_cases kj : k = j
  · subst k
    exact ⟨1,0,1,one_ne_zero,by simp⟩
  have fourth : ∀ x y z : Fin 4, ∃ l : Fin 4, l ≠ x ∧ l ≠ y ∧ l ≠ z := by decide
  obtain ⟨l,li,lj,lk⟩ := fourth i j k
  obtain ⟨C,hc,nz⟩ := compare k l (Ne.symm lk)
  let D := fun z => F l * C z - C l * F z
  have dz : D l = 0 := by simp [D,mul_comm]
  have dk : D k ≠ 0 := sub_ne_zero.mpr (by rw [mul_comm (F l)]; exact nz)
  have row : ∑ z, D z • a z = 0 := by
    simp only [D,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,hc,base,smul_zero,sub_self]
  have all : (univ : Finset (Fin 4)) = {k,i,j,l} := by
    symm
    apply eq_univ_of_card
    simp [Fintype.card_fin,ki,kj,ij,Ne.symm li,Ne.symm lj,Ne.symm lk]
  rw [all,sum_insert (by simp [ki,kj,Ne.symm lk]),sum_insert (by simp [ij,Ne.symm li]),
    sum_insert (by simp [Ne.symm lj]),sum_singleton,dz,zero_smul,add_zero] at row
  refine ⟨D k,-D i,-D j,dk,?_⟩
  rw [neg_smul,neg_smul,← neg_add]
  exact eq_neg_of_add_eq_zero_left row

lemma common_image (a : Fin 4 → V)
    (gen : ∀ i j : Fin 4, i ≠ j → ∀ k, ∃ p q r : K, p ≠ 0 ∧
      p • a k = q • a i + r • a j)
    (live : ∃ i, ∀ p : K, p ≠ 0 → p • a i ≠ 0)
    (j : Fin 4) (axis : ∀ k, ∃ p q : K, p ≠ 0 ∧ p • a k = q • a j) :
    ∃ (b : V) (c : Fin 4 → K),
      (∀ w : K, w ≠ 0 → w • b ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
      (∀ i, c i • a i = b ∨ c i • a i = 0) ∧
      ∀ i l, i ≠ l → c i • a i = b ∨ c l • a l = b := by
  classical
  obtain ⟨k,hk⟩ := live
  choose p q np eq using axis
  have hj (w : K) (nw : w ≠ 0) : w • a j ≠ 0 := by
    intro h
    apply hk (w*p k) (mul_ne_zero nw (np k))
    rw [mul_smul,eq,smul_comm,h,smul_zero]
  let u := fun i => if q i = 0 then (1 : K) else q i
  have nz (i : Fin 4) : u i ≠ 0 := by
    unfold u
    split
    · exact one_ne_zero
    · assumption
  let m := ∏ i, u i
  let v := fun i : Fin 4 => ∏ l ∈ univ.erase i, u l
  have mn : m ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nz i
  have vn (i : Fin 4) : v i ≠ 0 := prod_ne_zero_iff.mpr fun l _ => nz l
  have image (i : Fin 4) (h : q i ≠ 0) : (v i * p i) • a i = m • a j := by
    have vi : v i * u i = m := prod_erase_mul _ _ (mem_univ i)
    rw [mul_smul,eq,← mul_smul,← vi,show u i = q i from if_neg h]
  refine ⟨m • a j,fun i => v i * p i,fun w nw => ?_,
    fun i => mul_ne_zero (vn i) (np i),fun i => ?_,fun i l il => ?_⟩
  · rw [← mul_smul]
    exact hj _ (mul_ne_zero nw mn)
  · by_cases h : q i = 0
    · right
      rw [mul_smul,eq,h,zero_smul,smul_zero]
    · exact Or.inl (image i h)
  · by_cases h : q i = 0
    · right
      apply image
      intro h'
      obtain ⟨r,s,t,nr,e⟩ := gen i l il j
      apply hj ((p i * p l) * r) (mul_ne_zero (mul_ne_zero (np i) (np l)) nr)
      have zi : (p i * p l) • a i = 0 := by
        rw [mul_comm,mul_smul,eq,h,zero_smul,smul_zero]
      have zl : (p i * p l) • a l = 0 := by
        rw [mul_smul,eq,h',zero_smul,smul_zero]
      rw [mul_smul,e,smul_add,smul_comm _ s,zi,smul_comm _ t,zl,smul_zero,smul_zero,add_zero]
    · exact Or.inl (image i h)

lemma alternatives (a : Fin 4 → V)
    (gen : ∀ i j : Fin 4, i ≠ j → ∀ k, ∃ p q r : K, p ≠ 0 ∧
      p • a k = q • a i + r • a j)
    (live : ∃ i, ∀ p : K, p ≠ 0 → p • a i ≠ 0) :
    (∀ i j : Fin 4, i ≠ j →
      (∀ u v : K, u • a i = v • a j → u = 0 ∧ v = 0) ∧
      ∀ k, k ≠ i → k ≠ j → ∃ u v w : K, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
        u • a k = v • a i + w • a j) ∨
    (∃ (b : V) (c : Fin 4 → K),
      (∀ w : K, w ≠ 0 → w • b ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
      (∀ i, c i • a i = b ∨ c i • a i = 0) ∧
      ∀ i l, i ≠ l → c i • a i = b ∨ c l • a l = b) := by
  by_cases h : ∀ i j : Fin 4, i ≠ j → ∀ u v : K, u • a i = v • a j → u = 0
  · left
    intro i j ij
    refine ⟨fun p q e => ⟨h i j ij p q e,h j i (Ne.symm ij) q p e.symm⟩,?_⟩
    intro k ki kj
    obtain ⟨p,q,r,np,e⟩ := gen i j ij k
    refine ⟨p,q,r,np,?_,?_,e⟩
    · intro z
      rw [z,zero_smul,zero_add] at e
      exact np (h _ _ kj p r e)
    · intro z
      rw [z,zero_smul,add_zero] at e
      exact np (h _ _ ki p q e)
  · right
    push Not at h
    obtain ⟨i,j,ij,p,q,e,ne⟩ := h
    exact common_image a gen live j (one_axis a gen i j ij p q ne e)

end Elimination

section Lattice

variable [Module (AddMonoidAlgebra ℤ (ℤ × ℤ)) ((ℤ × ℤ) → ℤ)]

lemma lattice_filter
    (shift : ∀ (d : ℤ × ℤ) (n : ℤ) (u : (ℤ × ℤ) → ℤ) x,
      ((AddMonoidAlgebra.single d n) • u) x = n * u (x-d))
    (p : AddMonoidAlgebra ℤ (ℤ × ℤ)) (a : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) :
    (∑ d ∈ p.coeff.support, p.coeff d * a (x-d)) = (p • a) x := by
  have e : ∑ d ∈ p.coeff.support, AddMonoidAlgebra.single d (p.coeff d) = p :=
    AddMonoidAlgebra.sum_coeff_single p
  conv => rhs; rw [← e]
  rw [sum_smul,Finset.sum_apply]
  exact sum_congr rfl fun d _ => (shift d _ a x).symm

lemma shift_nonzero
    (shift : ∀ (d : ℤ × ℤ) (n : ℤ) (u : (ℤ × ℤ) → ℤ) x,
      ((AddMonoidAlgebra.single d n) • u) x = n * u (x-d)) :
    ∃ w : AddMonoidAlgebra ℤ (ℤ × ℤ), w ≠ 0 ∧ w • (fun _ : ℤ × ℤ => (1 : ℤ)) = 0 := by
  let a : (ℤ × ℤ) → ℤ := fun z => if z = 0 then 1 else 0
  let w := AddMonoidAlgebra.single (0 : ℤ × ℤ) (1 : ℤ) -
    AddMonoidAlgebra.single ((1,0) : ℤ × ℤ) (1 : ℤ)
  refine ⟨w,?_,?_⟩
  · intro hw
    have z : (w • a) 0 = 0 := by rw [hw,zero_smul]; rfl
    simp [w,sub_smul,shift,a] at z
  · funext x
    simp [w,sub_smul,shift]

/-- The negative sign on the atom index converts a dot product with a
translated pattern into a convolution. The same statistic distinguishes
the two cross-products at the origin. Multiplying by the chosen filter
keeps their difference nonzero because the kernel ring is a domain. -/
lemma failure_row
    (shift : ∀ (d : ℤ × ℤ) (n : ℤ) (u : (ℤ × ℤ) → ℤ) x,
      ((AddMonoidAlgebra.single d n) • u) x = n * u (x-d))
    (a : Fin 4 → (ℤ × ℤ) → ℤ) (F : Fin 4 → AddMonoidAlgebra ℤ (ℤ × ℤ))
    (δ : (ℤ × ℤ) → ℤ) (i j : Fin 4)
    (w : AddMonoidAlgebra ℤ (ℤ × ℤ)) (nw : w ≠ 0) (D : Finset (ℤ × ℤ))
    (miss : (fun z : Fin 4 × ↥D =>
      (((if z.1 = i then (F j • δ) z.2.val else 0) -
        (if z.1 = j then (F i • δ) z.2.val else 0) : ℤ) : ℚ)) ∉
      Submodule.span ℚ (Set.range fun (x : ℤ × ℤ) (z : Fin 4 × ↥D) =>
        ((w • a z.1) (x+z.2.val) : ℚ))) :
    ∃ C : Fin 4 → AddMonoidAlgebra ℤ (ℤ × ℤ),
      (∑ k, C k • a k) = 0 ∧ C i * F j ≠ C j * F i := by
  let B := fun z : Fin 4 × ↥D =>
    (if z.1 = i then (F j • δ) z.2.val else 0) -
    (if z.1 = j then (F i • δ) z.2.val else 0)
  let s := fun (x : ℤ × ℤ) (z : Fin 4 × ↥D) => (w • a z.1) (x+z.2.val)
  obtain ⟨c,hc,nc⟩ := separation B s miss
  let C := fun k : Fin 4 => ∑ d : ↥D, AddMonoidAlgebra.single (-d.val) (c (k,d))
  have dot (k : Fin 4) (b : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) :
      (C k • b) x = ∑ d : ↥D, c (k,d) * b (x+d.val) := by
    simp only [C,sum_smul,Finset.sum_apply,shift,sub_neg_eq_add]
  refine ⟨fun k => C k * w,?_,?_⟩
  · funext x
    have hx := hc x
    rw [Fintype.sum_prod_type] at hx
    simp only [Finset.sum_apply,mul_smul,dot,Pi.zero_apply]
    exact hx
  · intro bad
    have eq : C i * F j = C j * F i := mul_right_cancel₀ nw (by
      rw [mul_right_comm _ _ w,mul_right_comm (C j) _ w]
      exact bad)
    have e : ((C i * F j) • δ) 0 = ((C j * F i) • δ) 0 := by rw [eq]
    simp only [mul_smul,dot,zero_add] at e
    apply nc
    rw [Fintype.sum_prod_type]
    simp only [B,mul_sub,sum_sub_distrib,mul_ite,mul_zero]
    rw [Finset.sum_comm,Finset.sum_comm (s:=(univ : Finset (Fin 4)))]
    simp only [Fintype.sum_ite_eq',e,sub_self]

lemma live_column
    (shift : ∀ (d : ℤ × ℤ) (n : ℤ) (u : (ℤ × ℤ) → ℤ) x,
      ((AddMonoidAlgebra.single d n) • u) x = n * u (x-d))
    (a : Fin 4 → (ℤ × ℤ) → Bool)
    (high : ∀ D : Finset (ℤ × ℤ), ∃ i : Fin 4, ∀ c : (ℤ × ℤ) → ℤ,
      (∃ d ∈ D, c d ≠ 0) → ∃ x y : ℤ × ℤ,
        (∑ d ∈ D, if a i (x-d) then c d else 0) ≠
        ∑ d ∈ D, if a i (y-d) then c d else 0) :
    ∃ i, ∀ p : AddMonoidAlgebra ℤ (ℤ × ℤ), p ≠ 0 →
      p • (fun x : ℤ × ℤ => if a i x then (1 : ℤ) else 0) ≠ 0 := by
  classical
  by_contra miss
  push Not at miss
  choose f nz zero using miss
  let D := univ.biUnion fun k => (f k).coeff.support
  obtain ⟨i,full⟩ := high D
  have sub : (f i).coeff.support ⊆ D :=
    fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have nn : (f i).coeff ≠ 0 := fun e => nz i (AddMonoidAlgebra.ext e)
  obtain ⟨d,hd⟩ := Finsupp.support_nonempty_iff.mpr nn
  have z (x : ℤ × ℤ) : (∑ y ∈ D, if a i (x-y) then (f i).coeff y else 0) = 0 := by
    rw [← sum_subset sub (by
      intro y _ hy
      have zy := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hy)
      simp [zy])]
    have eq := lattice_filter shift (f i)
      (fun t : ℤ × ℤ => if a i t then (1 : ℤ) else 0) x
    rw [zero,Pi.zero_apply] at eq
    simpa only [mul_ite,mul_one,mul_zero] using eq
  obtain ⟨x,y,ne⟩ := full (f i).coeff ⟨d,sub hd,Finsupp.mem_support_iff.mp hd⟩
  exact ne ((z x).trans (z y).symm)

end Lattice

lemma exact_array {P : Finset (ℤ × ℤ)}
    (loc : ∀ W : Finset (ℤ × ℤ), ∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      ∀ x ∈ W, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) :
    ∃ a : Fin 4 → (ℤ × ℤ) → Bool, ∀ x, ∃! z : Fin 4 × ↥P,
      a z.1 (x-rot90^[z.1.val] z.2.val) = true := by
  classical
  choose b cover using loc
  let g := fun (W : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (i : Fin 4) => b W i x
  obtain ⟨u,h⟩ := rado_selection (β:=fun _ : ℤ × ℤ => Fin 4 → Bool) g
  let a := fun i x => u x i
  refine ⟨a,fun x => ?_⟩
  let pos := fun z : Fin 4 × ↥P => x-rot90^[z.1.val] z.2.val
  obtain ⟨W,hw,eq⟩ := h (insert x (univ.image pos))
  have same (z : Fin 4 × ↥P) : a z.1 (pos z) = b W z.1 (pos z) :=
    congrFun (eq _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ z)))) _
  change ∃! z : Fin 4 × ↥P, a z.1 (pos z) = true
  simp only [same]
  exact cover W x (hw (mem_insert_self _ _))

theorem main : H1 → H2 → H3 → OMA.R_mse_100293_c2_R1_H2_R1.H2 := by
  intro exchanges two one P poly loc high
  classical
  obtain ⟨a,ha⟩ := exact_array loc
  let A := fun i x => if a i x then (1 : ℤ) else 0
  let shifts : Multiplicative (ℤ × ℤ) →* Module.End ℤ ((ℤ × ℤ) → ℤ) := {
    toFun := fun v => {
      toFun := fun f x => f (x-v.toAdd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    map_one' := by
      ext f x
      exact congrArg f (sub_zero x)
    map_mul' := by
      intro v w
      ext f x
      exact congrArg f (sub_sub x v.toAdd w.toAdd).symm }
  let ρ := (AddMonoidAlgebra.lift ℤ _ (ℤ × ℤ)) shifts
  let _ : Module (AddMonoidAlgebra ℤ (ℤ × ℤ)) ((ℤ × ℤ) → ℤ) :=
    Module.compHom _ ρ.toRingHom
  have shift (d : ℤ × ℤ) (n : ℤ) (u : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) :
      ((AddMonoidAlgebra.single d n) • u) x = n * u (x-d) := by
    change ρ (AddMonoidAlgebra.single d n) u x = _
    rw [show ρ = (AddMonoidAlgebra.lift ℤ _ (ℤ × ℤ)) shifts from rfl,
      AddMonoidAlgebra.lift_single,LinearMap.smul_apply,Pi.smul_apply,zsmul_eq_mul]
    rfl
  have fil (p : AddMonoidAlgebra ℤ (ℤ × ℤ)) (u : (ℤ × ℤ) → ℤ) :
      (fun x : ℤ × ℤ => ∑ d ∈ p.coeff.support, p.coeff d * u (x-d)) = p • u :=
    funext (lattice_filter shift p u)
  have live : ∃ i, ∀ p : AddMonoidAlgebra ℤ (ℤ × ℤ), p ≠ 0 → p • A i ≠ 0 := by
    apply live_column shift a
    intro D
    obtain ⟨W,test⟩ := high D
    obtain ⟨i,j,_,yes⟩ := test a (fun x _ => ha x)
    refine ⟨i,fun c dc => ?_⟩
    obtain ⟨x,_,y,_,ne⟩ := yes i (Or.inl rfl) c dc
    exact ⟨x,y,ne⟩

  let F := fun i : Fin 4 => ∑ p : ↥P, AddMonoidAlgebra.single
    (rot90^[i.val] p.val) (1 : ℤ)
  let δ := fun x : ℤ × ℤ => if x = 0 then (1 : ℤ) else 0
  have fi (i : Fin 4) (x : ℤ × ℤ) :
      (F i • δ) x = ∑ p : ↥P, if x = rot90^[i.val] p.val then (1 : ℤ) else 0 := by
    simp only [F,sum_smul,Finset.sum_apply,shift,one_mul,δ,sub_eq_zero]
  have cov : ∑ k, F k • A k = (fun _ : ℤ × ℤ => (1 : ℤ)) := by
    funext x
    simp only [Finset.sum_apply,F,sum_smul,shift,one_mul,A]
    rw [← Fintype.sum_prod_type (fun z : Fin 4 × ↥P =>
       if a z.1 (x-rot90^[z.1.val] z.2.val) then (1 : ℤ) else 0)]
    obtain ⟨z,hz,only⟩ := ha x
    rw [Fintype.sum_eq_single z (fun y yne => if_neg (mt (only y) yne)),if_pos hz]

  by_cases h : ∃ i j : Fin 4, i ≠ j ∧
      ∀ w : AddMonoidAlgebra ℤ (ℤ × ℤ), w ≠ 0 → ∀ D : Finset (ℤ × ℤ),
        (fun z : Fin 4 × ↥D =>
          (((if z.1 = i then (F j • δ) z.2.val else 0) -
            (if z.1 = j then (F i • δ) z.2.val else 0) : ℤ) : ℚ)) ∈
        Submodule.span ℚ (Set.range fun (x : ℤ × ℤ) (z : Fin 4 × ↥D) =>
          ((w • A z.1) (x+z.2.val) : ℚ))
  · obtain ⟨i,j,ij,e⟩ := h
    apply exchanges P poly
    refine ⟨a,ha,i,j,ij,fun w nw D => ?_⟩
    have z := e w nw D
    simp only [fi] at z
    simpa only [← lattice_filter shift] using z

  -- Failure at some window of each pair supplies a row admitting
  -- elimination against the coverage row at that pair of columns.
  obtain ⟨d,nd,d0⟩ := shift_nonzero shift
  have base : ∑ k, (d*F k) • A k = 0 := by
    simp only [mul_smul,← Finset.smul_sum,cov,d0]
  have comp (i j : Fin 4) (ij : i ≠ j) : ∃ C : Fin 4 → AddMonoidAlgebra ℤ (ℤ × ℤ),
      (∑ k, C k • A k) = 0 ∧ C i * (d*F j) ≠ C j * (d*F i) := by
    have no := fun e => h ⟨i,j,ij,e⟩
    obtain ⟨w,bad⟩ := not_forall.mp no
    obtain ⟨nw,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨D,miss⟩ := not_forall.mp bad
    obtain ⟨C,row,neq⟩ := failure_row shift A F δ i j w nw D miss
    refine ⟨C,row,fun eq => neq (mul_left_cancel₀ nd ?_)⟩
    rw [mul_left_comm d (C i),mul_left_comm d (C j)]
    exact eq
  have gen := determinant_rows A (fun k => d*F k) base comp
  rcases alternatives A gen live with pairs | single
  · apply two P poly
    refine ⟨a,ha,?_⟩
    dsimp only
    simpa only [← fil] using pairs
  · apply one P poly
    refine ⟨a,ha,?_⟩
    dsimp only
    simpa only [← fil] using single

end OMA.R_mse_100293_c2_R1_H2_R1_H2_R1
