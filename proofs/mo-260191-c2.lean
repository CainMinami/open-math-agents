import OMAStatements.S_mo_260191_c2

open OMA.S_mo_260191_c2

namespace PBIBDProof

variable {v b : ℕ} {S : PairPartition v}

/- 交数相等意味着可以按有序类对逐一匹配中间点，无需假设交换性。 -/
private theorem closed_of_scheme (h : Scheme S) : Coherent S := by
  classical
  refine ⟨h.2.1, ?_⟩
  intro A B hA hB p q hp
  let f (a : Fin v × Fin v) (y : Fin v) : Quotient S × Quotient S :=
    (Quotient.mk S (a.1,y), Quotient.mk S (y,a.2))
  have cards (c : Quotient S × Quotient S) :
      Fintype.card {y // f p y = c} = Fintype.card {y // f q y = c} := by
    obtain ⟨i,j⟩ := c
    obtain ⟨i,rfl⟩ := Quotient.exists_rep i
    obtain ⟨j,rfl⟩ := Quotient.exists_rep j
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    simpa only [f, Prod.mk.injEq, Quotient.eq, intersectionNumber] using h.2.2 p q hp i j
  let e (c : Quotient S × Quotient S) := Fintype.equivOfCardEq (cards c)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv (Equiv.ofFiberEquiv e)
  intro y
  have he := (Equiv.ofFiberEquiv_map e y).symm
  exact congrArg₂ (· * ·) (hA _ _ (Quotient.exact (congrArg Prod.fst he)))
    (hB _ _ (Quotient.exact (congrArg Prod.snd he)))

private noncomputable def indicator (S : PairPartition v) (i : Fin v × Fin v) : Mat v := by
  classical
  exact Matrix.of fun x y => if S.r (x,y) i then 1 else 0

private theorem indicator_on (i : Fin v × Fin v) : OnClasses S (indicator S i) := by
  classical
  intro p q hp
  have he : S.r p i ↔ S.r q i :=
    ⟨S.trans (S.symm hp), S.trans hp⟩
  simp only [indicator, Matrix.of_apply, Prod.mk.eta, he]

private theorem count_entry (i j p : Fin v × Fin v) :
    (indicator S i * indicator S j) p.1 p.2 = (intersectionNumber S i j p : ℝ) := by
  classical
  rw [Matrix.mul_apply, intersectionNumber, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : S.r (p.1,y) i <;> simp [indicator, h]

private theorem scheme_of_closed (hd : Homogeneous S) (h : Coherent S) : Scheme S := by
  refine ⟨hd, h.1, ?_⟩
  intro p q hp i j
  have he := h.2 _ _ (indicator_on i) (indicator_on j) p q hp
  rw [count_entry, count_entry] at he
  exact_mod_cast he

private theorem one_on (h : Stable S) : OnClasses S 1 := by
  intro p q hp
  simp only [Matrix.one_apply, h.1 p q hp]

/- 所有相容矩阵代数的交决定最粗的相容划分。在该划分上按类取常值的矩阵，
在每个更细的相容划分上也按类取常值，故乘积仍属于该交。 -/
private theorem balancer {D : Blocks v b} (h : Scheme S) (hf : Fits D S) :
    PairwiseHBalanced D := by
  let common (A : Mat v) := ∀ T : PairPartition v, Coherent T → Fits D T → OnClasses T A
  let U : PairPartition v := Setoid.ker (fun p : Fin v × Fin v =>
    fun A : {M : Mat v // common M} => A.val p.1 p.2)
  have useU {p q} (hp : U.r p q) (A : Mat v) (ha : common A) :
      A p.1 p.2 = A q.1 q.2 := congrFun hp ⟨A,ha⟩
  have coarse (T : PairPartition v) (ht : Coherent T) (ft : Fits D T)
      (p q) (hp : T.r p q) : U.r p q := by
    apply funext
    intro A
    exact A.property T ht ft p q hp
  have liftU (A : Mat v) (ha : OnClasses U A) : common A :=
    fun T ht ft p q hp => ha p q (coarse T ht ft p q hp)
  refine ⟨U, ⟨⟨?_, ?_⟩, ?_⟩, ?_, fun x y =>
    coarse S (closed_of_scheme h) hf _ _ (h.1 x y), coarse⟩
  · intro p q hp
    have he := useU hp 1 (fun _ ht _ => one_on ht.1)
    simp only [Matrix.one_apply] at he
    by_cases a : p.1 = p.2 <;> by_cases c : q.1 = q.2 <;> simp [a,c] at he ⊢
  · intro p q hp
    apply funext
    intro A
    apply useU hp A.val.transpose
    intro T ht ft a c hac
    exact A.property T ht ft a.swap c.swap (ht.1.2 a c hac)
  · intro A B hA hB p q hp
    apply useU hp
    exact fun T ht ft => ht.2 _ _ (liftU A hA T ht ft) (liftU B hB T ht ft)
  · intro p q hp
    let L : Mat v := Matrix.of fun x y => (concurrence D x y : ℝ)
    have he := useU hp L (fun T _ ft a c hac => congrArg Nat.cast (ft a c hac))
    simpa [L] using he

private def classSpace (S : PairPartition v) : Submodule ℝ (Mat v) where
  carrier := {A | OnClasses S A}
  zero_mem' := by intro p q _; rfl
  add_mem' := by
    intro A B hA hB p q hp
    exact congrArg₂ (· + ·) (hA p q hp) (hB p q hp)
  smul_mem' := by
    intro t A hA p q hp
    exact congrArg (t • ·) (hA p q hp)

/- 右乘 A 在类常值矩阵空间上为单射，故在有限维下为满射。
单位矩阵的原像必为给定的逆。 -/
private theorem inverse_on (hc : Coherent S) {A G : Mat v}
    (ha : OnClasses S A) (hg : A * G = 1) : OnClasses S G := by
  let f : classSpace S →ₗ[ℝ] classSpace S :=
    (LinearMap.mulRight ℝ A).restrict (fun B hb => hc.2 B A hb ha)
  have cancel (B : Mat v) : B * A * G = B := by rw [mul_assoc, hg, mul_one]
  have inj : Function.Injective f := by
    intro B C h
    have he : B.val * A = C.val * A := congrArg Subtype.val h
    apply Subtype.ext
    simpa only [cancel] using congrArg (fun M => M * G) he
  obtain ⟨B,hB⟩ := LinearMap.surjective_of_injective inj ⟨1,one_on hc.1⟩
  have he : B.val * A = 1 := congrArg Subtype.val hB
  have eq : B.val = G := by rw [← cancel B.val, he, one_mul]
  rw [← eq]
  exact B.property

private theorem statistical {D : Blocks v b} {k r : ℕ}
    (h : GeneralizedPBIBD D k r S) (G : Mat v) (hg : adjusted D k r * G = 1) :
    OnClasses S G ∧ OnClasses S (contrast G) := by
  have hc := closed_of_scheme h.2.1
  have ha : OnClasses S (adjusted D k r) := by
    intro p q hp
    simp only [adjusted, Matrix.of_apply, hc.1.1 p q hp, h.2.2 p q hp]
  have hi := inverse_on hc ha hg
  refine ⟨hi, ?_⟩
  intro p q hp
  have diag (x y : Fin v) : G x x = G y y := hi _ _ (h.2.1.1 x y)
  have rev : G p.2 p.1 = G q.2 q.1 := hi _ _ (hc.1.2 p q hp)
  simp only [contrast, Matrix.of_apply, diag p.1 q.1, diag p.2 q.2, hi p q hp, rev]

/- 在对称方案中，交换路径的两个端点后，仍能找到一个中间点，
使两步的共现次数依次与原来的相同。 -/
private theorem reversed {D : Blocks v b} (h : Scheme S) (hf : Fits D S)
    (hs : SymmetricScheme S) (x y z : Fin v) :
    ∃ w, concurrence D z w = concurrence D x y ∧
      concurrence D w x = concurrence D y z := by
  have he := h.2.2 _ _ (hs (x,z)) (x,y) (y,z)
  have pos : 0 < intersectionNumber S (x,y) (y,z) (x,z) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨y, S.refl _, S.refl _⟩⟩, inferInstance⟩
  rw [he] at pos
  obtain ⟨⟨w,hw,hw'⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact ⟨w, hf _ _ hw, hf _ _ hw'⟩

/- 八阶二面体群的差表 d(x,y) = x⁻¹y，旋转元素排在前面。每一行都是保持差的置换。 -/
private def d : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,1,2,3,4,5,6,7], ![3,0,1,2,7,4,5,6],
    ![2,3,0,1,6,7,4,5], ![1,2,3,0,5,6,7,4],
    ![4,7,6,5,0,3,2,1], ![5,4,7,6,1,0,3,2],
    ![6,5,4,7,2,1,0,3], ![7,6,5,4,3,2,1,0]]

private abbrev thin : PairPartition 8 := Setoid.ker (fun p => d p.1 p.2)

private def design : Blocks 8 10 :=
  ![{0,1,4,7}, {0,3,6,7}, {1,2,4,5}, {2,3,5,6}, {0,1,6,7},
    {0,3,5,6}, {1,2,4,7}, {2,3,4,5}, {0,2,5,7}, {1,3,4,6}]

private def levels : Fin 8 → ℕ := ![5,2,1,2,1,2,3,4]

private theorem preserves : ∀ x y z, d (d x y) (d x z) = d y z := by
  decide +kernel

private theorem thin_scheme : Scheme thin := by
  have diag : ∀ x, d x x = 0 := by decide
  have zero : ∀ x y, d x y = 0 ↔ x = y := by decide
  have inv (x y) : d y x = d (d x y) 0 := by rw [← diag x, preserves]
  have perm (x) : Function.Bijective (d x) := by
    apply (Fintype.bijective_iff_surjective_and_card (d x)).mpr
    have onto : ∀ x i, ∃ y, d x y = i := by decide +kernel
    exact ⟨onto x,rfl⟩
  refine scheme_of_closed ?_ ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    exact (diag x).trans (diag y).symm
  · rintro ⟨x,y⟩ ⟨u,w⟩ (he : d x y = d u w)
    exact (zero x y).symm.trans (by rw [he, zero])
  · rintro ⟨x,y⟩ ⟨u,w⟩ (he : d x y = d u w)
    change d y x = d w u
    rw [inv x y, inv u w, he]
  · intro A B hA hB
    have normalize (x z) : (A * B) x z = (A * B) 0 (d x z) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Fintype.sum_equiv (Equiv.ofBijective (d x) (perm x))
      intro y
      have a : A x y = A 0 (d x y) := by
        apply hA (x,y) (0,d x y)
        change d x y = d 0 (d x y)
        rw [← diag x, preserves]
      have b' : B y z = B (d x y) (d x z) :=
        hB (y,z) (d x y,d x z) (preserves x y z).symm
      exact congrArg₂ (· * ·) a b'
    rintro ⟨x,y⟩ ⟨u,w⟩ (he : d x y = d u w)
    exact (normalize x y).trans ((congrArg ((A * B) 0) he).trans (normalize u w).symm)

private theorem design_fits : Fits design thin := by
  have h : ∀ x y, concurrence design x y = levels (d x y) := by
    decide +kernel
  intro p q hp
  rw [h, h, show d p.1 p.2 = d q.1 q.2 from hp]

/- 路径 0 → 4 → 1 的共现次数依次为 1、4。从 1 到 0 无法按此顺序实现。 -/
private theorem outside :
    ¬ ∃ T : PairPartition 8, GeneralizedPBIBD design 4 5 T ∧ SymmetricScheme T := by
  rintro ⟨T,h,hs⟩
  have impossible : ¬ ∃ w, concurrence design 1 w = concurrence design 0 4 ∧
      concurrence design w 0 = concurrence design 4 1 := by decide +kernel
  exact impossible (reversed h.2.1 h.2.2 hs 0 4 1)

end PBIBDProof

open PBIBDProof

theorem OMA.solution : type_of% @OMA.S_mo_260191_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v b k r D hr
    constructor
    · rintro ⟨S, _, h, hf⟩
      exact balancer h hf
    · rintro ⟨S, hc, hf, hd, _⟩
      exact ⟨S, hr, scheme_of_closed hd hc, hf⟩
  · intro v b k r D S h G hg
    exact statistical h G hg
  · refine ⟨8, 10, 4, 5, design, thin, by decide, by decide,
      ⟨?_, thin_scheme, design_fits⟩, ?_, outside⟩
    · unfold Regular
      decide +kernel
    · decide +kernel
