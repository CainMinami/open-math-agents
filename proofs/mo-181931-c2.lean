import OMAStatements.S_mo_181931_c2

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_181931_c2

namespace OMA.MO181931
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {m n p q : ℕ}

lemma square (A : Mat n n R) : localDet A = A.det := by
  simp [localDet]

lemma detRes (f : R →+* S) (A : Mat m n R) :
    f (localDet A) = localDet (A.map f) := by
  by_cases h : m = n
  · subst m
    rw [square, square, f.map_det]
    rfl
  · simp [localDet, h]

lemma detProd (h : m = n) (k : n = p) (A : Mat m n R) (B : Mat n p R) :
    localDet (A * B) = localDet A * localDet B := by
  subst m
  subst p
  rw [square, square, square, Matrix.det_mul]

lemma detBlock (h : m = n) (k : p = q) (A : Mat m n R) (B : Mat p q R) (b : Mat m q R) :
    localDet (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A b 0 B)) = localDet A * localDet B := by
  subst m
  subst p
  rw [square, square, square, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

variable {X : Scheme.{0}} {U T : Charts X} {r s : X → ℕ}

lemma sameRank (E : Bundle U r) {i j : X} {V : X.Opens} (hv : V ≠ ⊥)
    (hi : V ≤ U.u i) (hj : V ≤ U.u j) : r i = r j := by
  by_contra h
  apply hv
  apply eq_bot_iff.mpr
  intro x hx
  exact (h ((E.constRank i x (hi hx)).symm.trans (E.constRank j x (hj hx)))).elim

def detLine (E : Bundle U r) : Line U where
  g i j := localDet (E.g i j)
  diag i := by rw [E.diag, square, Matrix.det_one]
  cocycle i j k V hi hj hk := by
    by_cases hv : V = ⊥
    · subst V
      exact Subsingleton.elim _ _
    rw [detRes, detRes, detRes, ← detProd (sameRank E hv hi hj) (sameRank E hv hj hk),
      E.cocycle i j k V hi hj hk]

lemma inPic {z : FreeAbelianGroup (LGen X)} (h : PicRel X z) :
    (QuotientAddGroup.mk' (picRelations X)) z = 0 :=
  (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.subset_closure h)

lemma detIso (E : Bundle U r) (F : Bundle T r)
    (W : Charts X) (u : ∀ i, W.u i ≤ U.u i) (t : ∀ i, W.u i ≤ T.u i)
    (a : ∀ i, Mat (r i) (r i) (Sec X (W.u i))) (ha : ∀ i, IsUnit (a i))
    (comm : ∀ i j,
      (res (show W.u i ⊓ W.u j ≤ W.u i from inf_le_left)).mapMatrix (a i) *
        (E.g i j).map (res (inf_le_inf (u i) (u j))) =
      (F.g i j).map (res (inf_le_inf (t i) (t j))) *
        (res (show W.u i ⊓ W.u j ≤ W.u j from inf_le_right)).mapMatrix (a j)) :
    picClass (detLine E) = picClass (detLine F) := by
  apply sub_eq_zero.mp
  unfold picClass
  rw [← map_sub]
  apply inPic
  refine PicRel.iso _ _ W u t (fun i => (a i).det)
    (fun i => (ha i).map Matrix.detMonoidHom) ?_
  intro i j
  dsimp only [detLine]
  by_cases hv : W.u i ⊓ W.u j = ⊥
  · have hsub : Subsingleton (Sec X (W.u i ⊓ W.u j)) := by rw [hv]; infer_instance
    exact Subsingleton.elim _ _
  have hij := sameRank E hv (inf_le_left.trans (u i)) (inf_le_right.trans (u j))
  have he := congrArg localDet (comm i j)
  rw [detProd rfl hij, detProd hij rfl, square, square] at he
  rw [RingHom.map_det, RingHom.map_det, detRes, detRes]
  exact he

lemma detExt (A : Bundle U r) (B : Bundle U s) (E : Bundle U (r + s))
    (block : ∀ i j, ∃ b : Mat (r i) (s j) (Sec X (U.u i ⊓ U.u j)),
      E.g i j = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A.g i j) b 0 (B.g i j))) :
    picClass (detLine E) = picClass (detLine A) + picClass (detLine B) := by
  apply sub_eq_zero.mp
  unfold picClass
  rw [← map_add, ← map_sub]
  apply inPic
  apply PicRel.tensor
  intro i j
  by_cases hv : U.u i ⊓ U.u j = ⊥
  · have hsub : Subsingleton (Sec X (U.u i ⊓ U.u j)) := by rw [hv]; infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := block i j
  dsimp only [detLine]
  rw [hb, detBlock (sameRank A hv inf_le_left inf_le_right)
    (sameRank B hv inf_le_left inf_le_right)]

def onGenerators (X : Scheme.{0}) :
    FreeAbelianGroup (VGen X) →+ (X → ℤ) × Pic X :=
  FreeAbelianGroup.lift fun e => (fun x => (e.2.1 x : ℤ), picClass (detLine e.2.2))

lemma evalVec (E : Bundle U r) :
    onGenerators X (vec E) = (fun x => (r x : ℤ), picClass (detLine E)) := by
  unfold onGenerators vec
  rw [FreeAbelianGroup.lift_apply_of]

lemma killsRelations (X : Scheme.{0}) : kRelations X ≤ (onGenerators X).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change KRel X z at hz
  change onGenerators X z = 0
  cases hz with
  | iso E F W u t a ha comm =>
    rw [map_sub, evalVec, evalVec, detIso E F W u t a ha comm, sub_self]
  | ext A B E block =>
    rw [map_sub, map_add, evalVec, evalVec, evalVec, detExt A B E block, sub_eq_zero]
    apply Prod.ext
    · funext x
      simp
    · rfl

def rd (X : Scheme.{0}) : K0 X →+ (X → ℤ) × Pic X :=
  QuotientAddGroup.lift (kRelations X) (onGenerators X) (killsRelations X)

lemma rdVec (E : Bundle U r) :
    rd X (kClass E) = (fun x => (r x : ℤ), picClass (detLine E)) :=
  evalVec E

/-- 将标量余循环视为一阶转移矩阵。 -/
def asBundle (L : Line U) : Bundle U (fun _ => 1) where
  constRank _ _ _ := rfl
  g i j := Matrix.of fun _ _ => L.g i j
  diag i := by
    ext p q
    fin_cases p
    fin_cases q
    simp [L.diag]
  cocycle i j k V hi hj hk := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_one]
    exact L.cocycle i j k V hi hj hk

lemma detAsBundle (L : Line U) : detLine (asBundle L) = L := by
  have hg : (detLine (asBundle L)).g = L.g := by
    funext i j
    dsimp only [detLine, asBundle]
    rw [square, Matrix.det_fin_one]
    rfl
  cases L
  exact Line.mk.injEq .. |>.mpr hg

def trivialLine (U : Charts X) : Line U where
  g _ _ := 1
  diag _ := rfl
  cocycle _ _ _ _ _ _ _ := by simp

lemma trivialClass (U : Charts X) : picClass (trivialLine U) = 0 := by
  let L := trivialLine U
  have h := inPic (PicRel.tensor L L L (by intro i j; simp [L, trivialLine]))
  rw [map_sub, map_add, sub_eq_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

lemma lineCorrection (L : Line U) :
    rd X (kClass (asBundle L) - kClass (asBundle (trivialLine U))) = (0, picClass L) := by
  rw [map_sub, rdVec, rdVec, detAsBundle, detAsBundle, trivialClass]
  exact Prod.ext (sub_self _) (sub_zero _)

lemma rankZero (L : Pic X) : ∃ v : K0 X, rd X v = (0, L) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (picRelations X) L
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]; rfl⟩
  | of e =>
    obtain ⟨U, L⟩ := e
    exact ⟨_, lineCorrection L⟩
  | neg e ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨-v, ?_⟩
    rw [map_neg, map_neg, hv]
    exact Prod.ext neg_zero rfl
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨v + w, ?_⟩
    rw [map_add, map_add, hv, hw]
    exact Prod.ext (zero_add _) rfl

end
end OMA.MO181931

open OMA.MO181931

theorem OMA.solution : type_of% @OMA.S_mo_181931_c2.main := by
  intro X
  refine ⟨rd X, fun U r E => ⟨detLine E, fun _ _ => rfl, rdVec E⟩, ?_⟩
  intro degree v L L' hL hdeg
  obtain ⟨w, hw⟩ := rankZero (L' - L)
  refine ⟨v + w, ?_⟩
  rw [map_add, hw]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, hL, add_sub_cancel, hdeg, and_self]
