import OMAStatements.S_mo_311436

namespace OMA.S_mo_311436

section
open FreeAlgebra
open TrivSqZeroExt hiding lift

noncomputable def deg0 (k : Type) [CommRing k] (S : Type) [Ring S] [Algebra k S] : DGA k where
  R := S
  instRing := ‹_›
  instAlg := ‹_›
  proj
    | 0 => LinearMap.id
    | _ => 0
  proj_idem m n x := by cases m <;> cases n <;> simp
  degBound _ := 1
  proj_eq_zero_of_le x n h := by match n, h with | _ + 1, _ => rfl
  sum_proj x := by simp
  proj_one n := by cases n <;> simp
  proj_mul m n r a b := by cases m <;> cases n <;> cases r <;> simp
  d := 0
  d_proj_zero _ := rfl
  d_proj_succ _ _ _ := by simp
  d_d _ := rfl
  d_mul _ _ _ _ := by simp

variable {k : Type} [CommRing k] {X Y : DGA k}

def Conc0 (X : DGA k) : Prop := ∀ x : X.R, X.proj 0 x = x

lemma h0 {S : Type} [Ring S] [Algebra k S] : Conc0 (deg0 k S) := fun _ => rfl

def mkHom (hX : Conc0 X) (f : X.R →ₐ[k] Y.R) (hf : ∀ x, Y.proj 0 (f x) = f x) : DGAHom X Y where
  toAlgHom := f
  proj_map n x := by
    rw [← hf x, Y.proj_idem, ← hX x, X.proj_idem]
    split_ifs <;> simp [hf]
  d_map x := by rw [← hf x, Y.d_proj_zero, ← hX x, X.d_proj_zero, map_zero]

lemma DGAHom.ext' {f g : DGAHom X Y} (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f; cases g; congr

noncomputable def eT (hX : Conc0 X) (hY : Conc0 Y) : TensorProduct k X.R Y.R ≃ₐ[k] (tensor X Y).R :=
  AlgEquiv.ofLinearEquiv
    ⟨⟨⟨GradedTensor.mk, fun _ _ => rfl⟩, fun _ _ => rfl⟩, GradedTensor.val, fun _ => rfl, fun _ => rfl⟩
    rfl fun x y => congrArg GradedTensor.mk (LinearMap.congr_fun₂ (show LinearMap.mul k _ = mulMap X Y by
      ext a b a' b'
      simpa [hX _, hY _] using (mulMap_homog X Y 0 0 0 0 a b a' b').symm) x y)

noncomputable def incL (hX : Conc0 X) (hY : Conc0 Y) : X.R →ₐ[k] (tensor X Y).R :=
  (eT hX hY).toAlgHom.comp Algebra.TensorProduct.includeLeft

noncomputable def incR (hX : Conc0 X) (hY : Conc0 Y) : Y.R →ₐ[k] (tensor X Y).R :=
  (eT hX hY).toAlgHom.comp Algebra.TensorProduct.includeRight

lemma conc0_tensor (hX : Conc0 X) (hY : Conc0 Y) : Conc0 (tensor X Y) := by
  rintro ⟨v⟩
  show (⟨tProj X Y 0 v⟩ : GradedTensor k X Y) = ⟨v⟩
  congr 1
  induction v with
  | zero => simp
  | tmul a b => simpa [hX _, hY _] using tProj_tmul_homog X Y 0 0 0 a b
  | add => simp [*]

lemma tensor_algHom_ext {S : Type} [Ring S] [Algebra k S] (hX : Conc0 X) (hY : Conc0 Y)
    {φ ψ : (tensor X Y).R →ₐ[k] S} (hL : φ.comp (incL hX hY) = ψ.comp (incL hX hY))
    (hR : φ.comp (incR hX hY) = ψ.comp (incR hX hY)) : φ = ψ :=
  (AlgHom.cancel_right (f := (eT hX hY).toAlgHom) (eT hX hY).surjective).1 (Algebra.TensorProduct.ext hL hR)

def Racyc (k : Type) [CommRing k] : DGA k where
  R := DualNumber (Matrix (Fin 2) (Fin 2) k)
  instRing := inferInstance
  instAlg := inferInstance
  proj
    | 0 => (inlAlgHom k _ _).toLinearMap ∘ₗ (fstHom k _ _).toLinearMap
    | 1 => (inrHom _ _ ∘ₗ sndHom _ _).restrictScalars k
    | _ => 0
  proj_idem m n x := by
    rcases m with _|_|m <;> rcases n with _|_|n <;> ext1 <;> simp
  degBound _ := 2
  proj_eq_zero_of_le x n h := by match n, h with | _ + 2, _ => rfl
  sum_proj x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; exact inl_fst_add_inr_snd_eq x
  proj_one n := by rcases n with _|_|n <;> ext1 <;> simp
  proj_mul m n r a b := by
    rcases m with _|_|m <;> rcases n with _|_|n <;> rcases r with _|_|r <;> ext1 <;> simp [-DualNumber.inr_eq_smul_eps]
  d := (inlAlgHom k _ _).toLinearMap ∘ₗ (sndHom _ _).restrictScalars k
  d_proj_zero _ := rfl
  d_proj_succ n r _ := by
    rcases n with _|n <;> rcases r with _|_|r <;> ext1 <;> simp
  d_d _ := rfl
  d_mul m n a b := by
    rcases m with _|_|m <;> rcases n with _|_|n <;> ext1 <;> simp

noncomputable abbrev Bd (k : Type) [CommRing k] : DGA k := deg0 k (FreeAlgebra k Unit)
noncomputable abbrev Pd (k : Type) [CommRing k] : DGA k := deg0 k (FreeAlgebra k Bool)

lemma freeLift_deg0 {X : Type} (Y : DGA k) (f : FreeAlgebra k X →ₐ[k] Y.R)
    (hg : ∀ x, Y.proj 0 (f (ι k x)) = f (ι k x)) (z : FreeAlgebra k X) : Y.proj 0 (f z) = f z := by
  induction z using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, Y.proj_one]
  | grade1 x => exact hg x
  | mul a b ha hb => simpa [ha, hb] using Y.proj_mul 0 0 0 (f a) (f b)
  | add a b ha hb => simp [ha, hb]

lemma hom_deg0 (hX : Conc0 X) (f : DGAHom X Y) (x : X.R) : Y.proj 0 (f.toAlgHom x) = f.toAlgHom x := by
  rw [← f.proj_map, hX x]

noncomputable def iK : DGAHom (deg0 k k) (Bd k) := mkHom h0 (Algebra.ofId k _) fun _ => rfl

lemma iK_cof : IsCofibration (iK (k := k)) := by
  intro R T p hq hf u v _
  obtain ⟨a, b, ha, -, hb, hab⟩ := hq.1 0 (v.toAlgHom (ι k ())) (hom_deg0 h0 v _)
    ((v.d_map _).symm.trans (map_zero _))
  obtain ⟨r, hr, rfl⟩ := hf 0 b hb
  refine ⟨mkHom h0 (lift k fun _ => a + R.d r) (freeLift_deg0 R _ fun x => ?_),
    DGAHom.ext' (Algebra.ext_id _ _ _), DGAHom.ext' (hom_ext (funext fun _ => ?_))⟩
  · rw [lift_ι_apply, map_add, ha, ← hr, R.d_proj_succ, if_pos rfl]
  · show p.toAlgHom (lift k _ (ι k _)) = v.toAlgHom (ι k ())
    rw [lift_ι_apply, map_add, p.d_map]
    exact hab

noncomputable def inlP : DGAHom (tensor (Bd k) (deg0 k k)) (Pd k) :=
  mkHom (conc0_tensor h0 h0) ((lift k fun _ : Unit => ι k false).comp
    ((Algebra.TensorProduct.rid k k _).toAlgHom.comp (eT h0 h0).symm.toAlgHom)) fun _ => rfl

noncomputable def inrP : DGAHom (tensor (deg0 k k) (Bd k)) (Pd k) :=
  mkHom (conc0_tensor h0 h0) ((lift k fun _ : Unit => ι k true).comp
    ((Algebra.TensorProduct.lid k _).toAlgHom.comp (eT h0 h0).symm.toAlgHom)) fun _ => rfl

lemma inlP_gen : (inlP (k := k)).toAlgHom (incL h0 h0 (ι k ())) = ι k false := by
  show lift k (fun _ : Unit => (ι k false : (Pd k).R)) ((1 : k) • ι k ()) = _
  rw [one_smul, lift_ι_apply]

lemma inrP_gen : (inrP (k := k)).toAlgHom (incR h0 h0 (ι k ())) = ι k true := by
  show lift k (fun _ : Unit => (ι k true : (Pd k).R)) ((1 : k) • ι k ()) = _
  rw [one_smul, lift_ι_apply]

lemma pushout_P : IsPushout (tensorHom (iK (k := k)) (DGAHom.id (deg0 k k)))
    (tensorHom (DGAHom.id (deg0 k k)) iK) inlP inrP := by
  refine ⟨DGAHom.ext' (tensor_algHom_ext h0 h0 (Algebra.ext_id _ _ _) (Algebra.ext_id _ _ _)), ?_⟩
  intro Q u v _
  let g : Bool → Q.R := fun b =>
    bif b then v.toAlgHom (incR h0 h0 (ι k ())) else u.toAlgHom (incL h0 h0 (ι k ()))
  have hfx : ∀ b, lift k g (ι k b) = g b := lift_ι_apply g
  refine ⟨mkHom h0 (lift k g) (freeLift_deg0 Q _ fun b => ?_), ⟨DGAHom.ext' (tensor_algHom_ext h0 h0
      (hom_ext (funext fun _ => ?_)) (Algebra.ext_id _ _ _)),
    DGAHom.ext' (tensor_algHom_ext h0 h0 (Algebra.ext_id _ _ _) (hom_ext (funext fun _ => ?_)))⟩, ?_⟩
  · rw [hfx]
    cases b
    exacts [hom_deg0 (conc0_tensor h0 h0) u _, hom_deg0 (conc0_tensor h0 h0) v _]
  · show lift k g (inlP.toAlgHom (incL h0 h0 (ι k ()))) = u.toAlgHom (incL h0 h0 (ι k ()))
    rw [inlP_gen]; exact hfx _
  · show lift k g (inrP.toAlgHom (incR h0 h0 (ι k ()))) = v.toAlgHom (incR h0 h0 (ι k ()))
    rw [inrP_gen]; exact hfx _
  · rintro h' ⟨rfl, rfl⟩
    refine DGAHom.ext' (hom_ext (funext fun b => ?_))
    show _ = lift k g (ι k b)
    rw [hfx]
    cases b
    exacts [congrArg h'.toAlgHom inlP_gen.symm, congrArg h'.toAlgHom inrP_gen.symm]

noncomputable def mGen : Bool → (tensor (Bd k) (Bd k)).R := fun b =>
  bif b then incR h0 h0 (ι k ()) else incL h0 h0 (ι k ())

noncomputable def mP : DGAHom (Pd k) (tensor (Bd k) (Bd k)) :=
  mkHom h0 (lift k mGen) fun _ => conc0_tensor h0 h0 _

lemma mP_inl : DGAHom.comp mP inlP = tensorHom (DGAHom.id (Bd k)) iK := by
  refine DGAHom.ext' (tensor_algHom_ext h0 h0 (hom_ext (funext fun _ => ?_)) (Algebra.ext_id _ _ _))
  show mP.toAlgHom (inlP.toAlgHom (incL h0 h0 (ι k ()))) = eT (X := Bd k) (Y := Bd k) h0 h0 (ι k () ⊗ₜ[k] iK.toAlgHom 1)
  rw [inlP_gen, map_one]; exact lift_ι_apply mGen _

lemma mP_inr : DGAHom.comp mP inrP = tensorHom iK (DGAHom.id (Bd k)) := by
  refine DGAHom.ext' (tensor_algHom_ext h0 h0 (Algebra.ext_id _ _ _) (hom_ext (funext fun _ => ?_)))
  show mP.toAlgHom (inrP.toAlgHom (incR h0 h0 (ι k ()))) = eT (X := Bd k) (Y := Bd k) h0 h0 (iK.toAlgHom 1 ⊗ₜ[k] ι k ())
  rw [inrP_gen, map_one]; exact lift_ι_apply mGen _

lemma mGen_comm : mGen (k := k) false * mGen true = mGen true * mGen false :=
  (((Commute.one_right _).tmul (Commute.one_left _)).map (eT h0 h0)).eq

noncomputable def homZ (X : DGA k) : DGAHom X (deg0 k (Empty → k)) where
  toAlgHom := AlgHom.pi nofun
  proj_map _ _ := funext nofun
  d_map _ := funext nofun

lemma homZ_qiso : IsQuasiIso (homZ (Racyc k)) := by
  refine ⟨fun _ _ _ _ => ⟨0, 0, map_zero _, map_zero _, map_zero _, funext nofun⟩,
    fun n a _ ha hd _ _ => ⟨inr (fst a), ?_, ext rfl (congrArg fst hd)⟩⟩
  rcases n with _|n
  · rfl
  · rw [show fst a = 0 by rw [← ha]; cases n <;> rfl, inr_zero]; exact map_zero _

lemma not_ppa [Nontrivial k] : ¬ PushoutProductAxiom k := by
  intro H
  let g : Bool → Matrix (Fin 2) (Fin 2) k := fun b => bif b then !![0,1;0,0] else !![1,0;0,0]
  let u : DGAHom (Pd k) (Racyc k) := mkHom h0 ((inlAlgHom k _ _).comp (lift k g)) fun _ => rfl
  obtain ⟨h, hh1, -⟩ := H iK iK iK_cof iK_cof (Pd k) inlP inrP pushout_P mP mP_inl mP_inr
    (homZ (Racyc k)) homZ_qiso (fun _ _ _ => ⟨0, map_zero _, funext nofun⟩) u (homZ _)
    (DGAHom.ext' (AlgHom.ext fun _ => funext nofun))
  let φ := (fstHom k _ _).comp h.toAlgHom
  have hu : ∀ b, φ (mGen b) = g b := fun b => by
    rw [← lift_ι_apply (R := k) mGen b]
    exact (congrArg fst (congrArg (fun f : DGAHom _ _ => f.toAlgHom (ι k b)) hh1 :)).trans (lift_ι_apply g b)
  have key := congrArg φ mGen_comm
  rw [map_mul, map_mul, hu, hu] at key
  simpa [g, Matrix.mul_fin_two] using congrFun₂ key 0 1

end
end OMA.S_mo_311436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311436.main) := by
  intro H
  exact OMA.S_mo_311436.not_ppa (H ℚ)
