import OMAStatements.S_mo_434874_c2

open CategoryTheory Equiv OMA.S_mo_434874_c2

namespace DiagonalLimit

section Tower

variable {A : ℕ → Type} {Y X : Type} (s : ∀ i, A i → A (i+1)) (e : ∀ i, A i → Y)
    (he : ∀ i x, e (i+1) (s i x) = e i x)

include he in
lemma later {i j : ℕ} (h : i ≤ j) (x : A i) : ∃ y, e j y = e i x := by
  induction h with
  | refl => exact ⟨x, rfl⟩
  | step _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨s _ y, (he _ y).trans hy⟩

include he in
lemma together {i j : ℕ} (x : A i) (y : A j) :
    ∃ k u v, e k u = e i x ∧ e k v = e j y := by
  obtain ⟨u, hu⟩ := later s e he (le_max_left i j) x
  obtain ⟨v, hv⟩ := later s e he (le_max_right i j) y
  exact ⟨_, u, v, hu, hv⟩

include he in
lemma descend (inj : ∀ i, Function.Injective (e i)) (cover : ∀ y, ∃ i x, e i x = y)
    (a : ∀ i, A i → X) (ha : ∀ i x, a (i+1) (s i x) = a i x) :
    ∃ b : Y → X, ∀ i x, b (e i x) = a i x := by
  choose k rep hr using cover
  refine ⟨fun y ↦ a (k y) (rep y), fun i x ↦ ?_⟩
  let p : ∀ j, A j → Y × X := fun j z ↦ (e j z, a j z)
  have hp : ∀ j z, p (j+1) (s j z) = p j z :=
    fun j z ↦ Prod.ext (he j z) (ha j z)
  obtain ⟨j,u,v,hu,hv⟩ := together s p hp (rep (e i x)) x
  have huv : u = v := inj j
    ((congrArg Prod.fst hu).trans ((hr _).trans (congrArg Prod.fst hv).symm))
  subst v
  exact congrArg Prod.snd (hu.symm.trans hv)

end Tower

section Periodic

variable (n : ℕ) [NeZero n]

def repeatBlock (k : ℕ) : Stage n k →* Perm ℤ :=
  copies (Int.divModEquiv (n^k)).symm

lemma copy_apply {A B C : Type} (e : A × B ≃ C) (σ : Perm B) (a : A) (b : B) :
    copies e σ (e (a,b)) = e (a,σ b) := by
  simp [copies]

lemma repeat_apply (k : ℕ) (σ : Stage n k) (q : ℤ) (i : Fin (n^k)) :
    repeatBlock n k σ (q * (n : ℤ)^k + i) = q * (n : ℤ)^k + (σ i : ℕ) := by
  simpa only [repeatBlock, Int.divModEquiv_symm_apply, Nat.cast_pow] using
    copy_apply (Int.divModEquiv (n^k)).symm σ q i

lemma repeat_inj (k : ℕ) : Function.Injective (repeatBlock n k) := by
  intro σ τ h
  ext i
  have E := DFunLike.congr_fun h ((0 : ℤ) * (n : ℤ)^k + i)
  rw [repeat_apply, repeat_apply] at E
  simpa using E

omit [NeZero n] in
lemma index_eq (k : ℕ) (q : ℤ) (b : Fin n) (i : Fin (n^k)) :
    q * (n : ℤ)^(k+1) + (↑(blocks n k (b,i)).val : ℤ) =
      (q * n + b) * (n : ℤ)^k + i := by
  change q * (n : ℤ)^(k+1) + (↑(finProdFinEquiv (b,i)).val : ℤ) = _
  rw [finProdFinEquiv_apply_val, pow_succ]
  push_cast
  ring

lemma repeat_step (k : ℕ) (σ : Stage n k) :
    repeatBlock n (k+1) (phi n k σ) = repeatBlock n k σ := by
  ext z
  obtain ⟨⟨q,j⟩, rfl⟩ := (Int.divModEquiv (n^(k+1))).symm.surjective z
  obtain ⟨⟨b,i⟩, rfl⟩ := (blocks n k).surjective j
  rw [Int.divModEquiv_symm_apply, Nat.cast_pow]
  dsimp only
  rw [repeat_apply, phi, copy_apply, index_eq, index_eq, repeat_apply]

def periodic : Subgroup (Perm ℤ) where
  carrier := {g | ∃ k σ, repeatBlock n k σ = g}
  one_mem' := ⟨0, 1, map_one _⟩
  inv_mem' := by
    rintro _ ⟨k,σ,rfl⟩
    exact ⟨k,σ⁻¹,map_inv _ _⟩
  mul_mem' := by
    rintro _ _ ⟨i,σ,rfl⟩ ⟨j,τ,rfl⟩
    obtain ⟨k,u,v,hu,hv⟩ := together (A := Stage n) (fun i ↦ phi n i)
      (fun i ↦ repeatBlock n i) (repeat_step n) σ τ
    exact ⟨k,u*v,by rw [map_mul,hu,hv]⟩

def incl (k : ℕ) : Stage n k →* periodic n :=
  (repeatBlock n k).codRestrict (periodic n) (fun σ ↦ ⟨k, σ, rfl⟩)

lemma inj (k : ℕ) : Function.Injective (incl n k) :=
  fun _ _ h ↦ repeat_inj n k (congrArg Subtype.val h)

lemma cover (g : periodic n) : ∃ k σ, incl n k σ = g := by
  obtain ⟨k,σ,h⟩ := g.property
  exact ⟨k, σ, Subtype.ext h⟩

lemma step (k : ℕ) (σ : Stage n k) :
    incl n (k+1) (phi n k σ) = incl n k σ :=
  Subtype.ext (repeat_step n k σ)

lemma group_colimit (H : Type) [Group H] (f : ∀ k, Stage n k →* H)
    (hf : ∀ k σ, f (k+1) (phi n k σ) = f k σ) :
    ∃! b : periodic n →* H, ∀ k σ, b (incl n k σ) = f k σ := by
  obtain ⟨b,hb⟩ := descend (A := Stage n) (fun i ↦ phi n i) (fun i ↦ incl n i)
    (step n) (inj n) (cover n) (fun i ↦ f i) hf
  have h1 : b 1 = 1 := by simpa using hb 0 1
  have hmul : ∀ x y, b (x*y) = b x * b y := by
    intro x y
    obtain ⟨i,σ,rfl⟩ := cover n x
    obtain ⟨j,τ,rfl⟩ := cover n y
    obtain ⟨k,u,v,hu,hv⟩ := together (A := Stage n) (fun i ↦ phi n i)
      (fun i ↦ incl n i) (step n) σ τ
    rw [← hu, ← hv, ← map_mul, hb, hb, hb, map_mul]
  refine ⟨⟨⟨b,h1⟩,hmul⟩,hb,fun c hc ↦ MonoidHom.ext fun x ↦ ?_⟩
  obtain ⟨k,σ,rfl⟩ := cover n x
  exact (hc k σ).trans (hb k σ).symm

end Periodic

/-- Degreewise descent is natural because each simplex has a representative. -/
lemma nerve_colimit {M T : SSet.{0}} (s : M ⟶ M) (c : ℕ → (M ⟶ T))
    (comm : ∀ t, s ≫ c (t+1) = c t)
    (mono : ∀ d t, Function.Injective ((c t).app d))
    (joint : ∀ d (x : T.obj d), ∃ t y, (c t).app d y = x) :
    Stabilization s c := by
  refine ⟨comm, ?_⟩
  intro X a ha
  have factor : ∀ d, ∃ b : T.obj d → X.obj d, ∀ t y, b ((c t).app d y) = (a t).app d y :=
    fun d ↦ descend (A := fun _ ↦ M.obj d) (fun _ ↦ s.app d) (fun t ↦ (c t).app d)
      (fun t y ↦ CategoryTheory.congr_fun (NatTrans.congr_app (comm t) d) y)
      (mono d) (joint d) (fun t ↦ (a t).app d)
      (fun t y ↦ CategoryTheory.congr_fun (NatTrans.congr_app (ha t) d) y)
  choose b hb using factor
  let B : T ⟶ X := {
    app := fun d ↦ ↾(b d)
    naturality := by
      intro d e f
      apply ConcreteCategory.hom_ext
      intro x
      obtain ⟨t,y,rfl⟩ := joint d x
      change b e (T.map f ((c t).app d y)) = X.map f (b d ((c t).app d y))
      have hn : (c t).app e (M.map f y) = T.map f ((c t).app d y) :=
        CategoryTheory.congr_fun ((c t).naturality f) y
      rw [← hn, hb, hb]
      exact CategoryTheory.congr_fun ((a t).naturality f) y }
  refine ⟨B, fun t ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ (hb d t), ?_⟩
  intro C hC
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨t,y,rfl⟩ := joint d x
  exact (CategoryTheory.congr_fun (NatTrans.congr_app (hC t) d) y).trans (hb d t y).symm

lemma edge_ext {G V : Type} [Group G] {x y : Simplex G V}
    (h : ∀ i j, x.edge i j = y.edge i j) : x = y := by
  cases x
  cases y
  congr
  exact funext fun i ↦ funext (h i)

lemma push_inj {G H V : Type} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) : Function.Injective (Simplex.push (V := V) f) := by
  intro x y h
  exact edge_ext fun i j ↦ hf (congrArg (fun z ↦ z.edge i j) h)

section Telescope

variable (n : ℕ) [NeZero n]

/-- The finitely many edges can be lifted simultaneously. Injectivity at
the common stage reflects every composition equation. -/
lemma lift_simplex {V : Type} [Fintype V] (x : Simplex (periodic n) V) (r : ℕ) :
    ∃ k, r ≤ k ∧ ∃ y : Simplex (Stage n k) V, y.push (incl n k) = x := by
  choose l σ hσ using (fun p : V × V ↦ cover n (x.edge p.1 p.2))
  let k := max r (Finset.univ.sup l)
  have le (p : V × V) : l p ≤ k :=
    le_trans (Finset.le_sup (Finset.mem_univ p)) (le_max_right _ _)
  have lift (i j : V) : ∃ g, incl n k g = x.edge i j := by
    obtain ⟨g,hg⟩ := later (A := Stage n) (fun m ↦ phi n m) (fun m ↦ incl n m)
      (step n) (le (i,j)) (σ (i,j))
    exact ⟨g,hg.trans (hσ (i,j))⟩
  choose g hg using lift
  have comp : ∀ i j m, g j m * g i j = g i m := by
    intro i j m
    apply inj n k
    rw [map_mul, hg, hg, hg, x.comp]
  exact ⟨k, le_max_left _ _, ⟨g,comp⟩, edge_ext hg⟩

lemma compare_comm (t : ℕ) :
    tensorStep n ≫ compareAt (incl n) (t+1) = compareAt (incl n) t := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k,x⟩
  change (⟨(↑(k+1 : ℕ) : ℤ) - ↑(t+1 : ℕ), (x.push (phi n k)).push (incl n (k+1))⟩ :
    Σ _ : ℤ, Simplex (periodic n) (Vert d)) = ⟨(k : ℤ) - t, x.push (incl n k)⟩
  rw [show (↑(k+1 : ℕ) : ℤ) - ↑(t+1 : ℕ) = (k : ℤ) - t by omega]
  exact congrArg (Sigma.mk _) (edge_ext fun i j ↦ step n k (x.edge i j))

lemma compare_inj (d : SimplexCategoryᵒᵖ) (t : ℕ) :
    Function.Injective ((compareAt (incl n) t).app d) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  change (⟨(k : ℤ) - t, x.push (incl n k)⟩ : Σ _ : ℤ, Simplex (periodic n) (Vert d)) =
    ⟨(l : ℤ) - t, y.push (incl n l)⟩ at h
  obtain ⟨he,hs⟩ := Sigma.mk.inj h
  have : k = l := by omega
  subst l
  exact congrArg (Sigma.mk k) (push_inj (inj n k) (eq_of_heq hs))

lemma telescope : Stabilization (tensorStep n) (compareAt (incl n)) := by
  apply nerve_colimit _ _ (compare_comm n) (compare_inj n)
  rintro d ⟨z,x⟩
  obtain ⟨k,hk,y,hy⟩ := lift_simplex n x z.toNat
  let t := ((k : ℤ) - z).toNat
  have ht : (k : ℤ) - t = z := by unfold t; omega
  refine ⟨t, ⟨k,y⟩, ?_⟩
  change (⟨(k : ℤ) - t, y.push (incl n k)⟩ : Σ _ : ℤ, Simplex (periodic n) (Vert d)) = ⟨z,x⟩
  rw [ht, hy]

end Telescope

/-- All powers of one represent the same object of the skeleton. -/
lemma singleton_case :
    Stabilization (𝟙 (classifying (fun _ : Unit ↦ Stage 1 0)))
      (fun _ ↦ onNerve (H := fun _ : Unit ↦ ↥(periodic 1)) id (fun _ ↦ incl 1 0)) := by
  have trivial (g : periodic 1) : g = 1 := by
    obtain ⟨k,σ,rfl⟩ := cover 1 g
    have h : σ = 1 := by
      ext i
      have h₁ := (σ i).isLt
      have h₂ := i.isLt
      have hp : (1 : ℕ) ^ k = 1 := one_pow k
      change (σ i).val = i.val
      omega
    rw [h, map_one]
  apply nerve_colimit
  · intro t
    exact Category.id_comp _
  · intro d t
    rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩ h
    change (⟨(), x.push (incl 1 0)⟩ : Σ _ : Unit, Simplex (periodic 1) (Vert d)) =
      ⟨(), y.push (incl 1 0)⟩ at h
    exact congrArg (Sigma.mk ()) (push_inj (inj 1 0) (eq_of_heq (Sigma.mk.inj h).2))
  · rintro d ⟨⟨⟩,x⟩
    let y : Simplex (Stage 1 0) (Vert d) := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ one_mul _⟩
    have hy : y.push (incl 1 0) = x :=
      edge_ext fun i j ↦ (trivial _).trans (trivial (x.edge i j)).symm
    exact ⟨0, ⟨(),y⟩, congrArg (Sigma.mk ()) hy⟩

end DiagonalLimit

open DiagonalLimit

theorem OMA.solution : type_of% @OMA.S_mo_434874_c2.main := by
  intro n hn
  refine ⟨periodic n, incl n, repeat_apply n, inj n, cover n, step n, group_colimit n,
    fun _ ↦ telescope n, ?_⟩
  rintro rfl
  exact singleton_case
