import OMAStatements.S_mo_442663_c2

open OMA.S_mo_442663_c2 MonoidAlgebra
open scoped TensorProduct
noncomputable section
variable {k M A : Type} [Field k] [Monoid M] [PartialOrder M] [Ring A] [Algebra k A]

omit [Monoid M] [PartialOrder M] in
private theorem term (F : M → Submodule k A) (m : M) (a : A) :
    single m a ∈ series F ↔ a ∈ F m := by
  classical
  constructor
  · intro h
    simpa using (show (single m a).coeff m ∈ F m from h m)
  · intro h n
    by_cases e : m = n
    · subst n
      simpa using h
    · simp [e]

omit [Monoid M] in
private theorem ordered (k : Type) [Field k] (m n : M) :
    single m (1 : k) ∈ flag k n ↔ m ≤ n := by
  classical
  unfold flag
  rw [term]
  change (¬ m ≤ n → (1 : k) = 0) ↔ m ≤ n
  simp

omit [PartialOrder M] in
private theorem product_mem {F G H : M → Submodule k A}
    (h : ∀ m n a b, a ∈ F m → b ∈ G n → a * b ∈ H (m * n))
    {x y : MonoidAlgebra A M} (hx : x ∈ series F) (hy : y ∈ series G) :
    x * y ∈ series H := by
  rw [MonoidAlgebra.mul_def]
  exact Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun n _ =>
    (term H _ _).2 (h m n _ _ (hx m) (hy n))

omit [Monoid M] [PartialOrder M] in
private theorem stable_series (F : M → Submodule k A) : Stable (series F) := by
  intro x hx φ
  unfold delta Finsupp.sum
  rw [map_sum, map_sum]
  apply Submodule.sum_mem
  intro m _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
  exact (series F).smul_mem _ ((term F _ _).2 (hx m))

omit [PartialOrder M] in
private theorem extract_term {R : Submodule k (MonoidAlgebra A M)}
    (h : Stable R) {x} (hx : x ∈ R) (m : M) : single m (x.coeff m) ∈ R := by
  classical
  let φ : Module.Dual k (MonoidAlgebra k M) :=
    { toFun := fun y => y.coeff m
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ev (y : MonoidAlgebra k M) : φ y = y.coeff m := rfl
  have t := h x hx φ
  unfold delta Finsupp.sum at t
  rw [map_sum, map_sum, Finset.sum_eq_single m] at t
  · simpa [ev] using t
  · intro b _ hb
    simp [ev, hb]
  · intro hm
    simp [Finsupp.notMem_support_iff.mp hm]

private theorem recover {R : Submodule k (MonoidAlgebra A M)} (h : Rees R) :
    Filtered (pieces R) ∧ series (pieces R) = R := by
  refine ⟨⟨h.2.2.1, ?_, ?_⟩, ?_⟩
  · intro m n e a ha
    exact h.2.2.2 m n ((ordered k m n).2 e) a ha
  · intro m n a b ha hb
    change single (m * n) (a * b) ∈ R
    rw [← single_mul_single]
    exact h.2.1 _ ha _ hb
  · apply le_antisymm
    · intro x hx
      have : x.coeff.sum single ∈ R := Submodule.sum_mem _ fun m _ => hx m
      rwa [sum_coeff_single] at this
    · intro x hx m
      exact extract_term h.1 hx m

private theorem build {F : M → Submodule k A} (h : Filtered F) :
    Rees (series F) ∧ pieces (series F) = F := by
  refine ⟨⟨stable_series F, fun _ hx _ hy => product_mem h.2.2 hx hy, ?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨m, hm⟩ := h.1 a
    exact ⟨m, (term F m a).2 hm⟩
  · intro m n e a ha
    exact (term F n a).2 (h.2.1 ((ordered k m n).1 e) ((term F m a).1 ha))
  · funext m
    exact Submodule.ext fun a => term F m a

private theorem flags_mul (k : Type) [Field k]
    (ord : ∀ a b c d : M, a ≤ b → c ≤ d → a * c ≤ b * d)
    (m n : M) (x : MonoidAlgebra k M) (hx : x ∈ flag k m)
    (y : MonoidAlgebra k M) (hy : y ∈ flag k n) : x * y ∈ flag k (m * n) := by
  unfold flag at *
  refine product_mem ?_ hx hy
  intro i j a b ha hb e
  by_cases hi : i ≤ m
  · rw [show b = 0 from hb (fun hj => e (ord i m j n hi hj)), mul_zero]
  · rw [show a = 0 from ha hi, zero_mul]

private theorem associated {F : M → Submodule k A} (h : Filtered F)
    (strict : ∀ a b c : M, a < b → a * c < b * c ∧ c * a < c * b) :
    Associated F := by
  have lo (m : M) : lower F m ≤ F m :=
    iSup_le fun i => h.2.1 i.property.le
  refine ⟨fun _ hx m => lo m (hx m), stable_series _, ?_⟩
  have left : ∀ m n a b, a ∈ lower F m → b ∈ F n → a * b ∈ lower F (m * n) := by
    intro m n a b ha hb
    refine Submodule.iSup_induction (fun i : {i : M // i < m} => F i.val)
      (motive := fun z => z * b ∈ lower F (m * n)) ha ?_ ?_ ?_
    · intro i z hz
      exact (le_iSup (fun j : {j : M // j < m * n} => F j.val)
        ⟨i.val * n, (strict _ _ n i.property).1⟩) (h.2.2 _ _ _ _ hz hb)
    · simp
    · intro u v hu hv
      rw [add_mul]
      exact Submodule.add_mem _ hu hv
  have right : ∀ m n a b, a ∈ F m → b ∈ lower F n → a * b ∈ lower F (m * n) := by
    intro m n a b ha hb
    refine Submodule.iSup_induction (fun i : {i : M // i < n} => F i.val)
      (motive := fun z => a * z ∈ lower F (m * n)) hb ?_ ?_ ?_
    · intro i z hz
      exact (le_iSup (fun j : {j : M // j < m * n} => F j.val)
        ⟨m * i.val, (strict _ _ m i.property).2⟩) (h.2.2 _ _ _ _ ha hz)
    · simp
    · intro u v hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv
  let p (x y : series F) : series F :=
    ⟨x.val * y.val, product_mem h.2.2 x.property y.property⟩
  let mul : series F →ₗ[k] series F →ₗ[k] series F :=
    LinearMap.mk₂ k p
      (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
      (fun c x y => Subtype.ext (smul_mul_assoc c x.val y.val))
      (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
      (fun c x y => Subtype.ext (mul_smul_comm c x.val y.val))
  let q := (relations F).mkQ
  let f := mul.compr₂ q
  have hl : relations F ≤ f.ker := by
    intro x hx
    apply LinearMap.ext
    intro y
    change q (p x y) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact product_mem left (show x.val ∈ series (lower F) from hx) y.property
  have hr : relations F ≤ f.flip.ker := by
    intro y hy
    apply LinearMap.ext
    intro x
    change q (p x y) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact product_mem right x.property (show y.val ∈ series (lower F) from hy)
  refine ⟨LinearMap.liftQ₂ _ _ f hl hr, ?_, fun x y => ⟨(p x y).property, rfl⟩⟩
  intro a b c
  obtain ⟨x, rfl⟩ := (relations F).mkQ_surjective a
  obtain ⟨y, rfl⟩ := (relations F).mkQ_surjective b
  obtain ⟨z, rfl⟩ := (relations F).mkQ_surjective c
  exact congrArg q (show p (p x y) z = p x (p y z) from
    Subtype.ext (mul_assoc x.val y.val z.val))

theorem OMA.solution : type_of% @OMA.S_mo_442663_c2.main := by
  intro k M A _ _ _ _ _ ord
  refine ⟨fun m n => ⟨MonoidAlgebra.isGroupLikeElem_single_one m, ordered k m n⟩,
    flags_mul k ord, fun _ h => recover h, ?_⟩
  intro F h
  exact ⟨(build h).1, (build h).2, associated h⟩

end
