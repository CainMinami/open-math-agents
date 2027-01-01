import OMAStatements.S_mo_382202_c2

open OMA.S_mo_382202_c2
noncomputable section
namespace Effacement

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {N : Subgroup G} {ρ : Representation k G V} {m : ℕ}
  {a : (Fin (m+2) → N) → V}

def orbit (ρ : Representation k G V) : V →ₗ[k] (G → V) :=
  LinearMap.pi fun g => ρ g

def shift (k : Type) [Field k] {A : Type} [AddCommGroup A] [Module k A]
    (h : G) : (G → A) →ₗ[k] (G → A) :=
  LinearMap.pi fun g => LinearMap.proj (g * h)

lemma natural {A B K : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (L : A →ₗ[k] B) (f : (Fin (m+1) → K) → A) (x : Fin (m+2) → K) :
    L (differential f x) = differential (fun y => L (f y)) x := by
  simp [differential, map_sum]

lemma forward (he : Effaceable N ρ a) :
    ∃ b : (Fin (m+1) → N) → G → V, FiniteTranslates k b ∧
      (∀ n : N, ∀ x g, b (fun i => n * x i) g = b x (g * n.val)) ∧
      ∀ x g, differential (fun y => b y g) x = ρ g (a x) := by
  obtain ⟨W, aw, mw, fw, σ, j, inj, hj, c, hc, dc⟩ := he
  obtain ⟨π, hπ⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let L : W →ₗ[k] (G → V) := LinearMap.pi fun g => π.comp (σ g)
  refine ⟨fun x => L (c x), ?_, ?_, ?_⟩
  · unfold FiniteTranslates
    apply Submodule.finiteDimensional_of_le (S₂ := L.range)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,x⟩,rfl⟩
    refine ⟨σ h (c x), ?_⟩
    funext g
    change π (σ g (σ h (c x))) = π (σ (g*h) (c x))
    rw [map_mul]; rfl
  · intro n x g
    dsimp only
    rw [hc n x]
    change π (σ g (σ n.val (c x))) = π (σ (g*n.val) (c x))
    rw [map_mul]; rfl
  · intro x g
    change differential (fun y => (π.comp (σ g)) (c y)) x = _
    rw [← natural, dc, LinearMap.comp_apply, ← hj]
    exact DFunLike.congr_fun hπ (ρ g (a x))

variable [FiniteDimensional k V]

lemma backward (b : (Fin (m+1) → N) → G → V) (hf : FiniteTranslates k b)
    (hb : ∀ n : N, ∀ x g, b (fun i => n * x i) g = b x (g * n.val))
    (db : ∀ x g, differential (fun y => b y g) x = ρ g (a x)) :
    Effaceable N ρ a := by
  let T := Submodule.span k (Set.range
    (fun p : G × (Fin (m+1) → N) => shift k p.1 (b p.2)))
  let : FiniteDimensional k T := hf
  let S := (orbit ρ).range ⊔ T
  have act (h : G) (v : V) : shift k h (orbit ρ v) = orbit ρ (ρ h v) := by
    funext g
    change ρ (g*h) v = ρ g (ρ h v)
    rw [map_mul]; rfl
  have stable (h : G) : ∀ f ∈ S, shift k h f ∈ S := by
    rintro f hf'
    obtain ⟨_, ⟨v,rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp hf'
    rw [map_add, act]
    apply Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    clear hf'
    change t ∈ Submodule.span k _ at ht
    induction ht using Submodule.span_induction with
    | mem f hmem =>
      obtain ⟨⟨l,x⟩,rfl⟩ := hmem
      apply Submodule.subset_span
      refine ⟨(h*l,x), ?_⟩
      funext g
      change b x (g*(h*l)) = b x (g*h*l)
      rw [mul_assoc]
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ ih ih' => rw [map_add]; exact T.add_mem ih ih'
    | smul _ _ _ ih => rw [map_smul]; exact T.smul_mem _ ih
  let σ : Representation k G S :=
    { toFun := fun h => (shift k h).restrict (stable h)
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext g
        change f.val (g*1) = f.val g
        rw [mul_one]
      map_mul' := by
        intro h l
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext g
        change f.val (g*(h*l)) = f.val (g*h*l)
        rw [mul_assoc] }
  let j := (orbit ρ).codRestrict S (fun v => Submodule.mem_sup_left (LinearMap.mem_range_self _ v))
  let c : (Fin (m+1) → N) → S := fun x => ⟨b x, Submodule.mem_sup_right (by
    apply Submodule.subset_span
    refine ⟨(1,x), ?_⟩
    funext g
    change b x (g*1) = b x g
    rw [mul_one])⟩
  refine ⟨S, inferInstance, inferInstance, inferInstance, σ, j, ?_, ?_, c, ?_, ?_⟩
  · intro u v huv
    have h := congrArg (fun f : S => f.val 1) huv
    change ρ 1 u = ρ 1 v at h
    simpa using h
  · intro h v
    exact Subtype.ext (act h v).symm
  · intro n x
    exact Subtype.ext (funext (hb n x))
  · intro x
    apply Subtype.ext
    funext g
    let e : S →ₗ[k] V := (LinearMap.proj g).comp S.subtype
    change e (differential c x) = _
    rw [natural]
    exact db x g

omit [FiniteDimensional k V] in
lemma contract (da : differential a = 0) (t : N) (x : Fin (m+2) → N) :
    differential (fun y => a (Fin.cons t y)) x = a x := by
  have h := congrFun da (Fin.cons t x)
  have h0 : (Fin.cons t x : Fin (m+3) → N) ∘ (0 : Fin (m+3)).succAbove = x := by
    funext i
    simp
  have hs (i : Fin (m+2)) :
      (Fin.cons t x : Fin (m+3) → N) ∘ i.succ.succAbove =
      Fin.cons t (x ∘ i.succAbove) := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_succAbove_succ]
  rw [differential, Fin.sum_univ_succ, h0] at h
  simp only [hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, Pi.zero_apply] at h
  symm
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact h

def inserted (ρ : Representation k G V) (a : (Fin (m+2) → N) → V)
    (r : G → N) (x : Fin (m+1) → N) (g : G) := ρ g (a (Fin.cons (r g) x))

omit [FiniteDimensional k V] in
lemma insert_eq (ha : Equivariant (ρ.comp N.subtype) a)
    (r : G → N) (hr : ∀ g (n : N), r (g * n.val) = n⁻¹ * r g)
    (n : N) (x : Fin (m+1) → N) (g : G) :
    inserted ρ a r (fun i => n * x i) g = inserted ρ a r x (g * n.val) := by
  have hx : (Fin.cons (r g) (fun i => n * x i) : Fin (m+2) → N) =
      fun i => n * (Fin.cons (r (g * n.val)) x : Fin (m+2) → N) i := by
    funext i
    cases i using Fin.cases with
    | zero => simp [hr]
    | succ j => simp
  unfold inserted
  rw [hx, ha, map_mul]
  rfl

lemma sufficient (ha : Equivariant (ρ.comp N.subtype) a) (da : differential a = 0)
    (r : G → N) (hr : ∀ g (n : N), r (g * n.val) = n⁻¹ * r g)
    (hf : FiniteTranslates k (inserted ρ a r)) : Effaceable N ρ a := by
  apply backward _ hf (insert_eq ha r hr)
  intro x g
  unfold inserted
  rw [← natural, contract da]

omit [FiniteDimensional k V] in
lemma diff_one {f : (Fin 1 → N) → V} (x : Fin 1 → N) :
    differential f (Fin.cons (1 : N) x) = f x - f (fun _ => 1) := by
  let z : Fin 2 → N := Fin.cons 1 x
  have h0 : z ∘ (0 : Fin 2).succAbove = x := by funext i; simp [z]
  have h1 : z ∘ (1 : Fin 2).succAbove = fun _ => (1 : N) := by
    funext i
    fin_cases i
    rfl
  change differential f z = _
  rw [differential, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

lemma first [N.FiniteIndex] {u : (Fin 2 → N) → V}
    (hu : Equivariant (ρ.comp N.subtype) u) (du : differential u = 0) :
    Effaceable N ρ u := by
  classical
  choose r hr using QuotientGroup.mk_out_eq_mul N
  have law (g : G) (n : N) : r (g * n.val) = n⁻¹ * r g := by
    have eq : (↑(g * n.val) : G ⧸ N) = ↑g := by
      symm
      apply QuotientGroup.eq.mpr
      simp
    have h := hr (g * n.val)
    rw [eq, hr] at h
    apply Subtype.ext
    apply mul_left_cancel (a := g * n.val)
    rw [← h]
    simp [mul_assoc]
  apply sufficient hu du r law
  let b := inserted ρ u r
  let base : Fin 1 → N := fun _ => 1
  have delta (x : Fin 1 → N) (g : G) :
      b x g - b base g = ρ g (u (Fin.cons 1 x)) := by
    rw [← diff_one (f := fun y => b y g) x]
    unfold b inserted
    rw [← natural, contract du]
  let F : (G ⧸ N) → G → V := fun q g => b base (g * q.out)
  let T := Submodule.span k (Set.range F)
  let : FiniteDimensional k T := FiniteDimensional.span_of_finite k (Set.finite_range F)
  unfold FiniteTranslates
  apply Submodule.finiteDimensional_of_le (S₂ := (orbit ρ).range ⊔ T)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨h,x⟩,rfl⟩
  let q : G ⧸ N := ↑h
  let n := (r h)⁻¹
  have dec : q.out * n.val = h := by
    unfold q n
    rw [hr]
    simp [mul_assoc]
  let y : Fin 1 → N := fun i => n * x i
  let v := ρ q.out (u (Fin.cons 1 y))
  refine Submodule.mem_sup.mpr ⟨orbit ρ v, LinearMap.mem_range_self _ _,
    F q, Submodule.subset_span (Set.mem_range_self q), ?_⟩
  funext g
  change ρ g v + b base (g * q.out) = b x (g * h)
  have e : b y (g * q.out) = b x (g * h) := by
    rw [show b y (g * q.out) = b x (g * q.out * n.val) from
      insert_eq hu r law n x _, mul_assoc, dec]
  rw [← e, ← eq_sub_iff_add_eq, delta, map_mul]
  rfl

end Effacement

open Effacement

theorem OMA.solution : type_of% @OMA.S_mo_382202_c2.main := by
  intro k G V _ _ _ _ _ _ N _ ρ m a ha da
  refine ⟨⟨forward, ?_⟩, sufficient ha da, ?_⟩
  · rintro ⟨b,hf,hb,db⟩
    exact backward b hf hb db
  · rintro rfl hi
    exact first ha da
