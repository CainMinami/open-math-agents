import OMAStatements.S_mo_321191_c2

/-!
外代数基、体积配对与迹判据沿用 mo-321191 的证明。
下面从原代数的乘法核推出张量判据，并独立计算多项式环的判据。
-/
namespace OMA.S_mo_321191_c2

open Module

private theorem symm_iff_trace {K B : Type} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] :
    IsSymmetric K B ↔ ∃ f : Dual K B,
      (∀ x y, f (x * y) = f (y * x)) ∧ (∀ x, (∀ y, f (x * y) = 0) → x = 0) := by
  constructor
  · rintro ⟨e, he⟩
    have left (x y : B) : e x y = e 1 (x * y) := by simpa using he 1 1 x y
    have right (x y : B) : e x y = e 1 (y * x) := by simpa using he x 1 1 y
    refine ⟨e 1, fun x y => (left x y).symm.trans (right x y), ?_⟩
    intro x hx
    apply e.injective
    ext y
    simpa [left x y] using hx y
  · rintro ⟨f, hcyc, hnd⟩
    let F := (LinearMap.mul K B).compr₂ f
    have hi : Function.Injective F := by
      apply (injective_iff_map_eq_zero _).2
      intro x hx
      exact hnd x (fun y => LinearMap.congr_fun hx y)
    refine ⟨F.linearEquivOfInjective hi (Subspace.dual_finrank_eq.symm), ?_⟩
    intro a x b y
    change f (a * x * b * y) = f (x * (b * y * a))
    simpa only [mul_assoc] using hcyc a (x * b * y)

private theorem trace_from_basis {K B J : Type} [Field K] [Ring B] [Algebra K B]
    (b : Basis J K B) (f : Dual K B) (h : ∀ i j, f (b i * b j) = f (b j * b i)) :
    ∀ x y, f (x * y) = f (y * x) := by
  let F := (LinearMap.mul K B).compr₂ f
  have he : F = F.flip := LinearMap.ext_basis b b h
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

private theorem word_mul {K I : Type} [Field K] (u v : FreeMonoid I) :
    wordBasis K I u * wordBasis K I v = wordBasis K I (u * v) := by
  simp [wordBasis, MonoidAlgebra.single_mul_single]

section Exterior

open ExteriorAlgebra
open Set.powersetCard

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

private theorem generator_swap (v : V) {m : ℕ} (w : Fin m → V) :
    ι K v * ιMulti K m w = (-1 : K)^m • (ιMulti K m w * ι K v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let g := ι K v
    let a := ι K (w 0)
    let z := ιMulti K m (Matrix.vecTail w)
    have ha : g * a = -(a * g) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap v (w 0))
    have hz : g * z = (-1 : K)^m • (z * g) := ih _
    rw [ιMulti_succ_apply]
    change g * (a * z) = (-1 : K)^(m+1) • (a * z * g)
    rw [← mul_assoc, ha, neg_mul, mul_assoc, hz, mul_smul_comm, ← mul_assoc,
      pow_succ, mul_neg_one, neg_smul]

private theorem multi_swap {l m : ℕ} (v : Fin l → V) (w : Fin m → V) :
    ιMulti K l v * ιMulti K m w = (-1 : K)^(l*m) • (ιMulti K m w * ιMulti K l v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let a := ι K (v 0)
    let z := ιMulti K l (Matrix.vecTail v)
    let y := ιMulti K m w
    have hz : z * y = (-1 : K)^(l*m) • (y * z) := ih _
    have ha : a * y = (-1 : K)^m • (y * a) := generator_swap _ _
    rw [ιMulti_succ_apply]
    change a * z * y = (-1 : K)^((l+1)*m) • (y * (a*z))
    rw [mul_assoc, hz, mul_smul_comm, ← mul_assoc, ha, smul_mul_assoc, smul_smul,
      mul_assoc, Nat.succ_mul, pow_add]

private noncomputable abbrev blades (K : Type) [Field K] (n : ℕ) :=
  (Pi.basisFun K (Fin n)).ExteriorAlgebra

variable {n : ℕ}

private theorem blade_swap (s t : Finset (Fin n)) :
    blades K n s * blades K n t =
      (-1 : K)^(s.card * t.card) • (blades K n t * blades K n s) := by
  simp only [blades, ExteriorAlgebra.basis_apply]
  apply multi_swap

private theorem blade_overlap (s t : Finset (Fin n)) (h : ¬ Disjoint s t) :
    blades K n s * blades K n t = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint _ (ofCard (s := s) rfl) (ofCard (s := t) rfl) h

private theorem blade_union (s t : Finset (Fin n)) (h : Disjoint s t) :
    blades K n s * blades K n t = blades K n (s ∪ t) ∨
    blades K n s * blades K n t = -blades K n (s ∪ t) := by
  have hst : Disjoint (ofCard (s := s) rfl).val (ofCard (s := t) rfl).val := h
  have hh := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun K (Fin n)) _ _ hst
  have hu : (disjUnion hst).val = s ∪ t := Finset.disjUnion_eq_union s t h
  rw [hu] at hh
  rcases Int.units_eq_one_or (permOfDisjoint hst).sign with h1 | h1
  · left
    rw [h1] at hh
    simpa [blades, ofCard] using hh
  · right
    rw [h1] at hh
    simpa [Units.smul_def, blades, ofCard] using hh

private noncomputable abbrev volume (K : Type) [Field K] (n : ℕ) :=
  (blades K n).coord Finset.univ

private theorem volume_orthogonal (s t : Finset (Fin n)) (h : s ≠ tᶜ) :
    volume K n (blades K n s * blades K n t) = 0 := by
  classical
  by_cases hd : Disjoint s t
  · have hu : s ∪ t ≠ Finset.univ := by
      intro he
      apply h
      ext i
      have hmem : i ∈ s ∪ t := he ▸ Finset.mem_univ i
      have H : i ∈ s → i ∉ t := fun hi => Finset.disjoint_left.mp hd hi
      simp only [Finset.mem_union] at hmem
      simp only [Finset.mem_compl]
      tauto
    rcases blade_union (K := K) s t hd with he | he <;>
      simp [he, volume, Basis.coord_apply, Basis.repr_self, hu]
  · simp [blade_overlap _ _ hd]

private theorem volume_pair (s : Finset (Fin n)) :
    volume K n (blades K n s * blades K n sᶜ) ≠ 0 := by
  classical
  rcases blade_union (K := K) s sᶜ disjoint_compl_right with h | h <;>
    simp [h, volume, Basis.coord_apply]

private theorem volume_nondegenerate (x : ExteriorAlgebra K (Fin n → K))
    (hx : ∀ y, volume K n (x * y) = 0) : x = 0 := by
  classical
  let b := blades K n
  apply b.repr.injective
  ext s
  have h := hx (b sᶜ)
  have hsum : volume K n (x * b sᶜ) =
      b.repr x s * volume K n (b s * b sᶜ) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    apply Finset.sum_eq_single s
    · intro t _ ht
      rw [volume_orthogonal t sᶜ (by simpa using ht), mul_zero]
    · simp
  rw [hsum] at h
  simpa using (mul_eq_zero.mp h).resolve_right (volume_pair s)

private theorem volume_cyclic (hn : n = 0 ∨ Odd n) :
    ∀ x y, volume K n (x * y) = volume K n (y * x) := by
  classical
  apply trace_from_basis (blades K n)
  intro s t
  by_cases h : s = tᶜ
  · subst s
    have hc := Finset.card_compl_add_card t
    simp only [Fintype.card_fin] at hc
    have hp : Even (tᶜ.card * t.card) := by
      rw [Nat.even_mul]
      simp only [Nat.even_iff, Nat.odd_iff] at *
      omega
    rw [blade_swap, hp.neg_one_pow, one_smul]
  · rw [volume_orthogonal _ _ h, volume_orthogonal]
    intro he
    apply h
    simp [he]

private theorem exterior_parity (K : Type) [Field K] [CharZero K] (n : ℕ) :
    IsSymmetric K (ExteriorAlgebra K (Fin n → K)) ↔ n = 0 ∨ Odd n := by
  classical
  let b := blades K n
  let : FiniteDimensional K (ExteriorAlgebra K (Fin n → K)) := Module.Finite.of_basis b
  rw [symm_iff_trace]
  refine ⟨?_, fun hn => ⟨volume K n, volume_cyclic hn, volume_nondegenerate⟩⟩
  rintro ⟨f, hf, hnd⟩
  by_contra hn
  push Not at hn
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn.1⟩
  let s : Finset (Fin n) := {i}
  have hs : s.card = 1 := Finset.card_singleton _
  have hc := Finset.card_compl_add_card s
  simp only [Fintype.card_fin, hs] at hc
  have ho : Odd (s.card * sᶜ.card) := by
    rw [hs, one_mul, Nat.odd_iff]
    have := hn.2
    rw [Nat.odd_iff] at this
    omega
  have hneg := blade_swap (K := K) s sᶜ
  rw [ho.neg_one_pow, neg_one_smul] at hneg
  have hzero : f (b s * b sᶜ) = 0 := by
    have h : f (b s * b sᶜ) = -f (b s * b sᶜ) := by
      calc
        _ = f (-(b sᶜ * b s)) := congrArg f hneg
        _ = -f (b s * b sᶜ) := by rw [map_neg, hf]
    exact (CharZero.eq_neg_self_iff.mp h)
  have htop : f (b Finset.univ) = 0 := by
    rcases blade_union (K := K) s sᶜ disjoint_compl_right with he | he <;>
      simpa [b, he] using hzero
  have hkill : f.comp (LinearMap.mulLeft K (b Finset.univ)) = 0 := by
    apply b.ext
    intro t
    change f (b Finset.univ * b t) = 0
    by_cases ht : t = ∅
    · subst t
      rcases blade_union (K := K) (Finset.univ : Finset (Fin n)) ∅ (by simp) with he | he <;>
        simp [b, he, show f (blades K n Finset.univ) = 0 from htop]
    · have hd : ¬ Disjoint (Finset.univ : Finset (Fin n)) t := by
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        exact Finset.not_disjoint_iff.mpr ⟨j, Finset.mem_univ _, hj⟩
      simp [b, blade_overlap _ _ hd]
  exact b.ne_zero Finset.univ (hnd _ (fun y => LinearMap.congr_fun hkill y))

end Exterior

section Polynomial
open ExteriorAlgebra FreeMonoid MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

private theorem slide (t : FreeMonoid (Fin n) → K)
    (hs : ∀ u v i j, t (u * (of i * of j) * v) = - t (u * (of j * of i) * v))
    (i : Fin n) (w u v : FreeMonoid (Fin n)) :
    t (u * (of i * w) * v) = (-1 : K)^w.length * t (u * (w * of i) * v) := by
  induction w using FreeMonoid.inductionOn generalizing u v with
  | one => simp
  | of j => simpa using hs u v i j
  | mul a b ha hb =>
    have h := ha u (b * v)
    have g := hb (u * a) v
    simp only [mul_assoc] at h g
    simp only [length_mul, pow_add, mul_assoc, h, g]

private theorem poly_swap {t : FreeMonoid (Fin n) → K}
    (ht : KoszulTensor (X : Fin n → MvPolynomial (Fin n) K) n t)
    (u v : FreeMonoid (Fin n)) (i j : Fin n) :
    t (u * (of i * of j) * v) = - t (u * (of j * of i) * v) := by
  have h := congrArg (fun p : MvPolynomial (Fin n) K => pderiv i (pderiv j p)) (ht.2 u v)
  simp [Fintype.sum_prod_type, Finset.sum_add_distrib, smul_add] at h
  have he := congrArg (constantCoeff (R := K)) h
  simp [Pi.single_apply, apply_ite] at he
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he)
private noncomputable def ev (K : Type) [Field K] (n : ℕ) :=
  FreeMonoid.lift (fun i => ι K ((Pi.basisFun K (Fin n)) i))

private theorem realize {m : ℕ} (f : Fin m → Fin n) :
    ∃ w, FreeMonoid.length w = m ∧ ev K n w =
      ιMulti K m (fun i => (Pi.basisFun K (Fin n)) (f i)) := by
  induction m with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw, he⟩ := ih (Matrix.vecTail f)
    refine ⟨of (f 0) * w, by simp [hw, Nat.add_comm], ?_⟩
    rw [map_mul, he, ιMulti_succ_apply]
    simp [ev, Matrix.vecTail]; rfl

private theorem realize_top (K : Type) [Field K] (n : ℕ) :
    ∃ w, FreeMonoid.length w = n ∧ ev K n w = blades K n Finset.univ := by
  simp only [blades, ExteriorAlgebra.basis_apply, ιMulti_family]
  obtain ⟨w, hw, he⟩ := realize (K := K) (n := n)
    (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm (Finset.univ : Finset (Fin n))).snd)
  exact ⟨w, by simpa using hw, he⟩
end Polynomial

section General
variable {K I A : Type} [Field K] [Fintype I] [Ring A] [Algebra K A]
open FreeMonoid
private noncomputable abbrev proj (K : Type) [Field K] [Algebra K A] (X : I → A) :
    Words K I →ₐ[K] QuadraticDual K X := (dualIdeal K X).ringCon.mkₐ K
private noncomputable abbrev mon (K : Type) [Field K] [Algebra K A] (X : I → A)
    (w : FreeMonoid I) := proj K X (wordBasis K I w)

private theorem mon_mul (X : I → A) (u v : FreeMonoid I) :
    mon K X (u * v) = mon K X u * mon K X v := by
  rw [mon, ← word_mul, map_mul]

private theorem mon_ext (X : I → A) (f : Dual K (QuadraticDual K X))
    (h : ∀ w, f (mon K X w) = 0) (x : QuadraticDual K X) : f x = 0 := by
  have he : f.comp (proj K X).toLinearMap = 0 := (wordBasis K I).ext fun w => h w
  obtain ⟨p, rfl⟩ := (show Function.Surjective (proj K X) from RingCon.mkₐ_surjective _) x
  exact LinearMap.congr_fun he p

private theorem tensor_of_form (X : I → A) (f : Dual K (QuadraticDual K X)) (d : ℕ) :
    KoszulTensor X d (fun w => if w.length = d then f (mon K X w) else 0) := by
  refine ⟨fun w hw => if_neg hw, ?_⟩
  intro u v
  by_cases hd : u.length + (1 + 1) + v.length = d
  · apply (forall_dual_apply_eq_zero_iff K _).mp
    intro l
    let p := ∑ ij : I × I, l (X ij.1 * X ij.2) • wordBasis K I (of ij.1 * of ij.2)
    have hp : p ∈ dualIdeal K X := TwoSidedIdeal.subset_span (s := {p | ∃ l : Dual K A,
      p = ∑ ij : I × I, l (X ij.1 * X ij.2) • wordBasis K I (of ij.1 * of ij.2)}) ⟨l, rfl⟩
    have hz : proj K X p = 0 := (dualIdeal K X).ringCon.eq.mpr hp
    have he : f (mon K X u * proj K X p * mon K X v) = 0 := by simp [hz]
    simp only [p, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, smul_eq_mul] at he
    simp only [length_mul, length_of, hd, if_true, map_sum, map_smul, smul_eq_mul]
    apply Eq.trans _ he
    apply Finset.sum_congr rfl
    intro ij _
    rw [mon_mul, mon_mul (u := u), mul_comm]
  · simp [length_mul, hd]

/-- 每个相邻位置的乘法核条件保证线性泛函在整个双边理想上消失。 -/
private theorem form_of_tensor (X : I → A) {d : ℕ} {t : FreeMonoid I → K}
    (ht : KoszulTensor X d t) :
    ∃ f : Dual K (QuadraticDual K X), ∀ w, f (mon K X w) = t w := by
  let b := wordBasis K I
  let g := b.constr K t
  have gh (w) : g (b w) = t w := b.constr_basis K t w
  have bm (u v) : b u * b v = b (u * v) := word_mul u v
  have kill (p : Words K I) (hp : p ∈ dualIdeal K X) :
      ∀ a c : Words K I, g (a * p * c) = 0 := by
    unfold dualIdeal at hp
    induction hp using TwoSidedIdeal.span_induction with
    | mem p hp =>
      obtain ⟨l, rfl⟩ := hp
      let r := ∑ ij : I × I, l (X ij.1 * X ij.2) • b (of ij.1 * of ij.2)
      have hw (u v) : g (b u * r * b v) = 0 := by
        have he := congrArg l (ht.2 u v)
        simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
        simpa only [r, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
          map_sum, map_smul, smul_eq_mul, bm, gh, mul_comm] using he
      intro a c
      have h (u) : g.comp (LinearMap.mulLeft K (b u * r)) = 0 := b.ext fun v => hw u v
      have h' : (g.comp (LinearMap.mulRight K c)).comp (LinearMap.mulRight K r) = 0 :=
        b.ext fun u => LinearMap.congr_fun (h u) c
      exact LinearMap.congr_fun h' a
    | zero => simp
    | add x y _ _ hx hy => intro a c; simp [mul_add, add_mul, hx, hy]
    | neg x _ hx => intro a c; simp [hx]
    | left_absorb z x _ hx => intro a c; rw [← mul_assoc]; exact hx _ _
    | right_absorb z x _ hx => intro a c; simpa only [mul_assoc] using hx a (z*c)
  let q := proj K X
  obtain ⟨s, hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (show Function.Surjective q from RingCon.mkₐ_surjective _))
  refine ⟨g.comp s, fun w => ?_⟩
  have hq : q (s (q (b w))) = q (b w) := LinearMap.congr_fun hs (q (b w))
  have hz : q (s (q (b w)) - b w) = 0 := by rw [map_sub, hq, sub_self]
  have he := kill _ ((dualIdeal K X).ringCon.eq.mp hz) 1 1
  simp only [one_mul, mul_one, map_sub, gh] at he
  exact sub_eq_zero.mp he

private theorem witness {t : FreeMonoid I → K} {X : I → A} {d : ℕ}
    (ht : KoszulTensor X d t) (hne : t ≠ 0) :
    ∃ w, w.length = d ∧ t w ≠ 0 := by
  by_contra! h
  exact hne (funext fun w => by
    by_cases e : w.length = d
    · exact h w e
    · exact ht.1 w e)

private theorem criterion (X : I → A) [FiniteDimensional K (QuadraticDual K X)]
    (hf : FrobeniusForm K (QuadraticDual K X)) (d : ℕ) (hd : TopDegree K X d) :
    IsSymmetric K (QuadraticDual K X) ↔ CyclicPotential K X d := by
  classical
  let M := mon K X
  have mm (u v) : M (u*v) = M u * M v := mon_mul X u v
  have m1 : M 1 = 1 := map_one (proj K X)
  have vanish (w : FreeMonoid I) (hw : d < w.length) : M w = 0 := by
    apply (forall_dual_apply_eq_zero_iff K _).mp
    intro l
    have h := congrFun (hd.2 _ hw _ (tensor_of_form X l w.length)) w
    simpa [M] using h
  have top (w : FreeMonoid I) (hw : w.length = d) (v : FreeMonoid I) (hv : v ≠ 1) :
      M w * M v = 0 := by
    rw [← mm]
    apply vanish
    have := mt length_eq_zero.mp hv
    rw [length_mul]; omega
  rw [symm_iff_trace]
  constructor
  · rintro ⟨f, hc, hn⟩
    refine ⟨_, tensor_of_form X f d, ?_, ?_⟩
    · intro hz
      obtain ⟨t, ht, hne⟩ := hd.1
      obtain ⟨w, hw, htw⟩ := witness ht hne
      obtain ⟨l, hl⟩ := form_of_tensor X ht
      have hfw : f (M w) = 0 := by simpa [M, hw] using congrFun hz w
      have hm : M w = 0 := by
        apply hn
        exact mon_ext X (f.comp (LinearMap.mulLeft K (M w))) (fun v => by
          change f (M w * M v) = 0
          by_cases hv : v = 1
          · simp [hv, m1, hfw]
          · rw [top w hw v hv, map_zero])
      exact htw ((hl w).symm.trans (by rw [show mon K X w = 0 from hm, map_zero]))
    · intro i w
      simp only [length_mul, Nat.add_comm (of i).length w.length, mon_mul,
        hc (mon K X (of i)) (mon K X w)]
  · rintro ⟨t, ht, hne, hc⟩
    obtain ⟨f, hft⟩ := form_of_tensor X ht
    have cyc (u v : FreeMonoid I) : t (u*v) = t (v*u) := by
      induction u using FreeMonoid.inductionOn' generalizing v with
      | one => simp
      | of_mul i u ih => rw [mul_assoc, hc, mul_assoc, ih, mul_assoc]
    refine ⟨f, ?_, ?_⟩
    · have h : ∀ p r, f (proj K X p * proj K X r) = f (proj K X r * proj K X p) := by
        intro p r
        rw [← map_mul, ← map_mul]
        exact trace_from_basis (wordBasis K I) (f.comp (proj K X).toLinearMap)
          (fun u v => by
            rw [word_mul, word_mul]
            exact (hft _).trans ((cyc u v).trans (hft _).symm)) p r
      have hs : Function.Surjective (proj K X) := RingCon.mkₐ_surjective _
      intro x y
      obtain ⟨p, rfl⟩ := hs x
      obtain ⟨r, rfl⟩ := hs y
      exact h p r
    · obtain ⟨e, he⟩ := hf
      obtain ⟨w, hw, htw⟩ := witness ht hne
      have hfw : f (M w) ≠ 0 := (hft w).symm ▸ htw
      intro x hx
      by_contra hne'
      let P := fun m => ∃ u, FreeMonoid.length u = m ∧ x * M u ≠ 0
      have hp : P 0 := ⟨1, by simp, by simp [m1, hne']⟩
      obtain ⟨u, hu, hy⟩ := Nat.findGreatest_spec (Nat.zero_le d) hp
      let y := x * M u
      have kill (v : FreeMonoid I) (hv : v ≠ 1) : y * M v = 0 := by
        change x * M u * M v = 0
        rw [mul_assoc, ← mm]
        by_contra h
        have hle : (u*v).length ≤ d := by
          by_contra! hgt
          exact h (by rw [vanish _ hgt, mul_zero])
        have hmax := Nat.le_findGreatest hle (show P (u*v).length from ⟨_, rfl, h⟩)
        have := mt length_eq_zero.mp hv
        rw [length_mul] at hmax
        omega
      -- 两个被所有正次单项式右乘为零的元在 Frobenius 同构下成比例。
      have rel : e 1 y • M w = e 1 (M w) • y := by
        apply e.injective
        ext a
        apply sub_eq_zero.mp
        change (e (e 1 y • M w) - e (e 1 (M w) • y)) a = 0
        refine mon_ext X _ ?_ a
        intro v
        simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          he (M w), he y]
        change e 1 y * e 1 (M w * M v) - e 1 (M w) * e 1 (y * M v) = 0
        by_cases hv : v = 1
        · simp [hv, m1, mul_comm]
        · simp [top w hw v hv, kill v hv]
      have hfy : f y = 0 := hx (M u)
      have hz := congrArg f rel
      simp only [map_smul, hfy, smul_eq_mul, mul_zero] at hz
      have hy0 := (mul_eq_zero.mp hz).resolve_right hfw
      apply hy
      apply e.injective
      ext a
      rw [map_zero]
      exact mon_ext X (e y) (fun v => by
        rw [he]
        change e 1 (y * M v) = 0
        by_cases hv : v = 1
        · simp [hv, m1, hy0]
        · rw [show y * mon K X v = 0 from kill v hv, map_zero]) a


/-- 从有限基提升到自由代数，得到所有非零 Koszul 张量次数的统一上界。 -/
private theorem has_top (X : I → A) [FiniteDimensional K (QuadraticDual K X)] :
    ∃ d, TopDegree K X d := by
  classical
  let b := Module.finBasis K (QuadraticDual K X)
  have hs : Function.Surjective (proj K X) := RingCon.mkₐ_surjective _
  choose p hp using fun i => hs (b i)
  let B := wordBasis K I
  let s := fun i => (B.repr (p i)).support
  let N := Finset.univ.sup (fun i => (s i).sup FreeMonoid.length)
  let P := fun m => ∃ t : FreeMonoid I → K, KoszulTensor X m t ∧ t ≠ 0
  have hb (m) (hm : P m) : m ≤ N := by
    obtain ⟨t, ht, hne⟩ := hm
    obtain ⟨f, hf⟩ := form_of_tensor X ht
    by_contra! h
    have hz : f = 0 := by
      apply b.ext
      intro i
      rw [← hp i]
      have hr : ∑ w ∈ s i, B.repr (p i) w • B w = p i := B.linearCombination_repr (p i)
      change f (proj K X (p i)) = 0
      conv_lhs => rw [← hr]
      rw [map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro w hw
      have hle : w.length ≤ N :=
        le_trans (Finset.le_sup (f := FreeMonoid.length) hw)
          (Finset.le_sup (f := fun j => (s j).sup FreeMonoid.length) (Finset.mem_univ i))
      rw [map_smul, map_smul]
      change _ • f (mon K X w) = _
      rw [hf, ht.1 w (by omega), smul_zero]
    exact hne (funext fun w => (hf w).symm.trans (by simp [hz]))
  have h0 : P 0 := by
    refine ⟨fun w => if w.length = 0 then 1 else 0, ⟨fun w hw => if_neg hw, ?_⟩, ?_⟩
    · intro u v
      simp [length_mul]
    · intro h
      simpa using congrFun h 1
  refine ⟨Nat.findGreatest P N, Nat.findGreatest_spec (Nat.zero_le N) h0, ?_⟩
  intro m hm t ht
  by_contra hne
  have hp' : P m := ⟨t, ht, hne⟩
  exact (not_le.mpr hm) (Nat.le_findGreatest (hb m hp') hp')
end General

section PolynomialTest
open FreeMonoid ExteriorAlgebra MvPolynomial
private theorem polynomial_test (K : Type) [Field K] [CharZero K] (n : ℕ) :
    CyclicPotential K (X : Fin n → MvPolynomial (Fin n) K) n ↔ n = 0 ∨ Odd n := by
  classical
  constructor
  · rintro ⟨t, ht, hn, hc⟩
    obtain ⟨w, hw, htw⟩ := witness ht hn
    induction w using FreeMonoid.casesOn with
    | one => left; simpa using hw.symm
    | of_mul i w =>
      right
      rw [length_mul, length_of] at hw
      have h := slide t (poly_swap ht) i w 1 1
      simp only [one_mul, mul_one, ← hc] at h
      rcases Nat.even_or_odd w.length with he | ho
      · rw [Nat.odd_iff]
        have := Nat.even_iff.mp he
        omega
      · rw [ho.neg_one_pow, neg_one_mul] at h
        exact (htw (CharZero.eq_neg_self_iff.mp h)).elim
  · intro hn
    let t : FreeMonoid (Fin n) → K := fun w =>
      if w.length = n then volume K n (ev K n w) else 0
    have hs (u v : FreeMonoid (Fin n)) (i j : Fin n) :
        t (u * (of i * of j) * v) = -t (u * (of j * of i) * v) := by
      have hij := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := K)
        ((Pi.basisFun K (Fin n)) i) ((Pi.basisFun K (Fin n)) j))
      simp only [t, length_mul, length_of, ev, map_mul, FreeMonoid.lift_eval_of]
      rw [hij, mul_neg, neg_mul, map_neg]
      split <;> simp
    refine ⟨t, ⟨fun w hw => if_neg hw, ?_⟩, ?_, ?_⟩
    · intro u v
      apply CharZero.eq_neg_self_iff.mp
      rw [← Finset.sum_neg_distrib]
      apply Fintype.sum_equiv (Equiv.prodComm _ _)
      rintro ⟨i,j⟩
      change t (u * (of i * of j) * v) • (X i * X j : MvPolynomial (Fin n) K) =
        -(t (u * (of j * of i) * v) • (X j * X i))
      rw [hs, neg_smul, mul_comm]
    · obtain ⟨w, hw, he⟩ := realize_top K n
      intro hz
      have h := congrFun hz w
      simp [t, hw, he, volume, Basis.coord_apply] at h
    · intro i w
      by_cases h : 1 + w.length = n
      · have he : Even w.length := by
          rw [Nat.even_iff]
          rcases hn with hz | ho
          · omega
          · rw [Nat.odd_iff] at ho
            omega
        simpa only [one_mul, mul_one, he.neg_one_pow] using slide t hs i w 1 1
      · simp [t, length_mul, h, Nat.add_comm w.length 1]
end PolynomialTest
end OMA.S_mo_321191_c2

open OMA.S_mo_321191_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_321191_c2.main := by
  constructor
  · intro K _ _ n
    exact ⟨(exterior_parity K n).trans (polynomial_test K n).symm, polynomial_test K n⟩
  · intro K I A _ _ _ _ X _ hf
    constructor
    · intro h
      obtain ⟨d, hd⟩ := has_top (K := K) X
      exact ⟨d, hd, (criterion X hf d hd).mp h⟩
    · rintro ⟨d, hd, hc⟩
      exact (criterion X hf d hd).mpr hc
