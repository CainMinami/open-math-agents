import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R1

/-!
# Simple quotients in the puncture step

Concentrate the exponent of the erased letter in slot zero by integer row
operations. The projected tail then has perfect quotient. Indeed, in an
abelian image killing that tail, adjoining the exponent coordinate would
give a cyclic group projecting onto the integers with a nontrivial kernel.

Finite generation detects every remaining failure by a simple quotient.
The two inputs concern simultaneous avoidance of finite simple images and
then elimination of infinite simple images by enlarging the tail subgroup.
-/

open AndrewsCurtis Function Multiplicative Subgroup
open OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1 (replace_mod_others)

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1_H1_R1

variable {n : ℕ}

private theorem shift {r : RelatorTuple (n+1)} (hr : NormallyGenerates r)
    (i j : Fin (n+1)) (hij : i ≠ j) (k : ℤ) :
    let s := update r i (r i * r j ^ k)
    Equivalent r s ∧ NormallyGenerates s := by
  intro s
  constructor
  · apply replace_mod_others
    rw [inv_mul_cancel_left]
    apply Subgroup.zpow_mem
    exact subset_normalClosure ⟨j, hij.symm, rfl⟩
  · let N := normalClosure (Set.range s)
    have mem (a) : s a ∈ N := subset_normalClosure ⟨a, rfl⟩
    have other (a) (ha : a ≠ i) : r a ∈ N := by
      simpa only [s, update_of_ne ha] using mem a
    apply top_unique
    rw [← show normalClosure (Set.range r) = ⊤ from hr]
    apply normalClosure_le_normal
    rintro _ ⟨a, rfl⟩
    by_cases h : a = i
    · subst a
      have hm := N.mul_mem (mem i) (N.inv_mem (N.zpow_mem (other j hij.symm) k))
      change r i ∈ N
      simp only [s, update_self, mul_inv_cancel_right] at hm
      exact hm
    · exact other a h

/-- At a minimum of the total absolute exponent, two nonzero entries
would permit a strict decrease by a single Euclidean division. -/
theorem align (r : RelatorTuple (n+1)) (hr : NormallyGenerates r) :
    ∃ s, Equivalent r s ∧ NormallyGenerates s ∧
      ∀ j : Fin n, FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1)) (s j.succ) = 1 := by
  classical
  let exponent := FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1))
  let e (a : RelatorTuple (n+1)) (i : Fin (n+1)) := (exponent (a i)).toAdd
  let weight (a : RelatorTuple (n+1)) := ∑ i, (e a i).natAbs
  let P (m : ℕ) := ∃ a, Equivalent r a ∧ NormallyGenerates a ∧ weight a = m
  have hex : ∃ m, P m := ⟨_, r, .refl _, hr, rfl⟩
  obtain ⟨a, ha, hgen, hw⟩ := Nat.find_spec hex
  have smaller (i j) (hij : i ≠ j) (hj : e a j ≠ 0) :
      (e a i).natAbs < (e a j).natAbs := by
    by_contra! hle
    let k := -(e a i / e a j)
    let b := update a i (a i * a j ^ k)
    obtain ⟨hab, hb⟩ := shift hgen i j hij k
    have eq : e b i = e a i % e a j := by
      simp only [e, b, update_self, map_mul, map_zpow, toAdd_mul, Int.toAdd_zpow]
      rw [Int.emod_def]
      dsimp [k, e]
      ring
    have lt : (e b i).natAbs < (e a i).natAbs := by
      rw [eq]
      have := Int.emod_nonneg (e a i) hj
      have := (Int.emod_lt_abs (e a i) hj).trans_eq (Int.abs_eq_natAbs _)
      omega
    have hlt : weight b < weight a := by
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ _, lt⟩
      by_cases hl : l = i
      · exact hl ▸ lt.le
      · simp only [e, b, update_of_ne hl, le_refl]
    exact (Nat.find_min' hex (show P (weight b) from
      ⟨b, .trans _ _ _ ha hab, hb, rfl⟩)).not_gt (hw ▸ hlt)
  by_cases hx : ∃ i, e a i ≠ 0
  · obtain ⟨i, hi⟩ := hx
    let s := fun j => a (Equiv.swap 0 i j)
    refine ⟨s, .trans _ _ _ ha (.rel _ _ (.swap a 0 i)), ?_, ?_⟩
    · have eq : Set.range s = Set.range a := (Equiv.swap 0 i).surjective.range_comp a
      unfold NormallyGenerates
      rw [eq]
      exact hgen
    · intro j
      let l := Equiv.swap 0 i j.succ
      have hl : l ≠ i := by
        simpa only [l, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] using j.succ_ne_zero
      change e a l = 0
      by_contra he
      exact (smaller l i hl hi).asymm (smaller i l hl.symm he)
  · push Not at hx
    exact ⟨a, ha, hgen, fun j => hx j.succ⟩

/-- The two coordinates separate the missing generator from the projected ones. -/
theorem no_abelian_image {r : RelatorTuple (n+1)}
    (hr : NormallyGenerates r ∧ ∀ j : Fin n,
      FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1)) (r j.succ) = 1)
    {G : Type} [Group G] [IsMulCommutative G]
    (f : FreeGroup (Fin n) →* G) (hf :
      normalClosure (Set.range fun j : Fin n =>
        FreeGroup.lift (Fin.cons 1 (FreeGroup.of : Fin n → FreeGroup (Fin n))) (r j.succ)) ≤ f.ker) (x : FreeGroup (Fin n)) :
    f x = 1 := by
  let exponent := FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1))
  let eraseFirst := FreeGroup.lift (Fin.cons 1 (FreeGroup.of : Fin n → FreeGroup (Fin n)))
  let F := exponent.prod (f.comp eraseFirst)
  let z := F (r 0)
  have all (w) : F w ∈ zpowers z := by
    have le : normalClosure (Set.range r) ≤ (zpowers z).comap F := by
      apply normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      change F (r i) ∈ zpowers z
      cases i using Fin.cases with
      | zero => exact mem_zpowers z
      | succ j =>
        have he : f (eraseFirst (r j.succ)) = 1 :=
          hf (subset_normalClosure ⟨j, rfl⟩)
        have h : F (r j.succ) = 1 := Prod.ext (hr.2 j) he
        rw [h]
        exact one_mem _
    rw [show normalClosure (Set.range r) = ⊤ from hr.1] at le
    exact le (mem_top w)
  have hz : z.1.toAdd ≠ 0 := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (all (FreeGroup.of 0))
    have he := congrArg (fun p => p.1.toAdd) hk
    change (z.1 ^ k).toAdd = (exponent (FreeGroup.of 0)).toAdd at he
    rw [Int.toAdd_zpow] at he
    simp [exponent] at he
    intro h
    simp [h] at he
  have gen (i : Fin n) : f (FreeGroup.of i) = 1 := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (all (FreeGroup.of i.succ))
    have he := congrArg (fun p => p.1.toAdd) hk
    change (z.1 ^ k).toAdd = (exponent (FreeGroup.of i.succ)).toAdd at he
    rw [Int.toAdd_zpow] at he
    simp [exponent, hz] at he
    subst k
    simpa [F, eraseFirst] using congrArg Prod.snd hk.symm
  induction x using FreeGroup.induction_on with
  | C1 => exact map_one f
  | of i => exact gen i
  | inv_of i ih => simp [ih]
  | mul _ _ ih ik => simp [ih, ik]

/-- Finite generation keeps the supremum of a chain of proper normal
subgroups proper, so a nontrivial presented group has a simple image. -/
theorem simple_image (N : Subgroup (FreeGroup (Fin n))) [N.Normal] (hne : N ≠ ⊤) :
    ∃ (G : Type) (_ : Group G) (_ : IsSimpleGroup G)
      (f : FreeGroup (Fin n) →* G), Surjective f ∧ N ≤ f.ker := by
  let A := {H : Subgroup (FreeGroup (Fin n)) | H.Normal ∧ H ≠ ⊤}
  have bound (c : Set (Subgroup (FreeGroup (Fin n)))) (hc : c ⊆ A)
      (chain : IsChain (· ≤ ·) c) (y) (hy : y ∈ c) :
      ∃ U ∈ A, ∀ z ∈ c, z ≤ U := by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    let K : c → Subgroup (FreeGroup (Fin n)) := Subtype.val
    have (i : c) : (K i).Normal := (hc i.property).1
    have hd : Directed (· ≤ ·) K := directedOn_iff_directed.mp chain.directedOn
    refine ⟨⨆ i, K i, ⟨iSup_normal K, ?_⟩, fun z hz => le_iSup K ⟨z, hz⟩⟩
    intro ht
    have mem (i : Fin n) : ∃ j, FreeGroup.of i ∈ K j := by
      rw [← mem_iSup_of_directed hd, ht]
      exact mem_top _
    choose j hj using mem
    obtain ⟨l, hl⟩ := hd.finite_le j
    apply (hc l.property).2
    apply top_unique
    intro x hx
    clear hx
    change x ∈ K l
    induction x using FreeGroup.induction_on with
    | C1 => exact one_mem _
    | of i => exact hl i (hj i)
    | inv_of _ ih => exact (K l).inv_mem ih
    | mul _ _ ih ik => exact (K l).mul_mem ih ik
  obtain ⟨M, hNM, hM, hmax⟩ :=
    zorn_le_nonempty₀ A bound N ⟨inferInstance, hne⟩
  have : M.Normal := hM.1
  have : Nontrivial (FreeGroup (Fin n) ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.2
  let q := QuotientGroup.mk' M
  have sur : Surjective q := QuotientGroup.mk'_surjective M
  have ker : q.ker = M := QuotientGroup.ker_mk' M
  have simple : IsSimpleGroup (FreeGroup (Fin n) ⧸ M) := by
    constructor
    intro H hH
    by_cases ht : H.comap q = ⊤
    · right
      exact comap_injective sur (ht.trans (comap_top q).symm)
    · left
      apply comap_injective sur
      rw [MonoidHom.comap_bot, ker]
      have le : M ≤ H.comap q := by
        intro x hx
        rw [← ker] at hx
        change q x ∈ H
        rw [MonoidHom.mem_ker.mp hx]
        exact one_mem _
      exact le_antisymm (hmax ⟨normal_comap q, ht⟩ le) le
  exact ⟨_, inferInstance, simple, q, sur, ker.symm ▸ hNM⟩

private theorem noncommutative_image {r : RelatorTuple (n+1)}
    (hr : NormallyGenerates r ∧ ∀ j : Fin n,
      FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1)) (r j.succ) = 1)
    {G : Type} [Group G] [Nontrivial G] (f : FreeGroup (Fin n) →* G)
    (sur : Surjective f) (ker :
      normalClosure (Set.range fun j : Fin n =>
        FreeGroup.lift (Fin.cons 1 (FreeGroup.of : Fin n → FreeGroup (Fin n))) (r j.succ)) ≤ f.ker) :
    ∃ x y : G, x * y ≠ y * x := by
  by_contra! h
  have comm : IsMulCommutative G := ⟨⟨h⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨y, rfl⟩ := sur x
  exact hx (no_abelian_image hr f ker y)

/-- Simultaneously remove all finite nonabelian simple images of the
projected presentation, retaining the exponent normalization. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  let exponent := FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1))
  let eraseFirst := FreeGroup.lift (Fin.cons 1 (FreeGroup.of : Fin n → FreeGroup (Fin n)))
  let tailSubgroup (r : RelatorTuple (n+1)) :=
    normalClosure (Set.range (fun j : Fin n => eraseFirst (r j.succ)))
  let Aligned (r : RelatorTuple (n+1)) :=
    NormallyGenerates r ∧ ∀ j : Fin n, exponent (r j.succ) = 1
  let Obstruction (C : Type → Prop) (r : RelatorTuple (n+1)) :=
    ∃ (G : Type) (_ : Group G) (_ : IsSimpleGroup G), C G ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      ∃ f : FreeGroup (Fin n) →* G, Surjective f ∧ tailSubgroup r ≤ f.ker
  ∀ r : RelatorTuple (n+1), Aligned r →
    Obstruction Finite r →
      ∃ s, Equivalent r s ∧ Aligned s ∧ ¬ Obstruction Finite s

/-- When only infinite simple images remain, find new tail words whose
normal closure contains the old one and which hit every such image. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  let exponent := FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1))
  let eraseFirst := FreeGroup.lift (Fin.cons 1 (FreeGroup.of : Fin n → FreeGroup (Fin n)))
  let tailSubgroup (r : RelatorTuple (n+1)) :=
    normalClosure (Set.range (fun j : Fin n => eraseFirst (r j.succ)))
  let Aligned (r : RelatorTuple (n+1)) :=
    NormallyGenerates r ∧ ∀ j : Fin n, exponent (r j.succ) = 1
  let Obstruction (C : Type → Prop) (r : RelatorTuple (n+1)) :=
    ∃ (G : Type) (_ : Group G) (_ : IsSimpleGroup G), C G ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      ∃ f : FreeGroup (Fin n) →* G, Surjective f ∧ tailSubgroup r ≤ f.ker
  ∀ r : RelatorTuple (n+1), Aligned r →
    ¬ Obstruction Finite r → Obstruction Infinite r →
    ∃ s, Equivalent r s ∧ tailSubgroup r ≤ tailSubgroup s ∧
      ∀ (G : Type) [Group G] [IsSimpleGroup G] [Infinite G],
        (∃ x y : G, x * y ≠ y * x) →
        ∀ f : FreeGroup (Fin n) →* G, Surjective f → tailSubgroup r ≤ f.ker →
          ∃ j : Fin n, f (eraseFirst (s j.succ)) ≠ 1

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1.H1 := by
  intro finiteStep infiniteStep n hn r hr
  let exponent := FreeGroup.lift (Fin.cons (ofAdd (1 : ℤ)) (fun _ : Fin n => 1))
  let eraseFirst := FreeGroup.lift (Fin.cons 1 (FreeGroup.of : Fin n → FreeGroup (Fin n)))
  let tailSubgroup (r : RelatorTuple (n+1)) :=
    normalClosure (Set.range (fun j : Fin n => eraseFirst (r j.succ)))
  let Aligned (r : RelatorTuple (n+1)) :=
    NormallyGenerates r ∧ ∀ j : Fin n, exponent (r j.succ) = 1
  let Obstruction (C : Type → Prop) (r : RelatorTuple (n+1)) :=
    ∃ (G : Type) (_ : Group G) (_ : IsSimpleGroup G), C G ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      ∃ f : FreeGroup (Fin n) →* G, Surjective f ∧ tailSubgroup r ≤ f.ker
  obtain ⟨a, ha, hga⟩ := align r hr
  obtain ⟨b, hb, hgb, hf⟩ :
      ∃ b, Equivalent a b ∧ Aligned b ∧ ¬ Obstruction Finite b := by
    by_cases h : Obstruction Finite a
    · exact finiteStep n hn a hga h
    · exact ⟨a, .refl _, hga, h⟩
  have path : Equivalent r b := .trans _ _ _ ha hb
  by_cases ht : tailSubgroup b = ⊤
  · exact ⟨b, path, ht⟩
  have hi : Obstruction Infinite b := by
    have normal : (tailSubgroup b).Normal := normalClosure_normal
    obtain ⟨G, g, simple, f, sur, ker⟩ := simple_image _ ht
    have nc := noncommutative_image hgb f sur ker
    rcases finite_or_infinite G with h | h
    · exact (hf ⟨G, g, simple, h, nc, f, sur, ker⟩).elim
    · exact ⟨G, g, simple, h, nc, f, sur, ker⟩
  obtain ⟨s, hs, le, hits⟩ := infiniteStep n hn b hgb hf hi
  refine ⟨s, .trans _ _ _ path hs, ?_⟩
  change tailSubgroup s = ⊤
  by_contra hne
  have normal : (tailSubgroup s).Normal := normalClosure_normal
  obtain ⟨G, g, simple, f, sur, ker⟩ := simple_image _ hne
  have old := le.trans ker
  have nc := noncommutative_image hgb f sur old
  rcases finite_or_infinite G with h | h
  · exact hf ⟨G, g, simple, h, nc, f, sur, old⟩
  · obtain ⟨j, hj⟩ := hits G nc f sur old
    exact hj (ker (subset_normalClosure ⟨j, rfl⟩))

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1_H1_R1
