import OMAStatements.S_oeis_a233123_c2

open OMA.S_oeis_a233123_c2
open PowerSeries

namespace A233123Count

private abbrev Row := Fin 2 → Fin 6
private def horizontal (r : Row) : Prop := ¬ Clash (r 0) (r 1)
private def step (r s : Row) : Prop := horizontal s ∧ ∀ j, ¬ Clash (r j) (s j)
private def small (r : Row) : Prop := ∀ j, r j ≠ 2 ∧ r j ≠ 3
private def allowed (b : Bool) (r : Row) : Prop := b = true ∨ small r

private instance (r s : Row) : Decidable (step r s) := by
  unfold step horizontal Clash
  infer_instance

private instance (b : Bool) (r : Row) : Decidable (allowed b r) := by
  unfold allowed small
  infer_instance

private def Next (b : Bool) (r : Row) := {s : Row // step r s ∧ allowed b s}

private instance (b : Bool) (r : Row) : Fintype (Next b r) := by
  unfold Next
  infer_instance

private theorem next_count (b : Bool) (r : Row) (hr : horizontal r) (ha : allowed b r) :
    Nat.card (Next b r) = if b then 12 else 4 := by
  revert hr ha
  have h : ∀ (b : Bool) (u v : Fin 6),
      horizontal (Fin.cons u (Fin.cons v Fin.elim0)) →
      allowed b (Fin.cons u (Fin.cons v Fin.elim0)) →
      Fintype.card {s : Row // step (Fin.cons u (Fin.cons v Fin.elim0)) s ∧ allowed b s}
        = if b then 12 else 4 := by
    unfold horizontal Clash
    decide
  have he : r = Fin.cons (r 0) (Fin.cons (r 1) Fin.elim0) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  intro hr ha
  rw [Nat.card_eq_fintype_card]
  exact h b _ _ hr ha

private def Path (b : Bool) (r : Row) (n : ℕ) :=
  {x : Fin (n+1) → Row // x 0 = r ∧
    (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ ∀ i, allowed b (x i)}

private instance (b : Bool) (r : Row) (n : ℕ) : Finite (Path b r n) := by
  unfold Path
  infer_instance

private def path_succ (b : Bool) (r : Row) (n : ℕ) (ha : allowed b r) :
    Path b r (n+1) ≃ Σ s : Next b r, Path b s.val n := by
  refine
    { toFun := fun x =>
        ⟨⟨x.val 1, ?_, x.property.2.2 1⟩,
          ⟨fun i => x.val i.succ, rfl, ?_, fun i => x.property.2.2 i.succ⟩⟩
      invFun := fun ⟨s,x⟩ => ⟨Fin.cons r x.val, rfl, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := x.property.2.1 0
    rwa [show (0 : Fin (n+1)).castSucc = 0 from rfl, x.property.1] at h
  · intro i
    exact x.property.2.1 i.succ
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change step r (x.val 0)
      rw [x.property.1]
      exact s.property.1
    · exact x.property.2.1 j
  · intro i
    exact Fin.cases ha (fun j => x.property.2.2 j) i
  · intro x
    apply Subtype.ext
    funext i
    refine Fin.cases x.property.1.symm (fun _ => rfl) i
  · rintro ⟨⟨s, hs⟩, ⟨x, hx, ht⟩⟩
    change x 0 = s at hx
    subst s
    rfl

private theorem path_count (n : ℕ) (b : Bool) (r : Row)
    (hr : horizontal r) (ha : allowed b r) :
    Nat.card (Path b r n) = (if b then 12 else 4)^n := by
  induction n generalizing r with
  | zero =>
    have e : Path b r 0 ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨fun _ => r, rfl, Fin.elim0, fun _ => ha⟩,
        fun x => Subtype.ext (funext fun i => by fin_cases i; exact x.property.1.symm),
        fun x => by cases x; rfl⟩
    simp [Nat.card_congr e]
  | succ n ih =>
    rw [Nat.card_congr (path_succ b r n ha), Nat.card_sigma]
    have hs : ∀ s : Next b r, Nat.card (Path b s.val n) = (if b then 12 else 4)^n :=
      fun s => ih s.val s.property.1.1 s.property.2
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, next_count b r hr ha, pow_succ, Nat.mul_comm]

private def start : Row := Fin.cons 0 (Fin.cons 1 Fin.elim0)
private abbrev Grid (n : ℕ) := Fin (n+1) → Row

private def first (p q : Fin 6) {n : ℕ} (x : Grid n) : Prop :=
  ∀ i j, x i j = q → ∃ k l, pos k l < pos i j ∧ x k l = p

private def left (n : ℕ) : Set (Grid n) :=
  {x | x 0 = start ∧ (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ first 2 3 x}

private def right (n : ℕ) : Set (Grid n) :=
  {x | x 0 = start ∧ (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ first 3 2 x}

private theorem good_eq (n : ℕ) : {x : Grid n | Good x} = left n := by
  ext x
  change Good x ↔ x 0 = start ∧ (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ first 2 3 x
  constructor
  · rintro ⟨hh,hv,⟨_,hz⟩,ho,hf⟩
    have hz : x 0 0 = 0 := hz
    have h1 : x 0 1 = 1 := by
      have test : ∀ v : Fin 6, ¬ Clash 0 v → (v = 2 ∨ v = 3 ∨ v = 4 → False) → v = 1 := by
        unfold Clash
        decide
      apply test _ (hz ▸ hh 0)
      intro hc
      obtain ⟨k,l,hp,he⟩ := ho 0 1 hc
      change 2 * (k : ℕ) + (l : ℕ) < 1 at hp
      have hk : k = 0 := Fin.ext (show (k : ℕ) = 0 by omega)
      have hl : l = 0 := Fin.ext (show (l : ℕ) = 0 by omega)
      subst k
      subst l
      rw [hz] at he
      contradiction
    refine ⟨?_, fun i => ⟨hh _, hv _ _ rfl⟩, hf⟩
    funext j
    fin_cases j
    · exact hz
    · exact h1
  · rintro ⟨hs,hp,hf⟩
    refine ⟨?_, ?_, ⟨Nat.zero_lt_succ n, congrFun hs 0⟩, ?_, hf⟩
    · intro i
      refine Fin.cases ?_ (fun j => (hp j).1) i
      rw [hs]
      unfold Clash
      decide
    · intro i k h
      have hi : (i : ℕ) < n := by have := k.isLt; omega
      let j : Fin n := ⟨i,hi⟩
      have h₁ : j.castSucc = i := Fin.ext rfl
      have h₂ : j.succ = k := Fin.ext h.symm
      simpa only [h₁,h₂] using (hp j).2
    · intro i j hc
      refine ⟨0,1,?_,congrFun hs 1⟩
      have hi : i ≠ 0 := by
        rintro rfl
        rw [hs] at hc
        fin_cases j <;> exact (by decide : ¬ _) hc
      have hv : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      change 1 < 2 * (i : ℕ) + (j : ℕ)
      omega

private theorem first_either {n : ℕ} (x : Grid n) : first 2 3 x ∨ first 3 2 x := by
  classical
  by_cases h : first 2 3 x
  · exact Or.inl h
  right
  unfold first at h
  push_neg at h
  obtain ⟨i,j,h3,hm⟩ := h
  intro k l h2
  refine ⟨i,j,lt_of_le_of_ne (le_of_not_gt (fun hlt => hm k l hlt h2)) ?_,h3⟩
  intro he
  unfold pos at he
  have hi : i = k := Fin.ext (by have := j.isLt; have := l.isLt; omega)
  subst k
  have hj : j = l := Fin.ext (by omega)
  subst l
  rw [h2] at h3
  contradiction

private theorem first_both {n : ℕ} {x : Grid n} (h : first 2 3 x) (h' : first 3 2 x) :
    ∀ i, small (x i) := by
  have descend (p : ℕ) : ∀ i j, pos i j = p → x i j = 2 ∨ x i j = 3 → False := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro i j he hc
      rcases hc with h2 | h3
      · obtain ⟨k,l,hlt,hc⟩ := h' i j h2
        exact ih _ (he ▸ hlt) k l rfl (Or.inr hc)
      · obtain ⟨k,l,hlt,hc⟩ := h i j h3
        exact ih _ (he ▸ hlt) k l rfl (Or.inl hc)
  exact fun i j => ⟨fun h2 => descend _ i j rfl (Or.inl h2),
    fun h3 => descend _ i j rfl (Or.inr h3)⟩

private def flip : Equiv.Perm (Fin 6) := Equiv.swap 2 3

private theorem flip_clash (u v : Fin 6) : Clash (flip u) (flip v) ↔ Clash u v := by
  revert u v
  unfold flip Clash
  decide

private theorem flip_start (j : Fin 2) : flip (start j) = start j := by
  revert j
  unfold flip start
  decide

private theorem same_count (n : ℕ) : (left n).ncard = (right n).ncard := by
  let e : Equiv.Perm (Grid n) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => flip
  have hp (x : Grid n) : x ∈ left n ↔ e x ∈ right n := by
    change (x 0 = start ∧ (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ first 2 3 x) ↔
      ((fun j => flip (x 0 j)) = start ∧
        (∀ i : Fin n, step (fun j => flip (x i.castSucc j)) (fun j => flip (x i.succ j))) ∧
        first 3 2 (fun i j => flip (x i j)))
    have hstart : ((fun j => flip (x 0 j)) = start) ↔ x 0 = start := by
      constructor
      · intro h
        funext j
        exact flip.injective ((congrFun h j).trans (flip_start j).symm)
      · intro h
        rw [h]
        exact funext flip_start
    have h2 (v : Fin 6) : flip v = 2 ↔ v = 3 := by
      rw [← show flip 3 = 2 by decide, Equiv.apply_eq_iff_eq]
    have h3 (v : Fin 6) : flip v = 3 ↔ v = 2 := by
      rw [← show flip 2 = 3 by decide, Equiv.apply_eq_iff_eq]
    simp only [hstart, step, horizontal, flip_clash, first, h2, h3]
  exact Nat.card_congr (e.subtypeEquiv hp)

private theorem half (n : ℕ) : 2 * a (n+1) = 12^n + 4^n := by
  have hu : left n ∪ right n = {x : Grid n | x 0 = start ∧
      (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ ∀ i, allowed true (x i)} := by
    ext x
    have hf := first_either x
    simp only [Set.mem_union, left, right, Set.mem_setOf_eq, allowed, true_or]
    tauto
  have hi : left n ∩ right n = {x : Grid n | x 0 = start ∧
      (∀ i : Fin n, step (x i.castSucc) (x i.succ)) ∧ ∀ i, allowed false (x i)} := by
    ext x
    simp only [Set.mem_inter_iff, left, right, Set.mem_setOf_eq, allowed, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨⟨hs,hp,h⟩,_,_,h'⟩
      exact ⟨hs,hp,first_both h h'⟩
    · rintro ⟨hs,hp,h⟩
      exact ⟨⟨hs,hp,fun i j he => ((h i j).2 he).elim⟩,
        ⟨hs,hp,fun i j he => ((h i j).1 he).elim⟩⟩
  have h := Set.ncard_union_add_ncard_inter (left n) (right n)
  rw [hu,hi,← same_count,← good_eq] at h
  change Nat.card (Path true start n) + Nat.card (Path false start n) = a (n+1) + a (n+1) at h
  rw [path_count n true start (by unfold horizontal Clash; decide) (by decide),
    path_count n false start (by unfold horizontal Clash; decide) (by decide)] at h
  simp only [if_true, Bool.false_eq_true, if_false] at h
  omega

-- The recurrence and series calculation follow the earlier edition.
private lemma formula (n : ℕ) : 6*a (n+1)=4^n*(3^(n+1)+3) := by
  calc
    _=3*(2*a (n+1)) := by ring
    _=_ := by rw [half,show (12:ℕ)=4*3 by decide,mul_pow,pow_succ]; ring

private lemma rec (n : ℕ) : a (n+3)+48*a (n+1)=16*a (n+2) := by
  have h₀ := half n
  have h₁ := half (n+1)
  have h₂ := half (n+2)
  simp only [pow_succ] at h₁ h₂
  change 2*a (n+2)=12^n*12+4^n*4 at h₁
  change 2*a (n+3)=12^n*12*12+4^n*4*4 at h₂
  omega

private lemma seriesOfRec (f : ℕ → ℚ) (z : f 0=0) (o : f 1=1) (t : f 2=8)
    (R : ∀ n, f (n+3)+48*f (n+1)=16*f (n+2)) :
    (1-4*X)*(1-12*X)*(PowerSeries.mk f)=X*(1-8*X) := by
  let F := PowerSeries.mk f
  have h : F-C (16:ℚ)*(F*X)+C (48:ℚ)*((F*X)*X)=X-C (8:ℚ)*X^2 := by
    ext k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [F,coeff_C_mul,coeff_succ_mul_X,coeff_X,coeff_X_pow,
        coeff_zero_eq_constantCoeff,z,o,t]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
      simp [F,coeff_C_mul,coeff_succ_mul_X,coeff_X,coeff_X_pow]
      linarith [R j]
  change (1-4*X)*(1-12*X)*F=_
  simp only [map_ofNat] at h
  linear_combination h


private lemma zero_count : a 0 = 0 := by
  haveI : IsEmpty {x : Fin 0 → Row // Good x} :=
    ⟨fun x => by obtain ⟨h,_⟩ := x.property.2.2.1; omega⟩
  exact Nat.card_of_isEmpty

theorem result : type_of% @OMA.S_oeis_a233123_c2.main := by
  refine ⟨rec, seriesOfRec _ ?_ ?_ ?_ (fun j => by exact_mod_cast rec j), formula⟩
  · simp [zero_count]
  · have h := half 0
    norm_num at h
    exact_mod_cast (show a 1 = 1 by omega)
  · have h := half 1
    norm_num at h
    exact_mod_cast (show a 2 = 8 by omega)

end A233123Count

theorem OMA.solution : type_of% @OMA.S_oeis_a233123_c2.main :=
  A233123Count.result
