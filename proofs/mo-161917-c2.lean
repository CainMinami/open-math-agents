import OMAStatements.S_mo_161917_c2

open OMA.S_mo_161917_c2 Finset

namespace Chess

variable {m n L : ℕ} {C : ℤ}

lemma countDiff (u v : Word L) :
    hamming u v = (univ.filter fun i => u i ≠ v i).card := by
  unfold hamming
  simpa [ite_not] using (sum_boole (R := ℕ) (fun i => u i ≠ v i) univ)

def unary (x : Fin n) : Word n := fun i => decide (i < x)

lemma unaryDist (x y : Fin n) :
    hamming (unary x) (unary y) = Nat.dist x.val y.val := by
  rw [countDiff]
  have h : (univ.filter fun i => unary x i ≠ unary y i) =
      Ico (min x y) (max x y) := by
    ext i
    simp [unary]
    omega
  rw [h, Fin.card_Ico]
  unfold Nat.dist
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]; omega
  · rw [max_eq_left h, min_eq_right h]; omega

lemma found (n : ℕ) (C : ℤ) : ∃ f : Fin n → Word (bits n C), lineOK C f := by
  have h : bits n C ∈ lengths n C := min'_mem _ _
  rw [lengths, mem_insert, mem_filter] at h
  rcases h with e | ⟨_, h⟩
  · rw [e]
    refine ⟨unary, ?_, fun i j _ => unaryDist i j⟩
    intro i j hij
    have hd := unaryDist i j
    rw [hij] at hd
    simp [hamming, Nat.dist] at hd
    omega
  · exact h

lemma lower {f : Fin n → Word L} (hf : lineOK C f) : bits n C ≤ L := by
  unfold bits
  by_cases h : L < n
  · exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr h, f, hf⟩))
  · exact (min'_le _ n (mem_insert_self _ _)).trans (le_of_not_gt h)

lemma combine {K : ℕ} {f : Fin m → Word L} {g : Fin n → Word K}
    (hf : lineOK C f) (hg : lineOK C g) :
    boardOK C (fun p : Fin m × Fin n => Fin.append (f p.1) (g p.2)) := by
  constructor
  · intro p q hpq
    apply Prod.ext
    · apply hf.1
      funext i
      simpa only [Fin.append_left] using congrFun hpq (Fin.castAdd K i)
    · apply hg.1
      funext i
      simpa only [Fin.append_right] using congrFun hpq (Fin.natAdd L i)
  · intro p q hpq
    unfold manhattan at *
    unfold hamming
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ Nat.add (hf.2 _ _ (by omega)) (hg.2 _ _ (by omega))

-- A neighbor at distance one is determined by the bit it flips.
lemma other {u v : Word L} (h : hamming u v = 1)
    {i : Fin L} (hi : u i ≠ v i) {j : Fin L} (hj : j ≠ i) : u j = v j := by
  rw [countDiff, card_eq_one] at h
  obtain ⟨k, hk⟩ := h
  have uniq : ∀ t, u t ≠ v t → t = k := by
    intro t ht
    exact mem_singleton.mp (hk ▸ (show t ∈ univ.filter (fun s => u s ≠ v s) from
      mem_filter.mpr ⟨mem_univ _, ht⟩))
  by_contra hne
  exact hj ((uniq j hne).trans (uniq i hi).symm)

lemma corner {u v w : Word L} (hv : hamming u v = 1) (hw : hamming u w = 1)
    (hne : v ≠ w) {i : Fin L} (hi : u i ≠ v i) : u i = w i := by
  by_contra h
  apply hne
  funext j
  by_cases hj : j = i
  · subst j
    cases hu : u i <;> cases hv' : v i <;> cases hw' : w i <;> simp_all
  · exact (other hv hi hj).symm.trans (other hw h hj)

lemma constantOn {α : Sort*} (f : Fin n → α)
    (h : ∀ i j, Nat.dist i.val j.val = 1 → f i = f j) (x y : Fin n) : f x = f y := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    have all : ∀ t, f 0 = f t := by
      intro t
      induction t using Fin.induction with
      | zero => rfl
      | succ i ih =>
        exact ih.trans (h _ _ (by simp [Nat.dist]))
    exact (all x).symm.trans (all y)

variable {F : Fin m × Fin n → Word L}

lemma swapBoard (hf : boardOK C F) :
    boardOK C (fun p : Fin n × Fin m => F (p.2, p.1)) := by
  constructor
  · intro p q h
    exact congrArg Prod.swap (hf.1 h)
  · intro p q h
    have e : manhattan (p.2, p.1) (q.2, q.1) = manhattan p q := Nat.add_comm _ _
    exact (hf.2 _ _ (e.symm ▸ h)).trans e

lemma stepX (hf : boardOK C F) (hc : 1 ≤ C) {x x' : Fin m}
    (hx : Nat.dist x.val x'.val = 1) (y : Fin n) :
    hamming (F (x,y)) (F (x',y)) = 1 := by
  have e : manhattan (x,y) (x',y) = 1 := by simp [manhattan, hx]
  exact (hf.2 _ _ (by rw [e]; exact hc)).trans e

lemma across (hf : boardOK C F) (hc : 1 ≤ C) {x x' : Fin m}
    (hx : Nat.dist x.val x'.val = 1) {y z : Fin n} (hy : Nat.dist y.val z.val = 1)
    {i : Fin L} (hi : F (x,y) i ≠ F (x',y) i) : F (x,z) i ≠ F (x',z) i := by
  have a := corner (stepX hf hc hx y) (stepX (swapBoard hf) hc hy x)
    (fun h => by have := hf.1 h; simp [Nat.dist] at hx; simp at this; omega) hi
  have hx' : Nat.dist x'.val x.val = 1 := by rw [Nat.dist_comm]; exact hx
  have b := corner (stepX hf hc hx' y) (stepX (swapBoard hf) hc hy x')
    (fun h => by have := hf.1 h; simp [Nat.dist] at hx; simp at this; omega) (Ne.symm hi)
  exact fun e => hi (a.trans (e.trans b.symm))

lemma propagate (hf : boardOK C F) (hc : 1 ≤ C) {x x' : Fin m}
    (hx : Nat.dist x.val x'.val = 1) {y : Fin n} {i : Fin L}
    (hi : F (x,y) i ≠ F (x',y) i) (z : Fin n) : F (x,z) i ≠ F (x',z) i := by
  have e := constantOn (fun t => F (x,t) i ≠ F (x',t) i)
    (fun a b h => propext ⟨across hf hc hx h,
      across hf hc hx (by rw [Nat.dist_comm]; exact h)⟩) y z
  exact e.mp hi

def active (f : Fin n → Word L) : Finset (Fin L) :=
  univ.filter fun i => ∃ a b : Fin n, Nat.dist a.val b.val = 1 ∧ f a i ≠ f b i

lemma separate (hf : boardOK C F) (hc : 1 ≤ C) (r : Fin m) (s : Fin n) :
    Disjoint (active fun x => F (x,s)) (active fun y => F (r,y)) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨x,x',hx,ex⟩ := (mem_filter.mp hi).2
  obtain ⟨y,y',hy,ey⟩ := (mem_filter.mp hj).2
  have a := propagate hf hc hx ex y
  have b := propagate (swapBoard hf) hc hy ey x
  apply b
  exact corner (stepX hf hc hx y) (stepX (swapBoard hf) hc hy x)
    (fun h => by have := hf.1 h; simp [Nat.dist] at hx; simp at this; omega) a

lemma compress {f : Fin n → Word L} (hf : lineOK C f) :
    bits n C ≤ (active f).card := by
  let S := active f
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let g : Fin n → Word S.card := fun x j => f x (e j).val
  have fixed : ∀ i, i ∉ S → ∀ x y, f x i = f y i := by
    intro i hi
    apply constantOn (fun t => f t i)
    intro a b hab
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _, a,b,hab,h⟩)
  apply lower (f := g)
  constructor
  · intro x y h
    apply hf.1
    funext i
    by_cases hi : i ∈ S
    · have he := congrFun h (e.symm ⟨i,hi⟩)
      simpa [g] using he
    · exact fixed i hi x y
  · intro x y h
    rw [← hf.2 x y h]
    let w : Fin L → ℕ := fun i => if f x i = f y i then 0 else 1
    calc
      hamming (g x) (g y) = ∑ i : ↥S, w i := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ i ∈ S, w i := (sum_subtype S (fun _ => Iff.rfl) w).symm
      _ = hamming (f x) (f y) := by
        apply sum_subset (subset_univ S)
        intro i _ hi
        simp [w, fixed i hi x y]

lemma slice (hf : boardOK C F) (s : Fin n) : lineOK C (fun x => F (x,s)) := by
  constructor
  · intro i j h
    exact congrArg Prod.fst (hf.1 h)
  · intro i j h
    simpa [manhattan] using hf.2 (i,s) (j,s) (by simpa [manhattan] using h)

lemma nonposLine (hc : C < 1) {f : Fin n → Word L} (h : Function.Injective f) :
    lineOK C f := by
  refine ⟨fun _ _ e => h e, ?_⟩
  intro i j hd
  unfold Nat.dist at hd
  have : i = j := by omega
  subst j
  simp [hamming]

lemma nonposBoard (hc : C < 1) (h : Function.Injective F) : boardOK C F := by
  refine ⟨h, ?_⟩
  intro p q hd
  unfold manhattan Nat.dist at hd
  have : p = q := by apply Prod.ext <;> omega
  subst q
  simp [hamming, manhattan]

end Chess

open Chess

theorem OMA.solution : type_of% @OMA.S_mo_161917_c2.main := by
  intro m n C hm hn
  unfold optimum
  by_cases hc : 1 ≤ C
  · rw [if_pos hc, if_pos hc]
    constructor
    · intro L F hf
      let r : Fin m := ⟨0, hm⟩
      let s : Fin n := ⟨0, hn⟩
      have h := Nat.add_le_add (compress (slice hf s)) (compress (slice (swapBoard hf) r))
      apply h.trans
      rw [← card_union_of_disjoint (separate hf hc r s)]
      simpa using card_le_univ (active (fun x => F (x,s)) ∪ active (fun y => F (r,y)))
    · obtain ⟨f,hf⟩ := found m C
      obtain ⟨g,hg⟩ := found n C
      exact ⟨f,g,hf,hg,combine hf hg⟩
  · rw [if_neg hc, if_neg hc]
    constructor
    · intro L F hf
      exact lower (nonposLine (lt_of_not_ge hc) (hf.1.comp finProdFinEquiv.symm.injective))
    · obtain ⟨f,hf⟩ := found (m*n) C
      have inj : Function.Injective f := fun _ _ h => hf.1 _ _ h
      exact ⟨f,hf,nonposBoard (lt_of_not_ge hc) (inj.comp finProdFinEquiv.injective)⟩
