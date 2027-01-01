import OMAStatements.S_mo_261406_c2

open OMA.S_mo_261406_c2

private theorem factors_iff (a b n : ℤ) : (a,b) ∈ factors n ↔ a*b = n := by
  unfold factors
  split
  · subst n
    simp [mul_eq_zero, eq_comm]
  · rename_i hn
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Int.mul_ediv_cancel_of_dvd ht
    · rintro rfl
      have ha : a ≠ 0 := by intro h; simp [h] at hn
      exact ⟨a, dvd_mul_right a b, by simp [Int.mul_ediv_cancel_left _ ha]⟩

private theorem param : {x : V | q x = 1} = parametrized := by
  ext ⟨u,a,b,c,d⟩
  constructor
  · intro h
    change qE u + a*b + c*d = 1 at h
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
      ⟨d, (a,b), (factors_iff _ _ _).mpr (by omega), rfl⟩⟩⟩
  · simp only [parametrized, Set.mem_iUnion, Set.mem_image]
    rintro ⟨v,i,j,⟨s,t⟩,hst,h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    have := (factors_iff _ _ _).mp hst
    simp only [Set.mem_ofPred_eq, q]
    omega

private def e : E := fun i => if i = 0 then 1 else 0

private def grid (x y : ℤ) : Root :=
  ⟨(e,x,0,y,0), by norm_num [q,qE,e,Fin.sum_univ_succ]; decide⟩

private theorem gridFlip (a b x y : ℤ) :
    reflect (grid a b).val (grid x y).val = -(grid (2*a-x) (2*b-y)).val := by
  have h : q ((grid a b).val + (grid x y).val) = 4 := by
    change qE (e + e) + (a+x)*(0+0) + (b+y)*(0+0) = 4
    norm_num [qE,e,Fin.sum_univ_succ]; decide
  unfold reflect
  rw [h, (grid a b).property, (grid x y).property]
  ext <;> simp [grid]
  ring

private def Far (n : ℕ) (x y : ℤ) : Prop :=
  x > (n : ℤ) ∨ x < -(n : ℤ) ∨ y > (n : ℤ) ∨ y < -(n : ℤ)

private theorem avoid (σ : Equiv.Perm Root) (v : V) :
    ∃ n : ℕ, ∀ x y, Far n x y → (σ (grid x y)).val ≠ v := by
  by_cases h : ∃ x y, (σ (grid x y)).val = v
  · obtain ⟨a,b,rfl⟩ := h
    refine ⟨a.natAbs + b.natAbs, ?_⟩
    intro x y hf he
    have hg := σ.injective (Subtype.ext he)
    have hx : x = a := congrArg (fun z : Root => z.val.2.1) hg
    have hy : y = b := congrArg (fun z : Root => z.val.2.2.2.1) hg
    unfold Far at hf
    omega
  · exact ⟨0, fun x y _ he => h ⟨x,y,he⟩⟩

private theorem boundedSigns {I : Type} (M : CoxeterMatrix I)
    (ρ : M.Group →* Equiv.Perm Root) (α : I → Root) (P : V → Prop)
    (hs : ∀ (i : I) (x : Root), x.val ≠ (α i).val → x.val ≠ -(α i).val →
      (P (ρ (M.toCoxeterSystem.simple i) x).val ↔ P x.val)) (w : M.Group) :
    ∃ n : ℕ, ∀ x y, Far n x y → (P (ρ w (grid x y)).val ↔ P (grid x y).val) := by
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, fun x y _ => by simp⟩
  | mul_simple_left w i ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := avoid (ρ w) (α i).val
    obtain ⟨k,hk⟩ := avoid (ρ w) (-(α i).val)
    refine ⟨n+m+k, ?_⟩
    intro x y hf
    unfold Far at hf
    rw [map_mul, Equiv.Perm.mul_apply]
    exact (hs i _ (hm x y (by unfold Far; omega)) (hk x y (by unfold Far; omega))).trans
      (hn x y (by unfold Far; omega))

private theorem walkEdge (f : ℤ → Prop) (step : ∀ x, f x ↔ f (x - 2)) (n : ℕ) :
    f n ↔ f (-(n : ℤ)) := by
  have walk (k : ℕ) : f n ↔ f ((n : ℤ) - 2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (n : ℤ) - 2*↑(k+1) = (n : ℤ) - 2*k - 2 by omega]
      exact ih.trans (step _)
  simpa only [show (n : ℤ) - 2*n = -(n : ℤ) by omega] using walk n

private theorem impossible (f : ℤ → ℤ → Prop)
    (h : ∀ a b : ℤ, ∃ n : ℕ, ∀ x y, Far n x y →
      (f x y ↔ ¬ f (2*a-x) (2*b-y))) : False := by
  obtain ⟨k,hk⟩ := h 0 0
  obtain ⟨l,hl⟩ := h (-1) 0
  obtain ⟨m,hm⟩ := h 0 (-1)
  let n := k+l+m+1
  have h₁ : f n n ↔ f (-(n : ℤ)) n := by
    refine walkEdge (fun x => f x n) ?_ n
    intro x
    have u := hk x n (by unfold Far n; omega)
    have v := hl (-x) (-(n : ℤ)) (by unfold Far n; omega)
    rw [show 2*(-1)- -x = x-2 by omega, show 2*0- -(n : ℤ) = n by omega] at v
    simp only [mul_zero, zero_sub] at u
    exact u.trans ((not_congr v).trans not_not)
  have h₂ : f (-(n : ℤ)) n ↔ f (-(n : ℤ)) (-(n : ℤ)) := by
    refine walkEdge (f (-(n : ℤ))) ?_ n
    intro y
    have u := hk (-(n : ℤ)) y (by unfold Far n; omega)
    have v := hm n (-y) (by unfold Far n; omega)
    rw [show 2*(-1)- -y = y-2 by omega] at v
    simp only [mul_zero, zero_sub, neg_neg] at u v
    exact u.trans ((not_congr v).trans not_not)
  have hn := hk n n (by unfold Far n; omega)
  simp only [mul_zero, zero_sub] at hn
  exact iff_not_self ((h₁.trans h₂).symm.trans hn)

theorem OMA.solution : type_of% @OMA.S_mo_261406_c2.main := by
  refine ⟨?_, param⟩
  rintro ⟨I,M,ρ,α,P,hneg,hs,hr⟩
  apply impossible (fun x y => P (grid x y).val)
  intro a b
  obtain ⟨w,_,hw⟩ := hr (grid a b)
  obtain ⟨n,hn⟩ := boundedSigns M ρ α P hs w
  refine ⟨n, ?_⟩
  intro x y hf
  have hh := (hn x y hf).symm
  rw [hw, gridFlip, hneg] at hh
  exact hh
