import OMAReductions.R_oeis_a358339_c2_R2

-- Reduction of the longer games in A358339, corrected edition.
-- Credit: @knewberg
-- The parity bands use the number of moves available to Black.
-- The distance cap below is sufficient without computing a tablebase.

namespace OMA.R_oeis_a358339_c2_R2_H2_R1
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip

/-- Small boards. A missing layer forces all later counts to vanish. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → n ≤ 23 → n < k → k < 2*n^6 →
    A (n+1) k ≠ 0 → A n k < A (n+1) k

/-- The ranges accessible by geometric bounds on central and extra classes. -/
def H2 : Prop :=
  ∀ n k : ℕ, 24 ≤ n →
    (k = n+1 ∨ (k = n+2 ∧ (n%2 = 1 ∨ 1176 ≤ n ∨ n = 1172)) ∨
     (k = n+3 ∧ ((n%2 = 0 ∧ 624 ≤ n) ∨ (n%2 = 1 ∧ (2327 ≤ n ∨ n = 2323)))) ∨
     (k = n+4 ∧ n%2 = 1 ∧ 1707 ≤ n)) →
    A (n+1) k ≠ 0 → A n k < A (n+1) k

/-- The four remaining finite lists have 575, 300, 1150 and 841 pairs. -/
def H3 : Prop :=
  ∀ n k : ℕ, 24 ≤ n →
    ((n%2 = 0 ∧ k = n+2 ∧ n < 1176 ∧ n ≠ 1172) ∨
     (n%2 = 0 ∧ k = n+3 ∧ n < 624) ∨
     (n%2 = 1 ∧ k = n+3 ∧ n < 2327 ∧ n ≠ 2323) ∨
     (n%2 = 1 ∧ k = n+4 ∧ n < 1707)) →
    A (n+1) k ≠ 0 → A n k < A (n+1) k

/-- Longer distances with both layers occupied. -/
def H4 : Prop :=
  ∀ n k : ℕ, 24 ≤ n → n+4+n%2 ≤ k → k < 2*n^6 →
    A n k ≠ 0 → A (n+1) k ≠ 0 → A n k < A (n+1) k

variable {n k : ℕ} {p : Pos} {w r b : ℤ × ℤ} {t : Bool}

lemma afterWhite (h : Legal n ⟨w,r,b,t⟩) {a c : ℤ × ℤ}
    (m : WMove n w r b a c) : Legal n ⟨a,c,b,false⟩ := by
  obtain ⟨wo,ro,bo,_,rb,wb,na,_⟩ := h
  rcases m with ⟨rfl,on,_,ne,nb,sep⟩|⟨rfl,on,ne,nb,_⟩
  · exact ⟨on,ro,bo,ne,rb,nb,sep,by simp⟩
  · exact ⟨wo,on,bo,ne.symm,nb,wb,na,by simp⟩

lemma afterBlack (h : Legal n ⟨w,r,b,t⟩) {u : ℤ × ℤ}
    (m : BMove n w r b u) (ne : u ≠ r) : Legal n ⟨w,r,u,true⟩ := by
  refine ⟨h.1,h.2.1,m.1,h.2.2.2.1,Ne.symm ne,Ne.symm m.2.2.1,?_,
    fun _ => m.2.2.2.2.resolve_left ne⟩
  rintro ⟨a,x,y⟩
  exact m.2.2.2.1 ⟨Ne.symm a,by rwa [abs_sub_comm],by rwa [abs_sub_comm]⟩

/-- A nonzero exact distance has a legal successor at the previous exact distance.
On Black's turn the reply has to attain the worst continuation. -/
lemma previous (h : HasDTM n (k+1) p) : ∃ q, HasDTM n k q := by
  obtain ⟨w,r,b,t⟩ := p
  have good := h.1
  have no : ¬ MateIn n k ⟨w,r,b,t⟩ := fun x => Nat.not_succ_le_self _ (h.2.2 x)
  have win : MateIn n (k+1) ⟨w,r,b,t⟩ := h.2.1
  rw [MateIn] at win
  rcases win.resolve_left no with ⟨ht,a,c,m,u⟩|⟨ht,e,s⟩
  · refine ⟨_,afterWhite good m,u,?_⟩
    intro j v
    have l : k+1 ≤ j+1 := h.2.2 (show MateIn n (j+1) ⟨w,r,b,t⟩ by
      rw [MateIn]
      exact Or.inr (Or.inl ⟨ht,a,c,m,v⟩))
    omega
  · by_contra none
    have better : ∀ u, BMove n w r b u → ∃ j < k, MateIn n j ⟨w,r,u,true⟩ := by
      intro u m
      by_contra bad
      obtain ⟨ne,l⟩ := s u m
      exact none ⟨_,afterBlack good m ne,l,fun {j} v => le_of_not_gt (fun q => bad ⟨j,q,v⟩)⟩
    cases k with
    | zero =>
      obtain ⟨u,m,_⟩ := e
      obtain ⟨j,l,_⟩ := better u m
      omega
    | succ k =>
      apply no
      rw [MateIn]
      refine Or.inr (Or.inr ⟨ht,e,?_⟩)
      intro u m
      obtain ⟨j,l,v⟩ := better u m
      exact ⟨(s u m).1,mono (by omega) v⟩

lemma earlier (h : HasDTM n k p) {j : ℕ} (e : j ≤ k) : ∃ q, HasDTM n j q := by
  induction e generalizing p with
  | refl => exact ⟨p,h⟩
  | step _ ih =>
    obtain ⟨q,v⟩ := previous h
    exact ih v

lemma occupied : A n k ≠ 0 ↔ ∃ p, HasDTM n k p := by
  rw [← Nat.pos_iff_ne_zero,A,Set.ncard_pos (finite_orbits n k)]
  constructor
  · exact fun ⟨_,p,h,_⟩ => ⟨p,h⟩
  · exact fun ⟨p,h⟩ => ⟨_,p,h,rfl⟩

/-- The k+1 distances require distinct positions. Each has three squares and
a side to move, giving a finite search interval on every fixed board. -/
lemma distanceBound (nz : A n k ≠ 0) : k < 2*n^6 := by
  obtain ⟨p,hp⟩ := occupied.mp nz
  have ex : ∀ j : Fin (k+1), ∃ q, HasDTM n j.val q :=
    fun j => earlier hp (by omega)
  choose f hf using ex
  let square : {s : ℤ × ℤ // OnBoard n s} → Fin n × Fin n :=
    fun s => (⟨s.val.1.toNat,by have a := s.property;unfold OnBoard at a;omega⟩,
              ⟨s.val.2.toNat,by have a := s.property;unfold OnBoard at a;omega⟩)
  have inj : Function.Injective square := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ e
    simp only [square,Prod.mk.injEq,Fin.mk.injEq] at e
    unfold OnBoard at ha hb
    apply Subtype.ext
    apply Prod.ext <;> simp only <;> omega
  let code := fun j : Fin (k+1) =>
    (square ⟨(f j).wk,(hf j).1.1⟩,square ⟨(f j).wr,(hf j).1.2.1⟩,
     square ⟨(f j).bk,(hf j).1.2.2.1⟩,(f j).wtm)
  have distinct : Function.Injective code := by
    intro i j e
    simp only [code,Prod.mk.injEq] at e
    obtain ⟨a,b,c,d⟩ := e
    have u : (f i).wk = (f j).wk := congrArg Subtype.val (inj a)
    have v : (f i).wr = (f j).wr := congrArg Subtype.val (inj b)
    have w : (f i).bk = (f j).bk := congrArg Subtype.val (inj c)
    have eq : f i = f j := by
      cases hi : f i
      cases hj : f j
      simp only [hi,hj] at u v w d
      exact Pos.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨u,v,w,d⟩
    have a := hf i
    rw [eq] at a
    exact Fin.ext (le_antisymm (a.2.2 (hf j).2.1) ((hf j).2.2 a.2.1))
  have m := Fintype.card_le_of_injective _ distinct
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at m
  rw [show n*n*(n*n*(n*n*2)) = 2*n^6 by ring] at m
  exact m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a358339_c2_R2.H2 := by
  intro tables bands lists tail n k lo nk nz
  by_cases z : A n k = 0
  · rw [z]
    exact Nat.pos_of_ne_zero nz
  have bound := distanceBound z
  by_cases small : n ≤ 23
  · exact tables n k lo small nk bound nz
  by_cases long : n+4+n%2 ≤ k
  · exact tail n k (by omega) long bound z nz
  by_cases done : k = n+1 ∨ (k = n+2 ∧ (n%2 = 1 ∨ 1176 ≤ n ∨ n = 1172)) ∨
      (k = n+3 ∧ ((n%2 = 0 ∧ 624 ≤ n) ∨ (n%2 = 1 ∧ (2327 ≤ n ∨ n = 2323)))) ∨
      (k = n+4 ∧ n%2 = 1 ∧ 1707 ≤ n)
  · exact bands n k (by omega) done nz
  exact lists n k (by omega) (by omega) nz

end OMA.R_oeis_a358339_c2_R2_H2_R1

