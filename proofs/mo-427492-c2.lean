import OMAStatements.S_mo_427492_c2

namespace OMA.S_mo_427492_c2

variable {G : Type} [AddCommGroup G] {A : ℕ → Set G} {l : G → ℕ}

def sub (l : G → ℕ) n x := l x ≤ n

def atoms (l : G → ℕ) (n : ℕ) : Set G :=
  {x | l x ≤ n ∧ ∀ m, n = m + 1 → ¬ Forced (sub l) m x}

theorem ballEq (r : Represents A l) : Ball A = sub l := by
  ext
  exact r _ _

theorem transfer {n x} (g f : G → G) (add : ∀ y z, f (y + z) = g y + f z)
    (hg : ∀ y, l (g y) = l y) (hf : ∀ y, l (f y) = l y) (hx : Forced (sub l) n x) :
    Forced (sub l) n (f x) :=
  hx.imp (hf _).trans_le fun ⟨i,j,hi,hj,e,y,z,hy,hz,eq⟩ =>
    ⟨i,j,hi,hj,e,_,_,(hg _).trans_le hy,(hf _).trans_le hz,eq ▸ (add y z).symm⟩

theorem reconstruct (hl : IsLength l) : Represents (atoms l) l := by
  intro n x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · induction hx with
    | layer h => exact h.1
    | grow _ ih => omega
    | join _ _ _ _ ih ik => exact (hl.2.2 _ _).trans (add_le_add ih ik)
  · induction n using Nat.strongRecOn generalizing x with
    | _ n ih =>
      by_contra h
      refine h (.layer ⟨hx, fun m e hf => h ?_⟩)
      subst e
      rcases hf with hp | ⟨i,j,hi,hj,e,y,z,hy,hz,rfl⟩
      · exact .grow (ih m (by omega) x hp)
      · exact e ▸ .join hi hj (ih i (by omega) y hy) (ih j (by omega) z hz)

theorem valid (hl : IsLength l) : Admissible (atoms l) := by
  have per k (hk : l k = 0) y : l (y + k) = l y :=
    le_antisymm ((hl.2.2 y k).trans (by omega))
      (by simpa [hl.2.1, hk] using hl.2.2 (y + k) (-k))
  refine ⟨⟨hl.1.le, nofun⟩, fun n x hx => ⟨(hl.2.1 x).trans_le hx.1, fun m e hf =>
    hx.2 m e (neg_neg x ▸ transfer Neg.neg Neg.neg neg_add hl.2.1 hl.2.1 hf)⟩,
    fun n x k hx hk => ?_, fun n x hx hf => hx.2 n rfl (ballEq (reconstruct hl) ▸ hf),
    fun x => ⟨_, (reconstruct hl _ _).2 le_rfl⟩⟩
  have hk := Nat.le_zero.1 hk.1
  refine ⟨(per k hk x).trans_le hx.1, fun m e hf => hx.2 m e ?_⟩
  simpa using transfer id (· + -k) (fun y z => add_assoc y z _) (fun _ => rfl)
    (per _ ((hl.2.1 k).trans hk)) hf

theorem uniqueData (ha : Admissible A) (r : Represents A l) : A = atoms l := by
  ext n x
  refine ⟨fun hx => ⟨(r n x).1 (.layer hx), fun m e => ballEq r ▸ ha.2.2.2.1 m x (e ▸ hx)⟩,
    fun ⟨h, hn⟩ => ?_⟩
  rw [← ballEq r] at hn
  cases (r n x).2 h with
  | layer hx => exact hx
  | grow hx => cases hn _ rfl (.inl hx)
  | @join i j x y hi hj hx hy =>
    cases hn (i+j-1) (by omega) (.inr ⟨i,j,hi,hj,by omega,x,y,hx,hy,rfl⟩)

theorem translate (ha : Admissible A) {k} (hk : k ∈ A 0) {n x} (hx : Ball A n x) :
    Ball A n (x + k) := by
  induction hx with
  | layer h => exact .layer (ha.2.2.1 _ _ _ h hk)
  | grow _ ih => exact .grow ih
  | join hi hj hy _ _ ih =>
    rw [add_assoc]
    exact .join hi hj hy ih

theorem makesLength (ha : Admissible A) (r : Represents A l) : IsLength l := by
  have hx x := (r (l x) x).2 le_rfl
  have neg {n x} (h : Ball A n x) : Ball A n (-x) := by
    induction h with
    | layer h => exact .layer (ha.2.1 _ _ h)
    | grow _ ih => exact .grow ih
    | join hi hj _ _ ih ik =>
      rw [neg_add]
      exact .join hi hj ih ik
  have le x : l (-x) ≤ l x := (r _ _).1 (neg (hx x))
  refine ⟨Nat.le_zero.1 ((r 0 0).1 (.layer ha.1)), fun x =>
    le_antisymm (le x) (by simpa using le (-x)), fun x y => (r _ _).1 ?_⟩
  have zero x y (h : l x = 0) : Ball A (l y) (y + x) :=
    translate ha (uniqueData ha r ▸ ⟨h.le, nofun⟩) (hx y)
  by_cases ex : l x = 0
  · simpa [ex, add_comm] using zero x y ex
  by_cases ey : l y = 0
  · simpa [ey] using zero y x ey
  exact .join (by omega) (by omega) (hx x) (hx y)

theorem decode (ha : Admissible A) : ∃! l, IsLength l ∧ Represents A l := by
  have r : Represents A fun x => sInf {n | Ball A n x} := fun _ x =>
    ⟨fun h => Nat.sInf_le h, fun h =>
      Nat.le_induction (Nat.sInf_mem (ha.2.2.2.2 x)) (fun _ _ => .grow) _ h⟩
  exact ⟨_, ⟨makesLength ha r,r⟩, fun g hg => funext fun x =>
    eq_of_forall_ge_iff fun n => (hg.2 n x).symm.trans (r n x)⟩

theorem classify [IsAddTorsionFree G] : Classification G := by
  refine ⟨fun l hl => ⟨atoms l, ⟨valid hl,reconstruct hl⟩,
    fun _ h => uniqueData h.1 h.2⟩, fun _ => decode, fun A l ha r => ?_⟩
  obtain rfl := uniqueData ha r
  refine ⟨fun hp => ?_, fun ⟨h0,hf⟩ n => ?_⟩
  · have fin n : (atoms l n).Finite := (hp n).subset fun x hx =>
      hx.1.antisymm <| le_of_not_gt fun h =>
        hx.2 (n-1) (by omega) (.inl (Nat.le_sub_one_of_lt h))
    refine ⟨Set.eq_singleton_iff_unique_mem.2 ⟨ha.1, fun x hx => ?_⟩, fun n => fin _⟩
    exact (finite_multiples.1 <| (fin 0).subset <|
      (AddSubmonoid.multiples_le (P := ⟨⟨_, ha.2.2.1 0 _ _⟩, ha.1⟩)).2 hx).eq_zero'
  · suffices {x | l x ≤ n}.Finite from this.subset fun _ => le_of_eq
    induction n with
    | zero => exact (h0 ▸ Set.finite_singleton 0 : (atoms l 0).Finite).subset fun _ h => ⟨h, nofun⟩
    | succ n ih =>
      refine ((hf n).union (ih.union (ih.image2 (· + ·) ih))).subset fun x hx => ?_
      by_cases h : Forced (sub l) n x
      · exact .inr (h.imp id fun ⟨i,j,hi,hj,e,y,z,hy,hz,eq⟩ =>
          ⟨y, hy.trans (by omega), z, hz.trans (by omega), eq⟩)
      · exact .inl ⟨hx, fun m e => Nat.succ.inj e ▸ h⟩

end OMA.S_mo_427492_c2

theorem OMA.solution : type_of% @OMA.S_mo_427492_c2.main := by
  exact ⟨OMA.S_mo_427492_c2.classify, fun _ => OMA.S_mo_427492_c2.classify⟩
