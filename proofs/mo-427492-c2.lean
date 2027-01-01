import OMAStatements.S_mo_427492_c2

namespace OMA.S_mo_427492_c2

variable {G : Type} [AddCommGroup G] {A : ℕ → Set G} {l : G → ℕ}

private def sub (l : G → ℕ) (n : ℕ) (x : G) := l x ≤ n

private def atoms (l : G → ℕ) : ℕ → Set G
  | 0 => {x | l x ≤ 0}
  | n + 1 => {x | l x ≤ n + 1 ∧ ¬ Forced (sub l) n x}

private theorem transfer {B C : ℕ → G → Prop} {n : ℕ} {x : G}
    (f : G → G) (add : ∀ y z, f (y + z) = f y + f z)
    (h : ∀ i y, i ≤ n → B i y → C i (f y)) (hx : Forced B n x) :
    Forced C n (f x) := by
  rcases hx with hx | ⟨i,j,hi,hj,e,y,z,hy,hz,rfl⟩
  · exact Or.inl (h n x le_rfl hx)
  · exact Or.inr ⟨i,j,hi,hj,e,_,_,h i y (by omega) hy,h j z (by omega) hz,(add y z).symm⟩

private theorem reconstruct (hl : IsLength l) : Represents (atoms l) l := by
  intro n x
  constructor
  · intro hx
    induction hx with
    | @layer m y h =>
      cases m with
      | zero => exact h
      | succ m => exact (show l y ≤ m + 1 ∧ _ from h).1
    | grow _ ih => exact Nat.le_succ_of_le ih
    | join _ _ _ _ ih ik => exact le_trans (hl.2.2 _ _) (Nat.add_le_add ih ik)
  · induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      intro hx
      cases n with
      | zero => exact .layer hx
      | succ n =>
        by_cases hf : Forced (sub l) n x
        · rcases hf with hp | ⟨i,j,hi,hj,e,y,z,hy,hz,rfl⟩
          · exact .grow (ih n (by omega) x hp)
          · rw [← e]
            exact .join hi hj (ih i (by omega) y hy) (ih j (by omega) z hz)
        · apply Ball.layer
          exact ⟨hx,hf⟩

private theorem valid (hl : IsLength l) : Admissible (atoms l) := by
  have r := reconstruct hl
  refine ⟨hl.1.le, ?_, ?_, ?_, fun x => ⟨_, (r (l x) x).2 le_rfl⟩⟩
  · intro n x hx
    cases n with
    | zero => exact (hl.2.1 x).le.trans hx
    | succ n =>
      change l x ≤ n + 1 ∧ ¬ Forced (sub l) n x at hx
      refine ⟨(hl.2.1 x).le.trans hx.1, fun hf => hx.2 ?_⟩
      have ht := transfer (B := sub l) (C := sub l) (fun y => -y)
        (fun y z => by simp [add_comm])
        (fun i y _ hy => (hl.2.1 y).le.trans hy) hf
      simpa using ht
  · intro n x k hx hk
    change l k ≤ 0 at hk
    have shift (y : G) : l (y + k) ≤ l y := by
      have := hl.2.2 y k
      omega
    have back (y : G) : l (y + -k) ≤ l y := by
      have := hl.2.2 y (-k)
      rw [hl.2.1] at this
      omega
    cases n with
    | zero => exact (shift x).trans hx
    | succ n =>
      change l x ≤ n + 1 ∧ ¬ Forced (sub l) n x at hx
      refine ⟨(shift x).trans hx.1, fun hf => hx.2 ?_⟩
      rcases hf with hp | ⟨i,j,hi,hj,e,y,z,hy,hz,eq⟩
      · left
        have h := (back (x + k)).trans hp
        simpa [sub, add_assoc] using h
      · exact Or.inr ⟨i,j,hi,hj,e,y,z + -k,hy,(back z).trans hz,
          by rw [← add_assoc, eq, add_assoc, add_neg_cancel, add_zero]⟩
  · intro n x hx hf
    change l x ≤ n + 1 ∧ ¬ Forced (sub l) n x at hx
    exact hx.2 (transfer id (fun _ _ => rfl) (fun i y _ => (r i y).1) hf)

private theorem splitBall {n : ℕ} {x : G} (h : Ball A n x) :
    x ∈ A n ∨ (∃ m, n = m + 1 ∧ Forced (Ball A) m x) := by
  cases h with
  | layer hx => exact .inl hx
  | grow hx => exact .inr ⟨_, rfl, .inl hx⟩
  | @join i j x y hi hj hx hy =>
    exact .inr ⟨i+j-1, by omega, .inr ⟨i,j,hi,hj,by omega,x,y,hx,hy,rfl⟩⟩

private theorem uniqueData (ha : Admissible A) (r : Represents A l) : A = atoms l := by
  have eq : Ball A = sub l := funext fun n => funext fun x => propext (r n x)
  ext n x
  constructor
  · intro hx
    have h := (r n x).1 (.layer hx)
    cases n with
    | zero => exact h
    | succ n =>
      have hn := ha.2.2.2.1 n x hx
      rw [eq] at hn
      exact ⟨h,hn⟩
  · intro hx
    have h : l x ≤ n := by
      cases n with
      | zero => exact hx
      | succ m => exact (show l x ≤ m + 1 ∧ _ from hx).1
    rcases splitBall ((r n x).2 h) with h' | ⟨m,rfl,hf⟩
    · exact h'
    · rw [eq] at hf
      change l x ≤ m + 1 ∧ ¬ Forced (sub l) m x at hx
      exact (hx.2 hf).elim

private theorem translate (ha : Admissible A) {k : G} (hk : k ∈ A 0)
    {n : ℕ} {x : G} (hx : Ball A n x) : Ball A n (x + k) := by
  induction hx with
  | layer h => exact .layer (ha.2.2.1 _ _ _ h hk)
  | grow _ ih => exact .grow ih
  | join hi hj hy _ _ ih =>
    rw [add_assoc]
    exact .join hi hj hy ih

private theorem zeroLayer {x : G} (h : Ball A 0 x) : x ∈ A 0 := by
  rcases splitBall h with h | ⟨m,e,_⟩
  · exact h
  · omega

private theorem makesLength (ha : Admissible A) (r : Represents A l) : IsLength l := by
  have hx (x : G) := (r (l x) x).2 le_rfl
  have neg (x : G) : l (-x) ≤ l x := by
    apply (r _ _).1
    suffices ∀ n y, Ball A n y → Ball A n (-y) from this _ _ (hx x)
    intro n y h
    induction h with
    | layer h => exact .layer (ha.2.1 _ _ h)
    | grow _ ih => exact .grow ih
    | join hi hj _ _ ih ik =>
      rw [neg_add]
      exact .join hi hj ih ik
  refine ⟨Nat.eq_zero_of_le_zero ((r 0 0).1 (.layer ha.1)), fun x =>
    le_antisymm (neg x) (by simpa using neg (-x)), ?_⟩
  intro x y
  apply (r _ _).1
  by_cases ex : l x = 0
  · rw [ex, zero_add, add_comm]
    exact translate ha (zeroLayer ((r 0 x).2 ex.le)) (hx y)
  by_cases ey : l y = 0
  · rw [ey, add_zero]
    exact translate ha (zeroLayer ((r 0 y).2 ey.le)) (hx x)
  exact .join (by omega) (by omega) (hx x) (hx y)

private theorem decode (ha : Admissible A) : ∃! l, IsLength l ∧ Represents A l := by
  classical
  have cover := ha.2.2.2.2
  let f (x : G) := Nat.find (cover x)
  have r : Represents A f := by
    intro n x
    refine ⟨fun h => Nat.find_min' (cover x) h, ?_⟩
    intro h
    induction h with
    | refl => exact Nat.find_spec (cover x)
    | step _ ih => exact .grow ih
  refine ⟨f, ⟨makesLength ha r,r⟩, ?_⟩
  intro g hg
  funext x
  exact le_antisymm ((hg.2 _ _).1 ((r _ _).2 le_rfl)) ((r _ _).1 ((hg.2 _ _).2 le_rfl))

private theorem finiteBalls (r : Represents A l) (h0 : A 0 = {0})
    (hf : ∀ n, (A (n + 1)).Finite) (n : ℕ) : {x | Ball A n x}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (0 : G)).subset
    intro x hx
    rw [← h0]
    exact zeroLayer hx
  | succ n ih =>
    apply ((hf n).union (ih.union (ih.image2 (· + ·) ih))).subset
    intro x hx
    rcases splitBall hx with h | ⟨m,e,h⟩
    · exact Or.inl h
    have : m = n := by omega
    subst m
    right
    rcases h with h | ⟨i,j,hi,hj,e',y,z,hy,hz,eq⟩
    · exact Or.inl h
    · exact Or.inr ⟨y,(r n y).2 (((r i y).1 hy).trans (by omega)),
        z,(r n z).2 (((r j z).1 hz).trans (by omega)),eq⟩

private theorem classify
    (inj : ∀ x : G, x ≠ 0 → Function.Injective (fun n : ℕ => n • x)) :
    Classification G := by
  refine ⟨fun l hl => ⟨atoms l, ⟨valid hl,reconstruct hl⟩,
    fun _ h => uniqueData h.1 h.2⟩, fun _ ha => decode ha, ?_⟩
  intro A l ha r
  constructor
  · intro hp
    have fin (n : ℕ) : (A n).Finite := by
      apply (hp n).subset
      intro x hx
      have h := (r n x).1 (.layer hx)
      change l x = n
      cases n with
      | zero => omega
      | succ n =>
        have hn : ¬ l x ≤ n := fun he => ha.2.2.2.1 n x hx (.inl ((r n x).2 he))
        omega
    refine ⟨?_, fun n => fin _⟩
    ext x
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun e => e.symm ▸ ha.1⟩
    by_contra hne
    have hs : Set.range (fun n : ℕ => n • x) ⊆ A 0 := by
      rintro _ ⟨n,rfl⟩
      induction n with
      | zero => simpa using ha.1
      | succ n ih =>
        change (n + 1) • x ∈ A 0
        rw [succ_nsmul]
        exact ha.2.2.1 _ _ _ ih hx
    exact (Set.infinite_range_of_injective (inj x hne)) ((fin 0).subset hs)
  · rintro ⟨h0,hf⟩ n
    exact (finiteBalls r h0 hf n).subset fun x hx => (r n x).2 (le_of_eq hx)

private theorem intInj (x : ℤ) (hx : x ≠ 0) :
    Function.Injective (fun n : ℕ => n • x) := by
  intro i j h
  simp only [nsmul_eq_mul] at h
  exact_mod_cast (mul_right_cancel₀ hx h)

end OMA.S_mo_427492_c2

open OMA.S_mo_427492_c2

theorem OMA.solution : type_of% @OMA.S_mo_427492_c2.main := by
  refine ⟨classify intInj, fun d => classify ?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  intro i j h
  apply intInj (x k) hk
  simpa only [Pi.smul_apply] using congrFun h k
