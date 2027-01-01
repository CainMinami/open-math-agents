import OMAStatements.S_mo_383627_c2

open OMA.S_mo_383627_c2
namespace RootCells
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem fourth (q : Fintype.card F = 4) (a : F) : (a^2)^2 = a := by
  rw [← pow_mul]
  simpa [q] using FiniteField.pow_card a

private structure Iso (f : V F → V F) : Prop where
  iso : ∀ x y, h (f x) (f y) = h x y
  lin : ∀ (x y : V F) (s : F), f (x + s • y) = f x + s • f y
  bij : Function.Bijective f

private theorem Iso.comp {f g : V F → V F} (u : Iso f) (v : Iso g) : Iso (f ∘ g) :=
  ⟨fun x y => (u.iso _ _).trans (v.iso x y),
    by intro x y s; simp [v.lin, u.lin], u.bij.comp v.bij⟩

private theorem isoA (q : Fintype.card F = 4) (a : F) : Iso (A a) := by
  constructor
  · intro x y
    simp [h, A, CharTwo.add_sq, mul_pow, fourth q]
    grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [A, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [A, add_assoc, CharTwo.add_self_eq_zero]

private theorem isoB (q : Fintype.card F = 4) (a : F) : Iso (B a) := by
  constructor
  · intro x y
    simp [h, B, CharTwo.add_sq, mul_pow, fourth q]
    grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [B, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [B, add_assoc, CharTwo.add_self_eq_zero]

private theorem isoC (q : Fintype.card F = 4) (a : Bool) : Iso (F := F) (C a) := by
  constructor
  · intro x y
    cases a <;> simp [bit, h, C, CharTwo.add_sq, mul_pow]
    all_goals grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [C, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [C, add_assoc, CharTwo.add_self_eq_zero]

private theorem isoD (q : Fintype.card F = 4) (a : Bool) : Iso (F := F) (D a) := by
  constructor
  · intro x y
    cases a <;> simp [bit, h, D, CharTwo.add_sq, mul_pow]
    all_goals grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [D, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [D, add_assoc, CharTwo.add_self_eq_zero]

private theorem moving (q : Fintype.card F = 4) (p : Cells F) : Iso (move p) := by
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩
  · exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, Function.bijective_id⟩
  · exact isoA q a
  · exact (isoB q a).comp (isoD q b)
  · exact (isoA q (a^2)).comp ((isoB q (c^2)).comp (isoC q b))

private theorem base (p : Cells F) :
    Function.Involutive (T (seed p)) ∧
    (∀ x y, h (T (seed p) x) (T (seed p) y) = h x y) ∧
    h (seed p) (seed p) = 0 := by
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩ <;>
    simp [Function.Involutive, seed, T, h, Prod.smul_mk, smul_eq_mul,
      CharTwo.add_sq, add_assoc, CharTwo.add_self_eq_zero] <;> grind

private def rep (p : Cells F) := move p (seed p)

private theorem pivot (p : Cells F) : ∃ x, h x (rep p) = 1 := by
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩
  · exact ⟨(0,0,0,1), by simp [h, rep, move, seed]⟩
  · exact ⟨(0,0,1,0), by simp [h, rep, move, seed, A]⟩
  · exact ⟨(0,1,0,0), by simp [h, rep, move, seed, B, D]⟩
  · exact ⟨(1,0,0,0), by simp [h, rep, move, seed, A, B, C]⟩

private theorem bits (a b : Bool) (e : (bit a : F) = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

private theorem unique (q : Fintype.card F = 4) :
    Function.Injective (generator (F := F)) := by
  intro p r e
  obtain ⟨x,hx⟩ := pivot p
  have eq : rep p = h x (rep r) • rep r := by
    have t : x + h x (rep p) • rep p = x + h x (rep r) • rep r := congrFun e x
    simpa [hx] using add_left_cancel t
  generalize h x (rep r) = s at eq
  clear e hx
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩ <;>
    rcases r with _ | u | ⟨u,v⟩ | ⟨u,w,v⟩ <;>
    simp [rep, move, seed, A, B, C, D, fourth q, Prod.smul_mk, smul_eq_mul] at eq ⊢ <;>
    grind [bits]

private theorem fixed (a : F) (e : a^2 = a) : ∃ b, (bit b : F) = a := by
  have t : a * (a - 1) = 0 := by grind
  rcases mul_eq_zero.mp t with z | z
  · exact ⟨false,z.symm⟩
  · exact ⟨true,(sub_eq_zero.mp z).symm⟩

private theorem normal (q : Fintype.card F = 4) (v : V F)
    (hv : h v v = 0)
    (hn : v.2.2.2 = 1 ∨ v.2.2.2 = 0 ∧ (v.2.2.1 = 1 ∨
      v.2.2.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 0 ∧ v.1 = 1))) :
    ∃ p, rep p = v := by
  obtain ⟨x,y,z,t⟩ := v
  simp only at hn
  rcases hn with rfl | ⟨rfl, rfl | ⟨rfl, rfl | ⟨rfl,rfl⟩⟩⟩
  · simp [h] at hv
    obtain ⟨b,hb⟩ := fixed (x+z^2*y) (by
      rw [CharTwo.add_sq, mul_pow, fourth q]
      grind)
    refine ⟨.inr (.inr (.inr (z,y,b))), ?_⟩
    simp [rep, move, seed, A, B, C, fourth q, hb, add_assoc, CharTwo.add_self_eq_zero]
  · simp [h] at hv
    obtain ⟨b,hb⟩ := fixed y (by grind)
    exact ⟨.inr (.inr (.inl (x,b))), by simp [rep, move, seed, B, D, hb]⟩
  · exact ⟨.inr (.inl x), by simp [rep, move, seed, A]⟩
  · exact ⟨.inl (), rfl⟩

private theorem cover (q : Fintype.card F = 4) (v : V F) (nv : v ≠ 0) (hv : h v v = 0) :
    ∃ p, generator p = T v := by
  have choice : ∃ s : F, s ≠ 0 ∧ ∃ p, rep p = s • v := by
    have scale (s : F) : h (s • v) (s • v) = 0 := by
      simp [h, mul_pow, smul_eq_mul] at hv ⊢
      grind
    obtain ⟨x,y,z,t⟩ := v
    by_cases ht : t = 0
    · subst t
      by_cases hz : z = 0
      · subst z
        by_cases hy : y = 0
        · subst y
          have hx : x ≠ 0 := by intro e; subst x; exact nv rfl
          exact ⟨x⁻¹, inv_ne_zero hx, normal q _ (scale _) (by simp [smul_eq_mul,hx])⟩
        exact ⟨y⁻¹, inv_ne_zero hy, normal q _ (scale _) (by simp [smul_eq_mul,hy])⟩
      exact ⟨z⁻¹, inv_ne_zero hz, normal q _ (scale _) (by simp [smul_eq_mul,hz])⟩
    exact ⟨t⁻¹, inv_ne_zero ht, normal q _ (scale _) (by simp [smul_eq_mul,ht])⟩
  obtain ⟨s,hs,p,hp⟩ := choice
  refine ⟨p, ?_⟩
  change T (rep p) = T v
  rw [hp]
  have cube : s^3 = 1 := by simpa [q] using FiniteField.pow_card_sub_one_eq_one s hs
  funext x
  unfold T
  rw [smul_smul]
  congr 2
  simp [h, mul_pow, smul_eq_mul]
  grind

private theorem nonzero (p : Cells F) : rep p ≠ 0 := by
  obtain ⟨x,hx⟩ := pivot p
  intro e
  simp [e,h] at hx

end RootCells

open RootCells

theorem OMA.solution : type_of% @OMA.S_mo_383627_c2.main := by
  intro F inst ft q
  haveI : CharP F 2 := by
    apply (CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr
    have e := FiniteField.pow_card (-1 : F)
    rw [q] at e
    norm_num at e ⊢
    linear_combination e
  have inj := RootCells.unique q
  refine ⟨?_, ?_, inj, ?_, ?_⟩
  · ext f
    constructor
    · rintro ⟨p,rfl⟩
      rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩
      · exact ⟨0,3, by decide, by decide, by funext x; simp [T, seed, h, elementary]⟩
      · exact ⟨1,2, by decide, by decide, by funext x; simp [T, seed, h, elementary]⟩
      · exact ⟨2,1, by decide, by decide, by funext x; simp [T, seed, h, elementary]⟩
      · exact ⟨3,0, by decide, by decide, by funext x; simp [T, seed, h, elementary]⟩
    · rintro ⟨i,j,_,e,rfl⟩
      have ej : j = Fin.rev i := congrArg Prod.snd e
      subst j
      fin_cases i
      · exact ⟨.inl (), by funext x; change T (1,0,0,0) x = elementary 0 3 x; simp [T,h,elementary]⟩
      · exact ⟨.inr (.inl 0), by funext x; change T (0,1,0,0) x = elementary 1 2 x; simp [T,h,elementary]⟩
      · exact ⟨.inr (.inr (.inl (0,false))), by funext x; change T (0,0,1,0) x = elementary 2 1 x; simp [T,h,elementary]⟩
      · exact ⟨.inr (.inr (.inr (0,0,false))), by funext x; change T (0,0,0,1) x = elementary 3 0 x; simp [T,h,elementary]⟩
  · intro p
    have u := moving q p
    have eq (x : V F) : move p (T (seed p) x) = generator p (move p x) := by
      simp [generator, T, u.lin, u.iso]
    refine ⟨u.iso, funext eq, u.bij, ?_, ?_, ?_⟩
    · obtain ⟨x,hx⟩ := pivot p
      intro e
      have t : x + h x (rep p) • rep p = x := congrFun e x
      exact nonzero p (by simpa [hx] using t)
    · intro y
      obtain ⟨x,rfl⟩ := u.bij.2 y
      rw [← eq, ← eq, (base p).1 x]
    · intro y z
      obtain ⟨x,rfl⟩ := u.bij.2 y
      obtain ⟨w,rfl⟩ := u.bij.2 z
      rw [← eq, ← eq, u.iso, u.iso, (base p).2.1]
  · ext f
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨rep p, ⟨nonzero p, ((moving q p).iso _ _).trans (base p).2.2⟩, rfl⟩
    · rintro ⟨v,⟨nv,hv⟩,rfl⟩
      exact cover q v nv hv
  · rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    simp [Cells, q]
