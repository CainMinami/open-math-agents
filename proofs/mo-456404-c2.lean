import OMAStatements.S_mo_456404_c2

namespace OMA.S_mo_456404_c2

variable {g h : V → V}

private theorem compA (a : IsAut g) (b : IsAut h) : IsAut (g ∘ h) :=
  ⟨a.1.comp b.1, fun x y => (a.2 _ _).trans (b.2 x y)⟩

private theorem good (w : Word g) : IsAut g ∧ ∃ h, Word h ∧ Function.LeftInverse h g := by
  induction w with
  | one => exact ⟨⟨Function.bijective_id, fun _ _ => rfl⟩, id, .one, fun _ => rfl⟩
  | swap =>
    have i : Function.Involutive exchange := fun _ => rfl
    exact ⟨⟨i.bijective, by intros; simp [B, exchange]; ring⟩, _, .swap, i⟩
  | sign =>
    have i : Function.Involutive change := by intro x; simp [change]
    exact ⟨⟨i.bijective, by intros; simp [B, change]⟩, _, .sign, i⟩
  | step t =>
    have i : Function.Involutive (shear t) := by
      intro x
      ext <;> simp [shear] <;> ring
    exact ⟨⟨i.bijective, by intros; unfold B shear; dsimp; ring⟩, _, .step t, i⟩
  | mul _ _ a b =>
    obtain ⟨ha,u,wu,hu⟩ := a
    obtain ⟨hb,v,wv,hv⟩ := b
    exact ⟨compA ha hb, _, .mul wv wu, fun x => by simp only [Function.comp_apply, hu _, hv _]⟩

private def Q (x : V) := x.1*x.2.1 + x.2.2^2

private theorem normQ (x : V) : B x x = 2 * Q x := by unfold B Q; ring

private theorem keep (a : IsAut g) (x : V) : Q (g x) = Q x := by
  have e := a.2 x x
  rw [normQ, normQ] at e
  omega

private def Done (x : V) := ∃ g, Word g ∧ Rep (g x)

private theorem back {x : V} (w : Word g) (d : Done (g x)) : Done x := by
  obtain ⟨h,wh,r⟩ := d
  exact ⟨_, .mul wh w,r⟩

private theorem ready {x : V} (r : Rep x) : Done x := ⟨_, .one,r⟩

private theorem unitFirst (b c : ℤ) (lo : -2 ≤ b+c^2) (hi : b+c^2 ≤ 2) :
    Done (1,b,c) := by
  apply back (.step c)
  apply ready
  exact Or.inr (Or.inr ⟨b+c^2,lo,hi,by ext <;> simp [shear] <;> ring⟩)

private theorem axisOne (b : ℤ) : Done (0,b,1) := by
  apply back (.step (-(b/2)))
  apply back (.step 0)
  have e : shear 0 (shear (-(b/2)) (0,b,1)) = (0,b%2,1) := by
    ext <;> simp [shear] <;> omega
  rw [e]
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h|h
  · rw [h]
    exact ready (.inr (.inl rfl))
  · rw [h]
    exact back .swap (unitFirst 0 1 (by decide) (by decide))

private theorem axis (b c : ℤ) (hi : c^2 ≤ 2) : Done (0,b,c) := by
  have hc : c = 0 ∨ c = 1 ∨ c = -1 := by
    have : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith
    omega
  rcases hc with rfl|rfl|rfl
  · apply back .swap
    by_cases hb : 0 ≤ b
    · exact ready (.inl ⟨b,hb,rfl⟩)
    · apply back .sign
      exact ready (.inl ⟨-b,by omega,by simp [change, exchange]⟩)
  · exact axisOne b
  · apply back (.step 0)
    simpa [shear] using axisOne b

private theorem reduceAll (x : V) (lo : -2 ≤ Q x) (hi : Q x ≤ 2) : Done x := by
  induction nx : x.1.natAbs using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have pos (a b c : ℤ) (ha : 0 < a) (hn : a = (n : ℤ))
        (l : -2 ≤ a*b+c^2) (u : a*b+c^2 ≤ 2) : Done (a,b,c) := by
      by_cases h : a = 1
      · rw [h] at l u ⊢
        exact unitFirst b c (by simpa using l) (by simpa using u)
      let t := (c+a/2)/a
      let d := t*a-c
      let k := b+2*t*c-t*t*a
      have hd : -a ≤ 2*d ∧ 2*d ≤ a := by
        have m := Int.emod_add_mul_ediv (c+a/2) a
        rw [mul_comm a] at m
        have := Int.emod_nonneg (c+a/2) ha.ne'
        have := Int.emod_lt_of_pos (c+a/2) ha
        unfold d t
        omega
      have eq : a*k+d^2 = a*b+c^2 := by unfold k d; ring
      have sq : 4*d^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ a+2*d by omega)]
      have aa : 4 ≤ a^2 := by nlinarith [show 2 ≤ a by omega]
      have small : -a < k ∧ k < a := by
        constructor
        · by_contra! he
          nlinarith [mul_le_mul_of_nonneg_left he ha.le]
        · by_contra! he
          nlinarith [mul_le_mul_of_nonneg_left he ha.le]
      apply back (.step t)
      apply back .swap
      change Done (k,a,d)
      apply ih k.natAbs (by omega) _ _ _ rfl
      all_goals simp only [Q]; rw [mul_comm k, eq]; assumption
    obtain ⟨a,b,c⟩ := x
    simp only [Q] at lo hi nx
    rcases lt_trichotomy a 0 with h|h|h
    · apply back .sign
      exact pos (-a) (-b) c (by omega) (by omega) (by simpa using lo) (by simpa using hi)
    · subst a
      exact axis b c (by simpa using hi)
    · exact pos a b c h (by omega) lo hi

private def Divides (d : ℤ) (x : V) := ∀ y, d ∣ B x y

private theorem invD (a : IsAut g) (x : V) (d : ℤ) :
    Divides d (g x) ↔ Divides d x := by
  constructor
  · intro h y
    simpa only [a.2] using h (g y)
  · intro h y
    obtain ⟨z,rfl⟩ := a.1.2 y
    simpa only [a.2] using h z

private theorem lineD (d a : ℤ) : Divides d (a,0,0) ↔ d ∣ a := by
  constructor
  · intro h
    simpa [B] using h (0,1,0)
  · intro h y
    simpa [B] using dvd_mul_of_dvd_left h y.2.1

private theorem firstD (d q : ℤ) : Divides d (1,q,0) ↔ d ∣ 1 := by
  constructor
  · intro h
    simpa [B] using h (0,1,0)
  · intro h y
    exact h.trans (one_dvd _)

private theorem uniq {x y : V} (rx : Rep x) (ry : Rep y) (e : Q x = Q y)
    (f : ∀ d, Divides d x ↔ Divides d y) : x = y := by
  have z : Divides 2 (0,0,1) := by
    intro v
    simp [B]
  rcases rx with ⟨a,ha,rfl⟩|rfl|⟨p,_,_,rfl⟩ <;>
    rcases ry with ⟨b,hb,rfl⟩|rfl|⟨q,_,_,rfl⟩ <;>
    simp [Q] at e ⊢
  all_goals simp only [lineD, firstD] at f
  · exact Int.dvd_antisymm ha hb ((f a).mp (dvd_refl _)) ((f b).mpr (dvd_refl _))
  · have := Int.dvd_antisymm ha (show (0:ℤ) ≤ 1 by decide)
      ((f a).mp (dvd_refl _)) ((f 1).mpr (dvd_refl _))
    omega
  · have := (f 2).mp z
    omega
  · have := Int.dvd_antisymm (show (0:ℤ) ≤ 1 by decide) hb
      ((f 1).mp (dvd_refl _)) ((f b).mpr (dvd_refl _))
    omega
  · have := (f 2).mpr z
    omega
  · omega

private abbrev E : V := (1,0,0)
private abbrev F : V := (0,1,0)
private abbrev Zed : V := (0,0,1)

private theorem cancelWord (w : Word h) (r : Word (h ∘ g)) : Word g := by
  obtain ⟨u,wu,hu⟩ := (good w).2
  rw [show g = u ∘ (h ∘ g) from funext (fun x => (hu (g x)).symm)]
  exact .mul wu r

private theorem fixed (a : IsAut g) (e : g E = E) (f : g F = F) : Word g := by
  have fst (x : V) : (g x).1 = x.1 := by
    have h := a.2 F x
    rw [f] at h
    simpa [B,F] using h
  have snd (x : V) : (g x).2.1 = x.2.1 := by
    have h := a.2 E x
    rw [e] at h
    simpa [B,E] using h
  have z := keep a Zed
  simp only [Q, fst, snd] at z
  change 0*0 + (g Zed).2.2^2 = (0:ℤ)*0+1^2 at z
  have casesZ : (g Zed).2.2 = 1 ∨ (g Zed).2.2 = -1 := by
    have h : ((g Zed).2.2 - 1)*((g Zed).2.2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> omega
  have last (x : V) : 2*(g Zed).2.2*(g x).2.2 = 2*x.2.2 := by
    have h := a.2 Zed x
    rw [B,B,fst Zed,snd Zed] at h
    simpa [Zed] using h
  rcases casesZ with t|t
  · suffices g = id by rw [this]; exact .one
    funext x
    have l := last x
    rw [t] at l
    exact Prod.ext (fst x) (Prod.ext (snd x) (show (g x).2.2 = x.2.2 by omega))
  · suffices g = shear 0 by rw [this]; exact .step 0
    funext x
    have l := last x
    rw [t] at l
    ext <;> simp [shear, fst, snd] <;> omega

private theorem stabilizer (a : IsAut g) (e : g E = E) : Word g := by
  have b := a.2 E F
  rw [e] at b
  have b' : (g F).2.1 = 1 := by simpa [B,E] using b
  have q := keep a F
  simp only [Q,b',mul_one] at q
  change (g F).1 + (g F).2.2^2 = (0:ℤ)*1+0^2 at q
  let h := exchange ∘ shear (g F).2.2 ∘ exchange
  have w : Word h := .mul .swap (.mul (.step _) .swap)
  apply cancelWord w
  apply fixed (compA (good w).1 a)
  · simp [h,e,E,exchange,shear]
  · simp only [h,Function.comp_apply,exchange,shear,b']
    ext <;> simp [F] <;> unfold F at q <;> nlinarith

private theorem generate (a : IsAut g) : Word g := by
  have z : Q (g E) = 0 := (keep a E).trans (by decide)
  obtain ⟨h,w,r⟩ := reduceAll (g E) (by omega) (by omega)
  apply cancelWord w
  have b := compA (good w).1 a
  exact stabilizer b (uniq r (.inl ⟨1,by decide,rfl⟩) (keep b E) (invD b E))

end OMA.S_mo_456404_c2

open OMA.S_mo_456404_c2

theorem OMA.solution : type_of% @OMA.S_mo_456404_c2.main := by
  refine ⟨fun _ => ⟨generate, fun w => (good w).1⟩, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, normQ] at hx
  obtain ⟨g,w,r⟩ := reduceAll x (by omega) (by omega)
  have a := (good w).1
  refine ⟨g x, ⟨r,g,a,rfl⟩, ?_⟩
  rintro _ ⟨s,h,b,rfl⟩
  exact uniq s r ((keep b x).trans (keep a x).symm)
    (fun d => (invD b x d).trans (invD a x d).symm)
