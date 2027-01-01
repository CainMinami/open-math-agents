import OMAStatements.S_mo_490023_c2
open OMA.S_mo_490023_c2
namespace Higher
variable {A : Type} [CommRing A] [Algebra ℝ A] (c : Connection A)
  (u v : VF A) (F G : Family A) (g : A) (xs : List (VF A))

lemma formula : dualD c u F xs = u (F xs) - slots (c.nab u) F xs := by
  induction xs generalizing F with
  | nil => simp [dualD, slots]
  | cons w ws ih => rw [dualD, ih, slots]; abel

lemma dadd : dualD c u (F + G) xs = dualD c u F xs + dualD c u G xs := by
  induction xs generalizing F G with
  | nil => simp [dualD]
  | cons w ws ih =>
    erw [dualD, dualD, dualD,
      ih (fun ys => F (w :: ys)) (fun ys => G (w :: ys))]
    simp only [Pi.add_apply]
    abel

lemma dmul : dualD c u (g • F) xs = u g * F xs + g * dualD c u F xs := by
  induction xs generalizing F with
  | nil => simp [dualD, Derivation.leibniz]; ring
  | cons w ws ih =>
    erw [dualD, dualD, ih (fun ys => F (w :: ys))]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma dc (h : ∀ ys : List (VF A), ys.length = xs.length → F ys = G ys) :
    dualD c u F xs = dualD c u G xs := by
  induction xs generalizing F G with
  | nil => simp [dualD, h [] rfl]
  | cons w ws ih =>
    rw [dualD, dualD, h (c.nab u w :: ws) rfl]
    exact congrArg (· - G (c.nab u w :: ws))
      (ih _ _ (fun ys hy => h (w :: ys) (by simp [hy])))

lemma ds : dualD c u (F - G) xs = dualD c u F xs - dualD c u G xs := by
  have e := dadd c u (F-G) G xs
  rw [sub_add_cancel] at e
  exact eq_sub_iff_add_eq.mpr e.symm

lemma recMu (f : A) (w : VF A) : mu c f (w :: xs) = dualD c w (mu c f) xs := by
  change iterD c f (xs.length+1) (w :: xs) = _
  rw [iterD]
  exact dc c w _ _ xs (fun ys hy => by unfold mu; rw [hy])

lemma tsub {n : ℕ} (h : Tensorial F n) (k : Tensorial G n) : Tensorial (F-G) n := by
  induction n generalizing F G with
  | zero => trivial
  | succ n ih =>
    rw [Tensorial] at h k ⊢
    refine ⟨fun w => ih _ _ (h.1 w) (k.1 w), ?_⟩
    intro ys hy a b r
    obtain ⟨ha, hb⟩ := h.2 ys hy a b r
    obtain ⟨ka, kb⟩ := k.2 ys hy a b r
    simp only [Pi.sub_apply, ha, hb, ka, kb]
    constructor <;> ring

lemma dt {n : ℕ} (h : Tensorial F n) : Tensorial (dualD c u F) n := by
  induction n generalizing F with
  | zero => trivial
  | succ n ih =>
    rw [Tensorial] at h ⊢
    constructor
    · intro w
      have e : (fun ys => dualD c u F (w :: ys)) =
          dualD c u (fun ys => F (w :: ys)) - (fun ys => F (c.nab u w :: ys)) := by
        funext ys; rw [dualD]; rfl
      rw [e]
      exact tsub _ _ (ih _ (h.1 w)) (h.1 _)
    intro ys hy a b r
    let P := fun w (zs : List (VF A)) => F (w :: zs)
    have ea : dualD c u (P (a+b)) ys = dualD c u (P a + P b) ys :=
      dc c u _ _ ys (fun zs hz => (h.2 zs (hz.trans hy) a b r).1)
    have eb : dualD c u (P (r • a)) ys = dualD c u (r • P a) ys :=
      dc c u _ _ ys (fun zs hz => (h.2 zs (hz.trans hy) a b r).2)
    rw [dadd] at ea
    rw [dmul] at eb
    dsimp only [P] at ea eb
    simp only [dualD, ea, eb, c.addRight, c.leib,
      (h.2 ys hy (c.nab u a) (c.nab u b) r).1,
      (h.2 ys hy (u r • a) (r • c.nab u a) r).1,
      (h.2 ys hy a b (u r)).2, (h.2 ys hy (c.nab u a) b r).2]
    constructor <;> ring

lemma dir {n : ℕ} (h : Tensorial F n) (hx : xs.length = n) :
    dualD c (u+v) F xs = dualD c u F xs + dualD c v F xs ∧
    dualD c (g • u) F xs = g * dualD c u F xs := by
  subst n
  induction xs generalizing F with
  | nil => simp [dualD]
  | cons w ws ih =>
    rw [List.length_cons, Tensorial] at h
    obtain ⟨a,b⟩ := ih _ (h.1 w)
    simp only [dualD, a, b, c.addLeft, c.smulLeft,
      (h.2 ws rfl (c.nab u w) (c.nab v w) g).1,
      (h.2 ws rfl (c.nab u w) (c.nab v w) g).2]
    constructor <;> ring

lemma tm (f : A) (n : ℕ) : Tensorial (mu c f) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Tensorial]
    constructor
    · intro w
      have e : (fun ys => mu c f (w :: ys)) = dualD c w (mu c f) :=
        funext (fun ys => recMu c ys f w)
      rw [e]
      exact dt c w _ ih
    intro ys hy a b r
    simp only [recMu]
    exact dir c a b _ r ys ih hy

lemma comm (h : Tensorial F xs.length) :
    dualD c u (dualD c v F) xs - dualD c v (dualD c u F) xs =
      dualD c ⁅u,v⁆ F xs - slots (curvature c u v) F xs := by
  induction xs generalizing F with
  | nil => simp [dualD, slots, Derivation.commutator_apply]
  | cons w ws ih =>
    rw [List.length_cons, Tensorial] at h
    have e (a : VF A) : (fun ys => dualD c a F (w :: ys)) =
        dualD c a (fun ys => F (w :: ys)) - (fun ys => F (c.nab a w :: ys)) := by
      funext ys; rw [dualD]; rfl
    have lin (a b : VF A) : F ((a+b) :: ws) = F (a :: ws) + F (b :: ws) :=
      (h.2 ws rfl a b 1).1
    have eq : curvature c u v w + c.nab ⁅u,v⁆ w + c.nab v (c.nab u w) =
        c.nab u (c.nab v w) := by unfold curvature; abel
    have r := congrArg (fun a => F (a :: ws)) eq
    simp only [lin] at r
    have k := ih _ (h.1 w)
    rw [sub_eq_iff_eq_add] at k
    have s := eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr r)
    simp only [dualD, ↓e, ds, slots, k, s]
    abel

end Higher
open Higher
theorem OMA.solution : type_of% @OMA.S_mo_490023_c2.main := by
  intro A _ _ c f
  refine ⟨⟨by rfl, ?_⟩, ?_, tm c f, ?_⟩
  · intro u xs
    rw [recMu, formula]
  · intro D h
    funext xs
    suffices ∀ n (ys : List (VF A)), ys.length = n → D ys = mu c f ys from
      this _ xs rfl
    intro n
    induction n with
    | zero =>
      intro ys hy
      rw [List.length_eq_zero_iff.mp hy, h.1]
      rfl
    | succ n ih =>
      rintro (_ | ⟨w, ws⟩) hy
      · simp at hy
      have hw := Nat.succ.inj hy
      rw [h.2, recMu, ← formula]
      exact dc c w _ _ ws (fun zs hz => ih zs (hz.trans hw))
  · intro u v xs
    have t := tm c f xs.length
    have q : -torsion c u v + c.nab u v = ⁅u,v⁆ + c.nab v u := by
      unfold torsion; abel
    have l := congrArg (fun a => dualD c a (mu c f) xs) q
    rw [(dir c _ _ _ 1 xs t rfl).1, (dir c ⁅u,v⁆ _ _ 1 xs t rfl).1] at l
    have k := comm c u v _ xs t
    rw [sub_eq_iff_eq_add] at k
    have e (a : VF A) : (fun ys => mu c f (a :: ys)) = dualD c a (mu c f) :=
      funext (fun ys => recMu c ys f a)
    rw [recMu, recMu c (u :: xs), recMu, dualD, dualD, e, e, k, recMu, recMu]
    rw [eq_sub_iff_add_eq.mpr l]
    abel
