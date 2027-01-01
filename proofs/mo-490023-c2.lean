import OMAStatements.S_mo_490023_c2
section
open OMA.S_mo_490023_c2
variable {A : Type} [CommRing A] [Algebra ℝ A] (c : Connection A)
  (u v : VF A) (F G : Family A) (g : A) (xs : List (VF A))

lemma dual_formula : dualD c u F xs = u (F xs) - slots (c.nab u) F xs := by
  induction xs generalizing F <;> simp [dualD, slots, *]
  abel

lemma dual_add : dualD c u (fun ys => F ys + G ys) xs = dualD c u F xs + dualD c u G xs := by
  induction xs generalizing F G <;> simp [dualD, *]
  ring

lemma dual_mul : dualD c u (fun ys => g * F ys) xs = u g * F xs + g * dualD c u F xs := by
  induction xs generalizing F <;> simp [dualD, *] <;> ring

lemma dual_sub : dualD c u (fun ys => F ys - G ys) xs = dualD c u F xs - dualD c u G xs :=
  eq_sub_of_add_eq (by simp [← dual_add])

lemma dual_congr (h : ∀ ys : List (VF A), ys.length = xs.length → F ys = G ys) :
    dualD c u F xs = dualD c u G xs := by
  induction xs generalizing F G with
  | nil => simp [dualD, h]
  | cons w ws ih => simp [dualD, h, ih _ _ fun ys hy => h (w :: ys) (by simpa)]

lemma mu_cons (f : A) (w : VF A) : mu c f (w :: xs) = dualD c w (mu c f) xs :=
  dual_congr c w _ _ xs fun ys hy => by simp [mu, hy]

lemma tens_sub {n : ℕ} (h : Tensorial F n) (k : Tensorial G n) :
    Tensorial (fun ys => F ys - G ys) n := by
  induction n generalizing F G with
  | zero => trivial
  | succ n ih =>
    exact ⟨fun w => ih _ _ (h.1 w) (k.1 w), fun ys hy a b r => by
      simp only [h.2 ys hy a b r, k.2 ys hy a b r]
      constructor <;> ring⟩

lemma tens_dual {n : ℕ} (h : Tensorial F n) : Tensorial (dualD c u F) n := by
  induction n generalizing F with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun w => tens_sub _ _ (ih _ (h.1 w)) (h.1 _), fun ys hy a b r => ?_⟩
    simp only [dualD, c.addRight, c.leib, fun x y => (h.2 ys hy x y r).1, fun g x => (h.2 ys hy x x g).2,
      (dual_congr c u _ _ ys fun zs hz => (h.2 zs (hz.trans hy) a b r).1).trans (dual_add c u _ _ ys),
      (dual_congr c u _ _ ys fun zs hz => (h.2 zs (hz.trans hy) a b r).2).trans (dual_mul c u _ r ys)]
    constructor <;> ring

lemma dual_dir (h : Tensorial F xs.length) :
    dualD c (u+v) F xs = dualD c u F xs + dualD c v F xs ∧
    dualD c (g • u) F xs = g * dualD c u F xs := by
  induction xs generalizing F with
  | nil => simp [dualD]
  | cons w ws ih =>
    simp only [dualD, ih _ (h.1 w), c.addLeft, c.smulLeft, (h.2 ws rfl _ _ g).1, (h.2 ws rfl _ 0 g).2]
    constructor <;> ring

lemma tens_mu (f : A) (n : ℕ) : Tensorial (mu c f) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [Tensorial, mu_cons]
    exact ⟨fun w => tens_dual c w _ ih, fun ys hy a b r => dual_dir c a b _ r ys (hy ▸ ih)⟩

lemma dual_comm (h : Tensorial F xs.length) :
    dualD c u (dualD c v F) xs - dualD c v (dualD c u F) xs =
      dualD c ⁅u,v⁆ F xs - slots (curvature c u v) F xs := by
  induction xs generalizing F with
  | nil => simp [dualD, slots, Derivation.commutator_apply]
  | cons w ws ih =>
    have s (a b : VF A) : F ((a-b) :: ws) = F (a :: ws) - F (b :: ws) :=
      eq_sub_of_add_eq (by simp [← (h.2 ws rfl _ b 1).1])
    simp only [dualD, slots, curvature, s, dual_sub, sub_eq_iff_eq_add.mp (ih _ (h.1 w))]
    abel

lemma mu_unique (f : A) (h : IsDelta c f F) : ∀ xs, F xs = mu c f xs
  | [] => h.1
  | w :: ws => by
    rw [h.2, mu_cons, ← dual_formula]
    exact dual_congr c w _ _ ws fun zs _ => mu_unique f h zs
termination_by xs => xs.length

theorem OMA.solution : type_of% @OMA.S_mo_490023_c2.main := by
  intro A _ _ c f
  refine ⟨⟨rfl, fun u xs => by rw [mu_cons, dual_formula]⟩,
    fun D h => funext (mu_unique c D f h), tens_mu c f, fun u v xs => ?_⟩
  have t := tens_mu c f xs.length
  have l := congrArg (dualD c · (mu c f) xs)
    (show -torsion c u v + c.nab u v = ⁅u,v⁆ + c.nab v u by unfold torsion; abel)
  simp only [fun a b => (dual_dir c a b _ 1 xs t).1] at l
  simp only [mu_cons, dualD, sub_eq_iff_eq_add.mp (dual_comm c u v _ xs t)]
  linear_combination -l
end
