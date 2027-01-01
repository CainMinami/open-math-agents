import OMAStatements.S_mo_488075_c2

open OMA.S_mo_488075_c2
namespace BarCobar
noncomputable section
variable {r : ℕ} {K : Type} [Field K] {X Y : Type}

@[simp] lemma lin_term {M : Type} [AddCommMonoid M] [Module K M] (f : X → M) (x : X) :
    Finsupp.linearCombination K f (term K x) = f x := by
  simp [term, Finsupp.linearCombination_single]

@[simp] lemma lift_term (f : X → Y) (x : X) :
    liftBasis K f (term K x) = term K (f x) := by simp [liftBasis]

@[simp] lemma prod_term (f : X → X → X) (x : X) (v : X →₀ K) :
    product K f (term K x) v = liftBasis K (f x) v := by simp [product]

@[simp] lemma d_term (x : Word r) :
    D K (term K x) = boundary K x.1 x.2 := by simp [D]

@[simp] lemma e_term (x : Word r) :
    counit K (term K x) = evalWord K x.1 x.2 := by simp [counit]

@[simp] lemma i_term (a : Mon r) :
    incl K (term K a) = term K (a, Tail.nil) := by simp [incl]

lemma times_assoc (a b c : Mon r) :
    times (times a b) c = times a (times b c) := by
  apply Subtype.ext
  exact add_assoc a.val b.val c.val

lemma weight_mul (d : Fin r → ℕ) (a b : Mon r) :
    weight d (times a b) = weight d a + weight d b := by
  simp [weight, times, mul_add, Finset.sum_add_distrib]

lemma on_terms {M : Type} [AddCommMonoid M] [Module K M]
    {f g : (X →₀ K) →ₗ[K] M} (h : ∀ a, f (term K a) = g (term K a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a c
  have hc : Finsupp.single a c = c • term K a := by simp [term, Finsupp.smul_single]
  rw [hc, map_smul, map_smul, h]

variable (K)

lemma head_d (a b : Mon r) (t : Tail r) :
    liftBasis K (merge a) (boundary K b t) = boundary K (times a b) t := by
  have commute (s : Mon r → Tail r → Tail r) (v : Chains K r) :
      liftBasis K (merge a) (liftBasis K (front s b) v) =
      liftBasis K (front s (times a b)) v := by
    suffices (liftBasis K (merge a)).comp (liftBasis K (front s b)) =
        liftBasis K (front s (times a b)) from DFunLike.congr_fun this v
    apply on_terms
    intro x
    simp [front, merge]
  cases t <;> simp [boundary, commute, merge, times_assoc]

lemma cut_d (a : Mon r) (v : Chains K r) :
    D K (liftBasis K (front Tail.cut a) v) = liftBasis K (front Tail.cut a) (D K v) := by
  suffices (D K).comp (liftBasis K (front Tail.cut a)) =
      (liftBasis K (front Tail.cut a)).comp (D K) from DFunLike.congr_fun this v
  apply on_terms
  intro x
  simp [front, boundary]

lemma inner_d (a : Mon r) (v : Chains K r) :
    D K (liftBasis K (front Tail.inner a) v) =
      liftBasis K (front Tail.cut a) v - liftBasis K (merge a) v -
      liftBasis K (front Tail.inner a) (D K v) := by
  suffices (D K).comp (liftBasis K (front Tail.inner a)) =
      liftBasis K (front Tail.cut a) - liftBasis K (merge a) -
      (liftBasis K (front Tail.inner a)).comp (D K) from DFunLike.congr_fun this v
  apply on_terms
  intro x
  simp [front, merge, boundary]

lemma square (v : Chains K r) : D K (D K v) = 0 := by
  suffices (D K).comp (D K) = (0 : Chains K r →ₗ[K] Chains K r) from
    DFunLike.congr_fun this v
  apply on_terms
  rintro ⟨a,t⟩
  simp only [LinearMap.comp_apply, d_term, LinearMap.zero_apply]
  induction t generalizing a with
  | nil => simp [boundary]
  | cut b t ih => simp [boundary, cut_d, ih]
  | inner b t ih => simp [boundary, inner_d, head_d, ih]

/- 将最左边的块间分隔改成块内分隔，再对合并前两个字母的短字递归。 -/
def homWord : Mon r → Tail r → Chains K r
  | _, .nil => 0
  | a, .cut b t => term K (a, Tail.inner b t) + homWord (times a b) t
  | _, .inner _ _ => 0

def H : Chains K r →ₗ[K] Chains K r :=
  Finsupp.linearCombination K (fun x => homWord K x.1 x.2)

@[simp] lemma h_term (x : Word r) :
    H K (term K x) = homWord K x.1 x.2 := by simp [H]

lemma h_cut (a : Mon r) (v : Chains K r) :
    H K (liftBasis K (front Tail.cut a) v) =
      liftBasis K (front Tail.inner a) v + H K (liftBasis K (merge a) v) := by
  suffices (H K).comp (liftBasis K (front Tail.cut a)) =
      liftBasis K (front Tail.inner a) + (H K).comp (liftBasis K (merge a)) from
    DFunLike.congr_fun this v
  apply on_terms
  intro x
  simp [front, merge, homWord]

lemma h_inner (a : Mon r) (v : Chains K r) :
    H K (liftBasis K (front Tail.inner a) v) = 0 := by
  suffices (H K).comp (liftBasis K (front Tail.inner a)) =
      (0 : Chains K r →ₗ[K] Chains K r) from DFunLike.congr_fun this v
  apply on_terms
  intro x
  simp [front, homWord]

lemma contraction (v : Chains K r) :
    D K (H K v) + H K (D K v) = v - incl K (counit K v) := by
  suffices (D K).comp (H K) + (H K).comp (D K) =
      LinearMap.id - (incl K).comp (counit K) from DFunLike.congr_fun this v
  apply on_terms
  rintro ⟨a,t⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, h_term, d_term, e_term]
  induction t generalizing a with
  | nil => simp [homWord, boundary, evalWord]
  | cut b t ih =>
    simp only [homWord, map_add, d_term, boundary, evalWord, h_cut, head_d]
    rw [show D K (homWord K (times a b) t) = _ from eq_sub_of_add_eq (ih (times a b))]
    abel
  | inner b t ih =>
    simp [homWord, boundary, evalWord, h_inner]

lemma retract (p : Polys K r) : D K (incl K p) = 0 ∧ counit K (incl K p) = p := by
  constructor
  · suffices (D K).comp (incl K) = (0 : Polys K r →ₗ[K] Chains K r) from
      DFunLike.congr_fun this p
    apply on_terms
    intro a
    simp [boundary]
  · suffices (counit K).comp (incl K) = (LinearMap.id : Polys K r →ₗ[K] Polys K r) from
      DFunLike.congr_fun this p
    apply on_terms
    intro a
    simp [evalWord]

lemma e_d (v : Chains K r) : counit K (D K v) = 0 := by
  have h := congrArg (D K) (contraction K v)
  have h' := contraction K (D K v)
  simp only [map_add, map_sub, square, (retract K _).1, map_zero, zero_add, add_zero, sub_zero] at h h'
  rw [h, eq_comm, sub_eq_self] at h'
  rw [← (retract K (counit K (D K v))).2, h', map_zero]

lemma concat_assoc (x y z : Word r) : concat (concat x y) z = concat x (concat y z) := by
  have h (t : Tail r) : appendTail z (appendTail y t) = appendTail (concat y z) t := by
    induction t <;> simp_all [appendTail, concat]
  simp [concat, h]

lemma concat_grading (d : Fin r → ℕ) (x y : Word r) :
    wt d (concat x y) = wt d x + wt d y ∧ deg (concat x y).2 = deg x.2 + deg y.2 := by
  have h (t : Tail r) : tailWeight d (appendTail y t) = tailWeight d t + wt d y ∧
      deg (appendTail y t) = deg t + deg y.2 := by
    induction t with
    | nil => simp [appendTail, tailWeight, wt, deg]
    | cut b t ih => simp [appendTail, tailWeight, deg, ih, add_assoc]
    | inner b t ih =>
      simp [appendTail, tailWeight, deg, ih, add_assoc, add_comm, add_left_comm]
  exact ⟨by simp only [wt, concat, (h x.2).1, add_assoc], (h x.2).2⟩

lemma right_front (s : Mon r → Tail r → Tail r) (a : Mon r) (y : Word r) (v : Chains K r)
    (hs : s = Tail.cut ∨ s = Tail.inner) :
    product K concat (liftBasis K (front s a) v) (term K y) =
    liftBasis K (front s a) (product K concat v (term K y)) := by
  let R := (product K (@concat r)).flip (term K y)
  suffices R.comp (liftBasis K (front s a)) = (liftBasis K (front s a)).comp R from
    DFunLike.congr_fun this v
  apply on_terms
  intro x
  rcases hs with rfl | rfl <;> simp [R, front, concat, appendTail]

lemma left_front (s : Mon r → Tail r → Tail r) (a : Mon r) (x : Word r) (v : Chains K r)
    (hs : s = Tail.cut ∨ s = Tail.inner) :
    liftBasis K (concat (front s a x)) v =
    liftBasis K (front s a) (liftBasis K (concat x) v) := by
  suffices liftBasis K (concat (front s a x)) =
      (liftBasis K (front s a)).comp (liftBasis K (concat x)) from DFunLike.congr_fun this v
  apply on_terms
  intro y
  rcases hs with rfl | rfl <;> simp [concat, front, appendTail]

lemma leibniz (x y : Word r) : D K (term K (concat x y)) =
    product K concat (D K (term K x)) (term K y) +
    ((-1 : K) ^ deg x.2) • product K concat (term K x) (D K (term K y)) := by
  rcases x with ⟨a,t⟩
  simp only [d_term, prod_term]
  induction t generalizing a with
  | nil =>
    have h : concat (a, Tail.nil) = front Tail.cut a := by funext z; rfl
    change boundary K a (.cut y.1 y.2) = _
    simp [h, boundary, deg]
  | cut b t ih =>
    have h := left_front K Tail.cut a (b,t) (boundary K y.1 y.2) (.inl rfl)
    change boundary K a (.cut b (appendTail y t)) = _
    change liftBasis K (concat (a, Tail.cut b t)) _ = _ at h
    simp only [boundary, deg, right_front K Tail.cut _ _ _ (.inl rfl), h]
    change liftBasis K (front Tail.cut a)
      (boundary K (concat (b,t) y).1 (concat (b,t) y).2) = _
    rw [ih, map_add, map_smul]
  | inner b t ih =>
    have h := left_front K Tail.inner a (b,t) (boundary K y.1 y.2) (.inr rfl)
    change boundary K a (.inner b (appendTail y t)) = _
    change liftBasis K (concat (a, Tail.inner b t)) _ = _ at h
    have e := ih b
    change boundary K b (appendTail y t) = _ at e
    simp only [boundary, deg, map_sub, LinearMap.sub_apply, prod_term, lift_term,
      right_front K Tail.inner _ _ _ (.inr rfl), h, e, map_add, map_smul, pow_succ, mul_neg,
      mul_one, neg_smul, concat, appendTail]
    abel

lemma eval_left (a b : Mon r) (t : Tail r) :
    evalWord K (times a b) t = liftBasis K (times a) (evalWord K b t) := by
  induction t generalizing b with
  | nil => simp [evalWord]
  | cut c t ih => simp [evalWord, times_assoc, ih]
  | inner => simp [evalWord]

lemma eval_concat (a : Mon r) (t : Tail r) (y : Word r) :
    evalWord K a (appendTail y t) = product K times (evalWord K a t) (evalWord K y.1 y.2) := by
  induction t generalizing a with
  | nil => simp [appendTail, evalWord, eval_left]
  | cut c t ih => simp [appendTail, evalWord, ih]
  | inner => simp [appendTail, evalWord]

lemma multiplicative (x y : Chains K r) : counit K (product K concat x y) =
    product K times (counit K x) (counit K y) := by
  suffices (counit K).comp ((product K concat).flip y) =
      ((product K times).flip (counit K y)).comp (counit K) from DFunLike.congr_fun this x
  apply on_terms
  intro u
  suffices (counit K).comp (product K concat (term K u)) =
      (product K times (counit K (term K u))).comp (counit K) from DFunLike.congr_fun this y
  apply on_terms
  intro v
  simp [concat, eval_concat]

variable {K}

lemma supp_term {x y : X} (hy : y ∈ (term K x).support) : y = x :=
  Finset.mem_singleton.mp (Finsupp.support_single_subset hy)

lemma supp_lift {f : X → Y} {v : X →₀ K} {y : Y}
    (hy : y ∈ (liftBasis K f v).support) : ∃ x ∈ v.support, f x = y := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hy
  simp only [liftBasis, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro x hx
  simp [term, h x hx]

variable (K)

lemma h_grading (d : Fin r → ℕ) : shift K d 1 (H K) := by
  classical
  rintro ⟨a,t⟩ y
  rw [h_term]
  induction t generalizing a with
  | nil => simp [homWord]
  | inner => simp [homWord]
  | cut b t ih =>
    rw [homWord]
    intro hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
    · rw [supp_term h]
      simp [wt, tailWeight, deg]
    · have hh := ih (times a b) h
      simpa [wt, tailWeight, weight_mul, deg, add_assoc] using hh

lemma d_grading (d : Fin r → ℕ) : shift K d (-1) (D K) := by
  classical
  rintro ⟨a,t⟩ y
  rw [d_term]
  induction t generalizing a y with
  | nil => simp [boundary]
  | cut b t ih =>
    rw [boundary]
    intro hy
    obtain ⟨x,hx,rfl⟩ := supp_lift hy
    obtain ⟨hw,hn⟩ := ih b x hx
    change weight d a + wt d x = weight d a + wt d (b,t) ∧
        (deg x.2 : ℤ) = (deg t : ℤ) + -1
    exact ⟨congrArg (weight d a + ·) hw, hn⟩
  | inner b t ih =>
    rw [boundary]
    intro hy
    rcases Finset.mem_union.mp (Finsupp.support_sub hy) with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_sub h) with e | e
      · rw [supp_term e]
        simp [wt, tailWeight, deg]
      · rw [supp_term e]
        simp [wt, tailWeight, weight_mul, deg, add_assoc]
    · obtain ⟨x,hx,rfl⟩ := supp_lift h
      obtain ⟨hw,hn⟩ := ih b x hx
      refine ⟨congrArg (weight d a + ·) hw, ?_⟩
      simp only [front, deg, Nat.cast_add, Nat.cast_one] at *
      omega

lemma e_grading (d : Fin r → ℕ) (x : Word r) :
    ∀ a ∈ (counit K (term K x)).support, weight d a = wt d x ∧ deg x.2 = 0 := by
  rcases x with ⟨b,t⟩
  rw [e_term]
  induction t generalizing b with
  | nil =>
    rw [evalWord]
    intro a ha
    rw [supp_term ha]
    simp [wt, tailWeight, deg]
  | cut c t ih =>
    simpa [evalWord, wt, tailWeight, deg, weight_mul, add_assoc] using ih (times b c)
  | inner => simp [evalWord]

variable {K}

def act (a : Mon r) (f : Cochain K r) : Cochain K r := fun x => f (times a x.1, x.2)

@[simp] lemma pre_add (a : Mon r) (f g : Cochain K r) :
    pre a (f + g) = pre a f + pre a g := rfl

@[simp] lemma pre_smul (a : Mon r) (c : K) (f : Cochain K r) :
    pre a (c • f) = c • pre a f := rfl

@[simp] lemma pre_neg (a : Mon r) (f : Cochain K r) : pre a (-f) = -pre a f := rfl

lemma pre_delta (a : Mon r) (f : Cochain K r) :
    pre a (delta f) = -(act a f + delta (pre a f)) := by
  funext x
  simp [pre, delta, deltaAux, act, sub_eq_add_neg, add_comm]

lemma pre_cup (a : Mon r) (f g : Cochain K r) :
    pre a (cup f g) = f (a,[]) • g + cup (pre a f) g := by
  funext x
  simp [pre, cup, cupAux]

lemma pre_parity (a : Mon r) (f : Cochain K r) :
    pre a (parity f) = - parity (pre a f) := by
  funext x
  simp [pre, parity, pow_succ]

lemma delta_add (f g : Cochain K r) : delta (f + g) = delta f + delta g := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f g with
  | nil => simp [delta, deltaAux]
  | cons b t ih =>
    change pre a (delta (f + g)) (b,t) = pre a (delta f + delta g) (b,t)
    have e := ih (pre a f) (pre a g) b
    simp only [pre_add, pre_delta, Pi.add_apply, Pi.neg_apply, act] at *
    rw [e]
    abel

lemma delta_smul (c : K) (f : Cochain K r) : delta (c • f) = c • delta f := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [delta, deltaAux]
  | cons b t ih =>
    change pre a (delta (c • f)) (b,t) = pre a (c • delta f) (b,t)
    simp only [pre_smul, pre_delta, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, act, ih,
      smul_add, smul_neg]

lemma cup_add (f g h : Cochain K r) : cup (f + g) h = cup f h + cup g h := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f g with
  | nil => simp [cup, cupAux]
  | cons b t ih =>
    change pre a (cup (f + g) h) (b,t) = pre a (cup f h + cup g h) (b,t)
    simp only [pre_cup, pre_add, Pi.add_apply, Pi.smul_apply, ih, add_smul]
    abel

lemma cup_smul (c : K) (f g : Cochain K r) : cup (c • f) g = c • cup f g := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [cup, cupAux]
  | cons b t ih =>
    change pre a (cup (c • f) g) (b,t) = pre a (c • cup f g) (b,t)
    simp only [pre_cup, pre_smul, Pi.add_apply, Pi.smul_apply, ih, mul_add, smul_eq_mul,
      mul_assoc]

lemma delta_act (a : Mon r) (f : Cochain K r) : delta (act a f) = act a (delta f) := by
  funext x
  rcases x with ⟨b, _ | ⟨c,t⟩⟩ <;> simp [delta, deltaAux, act, times_assoc]
  rfl

lemma cup_act (a : Mon r) (f g : Cochain K r) : cup (act a f) g = act a (cup f g) := by
  funext x
  rcases x with ⟨b, _ | ⟨c,t⟩⟩ <;> simp [cup, cupAux, act]
  rfl

lemma delta_neg (f : Cochain K r) : delta (-f) = -delta f := by
  simpa using delta_smul (-1 : K) f

lemma cup_neg (f g : Cochain K r) : cup (-f) g = -cup f g := by
  simpa using cup_smul (-1 : K) f g

lemma delta_square (f : Cochain K r) : delta (delta f) = 0 := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [delta, deltaAux]
  | cons b t ih =>
    change pre a (delta (delta f)) (b,t) = 0
    simp [pre_delta, delta_neg, delta_add, delta_act, ih]

lemma cup_assoc (f g h : Cochain K r) : cup (cup f g) h = cup f (cup g h) := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [cup, cupAux]
  | cons b t ih =>
    change pre a (cup (cup f g) h) (b,t) = pre a (cup f (cup g h)) (b,t)
    have hz : cup f g (a,[]) = 0 := by simp [cup, cupAux]
    simp [pre_cup, hz, cup_add, cup_smul, ih]

lemma cup_leibniz (f g : Cochain K r) :
    delta (cup f g) = cup (delta f) g + cup (parity f) (delta g) := by
  funext x
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [delta, deltaAux, cup, cupAux]
  | cons b t ih =>
    change pre a (delta (cup f g)) (b,t) = pre a (cup (delta f) g + cup (parity f) (delta g)) (b,t)
    have hz : delta f (a,[]) = 0 := by simp [delta, deltaAux]
    have hp : parity f (a,[]) = - f (a,[]) := by simp [parity]
    simp only [pre_add, pre_delta, pre_cup, pre_parity, delta_add, delta_smul, cup_neg,
      cup_add, cup_act, hz, hp, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, ih, neg_smul,
      zero_smul, Pi.zero_apply]
    abel

lemma one_inside (f : Cochain K r) (a : Mon r) (t : List (Mon r)) :
    oneBlock f a (inside t) = f (a,t) := by
  induction t generalizing a f with
  | nil => simp [inside, oneBlock]
  | cons b t ih => simp [inside, oneBlock, ih, pre]

lemma two_inside (f g : Cochain K r) (a : Mon r) (t : List (Mon r)) :
    twoBlocks f g a (inside t) = 0 := by
  induction t generalizing a f with
  | nil => simp [inside, twoBlocks]
  | cons b t ih => simp [inside, twoBlocks, ih]

lemma pair_one_inner (f : Cochain K r) (a : Mon r) (v : Chains K r) :
    pairOne f (liftBasis K (front Tail.inner a) v) = pairOne (pre a f) v := by
  suffices (pairOne f).comp (liftBasis K (front Tail.inner a)) = pairOne (pre a f) from
    DFunLike.congr_fun this v
  apply on_terms
  intro x
  simp [pairOne, front, oneBlock]

lemma pair_two_inner (f g : Cochain K r) (a : Mon r) (v : Chains K r) :
    pairTwo f g (liftBasis K (front Tail.inner a) v) = -pairTwo (pre a f) g v := by
  suffices (pairTwo f g).comp (liftBasis K (front Tail.inner a)) = -pairTwo (pre a f) g from
    DFunLike.congr_fun this v
  apply on_terms
  intro x
  simp [pairTwo, front, twoBlocks]

lemma transpose_pair (f g : Cochain K r) (x : Bar r) :
    pairOne f (D K (term K (generator x))) = delta f x ∧
    pairTwo f g (D K (term K (generator x))) = cup f g x := by
  rcases x with ⟨a,t⟩
  simp only [generator, d_term, delta, cup]
  induction t generalizing a f with
  | nil => simp [inside, boundary, deltaAux, cupAux]
  | cons b t ih =>
    obtain ⟨h₁,h₂⟩ := ih (pre a f) b
    simp only [inside, boundary, map_sub, pair_one_inner, pair_two_inner, h₁, h₂,
      deltaAux, cupAux]
    simp [pairOne, pairTwo, oneBlock, twoBlocks, one_inside, two_inside]

lemma coord_le (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (a : Mon r) (i : Fin r) :
    a.val i ≤ weight d a := by
  have hp : 0 < 2 * d i := Nat.mul_pos (by decide) (hd i)
  exact (Nat.le_mul_of_pos_left _ hp).trans
    (Finset.single_le_sum (f := fun j => 2 * d j * a.val j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

lemma weight_pos (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (a : Mon r) : 0 < weight d a := by
  by_contra! hn
  apply a.property
  funext i
  exact Nat.eq_zero_of_le_zero ((coord_le d hd a i).trans hn)

lemma finite_mon (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    Set.Finite {a : Mon r | weight d a ≤ n} := by
  have hb := Set.finite_Iic (fun _ : Fin r => n)
  apply (hb.preimage (f := fun a : Mon r => a.val) Subtype.val_injective.injOn).subset
  intro a ha i
  exact (coord_le d hd a i).trans ha

@[simp] lemma bar_nil (d : Fin r → ℕ) (a : Mon r) :
    barWt d (a, []) = weight d a := by simp [barWt, wt, generator, inside, tailWeight]

@[simp] lemma bar_cons (d : Fin r → ℕ) (a b : Mon r) (t : List (Mon r)) :
    barWt d (a, b :: t) = weight d a + barWt d (b,t) := rfl

lemma finite_bar (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    Set.Finite {x : Bar r | barWt d x ≤ n} := by
  induction n with
  | zero =>
    apply Set.finite_empty.subset
    rintro ⟨a,t⟩ h
    have hp := weight_pos d hd a
    change weight d a + tailWeight d (inside t) ≤ 0 at h
    omega
  | succ n ih =>
    have ha := finite_mon d hd (n + 1)
    apply ((ha.image (fun a => (a, ([] : List (Mon r))))).union
      ((ha.prod ih).image (fun z => (z.1, z.2.1 :: z.2.2)))).subset
    rintro ⟨a, _ | ⟨b,t⟩⟩ h
    · exact Or.inl ⟨a, by simpa using h, rfl⟩
    · change weight d a + barWt d (b,t) ≤ n + 1 at h
      have hp := weight_pos d hd a
      exact Or.inr ⟨(a,(b,t)), ⟨show weight d a ≤ n + 1 by omega,
        show barWt d (b,t) ≤ n by omega⟩, rfl⟩

lemma delta_support (d : Fin r → ℕ) (f : Cochain K r) (x : Bar r) (h : delta f x ≠ 0) :
    ∃ y, f y ≠ 0 ∧ x.2.length = y.2.length + 1 ∧ barWt d x = barWt d y := by
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [delta, deltaAux] at h
  | cons b t ih =>
    by_cases he : f (times a b,t) = 0
    · have hn : delta (pre a f) (b,t) ≠ 0 := by simpa [delta, deltaAux, he] using h
      obtain ⟨⟨c,s⟩,hs,hl,hw⟩ := ih (pre a f) b hn
      exact ⟨(a,c :: s), hs, by simpa using hl, by rw [bar_cons, bar_cons, hw]⟩
    · exact ⟨(times a b,t), he, by simp, by
        simp [barWt, wt, generator, inside, tailWeight, weight_mul, add_assoc]⟩

lemma cup_support (d : Fin r → ℕ) (f g : Cochain K r) (x : Bar r) (h : cup f g x ≠ 0) :
    ∃ y z, f y ≠ 0 ∧ g z ≠ 0 ∧ x.2.length = y.2.length + 1 + z.2.length ∧
      barWt d x = barWt d y + barWt d z := by
  rcases x with ⟨a,t⟩
  induction t generalizing a f with
  | nil => simp [cup, cupAux] at h
  | cons b t ih =>
    by_cases he : f (a,[]) * g (b,t) = 0
    · have hn : cup (pre a f) g (b,t) ≠ 0 := by simpa [cup, cupAux, he] using h
      obtain ⟨⟨c,s⟩,z,hs,hz,hl,hw⟩ := ih (pre a f) b hn
      refine ⟨(a,c :: s), z, hs, hz, ?_, ?_⟩
      · simp only [List.length_cons] at *
        omega
      · rw [bar_cons, bar_cons, hw, add_assoc]
    · exact ⟨(a,[]), (b,t), left_ne_zero_of_mul he, right_ne_zero_of_mul he,
        by simp [add_comm], by simp⟩

lemma graded (K : Type) [Field K] (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) : GradedDual K d := by
  refine ⟨finite_bar d hd, ?_, ?_⟩
  · intro p w f hf x hx
    obtain ⟨y,hy,hl,hw⟩ := delta_support d f x hx
    obtain ⟨hp,he⟩ := hf y hy
    exact ⟨by omega, hw.trans he⟩
  · intro p w q v f g hf hg x hx
    obtain ⟨y,z,hy,hz,hl,hw⟩ := cup_support d f g x hx
    obtain ⟨hp,he⟩ := hf y hy
    obtain ⟨hq,hv⟩ := hg z hz
    exact ⟨by omega, by rw [hw, he, hv]⟩

end
end BarCobar

open BarCobar in
theorem OMA.solution : type_of% @OMA.S_mo_488075_c2.main := by
  intro K inst r d hd
  exact ⟨⟨delta_square, cup_assoc, cup_leibniz, transpose_pair⟩, graded K d hd,
    concat_assoc, concat_grading d, square K, d_grading K d, leibniz K,
    multiplicative K, e_grading K d, e_d K, retract K, H K, h_grading K d, contraction K⟩
