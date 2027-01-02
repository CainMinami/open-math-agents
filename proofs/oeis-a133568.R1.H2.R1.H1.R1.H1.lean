import OMAReductions.R_oeis_a133568_R1_H2_R1_H1_R1
import Mathlib

namespace RowVariation
open OMA.S_oeis_a133568 OMA.R_oeis_a133568_R1_H2_R1 Finset Filter Polynomial
variable {n : ℕ} {r : Fin n → ℕ} {i : Fin n} {s t : Finset (Fin n)} {x y : ℚ} {f g : ℕ → ℚ}

/-- A rational function of `k` with no pole at `0` or at large `k`. -/
def Regular (f : ℕ → ℚ) : Prop :=
  ∃ p q : ℚ[X], ∀ᶠ k : ℕ in pure 0 ⊔ atTop, q.eval (k : ℚ) ≠ 0 ∧ f k = p.eval (k : ℚ) / q.eval (k : ℚ)

theorem const (x : ℚ) : Regular fun _ => x :=
  ⟨C x, 1, .of_forall fun _ => by simp⟩

theorem plus (hf : Regular f) (hg : Regular g) : Regular fun k => f k + g k := by
  obtain ⟨p,q,a⟩ := hf
  obtain ⟨u,v,b⟩ := hg
  refine ⟨p*v + q*u, q*v, ?_⟩
  filter_upwards [a,b] with k ⟨h,ha⟩ ⟨h',hb⟩
  simp [ha, hb, h, h', div_add_div]

theorem times (hf : Regular f) (hg : Regular g) : Regular fun k => f k * g k := by
  obtain ⟨p,q,a⟩ := hf
  obtain ⟨u,v,b⟩ := hg
  refine ⟨p*u, q*v, ?_⟩
  filter_upwards [a,b] with k ⟨h,ha⟩ ⟨h',hb⟩
  simp [ha, hb, h, h', div_mul_div_comm]

theorem minus (hf : Regular f) (hg : Regular g) : Regular fun k => f k - g k := by
  simpa [sub_eq_add_neg] using plus hf (times (const (-1)) hg)

theorem nonzero (h : Regular f) (h0 : f 0 ≠ 0) : ∀ᶠ k in pure 0 ⊔ atTop, f k ≠ 0 := by
  obtain ⟨p,q,a⟩ := h
  rw [eventually_sup, eventually_pure] at a ⊢
  have hp : p ≠ 0 := by rintro rfl; simp [h0] at a
  refine ⟨h0, ?_⟩
  filter_upwards [a.2, tendsto_natCast_atTop_atTop.eventually (p.eventually_atTop_not_isRoot hp)] with k ⟨hq,e⟩ hk
  exact e ▸ div_ne_zero hk hq

theorem sep (hf : Regular f) (hg : Regular g) (h : f 0 ≠ g 0) : ∀ᶠ k in atTop, f k ≠ g k :=
  (eventually_sup.1 (nonzero (minus hf hg) (sub_ne_zero.2 h))).2.mono fun _ => sub_ne_zero.1

theorem inverse (h : Regular g) (h0 : g 0 ≠ 0) : Regular fun k => (g k)⁻¹ := by
  have z := nonzero h h0
  obtain ⟨p,q,a⟩ := h
  refine ⟨q,p, ?_⟩
  filter_upwards [a,z] with k ⟨_,e⟩ m
  rw [e] at m ⊢
  exact ⟨(div_ne_zero_iff.1 m).1, inv_div _ _⟩

def bump (r : Fin n → ℕ) (i : Fin n) (k : ℕ) : Fin n → ℕ := r + Pi.single i k

def Lift (r : Fin n → ℕ) (i : Fin n) (s : Finset (Fin n)) (x : ℚ) (f : ℕ → ℚ) : Prop :=
  Regular f ∧ f 0 = x ∧ ∀ᶠ k in atTop, Evaluates (bump r i k) s (f k)

theorem Lift.input (r : Fin n → ℕ) (i j : Fin n) : Lift r i {j} (r j) fun k => (bump r i k j : ℚ) := by
  refine ⟨⟨C (r j : ℚ) + if j = i then X else 0, 1, .of_forall fun k => ?_⟩, by simp [bump],
    .of_forall fun _ => .input j⟩
  by_cases h : j = i <;> simp [bump, h]

theorem Lift.op {o : ℚ → ℚ → ℚ} (a : Lift r i s x f) (b : Lift r i t y g) (h : Regular fun k => o (f k) (g k))
    (e : ∀ᶠ k in atTop, Evaluates (bump r i k) s (f k) → Evaluates (bump r i k) t (g k) →
      Evaluates (bump r i k) (s ∪ t) (o (f k) (g k))) :
    Lift r i (s ∪ t) (o x y) fun k => o (f k) (g k) :=
  ⟨h, congrArg₂ o a.2.1 b.2.1, (e.and (a.2.2.and b.2.2)).mono fun _ h => h.1 h.2.1 h.2.2⟩

/-- Induction over expressions, treating the four operations at once. -/
theorem ind {P : Finset (Fin n) → ℚ → Prop} (e : Evaluates r s x) (h₀ : ∀ j, P {j} (r j))
    (h₁ : ∀ (o : ℚ → ℚ → ℚ) s t x y, Disjoint s t → Evaluates r s x → Evaluates r t y →
      (∀ i f g, Lift r i s x f → Lift r i t y g → Lift r i (s ∪ t) (o x y) fun k => o (f k) (g k)) →
      (x ≠ 0 → y ≠ 0 → (o · y).Injective ∧ (o x).Injective) → P s x → P t y → P (s ∪ t) (o x y)) :
    P s x := by
  induction e with
  | input j => exact h₀ j
  | add hd a b c d =>
    exact h₁ (· + ·) _ _ _ _ hd a b (fun _ _ _ u v => u.op v (plus u.1 v.1) (.of_forall fun _ => .add hd))
      (fun _ _ => ⟨add_left_injective _, add_right_injective _⟩) c d
  | sub hd a b c d =>
    exact h₁ (· - ·) _ _ _ _ hd a b (fun _ _ _ u v => u.op v (minus u.1 v.1) (.of_forall fun _ => .sub hd))
      (fun _ _ => ⟨sub_left_injective, sub_right_injective⟩) c d
  | mul hd a b c d =>
    exact h₁ (· * ·) _ _ _ _ hd a b (fun _ _ _ u v => u.op v (times u.1 v.1) (.of_forall fun _ => .mul hd))
      (fun p q => ⟨mul_left_injective₀ q, mul_right_injective₀ p⟩) c d
  | div hd hy a b c d =>
    refine h₁ (· / ·) _ _ _ _ hd a b (fun _ _ _ u v => ?_)
      (fun p q => ⟨mul_left_injective₀ (inv_ne_zero q), (mul_right_injective₀ p).comp inv_injective⟩) c d
    have h : _ ≠ (0:ℚ) := v.2.1 ▸ hy
    exact u.op v (times u.1 (inverse v.1 h)) ((sep v.1 (const 0) h).mono fun _ h => .div hd h)

theorem all_lift (i : Fin n) (e : Evaluates r s x) : ∃ f, Lift r i s x f ∧ (i ∉ s → f = fun _ => x) := by
  apply ind e
  · exact fun j => ⟨_, Lift.input r i j, fun h => by ext; simp at h; simp [bump, Ne.symm h]⟩
  · intro o s t x y _ _ _ L _ ⟨f,a,c⟩ ⟨g,b,d⟩
    refine ⟨_, L i f g a b, fun h => ?_⟩
    rw [mem_union, not_or] at h
    simp only [c h.1, d h.2]

/-- By maximality of the row, a value free of input `i` stays matched when input `i` grows. -/
theorem rigid (hr : IsRow r) (a : Lift r i s x f) (e : Evaluates r t x) (hi : i ∉ t) :
    ∀ᶠ k in atTop, f k = x := by
  have h : ∀ z ∈ {z | ∃ u, Evaluates r u z}, ∃ g u, Lift r i u z g ∧ (z = x → g = f) := by
    rintro z ⟨u,hu⟩
    by_cases h : z = x
    · exact ⟨f, s, h ▸ a, fun _ => rfl⟩
    · obtain ⟨g,l,-⟩ := all_lift i hu
      exact ⟨g, u, l, fun e => (h e).elim⟩
  choose! F S hF hx using h
  have W : {z | ∃ u, Evaluates r u z}.Finite := finite_results r
  obtain ⟨g,b,c⟩ := all_lift i e
  rw [c hi] at b
  filter_upwards [W.eventually_all.2 fun z hz => (hF z hz).2.2,
    W.eventually_all.2 fun z hz => W.eventually_all.2 fun w hw => eventually_imp_distrib_left.2 fun h : z ≠ w =>
      sep (hF z hz).1 (hF w hw).1 (by rwa [(hF z hz).2.1, (hF w hw).2.1]),
    W.eventually_all.2 fun w hw => eventually_imp_distrib_left.2 fun h : w ≠ x =>
      sep (hF w hw).1 (const x) (by rwa [(hF w hw).2.1]),
    b.2.2] with k v d c hb
  have h : (F · k) '' {z | ∃ u, Evaluates r u z} = {z | ∃ u, Evaluates (bump r i k) u z} :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 fun z hz => ⟨_, v z hz⟩)
      ((hr.2 _ fun j => Nat.add_pos_left (hr.1 j) _).1.trans_eq
        (Set.InjOn.ncard_image fun z hz w hw => not_imp_not.1 (d z hz w hw)).symm)
      (finite_results _)
  obtain ⟨w,hw,h⟩ := h.ge ⟨t,hb⟩
  exact (congrFun (hx w hw (by_contra fun e => c w hw e h)) k).symm.trans h

def Sensitive (r : Fin n → ℕ) (s : Finset (Fin n)) (x : ℚ) : Prop :=
  s.Nonempty ∧ ∀ i ∈ s, ∃ f, Lift r i s x f ∧ ∀ᶠ k in atTop, f k ≠ x

theorem nz (hr : IsRow r) (a : Sensitive r s x) (b : t.Nonempty) (hd : Disjoint s t) : x ≠ 0 := by
  obtain ⟨i,hi⟩ := a.1
  obtain ⟨j,hj⟩ := b
  have h : j ≠ i := fun e => disjoint_left.1 hd hi (e ▸ hj)
  obtain ⟨f,u,v⟩ := a.2 i hi
  rintro rfl
  have l := Lift.input r i j
  have w := rigid hr (u.op (o := (· + ·)) l (plus u.1 l.1) (.of_forall fun _ =>
      .add (disjoint_singleton_right.2 (disjoint_right.1 hd hj))))
    (t := {j}) (by rw [zero_add]; exact .input j) (by simpa using h.symm)
  obtain ⟨k,c,d⟩ := (w.and v).exists
  exact d (by simpa [bump,h] using c)

theorem sensitive (hr : IsRow r) (e : Evaluates r s x) : Sensitive r s x := by
  apply ind e
  · intro j
    refine ⟨singleton_nonempty j, fun i hi => ?_⟩
    obtain rfl := mem_singleton.1 hi
    refine ⟨_, Lift.input r i i, (eventually_gt_atTop 0).mono fun k hk => ?_⟩
    simp [bump, hk.ne']
  · intro o s t x y hd ex ey L I a b
    obtain ⟨p,q⟩ := I (nz hr a b.1 hd) (nz hr b a.1 hd.symm)
    refine ⟨a.1.mono subset_union_left, fun i hi => ?_⟩
    rcases mem_union.1 hi with h | h
    · obtain ⟨f,u,v⟩ := a.2 i h
      obtain ⟨g,w,c⟩ := all_lift i ey
      rw [c (disjoint_left.1 hd h)] at w
      exact ⟨_, L _ _ _ u w, v.mono fun _ h e => h (p e)⟩
    · obtain ⟨f,u,v⟩ := b.2 i h
      obtain ⟨g,w,c⟩ := all_lift i ex
      rw [c (disjoint_right.1 hd h)] at w
      exact ⟨_, L _ _ _ w u, v.mono fun _ h e => h (q e)⟩

theorem supports (hr : IsRow r) (e : Evaluates r s x) (e' : Evaluates r t x) : s ⊆ t := by
  intro i hi
  by_contra h
  obtain ⟨f,u,v⟩ := (sensitive hr e).2 i hi
  obtain ⟨k,a,b⟩ := ((rigid hr u e' h).and v).exists
  exact b a

end RowVariation

theorem OMA.solution : OMA.R_oeis_a133568_R1_H2_R1_H1_R1.H1 := by
  intro n r hr s t x a b
  exact (RowVariation.supports hr a b).antisymm (RowVariation.supports hr b a)
