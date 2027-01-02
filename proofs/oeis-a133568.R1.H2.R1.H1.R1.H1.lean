import OMAReductions.R_oeis_a133568_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a133568 OMA.R_oeis_a133568_R1_H2_R1 Finset Filter Polynomial

namespace RowVariation
variable {n : ℕ} {r : Fin n → ℕ} {i : Fin n} {s t : Finset (Fin n)} {x y : ℚ}

def Regular (f : ℕ → ℚ) : Prop :=
  ∃ p q : ℚ[X], q.eval 0 ≠ 0 ∧ f 0 * q.eval 0 = p.eval 0 ∧
    ∀ᶠ k : ℕ in atTop, f k * q.eval (k : ℚ) = p.eval (k : ℚ)

variable {f g : ℕ → ℚ}

theorem avoid {p : ℚ[X]} (hp : p.eval 0 ≠ 0) :
    ∀ᶠ k : ℕ in atTop, p.eval (k : ℚ) ≠ 0 := by
  have h : p ≠ 0 := by intro he; simp [he] at hp
  have ht : Tendsto (fun k : ℕ => (k : ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := p.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [ht.eventually (eventually_gt_atTop M)] with k hk he
  exact hk.not_ge (hM (Multiset.mem_toFinset.mpr ((mem_roots h).mpr he)))

theorem sep (hf : Regular f) (hg : Regular g) (hne : f 0 ≠ g 0) :
    ∀ᶠ k in atTop, f k ≠ g k := by
  obtain ⟨p,q,hq,a,b⟩ := hf
  obtain ⟨u,v,hv,c,d⟩ := hg
  have h : (p*v-u*q).eval 0 ≠ 0 := by
    rw [eval_sub, eval_mul, eval_mul, ← a, ← c]
    convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hq) hv using 1
    ring
  filter_upwards [avoid h,b,d] with k hh ha hb he
  apply hh
  rw [eval_sub, eval_mul, eval_mul, ← ha, ← hb, he]
  ring

theorem const (x : ℚ) : Regular (fun _ => x) :=
  ⟨C x, 1, by simp, by simp, Eventually.of_forall fun k => by simp⟩

theorem plus (hf : Regular f) (hg : Regular g) :
    Regular (fun k => f k + g k) := by
  obtain ⟨p,q,hq,a,b⟩ := hf
  obtain ⟨u,v,hv,c,d⟩ := hg
  refine ⟨p*v + u*q,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv, ?_, ?_⟩
  · simp only [eval_add, eval_mul, ← a, ← c]
    ring
  · filter_upwards [b,d] with k ha hc
    simp only [eval_add, eval_mul, ← ha, ← hc]
    ring

theorem minus (hf : Regular f) (hg : Regular g) :
    Regular (fun k => f k - g k) := by
  obtain ⟨p,q,hq,a,b⟩ := hf
  obtain ⟨u,v,hv,c,d⟩ := hg
  refine ⟨p*v - u*q,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv, ?_, ?_⟩
  · simp only [eval_sub, eval_mul, ← a, ← c]
    ring
  · filter_upwards [b,d] with k ha hc
    simp only [eval_sub, eval_mul, ← ha, ← hc]
    ring

theorem times (hf : Regular f) (hg : Regular g) :
    Regular (fun k => f k * g k) := by
  obtain ⟨p,q,hq,a,b⟩ := hf
  obtain ⟨u,v,hv,c,d⟩ := hg
  refine ⟨p*u,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv, ?_, ?_⟩
  · simp only [eval_mul, ← a, ← c]
    ring
  · filter_upwards [b,d] with k ha hc
    simp only [eval_mul, ← ha, ← hc]
    ring

theorem quotient (hf : Regular f) (hg : Regular g) (hne : g 0 ≠ 0) :
    Regular (fun k => f k / g k) := by
  obtain ⟨p,q,hq,a,b⟩ := hf
  have hg' := hg
  obtain ⟨u,v,hv,c,d⟩ := hg
  refine ⟨p*v,q*u,by rw [eval_mul, ← c]; exact mul_ne_zero hq (mul_ne_zero hne hv), ?_, ?_⟩
  · simp only [eval_mul, ← a, ← c]
    field_simp
  · filter_upwards [b,d, sep hg' (const 0) hne] with k ha hc hn
    change g k ≠ 0 at hn
    simp only [eval_mul, ← ha, ← hc]
    field_simp

def bump (r : Fin n → ℕ) (i : Fin n) (k : ℕ) (j : Fin n) : ℕ :=
  if j = i then r j + k else r j

structure Lift (r : Fin n → ℕ) (i : Fin n) (s : Finset (Fin n)) (x : ℚ) (f : ℕ → ℚ) : Prop where
  reg : Regular f
  initial : f 0 = x
  good : ∀ᶠ k : ℕ in atTop, Evaluates (bump r i k) s (f k)

theorem Lift.input (r : Fin n → ℕ) (i j : Fin n) :
    Lift r i {j} (r j) (fun k => (bump r i k j : ℚ)) := by
  refine ⟨?_, by simp [bump], Eventually.of_forall fun _ => Evaluates.input j⟩
  by_cases h : j = i
  · refine ⟨C (r j : ℚ) + X,1,by simp,by simp [bump], ?_⟩
    exact Eventually.of_forall fun k => by simp [bump, h]
  · simpa [bump,h] using const (r j)

theorem Lift.add (a : Lift r i s x f) (b : Lift r i t y g) (hd : Disjoint s t) :
    Lift r i (s ∪ t) (x + y) (fun k => f k + g k) := by
  refine ⟨plus a.reg b.reg,by rw [a.initial,b.initial],?_⟩
  filter_upwards [a.good,b.good] with k hk hl
  exact Evaluates.add hd hk hl

theorem Lift.sub (a : Lift r i s x f) (b : Lift r i t y g) (hd : Disjoint s t) :
    Lift r i (s ∪ t) (x - y) (fun k => f k - g k) := by
  refine ⟨minus a.reg b.reg,by rw [a.initial,b.initial],?_⟩
  filter_upwards [a.good,b.good] with k hk hl
  exact Evaluates.sub hd hk hl

theorem Lift.mul (a : Lift r i s x f) (b : Lift r i t y g) (hd : Disjoint s t) :
    Lift r i (s ∪ t) (x * y) (fun k => f k * g k) := by
  refine ⟨times a.reg b.reg,by rw [a.initial,b.initial],?_⟩
  filter_upwards [a.good,b.good] with k hk hl
  exact Evaluates.mul hd hk hl

theorem Lift.div (a : Lift r i s x f) (b : Lift r i t y g) (hd : Disjoint s t) (hy : y ≠ 0) :
    Lift r i (s ∪ t) (x / y) (fun k => f k / g k) := by
  have hn : g 0 ≠ 0 := by rw [b.initial]; exact hy
  refine ⟨quotient a.reg b.reg hn,by rw [a.initial,b.initial],?_⟩
  filter_upwards [a.good,b.good,sep b.reg (const 0) hn] with k hk hl hk0
  exact Evaluates.div hd hk0 hk hl

theorem all_lift (i : Fin n) (e : Evaluates r s x) : ∃ f, Lift r i s x f := by
  induction e with
  | input j => exact ⟨_,Lift.input r i j⟩
  | add hd _ _ a b => exact ⟨_,a.choose_spec.add b.choose_spec hd⟩
  | sub hd _ _ a b => exact ⟨_,a.choose_spec.sub b.choose_spec hd⟩
  | mul hd _ _ a b => exact ⟨_,a.choose_spec.mul b.choose_spec hd⟩
  | div hd hy _ _ a b => exact ⟨_,a.choose_spec.div b.choose_spec hd hy⟩

theorem rigid (hr : IsRow r) (a : Lift r i s x f) (b : Lift r i t x g) :
    ∀ᶠ k in atTop, f k = g k := by
  classical
  let W : Set ℚ := {z | ∃ u, Evaluates r u z}
  let _ : Finite W := Set.finite_coe_iff.mpr (finite_results r)
  choose S hS using fun z : W => z.property
  choose F hF using fun z : W => all_lift i (hS z)
  have valid : ∀ᶠ k in atTop, ∀ z : W, Evaluates (bump r i k) (S z) (F z k) :=
    eventually_all.mpr fun z => (hF z).good
  have inject : ∀ᶠ k in atTop, ∀ z w : W, F z k = F w k → z = w := by
    refine eventually_all.mpr fun z => eventually_all.mpr fun w => ?_
    by_cases eq : z = w
    · exact Eventually.of_forall fun _ _ => eq
    have hz : F z 0 ≠ F w 0 := by
      rw [(hF z).initial,(hF w).initial]
      exact fun e => eq (Subtype.ext e)
    filter_upwards [sep (hF z).reg (hF w).reg hz] with k hk he
    exact (hk he).elim
  have transfer {u : Finset (Fin n)} {h : ℕ → ℚ} (l : Lift r i u x h) :
      ∀ᶠ k in atTop, ∀ z : W, h k = F z k → x = z.val := by
    refine eventually_all.mpr fun z => ?_
    by_cases eq : x = z.val
    · exact Eventually.of_forall fun _ _ => eq
    have hz : h 0 ≠ F z 0 := by rw [l.initial,(hF z).initial]; exact eq
    filter_upwards [sep l.reg (hF z).reg hz] with k hk he
    exact (hk he).elim
  filter_upwards [valid,inject,a.good,b.good,transfer a,transfer b] with k hv hi ha hb ta tb
  let U : Set ℚ := {z | ∃ u, Evaluates (bump r i k) u z}
  let _ : Finite U := Set.finite_coe_iff.mpr (finite_results (bump r i k))
  let G : W → U := fun z => ⟨F z k,S z,hv z⟩
  have hinj : Function.Injective G := fun z w e => hi z w (congrArg Subtype.val e)
  have hs : Function.Surjective G := by
    refine ((Nat.bijective_iff_injective_and_card G).2
      ⟨hinj,le_antisymm (Nat.card_le_card_of_injective G hinj) ?_⟩).2
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    refine (hr.2 (bump r i k) ?_).1
    intro j
    have := hr.1 j
    unfold bump
    split <;> omega
  obtain ⟨z,hz⟩ := hs ⟨f k,s,ha⟩
  obtain ⟨w,hw⟩ := hs ⟨g k,t,hb⟩
  have h1 : f k = F z k := congrArg Subtype.val hz.symm
  have h2 : g k = F w k := congrArg Subtype.val hw.symm
  have he : z = w := Subtype.ext ((ta z h1).symm.trans (tb w h2))
  rw [h1,h2,he]

theorem fixed (e : Evaluates r s x) (hi : i ∉ s) : Lift r i s x (fun _ => x) := by
  refine ⟨const x, rfl, Eventually.of_forall fun k => ?_⟩
  induction e with
  | input j =>
    have h : j ≠ i := (show i ≠ j by simpa using hi).symm
    simpa [bump,h] using Evaluates.input (values := bump r i k) j
  | add hd _ _ a b =>
    exact Evaluates.add hd (a (fun h => hi (mem_union_left _ h))) (b (fun h => hi (mem_union_right _ h)))
  | sub hd _ _ a b =>
    exact Evaluates.sub hd (a (fun h => hi (mem_union_left _ h))) (b (fun h => hi (mem_union_right _ h)))
  | mul hd _ _ a b =>
    exact Evaluates.mul hd (a (fun h => hi (mem_union_left _ h))) (b (fun h => hi (mem_union_right _ h)))
  | div hd h _ _ a b =>
    exact Evaluates.div hd h (a (fun h => hi (mem_union_left _ h))) (b (fun h => hi (mem_union_right _ h)))

def Sensitive (r : Fin n → ℕ) (s : Finset (Fin n)) (x : ℚ) : Prop :=
  s.Nonempty ∧ ∀ i ∈ s, ∃ f, Lift r i s x f ∧ ∀ᶠ k in atTop, f k ≠ x

theorem nz (hr : IsRow r) (a : Sensitive r s x) (b : Sensitive r t y)
    (hd : Disjoint s t) : x ≠ 0 := by
  obtain ⟨i,hi⟩ := a.1
  obtain ⟨j,hj⟩ := b.1
  have hn : i ∉ ({j} : Finset (Fin n)) := by
    simpa using (show i ≠ j from fun eq => disjoint_left.mp hd hi (eq.symm ▸ hj))
  have hd' : Disjoint s {j} := disjoint_singleton_right.mpr (disjoint_right.mp hd hj)
  obtain ⟨f,hf,hv⟩ := a.2 i hi
  have c := fixed (Evaluates.input (values := r) j) hn
  rintro rfl
  have z := hf.add c hd'
  rw [zero_add] at z
  obtain ⟨k,hk,hl⟩ := ((rigid hr z c).and hv).exists
  apply hl
  exact add_right_cancel (hk.trans (zero_add _).symm)

theorem sensitive (hr : IsRow r) (e : Evaluates r s x) : Sensitive r s x := by
  induction e with
  | input j =>
    refine ⟨singleton_nonempty j, ?_⟩
    intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨_, Lift.input r i i, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp [bump,hk.ne']
  | @add s t x y hd ex ey a b =>
    refine ⟨a.1.mono subset_union_left, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hs | ht
    · obtain ⟨f,hf,hv⟩ := a.2 i hs
      refine ⟨_,hf.add (fixed ey (disjoint_left.mp hd hs)) hd,?_⟩
      filter_upwards [hv] with k h he
      exact h (add_right_cancel he)
    · obtain ⟨g,hg,hv⟩ := b.2 i ht
      refine ⟨_,(fixed ex (disjoint_right.mp hd ht)).add hg hd,?_⟩
      filter_upwards [hv] with k h he
      exact h (add_left_cancel he)
  | @sub s t x y hd ex ey a b =>
    refine ⟨a.1.mono subset_union_left, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hs | ht
    · obtain ⟨f,hf,hv⟩ := a.2 i hs
      refine ⟨_,hf.sub (fixed ey (disjoint_left.mp hd hs)) hd,?_⟩
      filter_upwards [hv] with k h he
      exact h (sub_left_inj.mp he)
    · obtain ⟨g,hg,hv⟩ := b.2 i ht
      refine ⟨_,(fixed ex (disjoint_right.mp hd ht)).sub hg hd,?_⟩
      filter_upwards [hv] with k h he
      exact h (sub_right_inj.mp he)
  | @mul s t x y hd ex ey a b =>
    refine ⟨a.1.mono subset_union_left, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hs | ht
    · obtain ⟨f,hf,hv⟩ := a.2 i hs
      refine ⟨_,hf.mul (fixed ey (disjoint_left.mp hd hs)) hd,?_⟩
      filter_upwards [hv] with k h he
      exact h (mul_right_cancel₀ (nz hr b a hd.symm) he)
    · obtain ⟨g,hg,hv⟩ := b.2 i ht
      refine ⟨_,(fixed ex (disjoint_right.mp hd ht)).mul hg hd,?_⟩
      filter_upwards [hv] with k h he
      exact h (mul_left_cancel₀ (nz hr a b hd) he)
  | @div s t x y hd hy ex ey a b =>
    refine ⟨a.1.mono subset_union_left, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hs | ht
    · obtain ⟨f,hf,hv⟩ := a.2 i hs
      refine ⟨_,hf.div (fixed ey (disjoint_left.mp hd hs)) hd hy,?_⟩
      filter_upwards [hv] with k h he
      exact h (mul_right_cancel₀ (inv_ne_zero hy) (by simpa only [div_eq_mul_inv] using he))
    · obtain ⟨g,hg,hv⟩ := b.2 i ht
      refine ⟨_,(fixed ex (disjoint_right.mp hd ht)).div hg hd hy,?_⟩
      filter_upwards [hv] with k h he
      apply h
      apply inv_injective
      exact mul_left_cancel₀ (nz hr a b hd) (by simpa only [div_eq_mul_inv] using he)

theorem supports (hr : IsRow r) (e : Evaluates r s x) (e' : Evaluates r t x) : s ⊆ t := by
  intro i hi
  by_contra hn
  obtain ⟨f,hf,hv⟩ := (sensitive hr e).2 i hi
  obtain ⟨k,hk,h⟩ := ((rigid hr hf (fixed e' hn)).and hv).exists
  exact h hk

end RowVariation

theorem OMA.solution : OMA.R_oeis_a133568_R1_H2_R1_H1_R1.H1 := by
  intro n r hr s t x a b
  exact Subset.antisymm (RowVariation.supports hr a b) (RowVariation.supports hr b a)
