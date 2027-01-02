import OMAReductions.R_oeis_a345453_R1_H1_R1_H2_R1_H1_R1

/-!
# Optimist sorting. Reversing one step and separating two rotations

Write D(j,k) for derangements sorting in k steps and T(n,k) for
the all-permutation count. The support transform expresses T in
terms of D. Here a nonzero pivot and a permutation on one fewer
letter encode a derangement. Thus D(n+1,k+1) ≤ n T(n,k).

For depth two choose a support of size j among n positions and a
nonzero cyclic shift u. After reinserting the pivot, the forward
distance of every moving letter remains between u and n+1-j+u.
So every nonzero pivot below j-u or above n+1-u gives a valid
predecessor. These j-2 choices are recoverable. This proves

  D(n+1,2) ≥ ∑ j, choose(n,j) (j-1) (j-2)

with natural subtraction. Together with the pointed construction
in the parent, coefficient cancellation now proves the requested
third-column comparisons at n = 28, 29, 30 unconditionally. The
remaining claims are finite balances over deranged supports.
-/

-- Credit: @PythonProgrammer77
namespace OptimistWeights
open OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open Finset OptimistCodes OptimistEndpoint
open scoped Classical

-- Uses the orbit and support lemmas of @flash631 and @minimumnz and
-- the pivot and recovery lemmas of @jh005479-sudo via the imports.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a345453.R1.H1.R1.H2.R1.lean

/-- Delete an arbitrary fixed position without changing the exact
sorting time. The deleted letter need not be the only fixed one. -/
theorem remove_one {n k : ℕ} (t : Fin (n+1)) (g : Equiv.Perm (Fin (n+1)))
    (hf : g t = t)
    (h : IsLeast {r : ℕ | (step^[r]) (fun x => g x) = id} k) :
    ∃ p : Equiv.Perm (Fin n),
      IsLeast {r : ℕ | (step^[r]) (fun x => p x) = id} k ∧
      ∀ i, g (t.succAbove i) = t.succAbove (p i) := by
  let e := t.succAboveOrderEmb
  have rng (x) : x ∈ Set.range e ↔ x ≠ t := by
    change x ∈ Set.range t.succAbove ↔ _
    rw [Fin.range_succAbove]
    rfl
  have ex (i) : ∃ r, e r = g (e i) := by
    apply (rng _).mpr
    intro hx
    exact (rng _).mp ⟨i,rfl⟩ (g.injective (hx.trans hf.symm))
  choose a ha using ex
  have hi : Function.Injective a := by
    intro i j hh
    apply e.injective
    apply g.injective
    rw [← ha, ← ha, hh]
  let p := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hi)
  have eq (i) : e (p i) = g (e i) := ha i
  obtain ⟨u, hu, ho⟩ := embed_orbit p e
  have he : u = g := by
    apply Equiv.ext
    intro x
    by_cases hx : x = t
    · subst x
      exact (ho 0 t (fun ht => (rng t).mp ht rfl)).trans hf.symm
    obtain ⟨i,rfl⟩ := (rng x).mpr hx
    exact (hu 0 i).trans (eq i)
  subst u
  refine ⟨p, ⟨?_, ?_⟩, fun i => (eq i).symm⟩
  · have hk : (step^[k]) (fun x => g x) = id := h.1
    change (step^[k]) (fun x => p x) = id
    funext i
    apply e.injective
    rw [← hu, hk]
    rfl
  · intro r hr
    change (step^[r]) (fun x => p x) = id at hr
    apply h.2
    change (step^[r]) (fun x => g x) = id
    funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      rw [hu,hr]
      rfl
    exact ho r x hx

/-- The first moving letter supplies one nonzero pivot and one
smaller permutation. These two data reconstruct the whole word. -/
theorem pivot_bound (n k : ℕ) :
    (univ.filter fun p : Equiv.Perm (Fin (n+1)) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} (k+1) ∧
      ∀ i, p i ≠ i).card ≤ n * count n k := by
  let A := univ.filter fun p : Equiv.Perm (Fin (n+1)) =>
    IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i
  let B := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} k
  have full (p : Equiv.Perm (Fin (n+1))) (hp : p ∈ A) :
      (List.finRange (n+1)).filter (fun i => p i != i) = List.finRange (n+1) := by
    apply List.filter_eq_self.mpr
    intro i _
    simpa using (mem_filter.mp hp).2.2 i
  have head : (List.finRange (n+1)).head? = some 0 := by
    rw [List.finRange_succ]
    rfl
  have get (p : Equiv.Perm (Fin (n+1))) (hp : p ∈ A) :
      ∃ v ∈ B, step (fun x => p x) (p 0) = p 0 ∧
        ∀ i, step (fun x => p x) ((p 0).succAbove i) = (p 0).succAbove (v i) := by
    have ht := (mem_filter.mp hp).2.1
    have hh := (new_pivot_fixed p.injective 0 (congrArg List.head? (full p hp) |>.trans head)).2
    let g := Equiv.ofBijective (step (fun x => p x))
      (Finite.surjective_iff_bijective.mp (step_surjective p.surjective))
    have htime : IsLeast {r : ℕ | (step^[r]) (fun x => g x) = id} k := by
      have eq (r : ℕ) :
          (step^[r]) (fun x => g x) = (step^[r+1]) (fun x => p x) :=
        (Function.iterate_succ_apply _ _ _).symm
      constructor
      · change (step^[k]) (fun x => g x) = id
        rw [eq]
        exact ht.1
      · intro i hi
        apply Nat.le_of_succ_le_succ
        apply ht.2
        change (step^[i+1]) (fun x => p x) = id
        rw [← eq]
        exact hi
    obtain ⟨v,hv,he⟩ := remove_one (p 0) g hh htime
    exact ⟨v, mem_filter.mpr ⟨mem_univ _,hv⟩, hh, he⟩
  let f (p : Equiv.Perm (Fin (n+1))) := if h : p ∈ A then (get p h).choose else 1
  let V : Finset (Fin (n+1)) := univ.erase 0
  have size : (V ×ˢ B).card = n * count n k := by
    rw [card_product, show V.card = n by simp [V]]
    rfl
  rw [← size]
  apply card_le_card_of_injOn (fun p => (p 0, f p))
  · intro p hp
    apply mem_product.mpr
    refine ⟨mem_erase.mpr ⟨(mem_filter.mp hp).2.2 0, mem_univ _⟩, ?_⟩
    simp only [f, dif_pos (show p ∈ A from hp)]
    exact (get p hp).choose_spec.1
  · intro p hp q hq h
    obtain ⟨e,w⟩ := Prod.mk.inj h
    simp only [f, dif_pos (show p ∈ A from hp), dif_pos (show q ∈ A from hq)] at w
    apply Equiv.ext
    apply congrFun
    refine recover_step ((full p hp).trans (full q hq).symm) ?_ ?_
    · intro i hi
      have h0 := ((congrArg List.head? (full p hp)).trans head).symm.trans hi
      cases Option.some.inj h0
      exact e
    · funext i
      obtain ⟨hp0, hp1⟩ := (get p hp).choose_spec.2
      obtain ⟨hq0, hq1⟩ := (get q hq).choose_spec.2
      by_cases hi : i = p 0
      · subst i
        exact hp0.trans ((congrArg (step (fun x => q x)) e).trans (hq0.trans e.symm)).symm
      have hmem : i ∈ Set.range (p 0).succAbove := by rw [Fin.range_succAbove]; exact hi
      obtain ⟨j,rfl⟩ := hmem
      rw [hp1, w, e, hq1]

theorem zero_time (m : ℕ) : count m 0 = 1 := by
  unfold count
  have e : (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} 0) = {Equiv.refl _} := by
    ext p
    rw [mem_singleton, mem_filter]
    constructor
    · intro h
      have hp : (fun x => p x) = id := h.2.1
      exact Equiv.ext (congrFun hp)
    · rintro rfl
      exact ⟨mem_univ _,rfl,fun _ _ => Nat.zero_le _⟩
  rw [e,card_singleton]

theorem empty_positive (k : ℕ) :
    (univ.filter fun p : Equiv.Perm (Fin 0) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} (k+1) ∧
      ∀ i, p i ≠ i).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  have h0 : k+1 ≤ 0 := (mem_filter.mp h).2.1.2
    (show (step^[0]) (fun i => p i) = id by funext x; exact Fin.elim0 x)
  omega

/-- All one-step derangements are obtained by nonzero rotations. -/
theorem rotations (m : ℕ) :
    (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} 1 ∧
      ∀ i, p i ≠ i).card = m-1 := by
  cases m with
  | zero => exact empty_positive 0
  | succ n =>
    apply le_antisymm
    · simpa only [zero_time, mul_one, Nat.add_sub_cancel] using pivot_bound n 0
    · have size : n+1-1 = ((univ : Finset (Fin (n+1))).erase 0).card := by simp
      rw [size]
      apply card_le_card_of_injOn (fun a => Equiv.addRight a)
      · intro a ha
        have hn := (mem_erase.mp ha).1
        have hmove : ∀ i, i + a ≠ i := fun _ e => hn (add_eq_left.mp e)
        apply mem_filter.mpr
        refine ⟨mem_univ _,⟨?_,?_⟩,hmove⟩
        · exact sorting_shift (Equiv.refl _) a rfl hmove
        · intro t ht
          by_contra! h
          have e : t = 0 := by omega
          subst t
          exact hmove 0 (congrFun (show (fun i => i+a) = id from ht) 0)
      · intro a ha b hb e
        have h : (0 : Fin (n+1)) + a = 0 + b :=
          congrArg (fun p : Equiv.Perm (Fin (n+1)) => p 0) e
        exact add_left_cancel h

theorem pad {n N : ℕ} (hn : n < N) (f : ℕ → ℕ) :
    (∑ i ∈ range (n+1), n.choose i * f i) =
      ∑ i ∈ range N, n.choose i * f i := by
  refine sum_subset (range_mono hn) ?_
  intro i _ hi
  rw [mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul]

/-- The transition matrices are indexed by support sizes. The lower
bound inserts two slots as in the pointed construction, the upper
bound deletes the first pivot. -/
theorem transition :
    let D (k j : ℕ) := (univ.filter fun p : Equiv.Perm (Fin j) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i).card
    let L (j i : ℕ) := if 3 ≤ j ∧ 1 ≤ i then (j-3).choose (i-1)*(j-1-i) else 0
    let U (j i : ℕ) := (j-1)*(j-1).choose i
    ∀ N j k : ℕ, j < N →
      (∑ i ∈ range N, L j i * D k i) ≤ D (k+1) j ∧
        D (k+1) j ≤ ∑ i ∈ range N, U j i * D k i := by
  intro D L U N j k hj
  constructor
  · by_cases h : 3 ≤ j
    · obtain ⟨m,rfl⟩ : ∃ m, j = m+3 := ⟨j-3,by omega⟩
      obtain ⟨b,rfl⟩ : ∃ b, N = b+1 := ⟨N-1,by omega⟩
      have lo : (∑ i ∈ range (m+1), m.choose i * D k (i+1) * (m-i+1)) ≤
          D (k+1) (m+3) := pointed_layer m k
      refine le_trans (le_of_eq ?_) lo
      rw [sum_range_succ',show L (m+3) 0 = 0 by simp [L],zero_mul,add_zero]
      have hp := pad (show m < b by omega) (fun i => D k (i+1)*(m-i+1))
      refine Eq.trans ?_ (hp.symm.trans ?_)
      · apply sum_congr rfl
        intro i _
        simp only [L, if_pos (show 3 ≤ m+3 ∧ 1 ≤ i+1 by omega),Nat.add_sub_cancel]
        by_cases hi : i ≤ m
        · rw [show m+3-1-(i+1)=m-i+1 by omega]
          ring
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp hi)]
          simp
      · simp only [mul_assoc]
    · have hz : ∀ i, L j i = 0 := fun i => by simp [L,h]
      simp [hz]
  · cases j with
    | zero =>
      have h : D (k+1) 0 = 0 := empty_positive k
      rw [h]
      exact Nat.zero_le _
    | succ m =>
      have hu : D (k+1) (m+1) ≤ m * count m k := pivot_bound m k
      have ht : count m k = ∑ i ∈ range (m+1), m.choose i * D k i := OptimistMarks.supports m k
      rw [ht,pad (show m < N by omega),Finset.mul_sum] at hu
      simpa only [U, Nat.add_sub_cancel, mul_assoc] using hu

/-- Cancel a common coefficient before bounding a term. -/
lemma cancel_term (a b x l u : ℕ) (hl : l ≤ x) (hu : x ≤ u) :
    a*x+(b-a)*l ≤ b*x+(a-b)*u := by
  calc
    _ ≤ a*x+(b-a)*x := Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
    _ = b*x+(a-b)*x := by rw [← add_mul, ← add_mul]; congr 1; omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _

lemma compare_weight (N : ℕ) (a b x l u : ℕ → ℕ)
    (bounds : ∀ j < N, l j ≤ x j ∧ x j ≤ u j)
    (h : (∑ j ∈ range N, (a j-b j)*u j) ≤ ∑ j ∈ range N, (b j-a j)*l j) :
    (∑ j ∈ range N, a j*x j) ≤ ∑ j ∈ range N, b j*x j := by
  have he := sum_le_sum (s := range N) (f := fun j => a j*x j+(b j-a j)*l j)
    (g := fun j => b j*x j+(a j-b j)*u j) fun j hj =>
      cancel_term _ _ _ _ _ (bounds j (mem_range.mp hj)).1 (bounds j (mem_range.mp hj)).2
  rw [sum_add_distrib,sum_add_distrib] at he
  omega

lemma transpose_weight (N : ℕ) (a x : ℕ → ℕ) (T : ℕ → ℕ → ℕ) :
    (∑ j ∈ range N, a j*(∑ i ∈ range N, T j i*x i)) =
      ∑ i ∈ range N, (∑ j ∈ range N, a j*T j i)*x i := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sum_comm

/-- A cyclic rotation of length j moves each letter through at least
its old distance in either direction when embedded in a longer list. -/
lemma spacing {j n : ℕ} (e : Fin j ↪o Fin n) (a b : Fin j) (hab : a ≤ b) :
    a.val + (e b).val ≥ b.val + (e a).val := by
  have gen : ∀ m : ℕ, a.val ≤ m → ∀ hm : m < j,
      m + (e a).val ≤ a.val + (e ⟨m,hm⟩).val := by
    intro m h
    induction m, h using Nat.le_induction with
    | base =>
      intro h
      exact le_rfl
    | succ m h ih =>
      intro hm
      have hlt : (e ⟨m,by omega⟩).val < (e ⟨m+1,hm⟩).val :=
        e.strictMono (show (⟨m,by omega⟩ : Fin j) < ⟨m+1,hm⟩ from Nat.lt_succ_self m)
      have := ih (by omega)
      omega
  exact gen b.val hab b.isLt

lemma separated {j n : ℕ} [NeZero j] (e : Fin j ↪o Fin (n+1))
    (a : Fin (n+1)) (u : Fin j) (hu : 0 < u.val)
    (h : a.val < j-u.val ∨ n+1-u.val < a.val) (i : Fin j) :
    e (i+u) + a ≠ e i := by
  intro he
  have eq := congrArg Fin.val he
  rw [Fin.val_add] at eq
  have hs : (e (i+u)).val + a.val = (e i).val ∨
      (e (i+u)).val + a.val = (e i).val + (n+1) := by
    by_cases hlt : (e (i+u)).val + a.val < n+1
    · left
      rwa [Nat.mod_eq_of_lt hlt] at eq
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
      right; omega
  have hd := Fin.val_add i u
  by_cases hlt : i.val + u.val < j
  · rw [Nat.mod_eq_of_lt hlt] at hd
    have h1 := spacing e i (i+u) (Fin.le_def.mpr (by omega))
    have h2 := spacing e (0 : Fin j) i (Fin.zero_le _)
    have h3 := spacing e (i+u) (Fin.last (j-1) |>.cast (Nat.sub_add_cancel (NeZero.pos j)))
      (Fin.le_def.mpr (by simp; omega))
    simp only [Fin.val_zero,Fin.val_cast,Fin.val_last] at h2 h3
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hd
    have h1 := spacing e (i+u) i (Fin.le_def.mpr (by omega))
    have h2 := spacing e (0 : Fin j) (i+u) (Fin.zero_le _)
    have h3 := spacing e i (Fin.last (j-1) |>.cast (Nat.sub_add_cancel (NeZero.pos j)))
      (Fin.le_def.mpr (by simp; omega))
    simp only [Fin.val_zero,Fin.val_cast,Fin.val_last] at h2 h3
    omega

/-- Build a two-step derangement, retaining the pivot, the support
with that pivot deleted, and the rotation on that support. -/
theorem realize_two {n : ℕ} (s : Finset (Fin n)) (u : ℕ)
    (hu : 0 < u) (hu' : u < s.card) (a : Fin (n+1)) (ha : 0 < a.val)
    (sep : a.val < s.card-u ∨ n+1-u < a.val) :
    ∃ p : Equiv.Perm (Fin (n+1)),
      (IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i) ∧
      p 0 = a ∧
      (∀ i : Fin n, step (fun x => p x) (a.succAbove i) ≠ a.succAbove i ↔ i ∈ s) ∧
      ∃ i j : Fin s.card, i.val = 0 ∧ j.val = u ∧
        step (fun x => p x) (a.succAbove (s.orderEmbOfFin rfl i)) =
          a.succAbove (s.orderEmbOfFin rfl j) := by
  let _ : NeZero s.card := ⟨by omega⟩
  let b : Fin s.card := ⟨u,hu'⟩
  let f := s.orderEmbOfFin (show s.card = s.card from rfl)
  let e := f.trans a.succAboveOrderEmb
  have hn : b ≠ 0 := fun h => (show u ≠ 0 by omega) (congrArg Fin.val h)
  have hmove : ∀ i, i+b ≠ i := fun _ h => hn (add_eq_left.mp h)
  obtain ⟨q,hq,ho⟩ := embed_orbit (Equiv.addRight b) e
  have hq0 (i) : q (e i) = e (i+b) := hq 0 i
  have hr (i : Fin n) : a.succAbove i ∈ Set.range e ↔ i ∈ s := by
    have hg : Set.range f = (s : Set (Fin n)) := range_orderEmbOfFin _ _
    rw [← Finset.mem_coe, ← hg]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j, Fin.succAbove_right_injective (p:=a) hj⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j,rfl⟩
  have hqa : q a = a := ho 0 _ (by
    rintro ⟨i,hi⟩
    exact Fin.succAbove_ne a (f i) hi)
  have hdis (i) : q (i+a) ≠ i := by
    intro hc
    by_cases h : i+a ∈ Set.range e
    · obtain ⟨j,hj⟩ := h
      have hv : e (j+b) = i := (hq0 j).symm.trans ((congrArg q hj).trans hc)
      exact separated e a b hu sep j ((congrArg (· + a) hv).trans hj.symm)
    have hi : q (i+a) = i+a := ho 0 _ h
    have ea := add_eq_left.mp (hi.symm.trans hc)
    exact (show a ≠ 0 by intro h; subst a; simp at ha) ea
  have hs : step (fun i => q i) = id := by
    have hdone : step (fun i => i+b) = id := sorting_shift (Equiv.refl _) b rfl hmove
    funext x
    by_cases h : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      have he : step (fun z => q z) (e i) = e (step (fun z => z+b) i) := hq 1 i
      rw [he,hdone]; rfl
    exact ho 1 _ h
  let p := (Equiv.addRight a).trans q
  have step1 : step (fun i => p i) = (fun i => q i) := sorting_shift q a hqa hdis
  refine ⟨p,⟨⟨?_,?_⟩,hdis⟩,?_,?_,?_⟩
  · change step (step (fun i => p i)) = id
    rw [step1, hs]
  · intro t ht
    by_contra! h
    interval_cases t
    · exact hdis 0 (congrFun (show (fun i => p i) = id from ht) 0)
    · have he : (fun i => q i) = id := step1.symm.trans ht
      exact hmove 0 (e.injective ((hq0 0).symm.trans (congrFun he (e 0))))
  · change q (0+a) = a
    rwa [zero_add]
  · intro i
    rw [step1,← hr]
    constructor
    · intro h; by_contra hx; exact h (ho 0 _ hx)
    · rintro ⟨j,hj⟩
      rw [← hj]
      change q (e j) ≠ e j
      rw [hq0]
      exact fun h => hmove j (e.injective h)
  · refine ⟨0,b,rfl,rfl,?_⟩
    rw [step1]
    change q (e 0) = e b
    rw [hq0,zero_add]

/-- Each support of size j contributes j-1 choices for the inner
rotation and at least j-2 choices for the outer pivot. -/
theorem second_lower (n : ℕ) :
    (∑ j ∈ range (n+1), n.choose j * ((j-1)*(j-2))) ≤
    (univ.filter fun p : Equiv.Perm (Fin (n+1)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i).card := by
  let S := (univ : Finset (Fin n)).powerset
  let T (s : Finset (Fin n)) (u : ℕ) := Ioo 0 (s.card-u) ∪ Ioo (n+1-u) (n+1)
  let dom := S.sigma (fun s => (Ioo 0 s.card).sigma (T s))
  let ran := univ.filter fun p : Equiv.Perm (Fin (n+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i
  have sz : dom.card = ∑ j ∈ range (n+1), n.choose j * ((j-1)*(j-2)) := by
    have h := sum_powerset_apply_card (x := (univ : Finset (Fin n))) (fun j => (j-1)*(j-2))
    simp only [card_univ,Fintype.card_fin,smul_eq_mul] at h
    rw [← h]
    unfold dom
    rw [card_sigma]
    apply sum_congr rfl
    intro s _
    have hsn : s.card ≤ n := by simpa using s.card_le_univ
    rw [card_sigma]
    refine Eq.trans (b := ∑ _u ∈ Ioo 0 s.card, (s.card-2)) (sum_congr rfl ?_) ?_
    · intro u hu
      have hu' := mem_Ioo.mp hu
      have dis : Disjoint (Ioo 0 (s.card-u)) (Ioo (n+1-u) (n+1)) := by
        rw [disjoint_left]
        intro x hx hy
        simp only [mem_Ioo] at hx hy
        omega
      unfold T
      rw [card_union_of_disjoint dis,Nat.card_Ioo,Nat.card_Ioo]
      omega
    · simp [Nat.card_Ioo]
  have code (x : ↥dom) :
      ∃ p : ↥ran, (p.val 0).val = x.val.2.2 ∧
      (∀ i, step (fun z => p.val z) ((p.val 0).succAbove i) ≠ (p.val 0).succAbove i ↔
        i ∈ x.val.1) ∧
      ∃ i j : Fin x.val.1.card, i.val = 0 ∧ j.val = x.val.2.1 ∧
        step (fun z => p.val z) ((p.val 0).succAbove (x.val.1.orderEmbOfFin rfl i)) =
          (p.val 0).succAbove (x.val.1.orderEmbOfFin rfl j) := by
    rcases x with ⟨⟨s,u,a⟩,hx⟩
    have hsn : s.card ≤ n := by simpa using s.card_le_univ
    obtain ⟨_,ht⟩ := mem_sigma.mp hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp ht
    have hu := mem_Ioo.mp h1
    change a ∈ Ioo 0 (s.card-u) ∪ Ioo (n+1-u) (n+1) at h2
    simp only [mem_union,mem_Ioo] at h2
    obtain ⟨p,hp,h0,hq,hr⟩ := realize_two s u hu.1 hu.2 ⟨a,by omega⟩
      (show 0 < a by omega) (show a < s.card-u ∨ n+1-u < a by omega)
    refine ⟨⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩,?_⟩
    simp only [h0]
    exact ⟨trivial,hq,hr⟩
  choose f hf using code
  rw [← sz]
  apply card_le_card_of_injective (f := f)
  intro x y h
  have hx := hf x
  have hy := hf y
  rw [← h] at hy
  have hs : x.val.1 = y.val.1 := Finset.ext fun i => (hx.2.1 i).symm.trans (hy.2.1 i)
  have ha : x.val.2.2 = y.val.2.2 := hx.1.symm.trans hy.1
  have hu : x.val.2.1 = y.val.2.1 := by
    have hy' := hy.2.2
    rw [← hs] at hy'
    obtain ⟨i,j,hi,hj,he⟩ := hx.2.2
    obtain ⟨r,t,hr,ht,he'⟩ := hy'
    have eq : i = r := Fin.ext (hi.trans hr.symm)
    rw [← eq] at he'
    have jt := (x.val.1.orderEmbOfFin rfl).injective
      (Fin.succAbove_right_injective (he.symm.trans he'))
    exact hj.symm.trans ((congrArg Fin.val jt).trans ht)
  apply Subtype.ext
  exact Sigma.ext hs (heq_of_eq (Sigma.ext hu (heq_of_eq ha)))

set_option maxHeartbeats 2000000 in
theorem rotation_test (n : ℕ) (h : n = 28 ∨ n = 29 ∨ n = 30) :
    let L (j i : ℕ) := if 3 ≤ j ∧ 1 ≤ i then (j-3).choose (i-1)*(j-1-i) else 0
    let U (j i : ℕ) := (j-1)*(j-1).choose i
    let A (j : ℕ) := 5 * Nat.choose n j
    let B (j : ℕ) := 3 * Nat.descFactorial (n-2) 4 * Nat.choose (n-6) j
    let a (i : ℕ) := ∑ j ∈ range 31, (A j-B j)*U j i
    let b (i : ℕ) := ∑ j ∈ range 31, (B j-A j)*L j i
    let lo (i : ℕ) := ∑ j ∈ range 31, (i-1).choose j * ((j-1)*(j-2))
    let hi (i : ℕ) := ∑ j ∈ range 31, U i j * (j-1)
    (∑ i ∈ range 31, (a i-b i)*hi i) ≤ ∑ i ∈ range 31, (b i-a i)*lo i := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/- An unconditional endpoint of the third column. Applying upper
and lower estimates directly would lose the common middle layers. -/
set_option maxHeartbeats 1600000 in
theorem third_end (n : ℕ) (h : n = 28 ∨ n = 29 ∨ n = 30) :
    5 * count n 3 ≤ 3 * ((n-2).descFactorial 4 * count (n-6) 3) := by
  let D (k j : ℕ) := (univ.filter fun p : Equiv.Perm (Fin j) =>
    IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i).card
  let L (j i : ℕ) := if 3 ≤ j ∧ 1 ≤ i then (j-3).choose (i-1)*(j-1-i) else 0
  let U (j i : ℕ) := (j-1)*(j-1).choose i
  let A (j : ℕ) := 5 * Nat.choose n j
  let B (j : ℕ) := 3 * Nat.descFactorial (n-2) 4 * Nat.choose (n-6) j
  let a (i : ℕ) := ∑ j ∈ range 31, (A j-B j)*U j i
  let b (i : ℕ) := ∑ j ∈ range 31, (B j-A j)*L j i
  let lo (i : ℕ) := ∑ j ∈ range 31, (i-1).choose j * ((j-1)*(j-2))
  let hi (i : ℕ) := ∑ j ∈ range 31, U i j * (j-1)
  have hh : ∀ i < 31, lo i ≤ D 2 i ∧ D 2 i ≤ hi i := by
    intro i h
    have one : ∀ j, D 1 j = j-1 := rotations
    have t : (∑ j ∈ range 31, L i j * D 1 j) ≤ D 2 i ∧ D 2 i ≤
        ∑ j ∈ range 31, U i j * D 1 j := transition 31 i 1 h
    simp only [one] at t
    refine ⟨?_,t.2⟩
    cases i with
    | zero =>
      unfold lo
      rw [← pad (show 0 - 1 < 31 by decide)]
      exact Nat.zero_le _
    | succ m =>
      unfold lo
      rw [← pad (show m+1-1 < 31 by omega),Nat.add_sub_cancel]
      exact second_lower m
  have h2 := compare_weight 31 a b (D 2) lo hi hh (rotation_test n h)
  have h3 : (∑ i ∈ range 31, A i*D 3 i) ≤ ∑ i ∈ range 31, B i*D 3 i := by
    apply compare_weight _ _ _ _ (fun j => ∑ i ∈ range 31, L j i * D 2 i)
      (fun j => ∑ i ∈ range 31, U j i * D 2 i)
    · exact fun j hj => transition 31 j 2 hj
    · rw [transpose_weight,transpose_weight]
      exact h2
  have x : count n 3 = ∑ i ∈ range (n+1), n.choose i * D 3 i := OptimistMarks.supports n 3
  have y : count (n-6) 3 = ∑ i ∈ range (n-6+1), (n-6).choose i * D 3 i :=
    OptimistMarks.supports (n-6) 3
  rw [x,y,pad (show n < 31 by omega) (D 3),pad (show n-6 < 31 by omega) (D 3)]
  simpa only [A,B,mul_assoc,Finset.mul_sum] using h3

end OptimistWeights

namespace OMA.R_oeis_a345453_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a345453 OptimistWeights Finset
open scoped Classical

/-- The remaining eight balances in column three. -/
def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → n ≤ 26 →
    let D (j : ℕ) := (univ.filter fun p : Equiv.Perm (Fin j) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} 3 ∧ ∀ i, p i ≠ i).card
    let A (j : ℕ) := 5 * Nat.choose n j
    let B (j : ℕ) := 3 * (n-2).descFactorial 4 * Nat.choose (n-6) j
    (∑ j ∈ range (n+1), (A j-B j)*D j) ≤ ∑ j ∈ range (n+1), (B j-A j)*D j

/-- The fifteen balances in column four. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n ≤ 38 →
    let D (j : ℕ) := (univ.filter fun p : Equiv.Perm (Fin j) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} 4 ∧ ∀ i, p i ≠ i).card
    let A (j : ℕ) := 5 * Nat.choose n j
    let B (j : ℕ) := 3 * (n-2).descFactorial 4 * Nat.choose (n-6) j
    (∑ j ∈ range (n+1), (A j-B j)*D j) ≤ ∑ j ∈ range (n+1), (B j-A j)*D j

lemma balance (n k : ℕ) :
    let D (j : ℕ) := (univ.filter fun p : Equiv.Perm (Fin j) =>
      IsLeast {r : ℕ | (step^[r]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i).card
    let A (j : ℕ) := 5 * Nat.choose n j
    let B (j : ℕ) := 3 * (n-2).descFactorial 4 * Nat.choose (n-6) j
    (∑ j ∈ range (n+1), (A j-B j)*D j) ≤ (∑ j ∈ range (n+1), (B j-A j)*D j) →
    5 * count n k ≤ 3 * ((n-2).descFactorial 4 * count (n-6) k) := by
  intro D A B h
  have h' := compare_weight (n+1) A B D D D (fun _ _ => ⟨le_rfl,le_rfl⟩) h
  have l : count n k = ∑ j ∈ range (n+1), n.choose j * D j := OptimistMarks.supports n k
  have r : count (n-6) k = ∑ j ∈ range (n-6+1), (n-6).choose j * D j :=
    OptimistMarks.supports (n-6) k
  rw [l,r,pad (show n-6 < n+1 by omega) D]
  simpa only [A,B,mul_assoc,Finset.mul_sum] using h'

set_option maxHeartbeats 2000000 in
lemma windows : ∀ n : Fin 99, ∀ k : Fin 5, 3 ≤ k.val → 5*(k.val+1) ≤ n.val+1 →
    k.val*(k.val+2) ≤ n.val+1 →
    ((n.val-k.val)/(k.val+1))^2 * ((n.val-k.val)/(k.val+1)-1) *
      2^((n.val-k.val)/(k.val+1)) < 16 * (n.val*(n.val-1)) →
    (k.val=3 ∧ ((19 ≤ n.val ∧ n.val ≤ 26) ∨ n.val=28 ∨ n.val=29 ∨ n.val=30)) ∨
    (k.val=4 ∧ 24 ≤ n.val ∧ n.val ≤ 38) := by
  decide +kernel

theorem third_to_fourth (n : ℕ) (h : n = 28 ∨ n = 29 ∨ n = 30) :
    count n 3 ≤ count n 4 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5 by decide)
  exact (third_end n h).trans (OptimistEndpoint.six_shift n 3 (by omega) (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a345453_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ n k hk kt hn hw hd q hq
  have hwnd := windows ⟨n,by omega⟩ ⟨k,by omega⟩ hk hw hd hq
  simp only at hwnd
  rcases hwnd with ⟨rfl, h | h⟩ | ⟨rfl, h, h'⟩
  · exact balance n 3 (h₁ n h.1 h.2)
  · exact third_end n h
  · exact balance n 4 (h₂ n h h')

end OMA.R_oeis_a345453_R1_H1_R1_H2_R1_H1_R1_H1_R1
