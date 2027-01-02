import OMAStatements.S_oeis_a375231_c2
open Finset Equiv OMA.S_oeis_a375231_c2
namespace Count375
variable {n : ℕ} {s t : Finset (Fin n)}

def Fits (s t : Finset (Fin n)) (p : Perm (Fin n)) : Prop :=
  (∀ x ∈ s, p x ∈ t) ∧ (∀ x ∈ t, p x ∈ s) ∧
  (∀ x, x ∉ s → x ∉ t → p x = x)

def glue (f : s ≃ t) (g : t ≃ s) (x : Fin n) : Fin n :=
  if h : x ∈ s then f ⟨x,h⟩ else if k : x ∈ t then g ⟨x,k⟩ else x

lemma undo (d : Disjoint s t) (f : s ≃ t) (g : t ≃ s) :
    Function.LeftInverse (glue g.symm f.symm) (glue f g) := by
  intro x
  have D := disjoint_left.mp d
  by_cases h : x ∈ s
  · have a := (f ⟨x,h⟩).property
    simp [glue, h, a, show (f ⟨x,h⟩).val ∉ s from fun b => D b a]
  by_cases k : x ∈ t
  · simp [glue, h, k]
  simp [glue, h, k]

def build (d : Disjoint s t) (z : (s ≃ t) × (t ≃ s)) :
    {p : Perm (Fin n) // Fits s t p} :=
  ⟨⟨glue z.1 z.2, glue z.2.symm z.1.symm, undo d _ _, undo d _ _⟩, by
    change (∀ x ∈ s, glue z.1 z.2 x ∈ t) ∧ (∀ x ∈ t, glue z.1 z.2 x ∈ s) ∧
      (∀ x, x ∉ s → x ∉ t → glue z.1 z.2 x = x)
    exact ⟨fun x h => by simp [glue,h], fun x h => by
      simp [glue,h, show x ∉ s from fun b => disjoint_left.mp d b h],
      fun x h k => by simp [glue,h,k]⟩⟩

lemma bij (d : Disjoint s t) : Function.Bijective (build d) := by
  have D := disjoint_left.mp d
  constructor
  · intro z w e
    have H (x : Fin n) : glue z.1 z.2 x = glue w.1 w.2 x :=
      congrArg (fun p : {p : Perm (Fin n) // Fits s t p} => p.val x) e
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      simpa [glue] using H x
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      simpa [glue, show x.val ∉ s from fun b => D b x.property] using H x
  · rintro ⟨p,A,B,C⟩
    have L (x) : x ∈ s ↔ p x ∈ t := by
      refine ⟨A x, fun h => ?_⟩
      by_contra a
      have b : x ∉ t := fun k => D (B x k) h
      exact b (C x a b ▸ h)
    have R (x) : x ∈ t ↔ p x ∈ s := by
      refine ⟨B x, fun h => ?_⟩
      by_contra b
      have a : x ∉ s := fun k => D h (A x k)
      exact a (C x a b ▸ h)
    refine ⟨⟨p.subtypeEquiv L, p.subtypeEquiv R⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change glue (p.subtypeEquiv L) (p.subtypeEquiv R) x = p x
    unfold glue
    split
    · rfl
    split
    · rfl
    · exact (C x ‹_› ‹_›).symm

open scoped Classical in
lemma fiber (d : Disjoint s t) :
    (∑ p : Perm (Fin n), if Fits s t p then 1 else 0 : ℕ) =
      if s.card = t.card then s.card.factorial ^ 2 else 0 := by
  rw [← card_filter, ← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective _ (bij d)),
      Fintype.card_prod]
  split
  next h =>
    let e : s ≃ t := Fintype.equivOfCardEq (by simpa using h)
    rw [Fintype.card_equiv e, Fintype.card_equiv e.symm, Fintype.card_coe, Fintype.card_coe, h, sq]
  next h =>
    have : IsEmpty (s ≃ t) := ⟨fun e => h (by simpa using Fintype.card_congr e)⟩
    simp

def side (n b : ℕ) := univ.filter (fun i : Fin n => i.val % 2 = b)

@[simp] lemma memSide {b : ℕ} {i : Fin n} : i ∈ side n b ↔ i.val % 2 = b := by
  simp [side]

lemma size (n b : ℕ) (hb : b ≤ 1) : (side n b).card = (n+1-b)/2 := by
  rw [← card_range ((n+1-b)/2)]
  apply card_bij' (fun i _ => i.val / 2)
    (fun j hj => ⟨2*j+b, by rw [mem_range] at hj; omega⟩)
  · intro i hi
    apply Fin.ext
    rw [memSide] at hi
    dsimp
    omega
  · intro j hj
    dsimp
    omega
  · intro i hi
    rw [memSide] at hi
    rw [mem_range]
    omega
  · intro j hj
    rw [memSide]
    dsimp
    omega

open scoped Classical
lemma weight (p : Perm (Fin n)) :
    (∏ i, checker n (p i) i) =
    ∑ s ∈ (side n 1).powerset, ∑ t ∈ (side n 0).powerset,
      if Fits s t p then 1 else 0 := by
  let S := (side n 1).filter (fun i => p i ≠ i)
  let T := (side n 0).filter (fun i => p i ≠ i)
  have uniqueFit {s t : Finset (Fin n)} (hs : s ∈ (side n 1).powerset)
      (ht : t ∈ (side n 0).powerset) (h : Fits s t p) : s = S ∧ t = T := by
    have A {x} (a : x ∈ s) := memSide.mp (mem_powerset.mp hs a)
    have B {x} (b : x ∈ t) := memSide.mp (mem_powerset.mp ht b)
    constructor
    · ext x
      simp only [S, mem_filter, memSide]
      constructor
      · intro a
        have := B (h.1 x a)
        have := A a
        exact ⟨A a, by intro e; grind⟩
      · rintro ⟨hx,hp⟩
        by_contra a
        exact hp (h.2.2 x a (fun b => by have := B b; omega))
    · ext x
      simp only [T, mem_filter, memSide]
      constructor
      · intro b
        have := A (h.2.1 x b)
        have := B b
        exact ⟨B b, by intro e; grind⟩
      · rintro ⟨hx,hp⟩
        by_contra b
        exact hp (h.2.2 x (fun a => by have := A a; omega) b)
  have hs : S ∈ (side n 1).powerset := mem_powerset.mpr (filter_subset _ _)
  have ht : T ∈ (side n 0).powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem S hs]
  · rw [sum_eq_single_of_mem T ht]
    · simp only [checker, prod_boole, mem_univ, forall_const]
      have move (i) (h : p i ≠ i) : p (p i) ≠ p i := fun e => h (p.injective e)
      suffices (∀ i, p i = i ∨ ((p i).val + i.val)%2 = 1) ↔ Fits S T p by
        simp only [this]
      simp only [Fits,S,T,mem_filter,memSide]
      constructor
      · intro H
        refine ⟨?_,?_,?_⟩
        · rintro x ⟨a,b⟩
          exact ⟨by have := (H x).resolve_left b; omega, move x b⟩
        · rintro x ⟨a,b⟩
          exact ⟨by have := (H x).resolve_left b; omega, move x b⟩
        · intro x a b
          by_contra e
          simp [e] at a b
          omega
      · rintro ⟨A,B,C⟩ x
        by_cases e : p x = x
        · exact Or.inl e
        right
        by_cases a : x.val % 2 = 1
        · have := (A x ⟨a,e⟩).1
          omega
        have := (B x ⟨by omega,e⟩).1
        omega
    · intro t h ne
      exact if_neg (fun f => ne (uniqueFit hs h f).2)
  · intro s h ne
    exact sum_eq_zero fun t k => if_neg (fun f => ne (uniqueFit h k f).1)

def total (m l : ℕ) := ∑ k ∈ range (m+1), m.descFactorial k * l.descFactorial k

lemma count (n : ℕ) : (checker n).permanent = total (n/2) ((n+1)/2) := by
  let U := side n 1
  let V := side n 0
  have u : U.card = n/2 := by simpa [U] using size n 1 (by decide)
  have v : V.card = (n+1)/2 := by simpa [V] using size n 0 (by decide)
  unfold Matrix.permanent
  simp_rw [weight]
  rw [sum_comm, sum_powerset, total, u]
  apply sum_congr rfl
  intro k hk
  have hkv : k ∈ range (V.card+1) := by rw [mem_range] at hk ⊢; omega
  let c := V.card.choose k * k.factorial ^ 2
  trans ∑ _s ∈ powersetCard k U, c
  · apply sum_congr rfl
    intro s hs
    obtain ⟨hS,hkS⟩ := mem_powersetCard.mp hs
    rw [sum_comm, sum_powerset, sum_eq_single_of_mem k hkv]
    · trans ∑ _t ∈ powersetCard k V, k.factorial ^ 2
      · apply sum_congr rfl
        intro t ht
        obtain ⟨hT,hkT⟩ := mem_powersetCard.mp ht
        have d : Disjoint s t := disjoint_left.mpr fun x a b => by
          have := memSide.mp (hS a)
          have := memSide.mp (hT b)
          omega
        rw [fiber d, hkS, hkT, if_pos rfl]
      simp [c,card_powersetCard]
    · intro j hj ne
      apply sum_eq_zero
      intro t ht
      obtain ⟨hT,hjT⟩ := mem_powersetCard.mp ht
      have d : Disjoint s t := disjoint_left.mpr fun x a b => by
        have := memSide.mp (hS a)
        have := memSide.mp (hT b)
        omega
      rw [fiber d, hkS, hjT, if_neg (Ne.symm ne)]
  simp only [sum_const,card_powersetCard,smul_eq_mul,c,u,v,Nat.descFactorial_eq_factorial_mul_choose]
  ring

lemma oddTotal (m : ℕ) : total m (m+1) = adjacent m := by
  induction m with
  | zero => simp [total,adjacent]
  | succ m ih =>
    rw [adjacent, ← ih]
    unfold total
    rw [sum_range_succ', mul_sum]
    simp only [Nat.descFactorial_zero, one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    ring
end Count375

open Count375 in
theorem OMA.solution : type_of% @OMA.S_oeis_a375231_c2.main := by
  intro n
  rw [count, a]
  split
  · rw [show (n+1)/2 = n/2 by omega]
    simp [total,balanced,sq]
  · rw [show (n+1)/2 = n/2+1 by omega, oddTotal]
