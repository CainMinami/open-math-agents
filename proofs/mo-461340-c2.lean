import OMAStatements.S_mo_461340_c2

namespace OMA.S_mo_461340_c2
open Finset
variable {n h : ℕ}

private def front : {h : ℕ} → Grid n h → Row n
  | 0, _ => fun _ => false
  | _ + 1, g => g 0

private def valid (g l : Grid n h) : Prop :=
  (∀ i : Fin h, i.val + 1 = h → ∀ j, g i j = true → l i j = false) ∧
  ∀ i j : Fin h, Nat.dist i.val j.val ≤ 1 → compatible (g i) (l i) (g j) (l j)

private noncomputable def summary (g : Grid n h) : State n := by
  classical
  exact (∑ i, weight (g i), front g, univ.filter fun x => ∃ l, valid g l ∧ front l = x)

private theorem labels (g : Grid n h) (x : Row n) :
    x ∈ (summary g).2.2 ↔ ∃ l, valid g l ∧ front l = x := by
  classical
  simp [summary]

private theorem mass (h : ℕ) (t : Table n) (f : State n → ℕ) :
    (∑ p ∈ advance h t, p.2 * f p.1) =
    ∑ r : Row n, ∑ p ∈ t, p.2 * f (step h r p.1) := by
  let s := (univ : Finset (Row n)) ×ˢ t
  let a := fun p : Row n × (State n × ℕ) => step h p.1 p.2.1
  unfold advance
  dsimp only
  rw [sum_image (by intro i _ j _ he; exact congrArg Prod.fst he)]
  have H : ∀ i ∈ s, a i ∈ s.image a := fun i hi => mem_image_of_mem a hi
  refine Eq.trans ?_ ((sum_fiberwise_of_maps_to H (fun i => i.2.2 * f (a i))).trans
    (sum_product ..))
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

private def push (r : Row n) (g : Grid n h) : Grid n (h+1) :=
  Fin.cons (α := fun _ => Row n) r g

private theorem flipCompat {r x s y : Row n} (H : compatible r x s y) :
    compatible s y r x := by
  intro i j hi hj d
  exact (H j i hj hi (by rwa [Nat.dist_comm])).symm

private theorem splitValid (r x : Row n) (g l : Grid n h) :
    valid (push r g) (push x l) ↔
      compatible r x r x ∧ (h = 0 → ∀ i, r i = true → x i = false) ∧
      valid g l ∧ compatible r x (front g) (front l) := by
  constructor
  · rintro ⟨B, C⟩
    refine ⟨C 0 0 (by simp), fun hh => B 0 (by simp [hh]), ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      simpa [push] using B i.succ (by simp [hi])
    · intro i j d
      simpa [push] using C i.succ j.succ (by simpa [Nat.dist_add_add_right] using d)
    · cases h with
      | zero => simp [compatible, front]
      | succ h =>
        simpa [push, front] using C 0 (Fin.succ (0 : Fin (h+1))) (by simp [Nat.dist])
  · rintro ⟨A, B, ⟨D, E⟩, F⟩
    have G (i : Fin h) (hi : i.val = 0) : compatible r x (g i) (l i) := by
      cases h with
      | zero => exact Fin.elim0 i
      | succ h =>
        have : i = 0 := Fin.ext hi
        subst i
        exact F
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => intro hi; exact B (by simp at hi; omega)
      | succ i =>
        intro hi
        simpa [push] using D i (by simpa using hi)
    · intro i j d
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact A
      · rename_i j
        simpa [push] using G j (by simp [Nat.dist] at d; omega)
      · rename_i i
        simpa [push] using flipCompat (G i (by simp [Nat.dist] at d; omega))
      · rename_i i j
        simpa [push] using E i j (by simpa [Nat.dist_add_add_right] using d)

private theorem transition (r : Row n) (g : Grid n h) :
    summary (push r g) = step h r (summary g) := by
  classical
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp [summary, step, Fin.sum_univ_succ, push]
  ext x
  rw [labels]
  change _ ↔ x ∈ univ.filter (fun x => compatible r x r x ∧
    (h = 0 → ∀ i, r i = true → x i = false) ∧
    ∃ y ∈ (summary g).2.2, compatible r x (front g) y)
  rw [mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨L, H, rfl⟩
    let l : Grid n h := fun i => L i.succ
    have e : push (front L) l = L := by
      funext i
      cases i using Fin.cases <;> simp [push, front, l]
    obtain ⟨A,B,D,F⟩ := (splitValid r (front L) g l).mp (by rwa [e])
    exact ⟨A,B,front l,(labels _ _).mpr ⟨l,D,rfl⟩,F⟩
  · rintro ⟨A,B,y,hy,F⟩
    obtain ⟨l,D,rfl⟩ := (labels _ _).mp hy
    exact ⟨push x l, (splitValid r x g l).mpr ⟨A,B,D,F⟩,rfl⟩

private theorem count (h : ℕ) (f : State n → ℕ) :
    (∑ p ∈ sweep n h, p.2 * f p.1) = ∑ g : Grid n h, f (summary g) := by
  classical
  induction h generalizing f with
  | zero =>
    have e (g : Grid n 0) : summary g = initial n := by
      refine Prod.ext (by simp [summary, initial]) (Prod.ext rfl ?_)
      ext x
      rw [labels]
      simp [initial, valid, front]
      exact eq_comm
    rw [Fintype.sum_unique, e]
    simp [sweep]
  | succ h ih =>
    rw [sweep, mass, ← Equiv.sum_comp (Fin.consEquiv (n := h) (fun _ => Row n))
      (fun g => f (summary g)), Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [ih (fun q => f (step h r q))]
    refine sum_congr rfl fun g _ => ?_
    exact congrArg f (transition r g).symm

private def lit (g : Grid n h) (b : Cell n h) : Prop :=
  ∃ a : Cell n h, a.1.val = 0 ∧ g a.1 a.2 = true ∧ Relation.ReflTransGen (edge g) a b

private theorem spread (g : Grid n h) (i j : Fin h) (u v : Fin n)
    (hi : g i u = true) (hj : g j v = true)
    (d : Nat.dist i.val j.val ≤ 1) (e : Nat.dist u.val v.val ≤ 1) :
    lit g (i,u) → lit g (j,v) := by
  by_cases he : (i,u) = (j,v)
  · rw [he]; exact id
  rintro ⟨a,ha,hb,p⟩
  exact ⟨a,ha,hb,p.tail ⟨hi,hj,he,d,e⟩⟩

private theorem criterion (g : Grid n h) :
    crosses g ↔ front g ∉ (summary g).2.2 := by
  classical
  rw [labels]
  constructor
  · rintro ⟨a,b,ha,hb,ga,gb,p⟩ ⟨l,⟨B,C⟩,T⟩
    have same {c : Cell n h} (w : Relation.ReflTransGen (edge g) a c) :
        l a.1 a.2 = l c.1 c.2 := by
      induction w with
      | refl => rfl
      | @tail u v _ E ih => exact ih.trans (C u.1 v.1 E.2.2.2.1 u.2 v.2 E.1 E.2.1 E.2.2.2.2)
    have top : l a.1 = g a.1 := by
      cases h with
      | zero => exact Fin.elim0 a.1
      | succ h =>
        rw [show a.1 = 0 from Fin.ext ha]
        exact T
    have bad := (same p).trans (B b.1 hb b.2 gb)
    simp [top, ga] at bad
  · intro H
    by_contra N
    let l : Grid n h := fun i j => decide (lit g (i,j))
    apply H
    refine ⟨l, ⟨?_, ?_⟩, ?_⟩
    · intro i hi u hu
      simp only [l, decide_eq_false_iff_not]
      rintro ⟨a,ha,ga,p⟩
      exact N ⟨a,(i,u),ha,hi,ga,hu,p⟩
    · intro i j d u v hu hv e
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
        (propext ⟨spread g i j u v hu hv d e,
          spread g j i v u hv hu (by rwa [Nat.dist_comm]) (by rwa [Nat.dist_comm])⟩)
    · have black {b : Cell n h} (w : lit g b) : g b.1 b.2 = true := by
        obtain ⟨a,_,ga,p⟩ := w
        induction p with
        | refl => exact ga
        | tail _ E _ => exact E.2.1
      cases h with
      | zero => rfl
      | succ h =>
        funext u
        change decide (lit g (0,u)) = g 0 u
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        exact ⟨fun w => black w, fun hu => ⟨(0,u),rfl,hu,.refl⟩⟩

theorem solve (n k : ℕ) : total n k = answer n k := by
  classical
  unfold answer
  rw [count n (fun q : State n => if q.1 = k ∧ q.2.1 ∉ q.2.2 then 1 else 0)]
  unfold total
  refine Eq.trans (sum_boole (R := ℕ) (fun g : Grid n n =>
    (∑ i, weight (g i)) = k ∧ crosses g) univ).symm ?_
  refine sum_congr rfl fun g _ => ?_
  exact if_congr (and_congr Iff.rfl (criterion g)) rfl rfl

end OMA.S_mo_461340_c2

theorem OMA.solution : type_of% @OMA.S_mo_461340_c2.main :=
  OMA.S_mo_461340_c2.solve
