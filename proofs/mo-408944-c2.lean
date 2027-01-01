import OMAStatements.S_mo_408944_c2

open SimpleGraph Finset Relation

namespace Comb408944

abbrev V (m : ℕ) := Fin (m+2) × Bool
abbrev E (m : ℕ) := ((Fin (m+1) × Fin m) ⊕ Fin (m+2)) × Bool

variable {m : ℕ}

def graph (m : ℕ) : SimpleGraph (V m) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = false ∧ y.2 = false ∧
      (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))
  symm := by
    constructor
    intro x y h
    exact h.elim (fun ⟨a,b⟩ => .inl ⟨a.symm, Ne.symm b⟩)
      (fun ⟨a,b,c⟩ => .inr ⟨b,a,c.symm⟩)
  loopless := by constructor; intro x; simp

def src : E m → V m
  | (.inl (i,_), false) => (i.castSucc, false)
  | (.inl (i,_), true) => (i.succ, false)
  | (.inr i, b) => (i,b)

def rev (e : E m) : E m := (e.1, !e.2)
def dst (e : E m) := src (rev e)

@[simp] theorem twice (e : E m) : rev (rev e) = e := by simp [rev]

theorem valid (e : E m) : (graph m).Adj (src e) (dst e) := by
  rcases e with ⟨(⟨i,j⟩|i),b⟩ <;> cases b <;> simp [graph, dst, rev, src]

def R (x y : V m) := ∃ e : E m, src e = x ∧ dst e = y

theorem strong (hm : 4 ≤ m) (x y : V m) : ReflTransGen R x y := by
  let root : V m := (0,false)
  have along (n : ℕ) (hn : n < m+2) :
      ReflTransGen R root ((⟨n,hn⟩ : Fin (m+2)),false) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      exact (ih (by omega)).tail
        ⟨(.inl (⟨n,by omega⟩,⟨0,by omega⟩),false),rfl,rfl⟩
  have go (z : V m) : ReflTransGen R root z := by
    rcases z with ⟨i, _|_⟩
    · exact along i i.isLt
    · exact (along i i.isLt).tail ⟨(.inr i,false),rfl,rfl⟩
  have back {a b : V m} (h : ReflTransGen R a b) : ReflTransGen R b a := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨e,rfl,rfl⟩ := h
      exact ih.head ⟨rev e,rfl,by simp [dst]⟩
  exact (back (go x)).trans (go y)

theorem conn (hm : 4 ≤ m) : (graph m).Connected := by
  constructor
  intro x y
  induction strong hm x y with
  | refl => exact .rfl
  | tail _ h ih =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact ih.trans (valid e).reachable

theorem balanced (v : V m) :
    #{e : E m | src e = v} = #{e : E m | dst e = v} := by
  apply card_bij' (fun e _ => rev e) (fun e _ => rev e)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [dst, twice] using (mem_filter.mp he).2⟩
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
  · exact fun e _ => twice e
  · exact fun e _ => twice e

def mid (i : Fin m) : V m := (i.succ.castSucc,false)

theorem high [DecidableRel (graph m).Adj] (i : Fin m) : 3 ≤ (graph m).degree (mid i) := by
  let a : V m := (i.castSucc.castSucc,false)
  let b : V m := (i.succ.succ,false)
  let c : V m := (i.succ.castSucc,true)
  have hab : a ≠ b := by simp [a,b,Fin.ext_iff]; omega
  have sub : ({a,b,c} : Finset (V m)) ⊆ (graph m).neighborFinset (mid i) := by
    intro x hx
    rw [mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [graph,mid,a,b,c]
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree] at h
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  simpa [hab,hac,hbc] using h

theorem many (i : Fin m) : m ≤ #{e : E m | src e = mid i} := by
  conv_lhs => rw [← Fintype.card_fin m, ← card_univ]
  apply card_le_card_of_injOn (fun j : Fin m => ((Sum.inl (i.succ,j),false) : E m))
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro j _ k _ h
    simpa using h

/- 缺少第 p 列的主路径顶点时，连通集无法跨过该列。 -/
theorem barrier {S : Set (V m)} (hs : ((graph m).induce S).Connected)
    (p : Fin (m+2)) (hp : (p,false) ∉ S) (x y : S) :
    (x.val.1.val < p.val ↔ y.val.1.val < p.val) ∧
    (p.val < x.val.1.val ↔ p.val < y.val.1.val) := by
  have avoid (z : S) (hz : z.val.2 = false) : z.val.1.val ≠ p.val := by
    intro he
    have eq : z.val = (p,false) := Prod.ext (Fin.ext he) hz
    exact hp (eq ▸ z.property)
  obtain ⟨w⟩ := hs.preconnected x y
  induction w with
  | nil => exact ⟨Iff.rfl,Iff.rfl⟩
  | @cons a b c h _ ih =>
    change (graph m).Adj a.val b.val at h
    rcases h with ⟨he,_⟩|⟨ha,hb,hd⟩
    · rw [he]; exact ih
    · have := avoid a ha
      have := avoid b hb
      omega

abbrev Code (m : ℕ) := (Fin m ⊕ Fin (m+2)) × Bool

def code : E m → Code m
  | (.inl (_,j),b) => (.inl j,b)
  | (.inr i,b) => (.inr i,b)

theorem unique {S : Set (V m)} (hs : ((graph m).induce S).Connected)
    (i k : Fin (m+1)) (j : Fin m) (b : Bool)
    (hi : src (Sum.inl (i,j),b) ∈ S ∧ dst (Sum.inl (i,j),b) ∉ S)
    (hk : src (Sum.inl (k,j),b) ∈ S ∧ dst (Sum.inl (k,j),b) ∉ S) : i = k := by
  apply Fin.ext
  cases b
  · have h₁ := (barrier hs i.succ hi.2 ⟨_,hi.1⟩ ⟨_,hk.1⟩).1
    have h₂ := (barrier hs k.succ hk.2 ⟨_,hi.1⟩ ⟨_,hk.1⟩).1
    simp only [src,Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := (barrier hs i.castSucc hi.2 ⟨_,hi.1⟩ ⟨_,hk.1⟩).2
    have h₂ := (barrier hs k.castSucc hk.2 ⟨_,hi.1⟩ ⟨_,hk.1⟩).2
    simp only [src,Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega

theorem cut (hm : 4 ≤ m) (S : Set (V m)) (hs : ((graph m).induce S).Connected) :
    Nat.card {e : E m // src e ∈ S ∧ dst e ∉ S} ≤ 5*m := by
  apply le_trans (Nat.card_le_card_of_injective (fun e => code e.val) ?_)
  · simp [Code,Nat.card_eq_fintype_card]
    omega
  · rintro ⟨⟨(⟨i,j⟩|i),b⟩,hi⟩ ⟨⟨(⟨k,l⟩|k),d⟩,hk⟩ h <;>
      simp only [code,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
        reduceCtorEq,false_and] at h
    · obtain ⟨rfl,rfl⟩ := h
      have := unique hs i k j b hi hk
      subst k
      rfl
    · obtain ⟨rfl,rfl⟩ := h
      rfl

end Comb408944

open Comb408944

theorem OMA.solution : type_of% @OMA.S_mo_408944_c2.main := by
  classical
  intro k
  let m := 4*k+4
  have hm : 4 ≤ m := by omega
  let da : DecidableRel (graph m).Adj := Classical.decRel _
  refine ⟨V m,E m,inferInstance,inferInstance,inferInstance,graph m,da,src,dst,
    conn hm,valid,strong hm,balanced,?_⟩
  let H := univ.filter (fun v : V m => 3 ≤ (graph m).degree v)
  let A := (univ : Finset (Fin m)).image mid
  have sub : A ⊆ H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,high i⟩
  have ca : #A = m := by
    have inj : Function.Injective (@mid m) := by
      intro i j h
      simpa [mid,Fin.ext_iff] using h
    unfold A; rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have lo : m ≤ #H := ca.ge.trans (card_le_card sub)
  have up : #H ≤ (m+2)*2 := by
    simpa [V] using (card_le_univ H)
  refine ⟨show k ≤ #H by omega,show 0 < #H by omega,?_,?_⟩
  · let f := fun v : V m => #{e : E m | src e = v} + #{e : E m | dst e = v}
    calc
      k * #H ≤ k * ((m+2)*2) := Nat.mul_le_mul_left _ up
      _ ≤ m*m := by unfold m; nlinarith
      _ = ∑ _v ∈ A, m := by simp [ca]
      _ ≤ ∑ v ∈ A, f v := by
        apply sum_le_sum
        intro v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact (many i).trans (Nat.le_add_right _ _)
      _ ≤ ∑ v ∈ H, f v := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  · intro S hs
    exact (cut hm S hs).trans (Nat.mul_le_mul_left 5 lo)
