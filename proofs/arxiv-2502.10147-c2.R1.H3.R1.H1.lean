import OMAReductions.R_arxiv_2502_10147_c2_R1_H3_R1

-- The Δ+1 case of Las Vergnas–Meyniel, as identified by @PaulClark4AWC
-- in the parent reduction. We use its single-vertex recoloring lemmas.
open OMA.S_arxiv_2502_10147_c2 OMA.R_arxiv_2502_10147_c2_R1_H3_R1
open Finset SimpleGraph Relation
namespace KempeLift
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

/-- Once a proper target differs only by a fixed transposition, each
disagreement component can be corrected by one Kempe change. -/
lemma finish (a b : Fin k) (ab : a ≠ b) (β : Fin n → Fin k)
    (proper : ∀ x y, G.Adj x y → β x ≠ β y)
    (m : ℕ) (α : G.Coloring (Fin k))
    (two : ∀ x, β x = α x ∨ β x = Equiv.swap a b (α x))
    (bound : (univ.filter fun x => β x ≠ α x).card ≤ m) :
    ∃ γ, ReflTransGen (IsKempeChange G) α γ ∧ ∀ x, γ x = β x := by
  classical
  induction m using Nat.strong_induction_on generalizing α with
  | h m ih =>
  by_cases done : ∀ x, α x = β x
  · exact ⟨α,.refl,done⟩
  push Not at done
  obtain ⟨v,hv⟩ := done
  let A : Set (Fin n) := {x | α x = a ∨ α x = b}
  have allowed (x) (hx : β x ≠ α x) : x ∈ A := by
    by_contra no
    apply hx
    rw [(two x).resolve_left hx]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => no (.inl h)) (fun h => no (.inr h))
  have av := allowed v hv.symm
  let root : A := ⟨v,av⟩
  let R := fun x => ∃ hx : x ∈ A, (G.induce A).Reachable root ⟨x,hx⟩
  have rv : R v := ⟨av,.refl _⟩
  have spread (x y : A) (p : (G.induce A).Walk x y) :
      β x ≠ α x → β y ≠ α y := by
    induction p with
    | nil => exact id
    | @cons x y z e _ ih =>
      intro hx
      apply ih
      intro hy
      have adj : G.Adj x y := e
      apply proper _ _ adj
      rw [(two x).resolve_left hx,hy]
      have ne := α.valid adj
      rcases x.property with h|h <;> rcases y.property with j|j
      · exact (ne (h.trans j.symm)).elim
      · rw [h,j,Equiv.swap_apply_left]
      · rw [h,j,Equiv.swap_apply_right]
      · exact (ne (h.trans j.symm)).elim
  have bad (x) (hx : R x) : β x ≠ α x := by
    obtain ⟨ax,⟨p⟩⟩ := hx
    exact spread _ _ p hv.symm
  have border (x y) (e : G.Adj x y) (hx : R x) (hy : ¬R y) : β x ≠ α y := by
    intro eq
    have ay : y ∈ A := by
      have ax : x ∈ A := hx.choose
      rw [(two x).resolve_left (bad x hx)] at eq
      change α y = a ∨ α y = b
      rw [← eq]
      rcases ax with h|h
      · exact Or.inr (by rw [h,Equiv.swap_apply_left])
      · exact Or.inl (by rw [h,Equiv.swap_apply_right])
    obtain ⟨ax,path⟩ := hx
    exact hy ⟨ay,path.trans (SimpleGraph.Adj.reachable (show
      (G.induce A).Adj ⟨x,ax⟩ ⟨y,ay⟩ from e))⟩
  let f := fun x => if R x then β x else α x
  have ok : ∀ {x y}, G.Adj x y → f x ≠ f y := by
    intro x y e
    unfold f
    split <;> split
    · exact proper x y e
    · exact border x y e ‹_› ‹_›
    · exact (border y x e.symm ‹_› ‹_›).symm
    · exact α.valid e
  let δ := SimpleGraph.Coloring.mk f ok
  have app (x) : δ x = if R x then β x else α x := rfl
  have move : IsKempeChange G α δ := by
    refine ⟨a,b,ab,root,fun x => ?_⟩
    exact ⟨fun hx => (app x).trans ((if_pos hx).trans ((two x).resolve_left (bad x hx))),
      fun hx => (app x).trans (if_neg hx)⟩
  have decrease : (univ.filter fun x => β x ≠ δ x) ⊂ (univ.filter fun x => β x ≠ α x) := by
    constructor
    · intro x hx
      simp only [mem_filter,app] at hx ⊢
      split at hx
      · exact (hx.2 rfl).elim
      · exact hx
    · intro rev
      exact (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ v,hv.symm⟩))).2
        (by rw [app,if_pos rv])
  obtain ⟨γ,path,eq⟩ := ih _ (lt_of_lt_of_le (card_lt_card decrease) bound) δ
    (fun x => by rw [app]; split; exact Or.inl rfl; exact two x) le_rfl
  exact ⟨γ,.head move path,eq⟩

variable [DecidableRel G.Adj]

/-- Extend the request by one vertex. If both candidate colors are
blocked, their witnesses had the same color before the swap. -/
lemma extend (hk : G.maxDegree < k) (a b : Fin k)
    (S : Finset (Fin n)) (v : Fin n) (vo : v ∉ S)
    (α : G.Coloring (Fin k)) (β : Fin n → Fin k)
    (two : ∀ x ∈ S, β x = α x ∨ β x = Equiv.swap a b (α x)) :
    ∃ (δ : G.Coloring (Fin k)) (c : Fin k),
      ReflTransGen (IsKempeChange G) α δ ∧ (∀ x ∈ S, δ x = α x) ∧
      (c = δ v ∨ c = Equiv.swap a b (δ v)) ∧ ∀ x ∈ S, G.Adj v x → β x ≠ c := by
  classical
  by_cases ok : ∀ x ∈ S, G.Adj v x → β x ≠ α v
  · exact ⟨α,α v,.refl,fun _ _ => rfl,.inl rfl,ok⟩
  by_cases ok' : ∀ x ∈ S, G.Adj v x → β x ≠ Equiv.swap a b (α v)
  · exact ⟨α,_,.refl,fun _ _ => rfl,.inr rfl,ok'⟩
  push Not at ok ok'
  obtain ⟨x,xs,ex,bx⟩ := ok
  obtain ⟨y,ys,ey,by'⟩ := ok'
  have ax : α x = Equiv.swap a b (α v) := by
    have h := (two x xs).resolve_left (fun eq => α.valid ex (bx.symm.trans eq))
    rw [← bx,h,Equiv.swap_apply_self]
  have ay : α y = Equiv.swap a b (α v) := by
    rcases two y ys with h|h
    · exact h.symm.trans by'
    · exact (α.valid ey ((Equiv.swap a b).injective (by'.symm.trans h))).elim
  have moved : α v ≠ Equiv.swap a b (α v) := fun eq => α.valid ex (eq.trans ax.symm)
  have ne : x ≠ y := by rintro rfl; exact moved (bx.symm.trans by')
  let F := (G.neighborFinset v).image α
  have lt : F.card < (G.neighborFinset v).card := by
    apply lt_of_le_of_ne card_image_le
    exact fun eq => ne (card_image_iff.mp eq ((G.mem_neighborFinset v x).mpr ex)
      ((G.mem_neighborFinset v y).mpr ey) (ax.trans ay.symm))
  have small : (insert (α v) F).card < (univ : Finset (Fin k)).card := by
    have le := card_insert_le (α v) F
    rw [card_univ,Fintype.card_fin]
    rw [card_neighborFinset_eq_degree] at lt
    have := G.degree_le_maxDegree v
    omega
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card small
  have dv : d ≠ α v := fun eq => hd (mem_insert.mpr (.inl eq))
  have free : ∀ z, G.Adj v z → α z ≠ d := fun z e eq =>
    hd (mem_insert_of_mem (mem_image.mpr ⟨z,(G.mem_neighborFinset v z).mpr e,eq⟩))
  have dx := (free x ex).symm
  have fixed : Equiv.swap a b d = d := by
    rw [ax] at dx
    by_cases av : α v = a
    · rw [av,Equiv.swap_apply_left] at dx
      exact Equiv.swap_apply_of_ne_of_ne (av ▸ dv) dx
    by_cases bv : α v = b
    · rw [bv,Equiv.swap_apply_right] at dx
      exact Equiv.swap_apply_of_ne_of_ne dx (bv ▸ dv)
    exact (moved (Equiv.swap_apply_of_ne_of_ne av bv).symm).elim
  obtain ⟨δ,app⟩ := exists_recolor α v d free
  refine ⟨δ,d,.single (kempe_recolor α δ v d dv.symm free app),?_,.inl ?_,?_⟩
  · intro z zs
    rw [app,Function.update_of_ne (show z ≠ v from fun eq => vo (eq ▸ zs))]
  · rw [app,Function.update_self]
  · intro z zs e eq
    apply free z e
    rcases two z zs with h|h
    · exact h.symm.trans eq
    · exact (Equiv.swap a b).injective (h.symm.trans (eq.trans fixed.symm))

/-- Lift a partial two-color change to a sequence of actual changes.
The induction is on the set of vertices outside the request. -/
lemma liftSwap (hk : G.maxDegree < k) (a b : Fin k) (ab : a ≠ b)
    (S : Finset (Fin n)) (α : G.Coloring (Fin k)) (β : Fin n → Fin k)
    (two : ∀ x ∈ S, β x = α x ∨ β x = Equiv.swap a b (α x))
    (ok : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → β x ≠ β y) :
    ∃ γ, ReflTransGen (IsKempeChange G) α γ ∧ ∀ x ∈ S, γ x = β x := by
  classical
  by_cases all : S = univ
  · subst S
    obtain ⟨γ,path,eq⟩ := finish a b ab β
      (fun x y => ok x (mem_univ _) y (mem_univ _)) _ α
      (fun x => two x (mem_univ _)) le_rfl
    exact ⟨γ,path,fun x _ => eq x⟩
  have missing : ∃ v, v ∉ S := by
    by_contra! h
    exact all (eq_univ_of_forall h)
  obtain ⟨v,vo⟩ := missing
  obtain ⟨δ,c,path,same,vc,free⟩ := extend hk a b S v vo α β two
  let f := Function.update β v c
  have fv : f v = c := Function.update_self ..
  have fs (x) (xs : x ∈ S) : f x = β x :=
    Function.update_of_ne (show x ≠ v from fun h => vo (h ▸ xs)) _ _
  have extTwo : ∀ x ∈ insert v S, f x = δ x ∨ f x = Equiv.swap a b (δ x) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|xs
    · rwa [fv]
    · rw [fs x xs,same x xs]; exact two x xs
  have extOk : ∀ x ∈ insert v S, ∀ y ∈ insert v S, G.Adj x y → f x ≠ f y := by
    intro x hx y hy e
    rcases mem_insert.mp hx with ex|xs <;> rcases mem_insert.mp hy with ey|ys
    · exact (e.ne (ex.trans ey.symm)).elim
    · subst x; rw [fv,fs y ys]; exact (free y ys e).symm
    · subst y; rw [fv,fs x xs]; exact free x xs e.symm
    · rw [fs x xs,fs y ys]; exact ok x xs y ys e
  obtain ⟨γ,p,eq⟩ := liftSwap hk a b ab (insert v S) δ f extTwo extOk
  exact ⟨γ,path.trans p,fun x xs => (eq x (mem_insert_of_mem xs)).trans (fs x xs)⟩
termination_by n - S.card
decreasing_by
  have le := card_le_univ (insert v S)
  rw [card_insert_of_notMem vo,Fintype.card_fin] at le
  rw [card_insert_of_notMem vo]
  omega

/-- First match the smaller set. At the last vertex the requested new
color is now free within the set, so this is a partial two-color change. -/
lemma matchSet (hk : G.maxDegree < k) (α β : G.Coloring (Fin k))
    (S : Finset (Fin n)) :
    ∃ γ, ReflTransGen (IsKempeChange G) α γ ∧ ∀ x ∈ S, γ x = β x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨α,.refl,by simp⟩
  | @insert v S _ ih =>
    obtain ⟨δ,p,eq⟩ := ih
    by_cases h : δ v = β v
    · refine ⟨δ,p,?_⟩
      intro x hx
      rcases mem_insert.mp hx with ex|xs
      · exact ex.symm ▸ h
      · exact eq x xs
    have two : ∀ x ∈ insert v S, β x = δ x ∨ β x = Equiv.swap (δ v) (β v) (δ x) := by
      intro x hx
      rcases mem_insert.mp hx with ex|xs
      · subst x; exact .inr (Equiv.swap_apply_left _ _).symm
      · exact .inl (eq x xs).symm
    obtain ⟨γ,q,r⟩ := liftSwap hk (δ v) (β v) h (insert v S) δ β two
      (fun _ _ _ _ e => β.valid e)
    exact ⟨γ,p.trans q,r⟩

end KempeLift

theorem OMA.solution : OMA.R_arxiv_2502_10147_c2_R1_H3_R1.H1 := by
  intro n G _ _ α β
  let _ : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  obtain ⟨γ,p,eq⟩ := KempeLift.matchSet (Nat.lt_succ_self G.maxDegree) α β univ
  have same : γ = β := DFunLike.ext _ _ (fun x => eq x (mem_univ _))
  exact same ▸ p


