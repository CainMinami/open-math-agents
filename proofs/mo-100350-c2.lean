import OMAStatements.S_mo_100350_c2

namespace SparseProof
open OMA.S_mo_100350_c2
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

lemma widen {u : Terms K n} {l : ℕ} (h : valid k u) (e : k ≤ l) : valid l u := by
  rcases u with _|⟨_,_⟩
  exacts [h,⟨h.1.trans_le e,h.2⟩]

lemma size : ∀ {k} {u : Terms K n}, valid k u → u.length ≤ k
  | _, [], _ => Nat.zero_le _
  | _, _::_, h => (size h.2.2).trans_lt h.1

lemma put_ok {j : Fin n} {t : Terms K n} (a : K) (hj : j.val < k)
    (h : valid j.val t) : valid k (put j a t) := by
  unfold put
  split
  exacts [widen h hj.le,⟨hj,‹_›,h⟩]

lemma put_dot (x : Fin n → K) (j : Fin n) (a : K) (t : Terms K n) :
    dot x (put j a t) = a*x j + dot x t := by
  by_cases ha : a = 0 <;> simp [put,ha,dot]

lemma mvalid (c : K) (u v : Terms K n) (hu : valid k u) (hv : valid k v) :
    valid k (merge c u v).1 := by
  induction u,v using merge.induct c generalizing k with
  | case1 u => simpa [merge]
  | case2 j b v ih => rw [merge]; exact put_ok _ hv.1 (ih trivial hv.2.2)
  | case3 i a u j b v hij ih => rw [merge,if_pos hij]; exact put_ok _ hv.1 (ih ⟨hij,hu.2⟩ hv.2.2)
  | case4 i a u j b v h hij ih => rw [merge,if_neg h,if_pos hij]; exact ⟨hu.1,hu.2.1,ih hu.2.2 ⟨hij,hv.2⟩⟩
  | case5 i a u j b v h g ih =>
    rw [merge,if_neg h,if_neg g]
    exact put_ok _ hu.1 (ih hu.2.2 (le_antisymm (le_of_not_gt h) (le_of_not_gt g) ▸ hv.2.2))

lemma facts (c : K) (x : Fin n → K) (u v : Terms K n) :
    (merge c u v).2 = 2*v.length ∧ dot x (merge c u v).1 = dot x u - c * dot x v := by
  induction u,v using merge.induct c with
  | case5 i a u j b v h g ih =>
    obtain rfl := le_antisymm (le_of_not_gt g) (le_of_not_gt h)
    simp [merge,ih,put_dot,dot,Nat.mul_add]; ring
  | _ => simp [*,merge,put_dot,dot,Nat.mul_add] <;> ring

lemma unchanged (x : Vector K n) (j : Fin n) (a : K) {t : Terms K n} (h : valid j.val t) :
    dot (x.set j a).get t = dot x.get t := by
  induction t with
  | nil => rfl
  | cons p t ih => exact congrArg₂ (·+·) (congrArg (p.2*·) (Vector.getElem_set_ne _ _ h.1.ne')) (ih (widen h.2.2 h.1.le))

lemma top (r : Row K m n) (h : valid k r.terms) : lead r ≤ k := by
  rcases r with ⟨_,_|⟨_,_⟩,_⟩
  exacts [Nat.zero_le _,h.1]

lemma correct (k : ℕ) (rs : List (Row K m n)) (h : ∀ r ∈ rs, valid k r.terms) :
    let q := solve k rs
    q.order.Perm (rs.map Row.idx) ∧
    (∀ x, q.answer = some x → holds rs x.get) ∧
    (q.answer = none → ∀ x, ¬ holds rs x) ∧
    q.ops ≤ k * (2*k+3) * rs.length ∧
    (staircase rs → q.ops ≤ 2 * nnz rs ∧
      ∃ s : List (Row K m n), s.Perm rs ∧ q.order = s.map Row.idx ∧
        s.Pairwise (fun r t => lead t ≤ lead r)) := by
  induction k generalizing rs with
  | zero =>
    have e (r) (mem : r ∈ rs) : r.terms = [] := by simpa using size (h r mem)
    have eq (x : Fin n → K) : holds rs x ↔ ∀ r ∈ rs, r.rhs = 0 :=
      forall₂_congr fun r mem => by rw [e r mem,dot,eq_comm]
    rw [solve]
    exact ⟨.refl _,fun x hx => (eq _).2 (by simp at hx; exact hx.1),fun hn x hx => absurd ((eq x).1 hx) (by simpa using hn),
      Nat.zero_le _,fun _ => ⟨Nat.zero_le _,rs,.refl _,rfl,
        List.pairwise_of_forall_mem_list fun r _ s hs => (top s (h s hs)).trans (Nat.zero_le _)⟩⟩
  | succ k ih =>
    have hr : ∀ r ∈ rs.filter (fun r => !(atCol k r)), valid k r.terms := by
      intro r mem
      obtain ⟨hm,hn⟩ := List.mem_filter.mp mem
      have hv := h r hm
      rcases r with ⟨i,_|⟨⟨j,a⟩,u⟩,b⟩
      exacts [hv,⟨(Nat.le_of_lt_succ hv.1).lt_of_ne (by simpa [atCol] using hn),hv.2⟩]
    have hp := List.filter_append_perm (atCol k) rs
    rw [solve]
    cases ha : rs.filter (atCol k) with
    | nil =>
      have eq : rs.filter (fun r => !(atCol k r)) = rs := List.filter_eq_self.2 (by simpa using ha)
      dsimp only
      rw [eq]
      obtain ⟨p,s,r,c,f⟩ := ih rs (eq ▸ hr)
      exact ⟨p,s,r,c.trans (by gcongr <;> omega),f⟩
    | cons p others =>
      have hk := (List.mem_filter.mp (ha ▸ List.mem_cons_self : p ∈ rs.filter (atCol k))).2
      rcases p with ⟨i,_|⟨⟨j,a⟩,t⟩,b⟩
      · simp [atCol] at hk
      obtain rfl : j.val = k := by simpa [atCol] using hk
      rw [ha,List.cons_append] at hp
      dsimp only
      obtain ⟨-,hn,ht⟩ : valid (j.val+1) ((j,a)::t) := h ⟨i,_,b⟩ (hp.mem_iff.1 (.head _))
      have hc : ∀ r ∈ others, let z := clearRow a b t r
          z.1.idx = r.idx ∧ valid j.val z.1.terms ∧ z.2 ≤ 2*j.val+3 ∧
          ∀ x, dot x ((j,a)::t) = b → (dot x z.1.terms = z.1.rhs ↔ dot x r.terms = r.rhs) := by
        intro r mem
        have hv := h r (hp.mem_iff.1 (by simp [mem]))
        have hm : r ∈ rs.filter (atCol j.val) := ha ▸ List.mem_cons_of_mem _ mem
        replace hm := (List.mem_filter.1 hm).2
        rcases r with ⟨i,_|⟨⟨l,d⟩,u⟩,e⟩
        · simp [atCol] at hm
        obtain rfl : l = j := Fin.ext (by simpa [atCol] using hm)
        refine ⟨rfl,mvalid _ _ _ hv.2.2 ht,
          Nat.add_le_add_right ((facts (d/a) 0 u t).1.trans_le (Nat.mul_le_mul_left 2 (size ht))) 3,?_⟩
        rintro x rfl
        simp only [clearRow,(facts (d/a) x u t).2,dot,mul_add,← mul_assoc,div_mul_cancel₀ d hn]
        constructor <;> intro h <;> linear_combination h
      let us := (others.map (clearRow a b t)).map Prod.fst ++ rs.filter (fun r => !(atCol j.val r))
      have equiv (x : Fin n → K) : holds rs x ↔ dot x ((j,a)::t) = b ∧ holds us x := by
        simp only [holds,us,← hp.mem_iff,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
        exact and_congr_right fun e => and_congr_left' (forall₂_congr fun r mem => ((hc r mem).2.2.2 x e).symm)
      have hu : ∀ r ∈ us, valid j.val r.terms :=
        List.forall_mem_append.2 ⟨List.forall_mem_map.2 (List.forall_mem_map.2 fun r mem => (hc r mem).2.1),hr⟩
      obtain ⟨p,s,r,c,f⟩ := ih us hu
      refine ⟨?_,?_,fun hy x hx => r (Option.map_eq_none_iff.1 hy) x ((equiv x).1 hx).2,?_,?_⟩
      · refine ((p.trans (.of_eq ?_)).cons i).trans (hp.map Row.idx)
        simp +contextual [us,hc]
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
        refine (equiv _).2 ⟨?_,fun r mem => unchanged x j _ (hu r mem) ▸ s x hx r mem⟩
        rw [dot,unchanged x j _ ht,show Vector.get _ j = _ from Vector.getElem_set_self j.isLt,mul_div_cancel₀ _ hn,sub_add_cancel]
      · have bd := List.sum_le_card_nsmul ((others.map (clearRow a b t)).map Prod.snd) (2*j.val+3)
          (by simpa using fun r mem => (hc r mem).2.2.1)
        have len := hp.length_eq
        have := size ht
        simp [us] at bd len c ⊢
        rw [← len]
        split <;> nlinarith
      · intro stair
        obtain rfl : others = [] := by simpa [ha] using stair j.val
        obtain ⟨c,s,sp,ord,so⟩ := f fun l => (List.filter_sublist.filter _).length_le.trans (stair l)
        refine ⟨?_,_ :: s,(sp.cons _).trans hp,congrArg (i :: ·) ord,
          List.pairwise_cons.2 ⟨fun r mem => (top r (hr r (sp.mem_iff.1 mem))).trans (Nat.le_succ _),so⟩⟩
        have nz : nnz (⟨i,(j,a)::t,b⟩ :: _) = nnz rs := (hp.map _).sum_eq
        simp [nnz,us] at nz c ⊢
        split <;> omega

end SparseProof

theorem OMA.solution : type_of% @OMA.S_mo_100350_c2.main := by
  intro K _ _ m n A b h rs q
  obtain ⟨p,s,r,c,f⟩ := SparseProof.correct n rs (List.forall_mem_map.2 fun i _ => h i)
  refine ⟨?_,?_,?_,f⟩
  · simpa [rs,Function.comp_def] using p
  · cases eq : q.answer with
    | none => exact fun ⟨x,hx⟩ => r eq x (List.forall_mem_map.2 fun i _ => hx i)
    | some x => exact fun i => s x eq _ (List.mem_map_of_mem (List.mem_finRange i))
  · simpa [rs] using c
