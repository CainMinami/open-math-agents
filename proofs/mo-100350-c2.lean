import OMAStatements.S_mo_100350_c2

open OMA.S_mo_100350_c2
namespace SparseProof
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

omit [DecidableEq K] in
lemma widen {u : Terms K n} {l : ℕ} (h : valid k u) (e : k ≤ l) : valid l u := by
  cases u with
  | nil => trivial
  | cons p t =>
    rcases p with ⟨j,a⟩
    rw [valid] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 e,h.2⟩

omit [DecidableEq K] in
lemma size {u : Terms K n} (h : valid k u) : u.length ≤ k := by
  induction u generalizing k with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨j,a⟩
    rw [valid] at h
    exact le_trans (Nat.succ_le_succ (ih h.2.2)) h.1

lemma put_ok {j : Fin n} {t : Terms K n} (a : K) (hj : j.val < k)
    (h : valid j.val t) : valid k (put j a t) := by
  unfold put
  split
  · exact widen h hj.le
  · rw [valid]; exact ⟨hj,by assumption,h⟩

lemma put_dot (x : Fin n → K) (j : Fin n) (a : K) (t : Terms K n) :
    dot x (put j a t) = a*x j + dot x t := by
  by_cases ha : a = 0 <;> simp [put,ha,dot]

lemma merged (c : K) (u v : Terms K n) (hu : valid k u) (hv : valid k v) :
    valid k (merge c u v).1 ∧ (merge c u v).2 = 2*v.length ∧
    ∀ x, dot x (merge c u v).1 = dot x u - c * dot x v := by
  induction u,v using merge.induct c generalizing k with
  | case1 u => simp [merge,hu,dot]
  | case2 j b v ih =>
    rw [valid] at hv
    obtain ⟨hs,hc,hd⟩ := ih (k := j.val) (by trivial) hv.2.2
    rw [merge]
    refine ⟨put_ok _ hv.1 hs, ?_, ?_⟩
    · simp [hc,Nat.mul_add]
    · intro x; simp only [put_dot,hd,dot]; ring
  | case3 i a u j b v hij ih =>
    rw [valid] at hu hv
    obtain ⟨hs,hc,hd⟩ := ih (k := j.val) (by rw [valid]; exact ⟨hij,hu.2⟩) hv.2.2
    rw [merge,if_pos hij]
    refine ⟨put_ok _ hv.1 hs, ?_, ?_⟩
    · simp [hc,Nat.mul_add]
    · intro x; simp only [put_dot,hd,dot]; ring
  | case4 i a u j b v h hij ih =>
    rw [valid] at hu hv
    obtain ⟨hs,hc,hd⟩ := ih hu.2.2 (by rw [valid]; exact ⟨hij,hv.2⟩)
    rw [merge,if_neg h,if_pos hij]
    refine ⟨by rw [valid]; exact ⟨hu.1,hu.2.1,hs⟩,hc,?_⟩
    intro x; simp only [dot,hd]; ring
  | case5 i a u j b v h g ih =>
    have e := le_antisymm (le_of_not_gt g) (le_of_not_gt h)
    subst j
    rw [valid] at hu hv
    obtain ⟨hs,hc,hd⟩ := ih hu.2.2 hv.2.2
    rw [merge,if_neg h,if_neg g]
    refine ⟨put_ok _ hu.1 hs, ?_, ?_⟩
    · simp [hc,Nat.mul_add]
    · intro x; simp only [put_dot,hd,dot]; ring

omit [DecidableEq K] in
lemma unchanged (x : Vector K n) (j : Fin n) (a : K)
    {t : Terms K n} (h : valid k t) (hj : j.val = k) :
    dot (x.set j a).get t = dot x.get t := by
  subst k
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨i,b⟩
    rw [valid] at h
    have ne : j.val ≠ i.val := ne_of_gt h.1
    rw [dot,dot,ih (widen h.2.2 h.1.le)]
    have e : (x.set j a).get i = x.get i := by
      change (x.set j a)[i.val] = x[i.val]
      simp [ne]
    rw [e]

omit [Field K] [DecidableEq K] in
lemma same (x : Vector K n) (j : Fin n) (a : K) : (x.set j a).get j = a := by
  change (x.set j a)[j.val] = a
  simp

def bounded (k : ℕ) (rs : List (Row K m n)) := ∀ r ∈ rs, valid k r.terms

structure Spec (k : ℕ) (rs : List (Row K m n)) (q : Report K m n) : Prop where
  perm : q.order.Perm (rs.map Row.idx)
  sound : ∀ x, q.answer = some x → holds rs x.get
  reject : q.answer = none → ∀ x, ¬ holds rs x
  cost : q.ops ≤ k * (2*k+3) * rs.length
  fast : staircase rs → q.ops ≤ 2 * nnz rs ∧
    ∃ s : List (Row K m n), s.Perm rs ∧ q.order = s.map Row.idx ∧ s.Pairwise (fun r t => lead t ≤ lead r)

lemma cleared {a b : K} {j : Fin n} {t : Terms K n} (ha : a ≠ 0)
    (ht : valid j.val t) (r : Row K m n) (hr : valid (j.val+1) r.terms)
    (hc : atCol j.val r = true) :
    let z := clearRow a b t r
    z.1.idx = r.idx ∧ valid j.val z.1.terms ∧ z.2 ≤ 2*j.val+3 ∧
    ∀ x, dot x ((j,a)::t) = b →
      (dot x z.1.terms = z.1.rhs ↔ dot x r.terms = r.rhs) := by
  rcases r with ⟨i,_|⟨⟨l,d⟩,u⟩,e⟩
  · simp [atCol] at hc
  simp [atCol] at hc
  have eq : l = j := Fin.ext hc
  subst l
  rw [valid] at hr
  obtain ⟨hs,hcost,hd⟩ := merged (d/a) u t hr.2.2 ht
  simp only [clearRow]
  refine ⟨trivial,hs,by rw [hcost]; have := size ht; omega,?_⟩
  intro x hx
  rw [hd,← hx,dot,dot]
  have eqn : d/a * a = d := div_mul_cancel₀ d ha
  rw [mul_add,← mul_assoc,eqn]
  constructor <;> intro h <;> linear_combination h

omit [Field K] [DecidableEq K] in
lemma spent (zs : List (Row K m n × ℕ)) (h : ∀ z ∈ zs, z.2 ≤ k) :
    (zs.map Prod.snd).sum ≤ k * zs.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have := ih (fun y hy => h y (by simp [hy]))
    have := h z (by simp)
    omega

omit [DecidableEq K] in
lemma top (r : Row K m n) (h : valid k r.terms) : lead r ≤ k := by
  rcases r with ⟨i,_|⟨⟨j,a⟩,u⟩,b⟩
  · exact Nat.zero_le _
  · rw [valid] at h; exact h.1

lemma budget {d e f l r : ℕ} (hd : d ≤ (2*k+3)*l)
    (he : e ≤ k*(2*k+3)*(l+r)) (hf : f ≤ 2*k+3) :
    d+e+f ≤ (k+1)*(2*(k+1)+3)*(l+r+1) := by
  calc
    _ ≤ (2*k+3)*l + k*(2*k+3)*(l+r) + (2*k+3) := by omega
    _ ≤ (k+1)*(2*k+3)*(l+r+1) := by
      nlinarith [Nat.zero_le ((2*k+3)*r), Nat.zero_le (k*(2*k+3))]
    _ ≤ _ := by gcongr; omega

lemma zeroCase (rs : List (Row K m n)) (h : bounded 0 rs) :
    Spec 0 rs (solve 0 rs) := by
  have empty : ∀ r ∈ rs, r.terms = [] := by
    intro r hr
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (size (h r hr)))
  rw [solve]
  refine ⟨.refl _, ?_, ?_, Nat.zero_le _, ?_⟩
  · intro x hx r hr
    simp only at hx
    split at hx
    · rename_i ha
      rw [empty r hr,dot]
      exact (of_decide_eq_true (List.all_eq_true.mp ha r hr)).symm
    · contradiction
  · intro hn x hx
    have ha : rs.all (fun r => decide (r.rhs = 0)) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      apply decide_eq_true
      simpa [empty r hr,dot] using (hx r hr).symm
    simp [ha] at hn
  · intro stair0
    refine ⟨Nat.zero_le _,rs,.refl _,rfl,?_⟩
    clear empty stair0
    induction rs with
    | nil => exact .nil
    | cons r rs ih =>
      rw [List.pairwise_cons]
      exact ⟨fun s hs => le_trans (top s (h s (by simp [hs]))) (Nat.zero_le _),
        ih (fun s hs => h s (by simp [hs]))⟩

lemma pivot (rs others rest : List (Row K m n)) (i : Fin m) (j : Fin n)
    (a b : K) (t : Terms K n)
    (h : bounded (j.val+1) rs)
    (ha : rs.filter (atCol j.val) = ⟨i,(j,a)::t,b⟩ :: others)
    (hp : (⟨i,(j,a)::t,b⟩ :: (others ++ rest)).Perm rs)
    (hr : bounded j.val rest) (sub : rest.Sublist rs)
    (ih : ∀ us : List (Row K m n), bounded j.val us → Spec j.val us (solve j.val us)) :
    let zs := others.map (clearRow a b t)
    let q := solve j.val (zs.map Prod.fst ++ rest)
    Spec (j.val+1) rs ⟨i :: q.order, q.answer.map (fun x => x.set j ((b - dot x.get t) / a)),
        (zs.map Prod.snd).sum + q.ops + (if q.answer.isSome then 2*t.length + 2 else 0)⟩ := by
  intro zs q
  have hv : valid (j.val+1) ((j,a)::t) := h ⟨i,(j,a)::t,b⟩ (hp.mem_iff.mp (by simp))
  rw [valid] at hv
  have hn := hv.2.1
  have ht := hv.2.2
  have hc (r) (mem : r ∈ others) :=
    cleared (b := b) hn ht r (h r (hp.mem_iff.mp (by simp [mem])))
      (List.mem_filter.mp (show r ∈ rs.filter (atCol j.val) by rw [ha]; simp [mem])).2
  let us := zs.map Prod.fst ++ rest
  have hu : bounded j.val us := by
    intro r mem
    rcases List.mem_append.mp mem with hm|hm
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      exact (hc s hs).2.1
    · exact hr r hm
  have spec : Spec j.val us q := ih us hu
  have equiv (x : Fin n → K) :
      holds rs x ↔ dot x ((j,a)::t) = b ∧ holds us x := by
    constructor
    · intro hx
      have eq : dot x ((j,a)::t) = b := hx ⟨i,(j,a)::t,b⟩ (hp.mem_iff.mp (by simp))
      refine ⟨eq,?_⟩
      intro r mem
      rcases List.mem_append.mp mem with hm|hm
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
        exact ((hc s hs).2.2.2 x eq).mpr (hx s (hp.mem_iff.mp (by simp [hs])))
      · exact hx r (sub.subset hm)
    · rintro ⟨eq,hx⟩ r mem
      rcases List.mem_cons.mp (hp.mem_iff.mpr mem) with rfl|hm
      · exact eq
      rcases List.mem_append.mp hm with ho|ho
      · exact ((hc r ho).2.2.2 x eq).mp (hx _ (List.mem_append_left _
          (List.mem_map_of_mem (f := Prod.fst) (List.mem_map_of_mem (f := clearRow a b t) ho))))
      · exact hx r (List.mem_append_right _ ho)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ids : us.map Row.idx = (others ++ rest).map Row.idx := by
      simp only [us,zs,List.map_append,List.map_map]
      congr 1
      apply List.map_congr_left
      intro r mem
      exact (hc r mem).1
    exact (List.Perm.cons i (ids ▸ spec.perm : q.order.Perm ((others ++ rest).map Row.idx))).trans
      (hp.map Row.idx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    apply (equiv _).mpr
    constructor
    · rw [dot,same,unchanged x j _ ht rfl,mul_div_cancel₀ _ hn,sub_add_cancel]
    · intro r mem
      rw [unchanged x j _ (hu r mem) rfl]
      exact spec.sound x hx r mem
  · intro hy x hx
    have eq : q.answer = none := by simpa using hy
    exact spec.reject eq x ((equiv x).mp hx).2
  · have bd : (zs.map Prod.snd).sum ≤ (2*j.val+3)*zs.length := by
      apply spent
      intro z hz
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hz
      exact (hc r mem).2.2.1
    have len : rs.length = zs.length + rest.length + 1 := by
      simpa [zs] using hp.length_eq.symm
    rw [len]
    apply budget bd
    · simpa [us] using spec.cost
    · have := size ht
      split <;> omega
  · intro stair
    have no := stair j.val
    rw [ha,List.length_cons] at no
    have nil : others = [] := List.length_eq_zero_iff.mp (by omega)
    have zu : zs = [] := by simp [zs,nil]
    have uu : us = rest := by simp [us,zu]
    have stair' : staircase us := by
      rw [uu]
      exact fun l => (sub.filter (atCol l)).length_le.trans (stair l)
    obtain ⟨cost,s,sp,ord,sorted⟩ := spec.fast stair'
    rw [uu] at cost sp
    rw [nil,List.nil_append] at hp
    constructor
    · have nz : nnz rs = t.length + 1 + nnz rest := by
        simpa [nnz] using (hp.map (fun r => r.terms.length)).sum_eq.symm
      simp only [zu,List.map_nil,List.sum_nil,nz]
      split <;> omega
    · refine ⟨_ :: s,(List.Perm.cons _ sp).trans hp,by simp [ord],?_⟩
      rw [List.pairwise_cons]
      exact ⟨fun r mem => (top r (hr r (sp.mem_iff.mp mem))).trans (Nat.le_succ _),sorted⟩

lemma correct (k : ℕ) (rs : List (Row K m n)) (h : bounded k rs) :
    Spec k rs (solve k rs) := by
  induction k generalizing rs with
  | zero => exact zeroCase rs h
  | succ k ih =>
    let rest := rs.filter (fun r => !(atCol k r))
    have hr : bounded k rest := by
      intro r mem
      obtain ⟨hm,hn⟩ := List.mem_filter.mp mem
      have hv := h r hm
      rcases r with ⟨i,_|⟨⟨j,a⟩,u⟩,b⟩
      · trivial
      · simp [atCol] at hn
        rw [valid] at hv ⊢
        exact ⟨by omega,hv.2⟩
    have hp : (rs.filter (atCol k) ++ rest).Perm rs := List.filter_append_perm _ _
    rw [solve]
    cases ha : rs.filter (atCol k) with
    | nil =>
      rw [ha,List.nil_append] at hp
      have eq : rest = rs := List.Sublist.eq_of_length (List.filter_sublist) hp.length_eq
      rw [eq] at hr
      have s := ih rs hr
      change Spec (k+1) rs (solve k rest)
      rw [eq]
      refine ⟨s.perm,s.sound,s.reject,s.cost.trans ?_,s.fast⟩
      gcongr <;> omega
    | cons p others =>
      have hc := (List.mem_filter.mp (show p ∈ rs.filter (atCol k) by rw [ha]; simp)).2
      rcases p with ⟨i,_|⟨⟨j,a⟩,t⟩,b⟩
      · simp [atCol] at hc
      · simp [atCol] at hc
        subst k
        rw [ha,List.cons_append] at hp
        exact pivot rs others rest i j a b t h ha hp hr List.filter_sublist ih

end SparseProof

theorem OMA.solution : type_of% @OMA.S_mo_100350_c2.main := by
  intro K _ _ m n A b h rs q
  have hv : SparseProof.bounded n rs := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact h i
  have s : SparseProof.Spec n rs q := SparseProof.correct n rs hv
  refine ⟨?_,?_,?_,s.fast⟩
  · simpa [rs,Function.comp_def] using s.perm
  · cases eq : q.answer with
    | none =>
      rintro ⟨x,hx⟩
      apply s.reject eq x
      intro r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact hx i
    | some x =>
      intro i
      exact s.sound x eq _ (List.mem_map_of_mem (f := fun i => (⟨i,A i,b i⟩ : Row K m n))
        (List.mem_finRange i))
  · simpa [rs] using s.cost
