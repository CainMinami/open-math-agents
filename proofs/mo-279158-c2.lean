import OMAStatements.S_mo_279158_c2

/-!
Each occurrence is a vertex. A clique of size m selects a consistent literal
from every clause. Two other positions in its own clause and at most two
opposite occurrences account for all missing neighbors. Every cut therefore
has at most 1 + 16n unions. The simulation replaces unused record reads
with zero and uses two formula lookups per adjacency test.
-/

namespace OMA.S_mo_279158_c2
open Finset Filter
open scoped Classical
noncomputable section
variable {m : ℕ}

def reduction (F : Formula m) : Graph m where
  Adj x y := x.1 ≠ y.1 ∧ ¬ Opp F x y
  symm := by
    constructor
    intro x y h
    exact ⟨Ne.symm h.1, fun e => h.2 ⟨e.1.symm, Ne.symm e.2⟩⟩
  loopless := by exact ⟨fun _ h => h.1 rfl⟩

lemma degreeBound (F : Formula m) (h : Bounded F) : CoFour (reduction F) := by
  intro x
  let A := (univ.erase x.2).image (fun j => (x.1,j))
  let B := univ.filter fun y => F y = ((F x).1, !(F x).2)
  have ha : A.card ≤ 2 := by
    apply card_image_le.trans
    simp [card_erase_of_mem]
  have hb : B.card ≤ 2 := h _ _
  apply le_trans _ ((card_union_le A B).trans (Nat.add_le_add ha hb))
  apply card_le_card
  intro y hy
  obtain ⟨_, hne, hn⟩ := mem_filter.mp hy
  apply mem_union.mpr
  by_cases e : x.1 = y.1
  · left
    exact mem_image.mpr ⟨y.2, mem_erase.mpr ⟨fun he => hne (Prod.ext e.symm he),
      mem_univ _⟩, Prod.ext e rfl⟩
  · right
    have ho : Opp F x y := by_contra fun no => hn ⟨e, no⟩
    refine mem_filter.mpr ⟨mem_univ _, Prod.ext ho.1.symm ?_⟩
    change (F y).2 = !(F x).2
    have hh := ho.2
    cases hx : (F x).2 <;> cases hy' : (F y).2 <;> simp_all

lemma correct (F : Formula m) : Clique (reduction F) m ↔ Sat F := by
  constructor
  · rintro ⟨s, hs, hp⟩
    have hi : Set.InjOn Prod.fst (↑s : Set (V m)) := by
      intro x hx y hy e
      exact Classical.byContradiction fun ne => (hp hx hy ne).1 e
    have hall : s.image Prod.fst = univ := by
      apply eq_univ_of_card
      rw [card_image_iff.mpr hi, hs, Fintype.card_fin]
    let a := fun v : Fin (3*m) => decide (∃ y ∈ s, F y = (v,true))
    refine ⟨a, fun i => ?_⟩
    obtain ⟨⟨u,j⟩, hx, rfl⟩ := mem_image.mp (hall.symm ▸ mem_univ i :
      i ∈ s.image Prod.fst)
    refine ⟨j, ?_⟩
    let x : V m := (u,j)
    change a (F x).1 = (F x).2
    cases he : (F x).2
    · apply decide_eq_false
      rintro ⟨y, hy, eq⟩
      have ho : Opp F x y := ⟨(congrArg Prod.fst eq).symm, by rw [he, eq]; simp⟩
      exact (hp hx hy (show x ≠ y from fun e => ho.2 (congrArg (fun z => (F z).2) e))).2 ho
    · exact decide_eq_true ⟨x, hx, Prod.ext rfl he⟩
  · rintro ⟨a, h⟩
    choose j hj using h
    let g := fun i => (i,j i)
    refine ⟨univ.image g, ?_, ?_⟩
    · rw [card_image_of_injective _ (show Function.Injective g from
        fun _ _ e => congrArg Prod.fst e), card_univ, Fintype.card_fin]
    · intro x hx y hy ne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨l, _, rfl⟩ := mem_image.mp hy
      refine ⟨fun e => ne (congrArg g e), fun ho => ho.2 ?_⟩
      exact (hj i).symm.trans ((congrArg a ho.1).trans (hj l))

lemma cutBound (G : Graph m) (h : CoFour G) (s : Finset (V m)) :
    cut G s ≤ 2^K m := by
  let N := fun x => sᶜ.filter fun y => G.Adj x y
  let C := fun x => (sᶜ \ N x).powerset.image (fun t => sᶜ \ t)
  have hc : ∀ x ∈ s, (C x).card ≤ 16 := by
    intro x hx
    have hd : (sᶜ \ N x).card ≤ 4 := by
      apply le_trans _ (h x)
      apply card_le_card
      intro y hy
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_univ _, fun e => mem_compl.mp hy (e.symm ▸ hx),
        fun e => hn (mem_filter.mpr ⟨hy,e⟩)⟩
    apply card_image_le.trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) (1 + 16 * (3*m)))
  have sub : (s.powerset.image fun a => a.biUnion N) ⊆ insert ∅ (s.biUnion C) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rcases a.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨x, mem_powerset.mp ha hx, ?_⟩)
    refine mem_image.mpr ⟨sᶜ \ a.biUnion N, mem_powerset.mpr ?_, ?_⟩
    · intro y hy
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun e =>
        (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,e⟩)⟩
    · apply Finset.ext; intro y
      have hsub : y ∈ a.biUnion N → y ∈ sᶜ := by
        intro hy
        obtain ⟨z,_,hz⟩ := mem_biUnion.mp hy
        exact (mem_filter.mp hz).1
      constructor
      · intro hy
        by_contra hn
        exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hn⟩)
      · intro hy
        exact mem_sdiff.mpr ⟨hsub hy, fun e => (mem_sdiff.mp e).2 hy⟩
  apply (card_le_card sub).trans
  have hs : s.card ≤ 3*m := by
    simpa [V, Nat.mul_comm] using card_le_univ s
  have hsum := (card_biUnion_le (s := s) (t := C)).trans (sum_le_sum hc)
  simp only [sum_const, smul_eq_mul] at hsum
  have hu := card_insert_le (∅ : Finset (V m)) (s.biUnion C)
  omega

lemma treeBound (G : Graph m) (h : CoFour G) (s : Finset (V m)) :
    Tree G (K m) s := by
  induction s using Finset.induction_on with
  | empty => exact .leaf _ (by simp) (cutBound G h _)
  | @insert x s hx ih =>
    rw [← singleton_union]
    exact .join _ _ (by simpa using hx) (.leaf _ (by simp) (cutBound G h _)) ih
      (cutBound G h _)


def translate : Instr → Instr
  | .store i (.record _ _) pc => .store i (.const 0) pc
  | other => other

lemma simulate (F : Formula m) (p : Program) (fuel pc : ℕ) (a : Mem) :
    run (p.map translate) (compatible F) (literal F) fuel pc a =
    run p (matrix (reduction F)) (fun _ _ _ _ => 0) fuel pc a := by
  have eq : compatible F = matrix (reduction F) := by
    funext i j u v
    unfold compatible matrix
    cases lookupV m i j <;> cases lookupV m u v <;> simp [reduction]
    have same (P : Prop) (d e : Decidable P) :
        @ite ℕ P d 1 0 = @ite ℕ P e 1 0 := by rw [Subsingleton.elim d e]
    exact same _ _ _
  rw [eq]
  induction fuel generalizing pc a with
  | zero => rfl
  | succ fuel ih =>
    rw [run, run, List.getElem?_map]
    cases p[pc]? with
    | none => rfl
    | some ins =>
      cases ins with
      | halt => rfl
      | branch => exact ih _ _
      | store i op pc' => cases op <;> exact ih _ _

lemma transfer (p : Program) (f : ℕ → ℕ) (c : ℕ) (h : Solves p f c) :
    ∃ q : Program, ∀ m (F : Formula m), Bounded F →
      run q (compatible F) (literal F) (f (K m) * (3*m+1)^c) 0 (init m m) =
        some (decide (Sat F)) := by
  refine ⟨p.map translate, fun m F hf => ?_⟩
  have hd := degreeBound F hf
  rw [simulate, h m (reduction F) m (K m) (by omega) hd (treeBound _ hd _)]
  simp [correct F]

lemma logBound (m : ℕ) : 2^(K m) ≤ 2 * (1 + 16 * (3*m)) := by
  by_cases h : m = 0
  · subst m
    decide
  have lt : 2^(K m).pred < 1 + 16 * (3*m) :=
    Nat.pow_pred_clog_lt_self (by decide) (by omega)
  calc
    _ ≤ 2^((K m).pred + 1) := Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
    _ ≤ _ := by rw [pow_succ]; omega

lemma polynomial (a b c : ℕ) :
    Subexp (fun m => a * 2^(b * K m) * (3*m+1)^c) := by
  intro d
  let e := 1 + 2*b + 2*c
  have hl := tendsto_pow_const_div_const_pow_of_one_lt (e*d) (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 98,
    hl.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with m ha hm ht
  have hpow : m^(e*d) ≤ 2^m := by
    have hh : (m:ℝ)^(e*d) / 2^m < 1 := ht
    rw [div_lt_iff₀ (by positivity), one_mul] at hh
    exact_mod_cast hh.le
  have hk : 2^(K m) ≤ m^2 := (logBound m).trans (by nlinarith)
  have hn : 3*m+1 ≤ m^2 := by nlinarith
  apply le_trans _ hpow
  rw [pow_mul m e d]
  apply Nat.pow_le_pow_left _ d
  change a * 2^(b * K m) * (3*m+1)^c ≤ m^(1 + 2*b + 2*c)
  rw [pow_add, pow_add, pow_one, pow_mul m 2 b, pow_mul m 2 c, Nat.mul_comm b (K m), pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.pow_le_pow_left hk b))
    (Nat.pow_le_pow_left hn c)

lemma doubleExp : ¬ Subexp (fun m => 2^(2^(K m) : ℕ)) := by
  intro h
  obtain ⟨m, hm⟩ := (h 1).exists
  simp only [pow_one] at hm
  have hh : 1 + 16 * (3*m) ≤ 2^(K m) := Nat.le_pow_clog (by decide) _
  exact (not_lt_of_ge hm) (Nat.pow_lt_pow_right (by decide) (by omega))

end
end OMA.S_mo_279158_c2

open OMA.S_mo_279158_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_279158_c2.main := by
  refine ⟨transfer, ?_, logBound, doubleExp⟩
  rintro eth ⟨p,a,b,c,h⟩
  obtain ⟨q,hq⟩ := transfer p _ c h
  exact eth ⟨q, _, polynomial a b c, hq⟩
