import OMAStatements.S_mo_488172_c2
open OMA.S_mo_488172_c2 CelticTransfer CelticSquare Polynomial
noncomputable section
namespace CelticProof
variable {α : Type} [DecidableEq α]

private theorem flatSum {A M : Type} [AddMonoid M] (l : List A) (f : A → List M) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l <;> simp_all

private theorem flatLen {A B : Type} (l : List A) (f : A → List B) (m : ℕ)
    (h : ∀ x ∈ l, (f x).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), List.length_cons, Nat.add_mul, one_mul, add_comm]

private theorem numAux (k : ℕ) (t : List α) (h : t.length < k) :
    (pairingsAux k t).length = matchingCount t.length := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    match t with
    | [] => simp [pairingsAux, matchingCount]
    | [a] => simp [pairingsAux, matchingCount]
    | a :: c :: xs =>
      simp only [List.length_cons] at h ⊢
      rw [pairingsAux, matchingCount]
      apply flatLen (c :: xs)
      intro b hb
      rw [List.length_map, ih _ (by rw [List.length_erase_of_mem hb, List.length_cons]; omega),
        List.length_erase_of_mem hb, List.length_cons, Nat.add_sub_cancel]

theorem total (ts : List (List α)) :
    (configurations ts).length = (ts.map fun t => matchingCount t.length).prod := by
  induction ts with
  | nil => simp [configurations]
  | cons t ts ih =>
    rw [configurations, List.map_cons, List.prod_cons, ← ih,
      ← numAux (t.length+1) t (by omega)]
    apply flatLen
    intros
    exact List.length_map _

theorem squareTotal (n : ℕ) : (configurations (tiles n)).length = 3^(n*n) := by
  rw [total, (List.map_eq_replicate_iff (l := tiles n) (f := fun t => matchingCount t.length) (b := 3)).mpr (by
    intro x hx
    simp [tiles] at hx
    obtain ⟨i,rfl⟩ := hx
    rfl), List.prod_replicate]
  congr 1
  exact List.length_ofFn

private def test (f : Wiring α → ℕ[X]) : Table α →+ ℕ[X] where
  toFun d := d.sum fun u a => a * f u
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

omit [DecidableEq α] in
@[simp] private theorem onSingle (f : Wiring α → ℕ[X]) (w : Wiring α) (a : ℕ[X]) :
    test f (Finsupp.single w a) = a * f w :=
  Finsupp.sum_single_index (a := w) (b := a) (h := fun u c => c * f u) (zero_mul _)

private def paths (b : Finset α) (γ : Wiring α) (ts : List (List α)) (w : Wiring α) :=
  ((configurations ts).map fun ps => (X : ℕ[X]) ^ score b γ w ps).sum

private theorem scan (b : Finset α) (γ : Wiring α) (ts : List (List α)) (d : Table α) :
    test (fun u => X ^ boundaryCount b γ u) (ts.foldl step d) =
      test (paths b γ ts) d := by
  induction ts generalizing d with
  | nil => unfold paths; simp [configurations, score]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, step, Finsupp.sum, map_sum]
    change _ = ∑ w ∈ d.support, d w * paths b γ (t::ts) w
    apply Finset.sum_congr rfl
    intro w _
    rw [map_list_sum, paths, configurations, List.map_flatMap, flatSum, ← List.sum_map_mul_left]
    simp only [List.map_map, Function.comp_def, onSingle, score, pow_add, mul_assoc]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [List.sum_map_mul_left]
    rfl

theorem formula (b : Finset α) (γ w : Wiring α) (ts : List (List α)) :
    law b γ w ts = paths b γ ts w := by
  exact (scan b γ ts (Finsupp.single w 1)).trans ((onSingle ..).trans (one_mul _))

theorem coeffLaw (b : Finset α) (γ w : Wiring α) (ts : List (List α)) (g : ℕ) :
    (law b γ w ts).coeff g =
      ((configurations ts).filter (fun ps => score b γ w ps = g)).length := by
  rw [formula, paths]
  induction configurations ts with
  | nil => simp
  | cons p ps ih =>
    by_cases h : score b γ w p = g <;> simp [coeff_X_pow, h, ih, Ne.symm, Nat.add_comm]

theorem mass (n : ℕ) : (distribution n).eval 1 = 3^(n*n) := by
  rw [distribution, formula, paths, ← squareTotal]
  induction configurations (tiles n) with
  | nil => simp
  | cons p ps ih => simp [ih, Nat.add_comm]

private theorem fixed (u : Wiring α) (p : List (α × α)) (i : α) (h : u i = i) :
    (install u p).2 i = i := by
  induction p generalizing u with
  | nil => exact h
  | cons a ps ih =>
    simp only [install]
    apply ih
    by_cases ha : i = a.1
    · simp [splice, ha]
    by_cases hb : i = a.2
    · simp [splice, ← hb, ha]
    simp [splice, h, ha, hb]

private theorem localEffect (k : ℕ) (t : List α) (p : List (α × α))
    (hp : p ∈ pairingsAux k t) (u : Wiring α) (i : α) :
    (i ∈ t → (install u p).2 i = i) ∧
    (i ∉ t → u i ∉ t → (install u p).2 i = u i) := by
  induction k generalizing t p u with
  | zero => simp [pairingsAux] at hp
  | succ k ih =>
    cases t with
    | nil =>
      simp [pairingsAux] at hp
      simp [hp, install]
    | cons a xs =>
      simp only [pairingsAux, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨b,hb,q,hq,rfl⟩ := hp
      have H := ih (xs.erase b) q hq (splice u (a,b))
      simp only [install]
      constructor
      · intro hi
        by_cases ha : i = a
        · apply fixed; simp [splice, ha]
        by_cases he : i = b
        · apply fixed; simp [splice, ha, ← he]
        exact H.1 ((List.mem_erase_of_ne he).mpr ((List.mem_cons.mp hi).resolve_left ha))
      · intro hi hu
        simp only [List.mem_cons, not_or] at hi hu
        have he : i ≠ b := fun h => hi.2 (h ▸ hb)
        have hf : u i ≠ b := fun h => hu.2 (h ▸ hb)
        have hs : splice u (a,b) i = u i := by simp [splice, hi.1, he, hu.1, hf]
        rw [H.2 (fun h => hi.2 (List.mem_of_mem_erase h)) (by
          rw [hs]; exact fun h => hu.2 (List.mem_of_mem_erase h)), hs]

omit [DecidableEq α] in
private theorem source {A : Type} (l : List A) (f : A → Table α) (v : Wiring α)
    (h : v ∈ (l.map f).sum.support) : ∃ a ∈ l, v ∈ (f a).support := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with ha | hl
    · exact ⟨a, by simp, ha⟩
    obtain ⟨x,hx,hv⟩ := ih hl
    exact ⟨x, by simp [hx], hv⟩

private theorem invariant (w : Wiring α) (ts : List (List α)) (v : Wiring α)
    (hv : v ∈ (table w ts).support) (i : α) :
    (i ∈ ts.flatten → v i = i) ∧
    (i ∉ ts.flatten → w i ∉ ts.flatten → v i = w i) := by
  classical
  induction ts using List.reverseRecOn generalizing v with
  | nil =>
    have he : v = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
    simp [he]
  | append_singleton ts t ih =>
    rw [table, List.foldl_append, List.foldl_cons, List.foldl_nil, step] at hv
    obtain ⟨u,hu,hv'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hv)
    obtain ⟨p,hp,hv''⟩ := source _ _ _ hv'
    have he : v = (install u p).2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hv'')
    subst v
    have H := ih u hu
    have K := localEffect (t.length+1) t p hp u i
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append, not_or]
    constructor
    · rintro (h | h)
      · exact fixed u p i (H.1 h)
      · exact K.1 h
    · intro hi hw
      have e := H.2 hi.1 hw.1
      exact (K.2 hi.2 (by rw [e]; exact hw.2)).trans e

theorem bound [Fintype α] (w : Wiring α) (ts : List (List α)) :
    (table w ts).support.card ≤ Fintype.card α ^ (frontier w ts).card := by
  classical
  let f : ↥(table w ts).support → (↥(frontier w ts) → α) := fun v i => v.val i.val
  have inj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    have U := invariant w ts u.val u.property i
    have V := invariant w ts v.val v.property i
    by_cases hi : i ∈ ts.flatten
    · exact (U.1 hi).trans (V.1 hi).symm
    by_cases hw : w i ∈ ts.flatten
    · exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hw⟩⟩
    exact (U.2 hi hw).trans (V.2 hi hw).symm
  simpa only [Fintype.card_fun, Fintype.card_coe] using Fintype.card_le_of_injective f inj

open Side
variable {n : ℕ}

private def idx (r c : Fin n) : ℕ := c.val + n * r.val

private theorem inside (k : ℕ) (i : Port n) :
    i ∈ ((tiles n).take k).flatten ↔
    ∃ r c : Fin n, idx r c < k ∧ i ∈ tile r c := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨t,ht,hi⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
    simp only [tiles, List.length_take, List.length_ofFn, lt_min_iff] at hj
    let a : Fin (n*n) := ⟨j,hj.2⟩
    let rc : Cell n := finProdFinEquiv.symm a
    refine ⟨rc.1,rc.2,?_,?_⟩
    · change (finProdFinEquiv rc).val < k
      rw [show finProdFinEquiv rc = a from Equiv.apply_symm_apply _ _]
      exact hj.1
    · rw [List.getElem_take] at hi
      unfold tiles at hi
      rw [List.getElem_ofFn] at hi
      exact hi
  · rintro ⟨r,c,h,hi⟩
    refine ⟨tile r c, ?_, hi⟩
    let a := finProdFinEquiv (r,c)
    have ha : a.val < k := h
    have hj : a.val < ((tiles n).take k).length := by
      simpa only [tiles, List.length_take, List.length_ofFn, lt_min_iff] using And.intro ha a.isLt
    apply List.mem_iff_getElem.mpr
    refine ⟨a.val,hj,?_⟩
    rw [List.getElem_take]
    unfold tiles
    rw [List.getElem_ofFn]
    change tile (finProdFinEquiv.symm a : Cell n).1 (finProdFinEquiv.symm a : Cell n).2 = _
    simp [a]

private theorem cellMem (k : ℕ) (r c : Fin n) (d : Side) :
    tilePort r c d ∈ ((tiles n).take k).flatten ↔ idx r c < k := by
  rw [inside]
  cases d <;> simp [tile, tilePort]

private theorem rimOut (k : ℕ) (d : Side) (i : Fin n) :
    rim d i ∉ ((tiles n).take k).flatten := by
  rw [inside]
  simp [tile, tilePort, rim]

private theorem near (k : ℕ) (r c : Fin n) (d : Side)
    (h : initial (tilePort r c d) ∈ ((tiles n).take k).flatten) :
    idx r c < k + n := by
  have hn := c.isLt
  cases d <;> unfold tilePort at h <;> rw [initial] at h <;> split at h <;>
    simp only [rimOut, cellMem, idx, prev, CelticSquare.next, Nat.mul_add, Nat.mul_one,
      Nat.mul_sub] at h <;> unfold idx <;> omega

private abbrev cut (n k : ℕ) := CelticTransfer.frontier initial ((tiles n).take k)

private theorem cutMem [Fintype α] (w : Wiring α) (ts : List (List α)) (i : α)
    (h : i ∈ CelticTransfer.frontier w ts) :
    i ∉ ts.flatten ∧ w i ∈ ts.flatten := (Finset.mem_filter.mp h).2

private theorem rangeAtCut (k : ℕ) (r c : Fin n) (d : Side)
    (h : tilePort r c d ∈ cut n k) :
    k ≤ idx r c ∧ idx r c < k + n := by
  obtain ⟨hout,hin⟩ := cutMem initial ((tiles n).take k) (tilePort r c d) h
  exact ⟨le_of_not_gt (fun hh => hout ((cellMem k r c d).mpr hh)), near k r c d hin⟩

-- Keep rim terminals separately. A tile on the cut is identified by
-- its direction and its offset from the first unprocessed cell.
private def encode (n k : ℕ) : ↥(cut n k) → Terminal n ⊕ Terminal n
  | ⟨.inr p,_⟩ => .inr p
  | ⟨.inl ((r,c),d),h⟩ => .inl (d, ⟨idx r c - k, by
      have := rangeAtCut k r c d h
      omega⟩)

private theorem cutSize (n k : ℕ) : (cut n k).card ≤ 8*n := by
  have hi : Function.Injective (encode n k) := by
    rintro ⟨(⟨⟨r,c⟩,d⟩|p),h⟩ ⟨(⟨⟨s,t⟩,e⟩|q),g⟩ he <;>
      simp only [encode, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Fin.mk.injEq, reduceCtorEq, Subtype.mk.injEq] at he ⊢
    · have H := rangeAtCut k r c d h
      have G := rangeAtCut k s t e g
      have eq : idx r c = idx s t := by omega
      have E : (r,c) = (s,t) := finProdFinEquiv.injective (Fin.ext eq)
      exact ⟨Prod.mk.inj E, he.1⟩
    · exact he
  have h := Fintype.card_le_of_injective (encode n k) hi
  have hs : Fintype.card Side = 4 := (Fintype.card_congr sideIndex).trans (Fintype.card_fin _)
  simp only [Fintype.card_coe, Terminal, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, hs] at h
  omega

theorem squareBound (n k : ℕ) : (table initial ((tiles n).take k)).support.card ≤
    (4*n*n + 4*n) ^ (8*n) := by
  apply (bound initial ((tiles n).take k)).trans
  have hs : Fintype.card Side = 4 := (Fintype.card_congr sideIndex).trans (Fintype.card_fin _)
  have hp : Fintype.card (Port n) = 4*n*n + 4*n := by
    simp only [Port, Cell, Terminal, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hs]
    ring
  rw [hp]
  have h := cutSize n k
  change _ ^ (cut n k).card ≤ _
  by_cases hn : n = 0
  · rw [show (cut n k).card = 8*n by omega]
  exact Nat.pow_le_pow_right (by positivity) h

end CelticProof
open CelticProof

theorem OMA.solution : type_of% @OMA.S_mo_488172_c2.main := by
  refine ⟨?_, mass, ?_, ?_, squareBound⟩
  · intro n g
    rw [distribution, coeffLaw, squareTotal, Nat.cast_pow, Nat.cast_ofNat]
  · intro α _ b γ w ts g
    exact ⟨coeffLaw b γ w ts g, total ts⟩
  · intro α _ _ w ts
    exact bound w ts
