import OMAStatements.S_oeis_a275917_c2
import Mathlib

/-!
Use complementary Boolean words to mark the two sequences of coordinates
and the two diagonal sequences. A second substitution describes the gaps
between missing diagonals. Applying it twice also describes the gaps
between missing coordinates. The board invariant then determines both minima.
-/
open OMA.S_oeis_a275917_c2 OMA.S_oeis_a275917_c2.Letter in
theorem OMA.solution : type_of% @OMA.S_oeis_a275917_c2.main := by
  let H : Letter → List Letter
    | three => [six,five]
    | five => [six,six,five]
    | six => [six,three,six,five]
  let J := fun w : List Letter => three :: w.flatMap H
  let S := fun w : List Letter => w.flatMap substWord
  have conjH (w : List Letter) : J (S w) ++ [six,five,six] = S (J w) := by
    have aux (l : List Letter) : (l.flatMap substWord).flatMap H ++ [six,five,six] =
        [six,five,six] ++ (l.flatMap H).flatMap substWord := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.flatMap_cons, List.flatMap_append, List.append_assoc, ih,
          List.flatMap_cons, List.flatMap_append]
        cases a <;> rfl
    unfold J S
    rw [List.cons_append, aux]
    rfl
  have below (k : ℕ) : ∃ a l, gen k ++ (a :: l) = J (gen k) := by
    induction k with
    | zero => exact ⟨six,[five],rfl⟩
    | succ k ih =>
      obtain ⟨a,l,e⟩ := ih
      have he := conjH (gen k)
      rw [← e] at he
      unfold S at he
      rw [List.flatMap_append, List.flatMap_cons] at he
      let z := substWord a ++ l.flatMap substWord
      change J (gen (k+1)) ++ [six,five,six] = gen (k+1) ++ z at he
      have len : 4 ≤ z.length := by
        unfold z
        rw [List.length_append]
        have : 4 ≤ (substWord a).length := by cases a <;> decide
        omega
      have lt : (gen (k+1)).length < (J (gen (k+1))).length := by
        have hh := congrArg List.length he
        simp only [List.length_append, List.length_cons, List.length_nil] at hh
        omega
      have hp : gen (k+1) <+: J (gen (k+1)) :=
        (List.isPrefix_append_of_length lt.le).mp (show gen (k+1) <+: J (gen (k+1)) ++
          [six,five,six] from ⟨z, he.symm⟩)
      obtain ⟨b,hb⟩ := hp
      cases b with
      | nil => simp at hb; rw [← hb] at lt; omega
      | cons a b => exact ⟨a,b,hb⟩
  have grow (k : ℕ) : gen k <+: gen (k+1) := by
    induction k with
    | zero => exact ⟨[six,five,six],rfl⟩
    | succ k ih => exact ih.flatMap substWord
  let dx := fun a => dy a - dm a
  let dp := fun a => dy a + dx a
  let block := fun (b : Bool) (n : ℕ) => List.replicate (n-1) (!b) ++ [b]
  let path := fun (b : Bool) (d : Letter → ℕ) (w : List Letter) =>
    w.flatMap (fun a => block b (d a))
  have jM (w) : path true dm (J w) = path false dp w ++ [true] := by
    have aux (l : List Letter) : true :: path true dm (l.flatMap H) =
        path false dp l ++ [true] := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        unfold path at *
        rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons (f := fun t => block false (dp t)),
          List.append_assoc, ← ih]
        cases a <;> rfl
    exact aux w
  have yrun (w : List Letter) : (S w).map dy ++ [2] = 2 :: w.flatMap run := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      unfold S at *
      rw [List.flatMap_cons, List.map_append, List.append_assoc, ih]
      cases a <;> rfl
  have jX (w : List Letter) : path true dx (J (J w) ++ [six]) =
      path false dy (S w) ++ [true,false,true,true,false,true] := by
    let G : Letter → List ℕ
      | three => [3]
      | five => [2,3]
      | six => [3,3]
    have aux (l : List Letter) : path true dx (l.flatMap H ++ [six]) =
        [false] ++ (l.flatMap G).flatMap (block false) ++ [true] := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        unfold path at *
        rw [List.flatMap_cons, List.append_assoc, List.flatMap_append, ih,
          List.flatMap_cons, List.flatMap_append]
        cases a <;> simp only [List.append_assoc] <;> rfl
    have aux2 (l : List Letter) : (J l).flatMap G = l.flatMap run ++ [3] := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        change [3] ++ (H a ++ l.flatMap H).flatMap G = (run a ++ l.flatMap run) ++ [3]
        rw [List.flatMap_append, List.append_assoc (run a), ← ih]
        cases a <;> rfl
    have h := congrArg (List.flatMap (block false)) (yrun w)
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_map] at h
    change path false dy (S w) ++ [true,false] = [true,false] ++ (w.flatMap run).flatMap (block false) at h
    change true :: path true dx ((J w).flatMap H ++ [six]) = _
    rw [aux, aux2, List.flatMap_append]
    rw [show [true,false,true,true,false,true] = [true,false] ++ [true,true,false,true] from rfl,
      ← List.append_assoc (path false dy (S w)), h]
    simp only [List.append_assoc]
    rfl
  let total := fun (d : Letter → ℕ) (p : List Letter) => (p.map d).sum
  have add (d) (p : List Letter) (a) : total d (p ++ [a]) = total d p + d a := by
    simp [total]
  have len (b d p) (hd : ∀ a, 0 < d a) : (path b d p).length = total d p := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      change (block b (d a) ++ path b d p).length = d a + total d p
      rw [List.length_append, ih]
      simp only [block, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      have := hd a
      omega
  let inv := fun (W : List Bool) (x y : ℕ) (s : Finset ℕ) => 0 ∈ s ∧
    ∀ i, i+1 ∈ s ↔ (i < x ∧ W[i]? = some true) ∨ (i < y ∧ W[i]? = some false)
  have mark (W L : List Bool) (b : Bool) (x d : ℕ) (hx : L.length = x) (hd : 0 < d)
      (hp : L ++ block b d <+: W) (i : ℕ) (hi : x ≤ i) (hj : i < x+d) :
      W[i]? = some (if i+1 = x+d then b else !b) := by
    obtain ⟨z,rfl⟩ := hp
    rw [List.getElem?_append_left (by
      simp only [block, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega), List.getElem?_append_right (by omega), hx]
    unfold block
    split
    · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, show i-x-(d-1) = 0 by omega]
      rfl
    · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega)]
      simp [show i-x < d-1 by omega]
  have step (W : List Bool) (u v : Letter → ℕ) (p : List Letter) (a : Letter)
      (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t)
      (h1 : path true u (p ++ [a]) <+: W) (h2 : path false v (p ++ [a]) <+: W)
      (gap : total u p + u a ≤ total v p + 1)
      (s : Finset ℕ) (hs : inv W (total u p) (total v p) s) :
      mex s = total u (p ++ [a]) ∧
      inv W (total u (p ++ [a])) (total v (p ++ [a]))
        (insert (total u (p ++ [a])) (insert (total v (p ++ [a])) s)) := by
    rw [add, add]
    have m1 := mark W (path true u p) true _ _ (len _ _ _ hu) (hu a) (by
      simpa [path] using h1)
    have m2 := mark W (path false v p) false _ _ (len _ _ _ hv) (hv a) (by
      simpa [path] using h2)
    have up := hu a
    have vp := hv a
    constructor
    · have miss : total u p + u a ∉ s := by
        let i := total u p + u a - 1
        have ei : i+1 = total u p + u a := by unfold i; omega
        have h := m1 i (by omega) (by omega)
        rw [if_pos ei] at h
        rw [← ei, hs.2, h]
        simp [show ¬i < total u p by omega]
      have ne : {n : ℕ | n ∉ s}.Nonempty := ⟨_,miss⟩
      apply le_antisymm (Nat.sInf_le (s := {n : ℕ | n ∉ s}) miss)
      have lower (n : ℕ) (hn : n ∈ {n : ℕ | n ∉ s}) : total u p + u a ≤ n := by
        change n ∉ s at hn
        cases n with
        | zero => exact (hn hs.1).elim
        | succ i =>
          by_contra! h
          apply hn
          rw [hs.2]
          by_cases hi : i < total u p
          · have pref : ∃ t, W[i]? = some t := by
              obtain ⟨z, hz⟩ := h1
              have hh := congrArg List.length hz
              rw [List.length_append, len _ _ _ hu, add] at hh
              exact ⟨W[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
            obtain ⟨(_|_),e⟩ := pref
            · exact Or.inr ⟨by omega,e⟩
            · exact Or.inl ⟨hi,e⟩
          · exact Or.inr ⟨by omega, by rw [m1 i (by omega) (by omega), if_neg (by omega)]; rfl⟩
  
      exact lower _ (Nat.sInf_mem ne)
    · refine ⟨by simp [hs.1], fun i => ?_⟩
      rw [Finset.mem_insert, Finset.mem_insert, hs.2]
      have growB (b : Bool) (x d : ℕ) (hd : 0 < d)
          (h : x ≤ i → i < x+d → W[i]? = some (if i+1 = x+d then b else !b)) :
          (i < x+d ∧ W[i]? = some b) ↔ i+1 = x+d ∨ (i < x ∧ W[i]? = some b) := by
        by_cases lo : i < x
        · simp [lo, show i < x+d by omega, show i+1 ≠ x+d by omega]
        by_cases hi : i < x+d
        · rw [h (by omega) hi]
          cases b <;> by_cases he : i+1 = x+d <;> simp [hi,lo,he]
        simp [hi,lo,show i+1 ≠ x+d by omega]
      rw [growB true _ _ up (m1 i), growB false _ _ vp (m2 i)]
      tauto
  have xy (p : List Letter) : total dx p + total dm p = total dy p ∧
      total dx p + total dy p = total dp p := by
    induction p with
    | nil => exact ⟨rfl,rfl⟩
    | cons a p ih =>
      have e (d) : total d (a :: p) = d a + total d p := rfl
      simp only [e]
      have h : dx a + dm a = dy a := by cases a <;> decide
      unfold dp at *
      omega
  have result (k : ℕ) (p : List Letter) (hp : p <+: gen k) (hn : p ≠ []) :
      shell (p.length-1) = total dy p ∧ mex (board (p.length-1)).2 = total dm p := by
    let W := path true dx (J (J (gen k)) ++ [six])
    let V := path true dm (J (gen k))
    have low (r) : gen r <+: J (gen r) := by
      obtain ⟨a,l,h⟩ := below r
      exact ⟨_,h⟩
    have low2 : J (gen k) <+: J (J (gen k)) := by
      obtain ⟨l,h⟩ := (low k).flatMap H
      exact ⟨l, congrArg (List.cons three) h⟩
    have wx : path true dx (gen k) <+: W :=
      ((low k).trans (low2.trans (List.prefix_append _ [six]))).flatMap _
    have wy : path false dy (gen k) <+: W := by
      unfold W
      rw [jX]
      exact ((grow k).flatMap _).trans (List.prefix_append _ _)
    have vm : path true dm (gen k) <+: V := (low k).flatMap _
    have vp : path false dp (gen k) <+: V := by
      unfold V
      rw [jM]
      exact List.prefix_append _ _
    let ok := fun q : List Letter => inv W (total dx q) (total dy q) (board q.length).1 ∧
      inv V (total dm q) (total dp q) (board q.length).2
    have aux (q : List Letter) (hq : q <+: gen k) : ok q ∧ (q ≠ [] →
        shell (q.length-1) = total dy q ∧ mex (board (q.length-1)).2 = total dm q) := by
      induction q using List.reverseRecOn with
      | nil => simp [ok, inv, board, total]
      | append_singleton q a ih =>
        obtain ⟨iq,-⟩ := ih ((List.prefix_append _ _).trans hq)
        have gaps : total dx q + dx a ≤ total dy q + 1 ∧ total dm q + dm a ≤ total dp q + 1 := by
          have hd : dx a ≤ 2 ∧ dm a ≤ 2 := by cases a <;> decide
          obtain ⟨h,h'⟩ := xy q
          by_cases eq : q = []
          · subst q
            have ha : a = three := by
              have start (r) : [three] <+: gen r := by
                induction r with
                | zero => exact List.prefix_refl _
                | succ r hr => exact hr.trans (grow r)
              obtain ⟨l,hl⟩ := hq
              obtain ⟨t,ht⟩ := start k
              rw [← ht] at hl
              exact (List.cons.inj hl).1
            subst a
            decide
          · have pos (d : Letter → ℕ) (hd' : ∀ t, 0 < d t) : 0 < total d q := by
              cases q with
              | nil => contradiction
              | cons t l => exact Nat.add_pos_left (hd' t) _
            have := pos dm (by intro t; cases t <;> decide)
            have := pos dx (by intro t; cases t <;> decide)
            omega
        obtain ⟨ex,ix⟩ := step W dx dy q a (by intro t; cases t <;> decide)
          (by intro t; cases t <;> decide) ((hq.flatMap _).trans wx) ((hq.flatMap _).trans wy)
          gaps.1 _ iq.1
        obtain ⟨em,im⟩ := step V dm dp q a (by intro t; cases t <;> decide)
          (by intro t; cases t <;> decide) ((hq.flatMap _).trans vm) ((hq.flatMap _).trans vp)
          gaps.2 _ iq.2
        obtain ⟨h,h'⟩ := xy (q ++ [a])
        simp only [ok, List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel,
          board, shell, ex, em, h, h']
        exact ⟨⟨ix,im⟩,fun _ => ⟨trivial,trivial⟩⟩
    exact (aux p hp).2 hn
  intro k
  constructor
  · intro d hd
    have hp : 2 :: d <+: (gen (k+1)).map dy ++ [2] := by
      change 2 :: d <+: (S (gen k)).map dy ++ [2]
      rw [yrun]
      obtain ⟨z,hz⟩ := hd
      exact ⟨z,congrArg (List.cons 2) hz⟩
    have ext : gen (k+1) ++ [three] <+: gen (k+2) := by
      have g (r) : ∃ a t, gen r ++ (a :: t) = gen (r+1) := by
        induction r with
        | zero => exact ⟨six,[five,six],rfl⟩
        | succ r ih =>
          obtain ⟨a,t,e⟩ := ih
          change ∃ b l, S (gen r) ++ (b :: l) = S (gen (r+1))
          rw [← e]
          unfold S
          rw [List.flatMap_append, List.flatMap_cons]
          cases a <;> exact ⟨three,_,rfl⟩
      obtain ⟨a,t,e⟩ := g k
      change S (gen k) ++ [three] <+: S (gen (k+1))
      rw [← e]
      unfold S
      rw [List.flatMap_append, List.flatMap_cons]
      cases a <;> exact ⟨_, by rw [List.append_assoc]; rfl⟩
    have pref := hp.trans (show (gen (k+1)).map dy ++ [2] <+: (gen (k+2)).map dy by
      simpa [dy] using ext.map dy)
    let p := (gen (k+2)).take (2 :: d).length
    have ep : p.map dy = 2 :: d := by
      unfold p
      obtain ⟨z,hz⟩ := pref
      rw [List.map_take, ← hz, List.take_left]
    have el : p.length = d.length+1 := by simpa using congrArg List.length ep
    have h := (result (k+2) p (List.take_prefix _ _) (by intro e; simp [e] at el)).1
    simpa [el,total,ep] using h
  · intro p hp hn j _
    obtain ⟨h,g⟩ := result k p hp hn
    rw [ray,h,g]
