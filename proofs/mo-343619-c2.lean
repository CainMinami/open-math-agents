import OMAStatements.S_mo_343619_c2

open OMA.S_mo_343619_c2

namespace CircuitDecision

abbrev Wire := List ZCode
abbrev State := List Wire

def evalCode (op : Bool × Bool) (x y : ZCode) : ZCode :=
  bif op.1 then (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1)
  else bif op.2 then (x.1+y.2, x.2+y.1) else (x.1+y.1, x.2+y.2)

theorem calc_spec (op : Bool × Bool) (x y : ZCode) :
    value (evalCode op x y) = operation op (value x) (value y) := by
  rcases op with ⟨a,b⟩
  cases a <;> cases b <;> simp [value, evalCode, operation] <;> ring

def combine (op : Bool × Bool) (u v : Wire) : Wire :=
  u.flatMap fun x => v.map (evalCode op x)

theorem combine_spec (op : Bool × Bool) (u v : Wire) :
    inputsOf (combine op u v) = Set.image2 (operation op) (inputsOf u) (inputsOf v) := by
  ext z
  simp only [inputsOf, Set.mem_ofPred_eq, combine, List.mem_flatMap, List.mem_map,
    Set.mem_image2]
  constructor
  · rintro ⟨_, ⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(calc_spec op x y).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,calc_spec op x y⟩

theorem read_spec (s : State) (i : ℕ) :
    inputsOf (s.getD i []) = (s.map inputsOf).getD i ∅ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? with
  | none => ext; simp [inputsOf]
  | some w => rfl

def runGate (s : State) (g : Gate) : State :=
  combine g.1 (s.getD g.2.1 []) (s.getD g.2.2 []) :: s

theorem run_spec (gs : List Gate) (s : State) :
    (gs.foldl runGate s).map inputsOf = gs.foldl step (s.map inputsOf) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    simp only [runGate, List.map_cons, combine_spec, read_spec, step]

def enumerate (c : Circuit) : Wire := (c.2.1.foldl runGate c.1).getD c.2.2 []

theorem enumerate_spec (c : Circuit) : inputsOf (enumerate c) = output c := by
  unfold enumerate output
  rw [read_spec, run_spec]

open Primrec

theorem calc_pr : Primrec (fun p : (Bool × Bool) × ZCode × ZCode =>
    evalCode p.1 p.2.1 p.2.2) := by
  let D := (Bool × Bool) × ZCode × ZCode
  have a : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have b : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have c : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have d : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.cond (Primrec.fst.comp Primrec.fst)
    ((nat_add.comp (nat_mul.comp a c) (nat_mul.comp b d)).pair
      (nat_add.comp (nat_mul.comp a d) (nat_mul.comp b c)))
    (Primrec.cond (Primrec.snd.comp Primrec.fst)
      ((nat_add.comp a d).pair (nat_add.comp b c))
      ((nat_add.comp a c).pair (nat_add.comp b d)))

theorem combine_pr : Primrec (fun p : (Bool × Bool) × Wire × Wire =>
    combine p.1 p.2.1 p.2.2) := by
  unfold combine
  refine list_flatMap
    (f := fun p : (Bool × Bool) × Wire × Wire => p.2.1)
    (g := fun p x => p.2.2.map (evalCode p.1 x))
    (Primrec.fst.comp Primrec.snd) ?_
  change Primrec (fun p : ((Bool × Bool) × Wire × Wire) × ZCode =>
    p.1.2.2.map (evalCode p.1.1 p.2))
  refine list_map
    (f := fun p : ((Bool × Bool) × Wire × Wire) × ZCode => p.1.2.2)
    (g := fun p => evalCode p.1.1 p.2)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
  exact calc_pr.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

theorem gate_pr : Primrec₂ runGate := by
  change Primrec (fun p : State × Gate => runGate p.1 p.2)
  exact list_cons.comp (combine_pr.comp ((Primrec.fst.comp Primrec.snd).pair
    (((list_getD []).comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
     ((list_getD []).comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))) Primrec.fst

theorem enum_pr : Primrec enumerate := by
  have h : Primrec (fun c : Circuit => c.2.1.foldl runGate c.1) :=
    list_foldl (h := fun _ p => runGate p.1 p.2) (Primrec.fst.comp Primrec.snd)
      Primrec.fst (Primrec.to₂ (Primrec.comp (show Primrec (Function.uncurry runGate) from gate_pr)
        Primrec.snd))
  exact (list_getD []).comp h (Primrec.snd.comp Primrec.snd)

theorem same_pr : PrimrecRel (fun x y : ZCode => value x = value y) := by
  have h : PrimrecRel (fun x y : ZCode => x.1 + y.2 = x.2 + y.1) :=
    Primrec.eq.comp (nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  exact h.of_eq fun x y => by unfold value; omega

end CircuitDecision

open CircuitDecision

theorem OMA.solution : type_of% @OMA.S_mo_343619_c2.main := by
  refine (same_pr.exists_mem_list.comp (enum_pr.comp Primrec.fst) Primrec.snd).of_eq ?_
  intro p
  dsimp only
  rw [← enumerate_spec]
  rfl
