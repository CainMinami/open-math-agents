import OMAStatements.S_mo_108177_c2

namespace OMA.S_mo_108177_c2
variable {K E G : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup G] [Module K G]

lemma nilmem {x : E} : x ∈ cols K [] ↔ x = 0 := by simp [cols]

lemma consmem {x y : E} {L : List E} :
    x ∈ cols K (y :: L) ↔ ∃ a : K, ∃ z ∈ cols K L, x = a • y + z := by
  unfold cols
  rw [← Submodule.mem_span_insert]
  simp [Set.insert_def]

lemma mapmem (f : E →ₗ[K] G) {x : G} {L : List E} :
    x ∈ cols K (L.map f) ↔ ∃ z ∈ cols K L, f z = x := by
  have h : {y | y ∈ L.map f} = f '' {y | y ∈ L} := by ext; simp
  unfold cols
  rw [h, Submodule.span_image]
  rfl

lemma taille (x : E) (L : List E) : cols K L ≤ cols K (x :: L) :=
  fun y hy => consmem.mpr ⟨0, y, hy, by simp⟩

lemma imap (f : E →ₗ[K] G) {L : List E} (h : independent K L)
    (inj : ∀ z ∈ cols K L, f z = 0 → z = 0) : independent K (L.map f) := by
  induction L with
  | nil => trivial
  | cons x L ih =>
    rw [independent] at h
    rw [List.map_cons, independent]
    refine ⟨fun a ha => h.1 a ?_, ih h.2 (fun z hz => inj z (taille x L hz))⟩
    obtain ⟨z, hz, he⟩ := (mapmem f).mp ha
    have eq := inj (a • x - z) (consmem.mpr ⟨a, -z, (cols K L).neg_mem hz,
      by rw [sub_eq_add_neg]⟩) (by rw [map_sub, map_smul, he, sub_self])
    rwa [sub_eq_zero.mp eq]

lemma permute {L M : List E} (hp : L.Perm M) :
    cols K L = cols K M ∧ (independent K L → independent K M) := by
  have same {A B : List E} (p : A.Perm B) : cols K A = cols K B := by
    unfold cols
    rw [show {x | x ∈ A} = {x | x ∈ B} from Set.ext fun _ => p.mem_iff]
  refine ⟨same hp, ?_⟩
  induction hp with
  | nil => exact id
  | cons x p ih =>
    simp only [independent, same p]
    exact fun h => ⟨h.1, ih h.2⟩
  | trans _ _ ih jh => exact jh ∘ ih
  | swap x y L =>
    simp only [independent]
    rintro ⟨hy, hx, ht⟩
    refine ⟨fun a ha => ?_, fun a ha => hy a (taille x L ha), ht⟩
    obtain ⟨b,z,hz,e⟩ := consmem.mp ha
    have hb := hy b (consmem.mpr ⟨a,-z,(cols K L).neg_mem hz, by rw [e]; abel⟩)
    rw [hb, zero_smul, zero_add] at e
    exact hx a (e.symm ▸ hz)

variable {n : ℕ}

def row (i : Fin n) : PairVec K n →ₗ[K] K where
  toFun := gap i
  map_add' := by intros; simp [gap]; abel
  map_smul' := by intros; simp [gap, mul_sub]

def reduceCol (i : Fin n) (p : PairVec K n) : PairVec K n →ₗ[K] PairVec K n where
  toFun := clearCol i p
  map_add' := by
    intro x y
    change x + y - (row i (x+y) / gap i p) • p = _
    rw [map_add, add_div, add_smul]
    unfold clearCol
    simp only [row]
    abel
  map_smul' := by
    intro a x
    change a • x - (row i (a • x) / gap i p) • p = a • (x - (row i x / gap i p) • p)
    rw [map_smul, smul_eq_mul, mul_div_assoc, smul_sub, mul_smul]

lemma eliminate (i : Fin n) (p : PairVec K n) (xs : List (PairVec K n))
    (hp : gap i p ≠ 0) (h : independent K (p :: xs)) :
    independent K (xs.map (clearCol i p)) ∧
    ∀ v, v ∈ cols K (xs.map (clearCol i p)) ↔ v ∈ cols K (p :: xs) ∧ gap i v = 0 := by
  rw [independent] at h
  refine ⟨imap (reduceCol i p) h.2 ?_, fun v => ?_⟩
  · intro z hz he
    change z - (gap i z / gap i p) • p = 0 at he
    have e := sub_eq_zero.mp he
    have ha := h.1 _ (e ▸ hz : (gap i z / gap i p) • p ∈ cols K xs)
    exact e.trans (by rw [ha, zero_smul])
  · change v ∈ cols K (xs.map (reduceCol i p)) ↔ _
    rw [mapmem]
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨consmem.mpr ⟨-(gap i z / gap i p),z,hz, ?_⟩, ?_⟩
      · change z - _ • p = _
        rw [neg_smul, sub_eq_add_neg, add_comm]
      · change row i (z - (row i z / row i p) • p) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show row i p ≠ 0 from hp), sub_self]
    · rintro ⟨hv,he⟩
      obtain ⟨a,z,hz,rfl⟩ := consmem.mp hv
      change row i (a • p + z) = 0 at he
      rw [map_add, map_smul, smul_eq_mul] at he
      have eq : row i z / row i p = -a := by
        apply (div_eq_iff (show row i p ≠ 0 from hp)).mpr
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
      refine ⟨z,hz,?_⟩
      change z - (row i z / row i p) • p = _
      rw [eq, neg_smul, sub_neg_eq_add, add_comm]

variable [DecidableEq K]

lemma picked (i : Fin n) (L : List (PairVec K n)) :
    match pick i L with
    | none => ∀ x ∈ L, gap i x = 0
    | some (p,xs) => gap i p ≠ 0 ∧ L.Perm (p :: xs) := by
  induction L with
  | nil => simp [pick]
  | cons x xs ih =>
    rw [pick]
    by_cases hx : gap i x = 0
    · rw [if_pos hx]
      cases e : pick i xs with
      | none => rw [e] at ih; simp_all
      | some q =>
        obtain ⟨p,ys⟩ := q
        rw [e] at ih
        exact ⟨ih.1, (ih.2.cons x).trans (List.Perm.swap _ _ _)⟩
    · rw [if_neg hx]
      exact ⟨hx, List.Perm.refl _⟩

lemma run (is : List (Fin n)) (L : List (PairVec K n)) (h : independent K L) :
    independent K (sweep is L).1 ∧
    (∀ v, v ∈ cols K (sweep is L).1 ↔ v ∈ cols K L ∧ ∀ i ∈ is, gap i v = 0) ∧
    (sweep is L).2 ≤ 2 * is.length * L.length + (4*n+3) * L.length ^ 2 := by
  induction is generalizing L with
  | nil => simp [sweep, h]
  | cons i is ih =>
    have pk := picked i L
    rw [sweep]
    cases e : pick i L with
    | none =>
      rw [e] at pk
      have hz : cols K L ≤ LinearMap.ker (row i) := Submodule.span_le.mpr pk
      obtain ⟨hi,hm,hc⟩ := ih L h
      refine ⟨hi, fun v => ?_, ?_⟩
      · simp only [hm, List.forall_mem_cons]
        exact ⟨fun a => ⟨a.1, hz a.1, a.2⟩, fun a => ⟨a.1,a.2.2⟩⟩
      · simp only [List.length_cons]
        nlinarith
    | some q =>
      obtain ⟨p,xs⟩ := q
      rw [e] at pk
      obtain ⟨hp,perm⟩ := pk
      obtain ⟨hs,ht⟩ := permute (K := K) perm
      obtain ⟨hi,hm⟩ := eliminate i p xs hp (ht h)
      obtain ⟨hi',hm',hc⟩ := ih _ hi
      refine ⟨hi', fun v => ?_, ?_⟩
      · simp only [hm',hm,hs,List.forall_mem_cons,and_assoc]
      · rw [perm.length_eq]
        simp only [List.length_map,List.length_cons] at hc ⊢
        nlinarith [Nat.zero_le (n * xs.length)]

def start (A B : List (Vec K n)) : List (PairVec K n) :=
  A.map (fun x => (x, 0)) ++ B.map (fun y => (0, y))

omit [DecidableEq K] in
lemma initial (A B : List (Vec K n)) (ha : independent K A) (hb : independent K B) :
    independent K (start A B) ∧
    ∀ v, v ∈ cols K (start A B) ↔ v.1 ∈ cols K A ∧ v.2 ∈ cols K B := by
  induction A with
  | nil =>
    let f := LinearMap.inr K (Vec K n) (Vec K n)
    change independent K (B.map f) ∧ ∀ v, v ∈ cols K (B.map f) ↔ _
    refine ⟨imap f hb (fun z _ hz => congrArg Prod.snd hz), ?_⟩
    rintro ⟨x,y⟩
    rw [mapmem, nilmem]
    simp [f, eq_comm, and_comm]
  | cons x xs ih =>
    rw [independent] at ha
    obtain ⟨hi,hm⟩ := ih ha.2
    change independent K ((x,0) :: start xs B) ∧ ∀ v, v ∈ cols K ((x,0) :: start xs B) ↔ _
    rw [independent]
    refine ⟨⟨fun a h => ha.1 a ((hm _).mp h).1, hi⟩, ?_⟩
    rintro ⟨u,v⟩
    rw [consmem,consmem]
    constructor
    · rintro ⟨a,⟨z,w⟩,hz,e⟩
      obtain ⟨hz,hw⟩ := (hm _).mp hz
      simp at e
      exact ⟨⟨a,z,hz,e.1⟩, e.2.symm ▸ hw⟩
    · rintro ⟨⟨a,z,hz,e⟩,hv⟩
      exact ⟨a,(z,v),(hm _).mpr ⟨hz,hv⟩, by simp; exact e⟩

end OMA.S_mo_108177_c2

open OMA.S_mo_108177_c2

theorem OMA.solution : type_of% @OMA.S_mo_108177_c2.main := by
  intro K _ _ n A B ha hb
  obtain ⟨hi,hm⟩ := initial A B ha hb
  obtain ⟨hi',hm',hc⟩ := run (List.finRange n) _ hi
  let L := (sweep (List.finRange n) (start A B)).1
  let f := LinearMap.fst K (Vec K n) (Vec K n)
  have spec (v : PairVec K n) :
      v ∈ cols K L ↔ (v.1 ∈ cols K A ∧ v.2 ∈ cols K B) ∧ v.1 = v.2 := by
    unfold L; rw [hm', hm]
    simp [gap, sub_eq_zero, funext_iff]
  refine ⟨imap f hi' ?_, ?_, ?_⟩
  · intro z hz he
    exact Prod.ext he (((spec z).mp hz).2.symm.trans he)
  · change cols K (L.map f) = _
    ext x
    rw [mapmem, Submodule.mem_inf]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨⟨a,b⟩,e⟩ := (spec z).mp hz
      exact ⟨a, by change z.1 ∈ cols K B; rwa [e]⟩
    · intro hx
      exact ⟨(x,x),(spec _).mpr ⟨hx,rfl⟩,rfl⟩
  · simpa only [List.length_finRange, start, List.length_append, List.length_map,
      intersectBases] using hc
