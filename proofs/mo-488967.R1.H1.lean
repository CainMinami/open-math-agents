import OMAReductions.R_mo_488967_R1

/-
Nonamenability input for J. De Ro's MathOverflow question 488967.
We credit @destroy314 for the statement, @MonMothma1ABY for the reduction,
and @deetilya for this formalization.

This is a formalization of known mathematics. The recursive argument is
due to OpenAI (Thompson's group F is nonamenable, with the accompanying
Lean development at github.com/openai/math/tree/main/lean/OAI/GroupTheory/Thompson).
We follow the finite-subset approach of Kate Juschenko (arXiv:2612.04474).
See also Sang-hyun Kim and Yash Lodha (arXiv:2610.18360).

We act directly on binary words, build the displacing map on finitely
supported sequences, and integrate only finite sums of indicators. Each
pair in the cancellation has its own prefix substitution. The proof
makes no assertion about the remaining operator inequality.
-/

/- The generators and their conjugates on finite binary words -/

namespace BinaryF

abbrev Word := List Bool
abbrev Perm := Equiv.Perm Word

-- The two exceptional singletons complete the substitutions to a permutation.
def left : Word → Word
  | [] => [false]
  | false :: t => false :: false :: t
  | [true] => []
  | true :: false :: t => false :: true :: t
  | true :: true :: t => true :: t

def right : Word → Word
  | [] => [true]
  | [false] => []
  | false :: false :: t => false :: t
  | false :: true :: t => true :: false :: t
  | true :: t => true :: true :: t

def a : Perm where
  toFun := left
  invFun := right
  left_inv := by
    rintro (_ | ⟨(_|_), _|⟨(_|_), _⟩⟩) <;> rfl
  right_inv := by
    rintro (_ | ⟨(_|_), _|⟨(_|_), _⟩⟩) <;> rfl

def branch (f : Word → Word) : Word → Word
  | [] => []
  | false :: t => false :: t
  | true :: t => true :: f t

def under (p : Perm) : Perm where
  toFun := branch p
  invFun := branch p.symm
  left_inv := by
    rintro (_ | ⟨(_|_), t⟩) <;> simp [branch]
  right_inv := by
    rintro (_ | ⟨(_|_), t⟩) <;> simp [branch]

def b := under a

def R : ℕ → Perm
  | 0 => a
  | n+1 => under (R n)

theorem conjug (p : Perm) : a⁻¹ * under p * a = under (under p) := by
  ext x
  rcases x with _ | ⟨(_|_), _|⟨(_|_), _⟩⟩ <;> rfl

theorem comm (p : Perm) : Commute (a * b⁻¹) (under (under p)) := by
  change a * b⁻¹ * under (under p) = under (under p) * (a * b⁻¹)
  apply Equiv.ext
  rintro (_ | ⟨(_|_), _ | ⟨(_|_), _ | ⟨(_|_), _⟩⟩⟩) <;> rfl

def G : Subgroup Perm := Subgroup.closure ({a,b} : Set Perm)

def ga : G := ⟨a, Subgroup.subset_closure (by simp)⟩
def gb : G := ⟨b, Subgroup.subset_closure (by simp)⟩

theorem generated : Subgroup.closure ({ga,gb} : Set G) = ⊤ := by
  have h : (Subgroup.closure ({ga,gb} : Set G)).map G.subtype = G := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
    rfl
  apply top_unique
  intro g _
  have mg : g.val ∈ (Subgroup.closure ({ga,gb} : Set G)).map G.subtype := by
    rw [h]
    exact g.property
  obtain ⟨k,hk,e⟩ := mg
  exact (Subtype.ext e : k = g) ▸ hk

theorem relOne : Commute (ga * gb⁻¹) (ga⁻¹ * gb * ga) := by
  apply Subtype.ext
  change Commute (a * b⁻¹) (a⁻¹ * under a * a)
  rw [conjug]
  exact comm a

theorem relTwo : Commute (ga * gb⁻¹) ((ga^2)⁻¹ * gb * ga^2) := by
  apply Subtype.ext
  change Commute (a * b⁻¹) ((a^2)⁻¹ * under a * a^2)
  have e : (a^2)⁻¹ * under a * a^2 = a⁻¹ * (a⁻¹ * under a * a) * a := by
    rw [pow_two, mul_inv_rev]
    simp only [mul_assoc]
  rw [e, conjug, conjug]
  exact comm (under a)

theorem Rmem (n : ℕ) : R n ∈ G := by
  cases n with
  | zero => exact ga.property
  | succ n =>
    induction n with
    | zero => exact gb.property
    | succ n ih =>
      change under (under (R n)) ∈ G
      rw [← conjug]
      exact G.mul_mem (G.mul_mem (G.inv_mem ga.property) ih) ga.property

def U (n : ℕ) : G := ⟨(R n)⁻¹,G.inv_mem (Rmem n)⟩

def C : ℕ → Word
  | 0 => [false]
  | i+1 => true :: C i

def Sends (g : G) (p q : Word) : Prop := ∀ t : Word, g.val (p ++ t) = q ++ t

theorem Sends.mul {g h : G} {p q r : Word} (a₁ : Sends g p q) (a₂ : Sends h q r) :
    Sends (h * g) p r := by
  intro t
  change h.val (g.val (p ++ t)) = _
  rw [a₁ t, a₂ t]

theorem Sends.inv {g : G} {p q : Word} (h : Sends g p q) : Sends g⁻¹ q p := by
  intro t
  change g.val.symm (q ++ t) = _
  rw [← h t, Equiv.symm_apply_apply]

theorem Ufix {h i : ℕ} (l : h < i) : Sends (U i) (C h) (C h) := by
  induction i generalizing h with
  | zero => omega
  | succ i ih =>
    cases h with
    | zero => intro t; rfl
    | succ h =>
      intro t
      exact congrArg (List.cons true) (ih (h := h) (by omega) t)

theorem Uraise {i h : ℕ} (l : i < h) : Sends (U i) (C h) (C (h+1)) := by
  induction i generalizing h with
  | zero =>
    cases h with
    | zero => omega
    | succ h => intro t; rfl
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      intro t
      exact congrArg (List.cons true) (ih (h := h) (by omega) t)

theorem Uzero (i : ℕ) (t : Word) : (U i).val (C i ++ false :: t) = C i ++ t := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (List.cons true) ih

theorem Uone (i : ℕ) (t : Word) : (U i).val (C i ++ true :: t) = C (i+1) ++ t := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (List.cons true) ih

end BinaryF

/- Transport of separated pairs of cones to C 1 and C 3 -/

namespace BinaryF

-- Flatten a child cone by consuming the bits after the first zero.
def V (i : ℕ) : ℕ → G
  | 0 => 1
  | t+1 => V (i+1) t * U i

theorem Vfix {h i : ℕ} (l : h < i) (t : ℕ) : Sends (V i t) (C h) (C h) := by
  induction t generalizing i with
  | zero => intro x; rfl
  | succ t ih => exact (Ufix l).mul (ih (by omega))

theorem Vraise {h i : ℕ} (l : i < h) (t : ℕ) : Sends (V i t) (C h) (C (h+t)) := by
  induction t generalizing h i with
  | zero => intro x; rfl
  | succ t ih =>
    rw [show h + (t+1) = (h+1)+t by omega]
    exact (Uraise l).mul (ih (by omega))

theorem Vchild (i j t : ℕ) (l : j < t) : Sends (V i t) (C i ++ C j) (C (i+j)) := by
  induction j generalizing i t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      refine Sends.mul (g := U i) (q := C i) (h := V (i+1) t) ?_ (Vfix (by omega) t)
      intro x
      rw [List.append_assoc]
      exact Uzero i x
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [show i + (j+1) = (i+1)+j by omega]
      refine Sends.mul (g := U i) (h := V (i+1) t) ?_ (ih (i+1) t (by omega))
      intro x
      rw [List.append_assoc, List.append_assoc]
      exact Uone i (C j ++ x)

def OrderedPair (p q : Word) : Prop :=
  ∃ g : G, Sends g p (C 1) ∧ Sends g q (C 3)

def Pair (p q : Word) : Prop := OrderedPair p q ∨ OrderedPair q p

theorem OrderedPair.pull {p q r s : Word} {g : G} (h : OrderedPair r s)
    (hr : Sends g p r) (hs : Sends g q s) : OrderedPair p q := by
  obtain ⟨k,hk,hl⟩ := h
  exact ⟨k*g,hr.mul hk,hs.mul hl⟩

theorem standard (i j : ℕ) (hi : 1 ≤ i) (hij : i+2 ≤ j) : OrderedPair (C i) (C j) := by
  induction i, hi using Nat.le_induction generalizing j with
  | base =>
    induction j, hij using Nat.le_induction with
    | base => exact ⟨1,fun _ => rfl,fun _ => rfl⟩
    | succ j hj ih =>
      exact ih.pull (Ufix (show 1 < 2 by omega)).inv (Uraise (show 2 < j by omega)).inv
  | succ i hi ih =>
    cases j with
    | zero => omega
    | succ j =>
      exact (ih j (by omega)).pull (Uraise (show 0 < i by omega)).inv
        (Uraise (show 0 < j by omega)).inv

def parent (i : ℕ) := C (2*i+1)
def child (i j : ℕ) := parent i ++ parent j

theorem parents {i j : ℕ} (h : i ≠ j) : Pair (parent i) (parent j) := by
  unfold parent
  rcases lt_or_gt_of_ne h with l|l
  · exact Or.inl (standard _ _ (by omega) (by omega))
  · exact Or.inr (standard _ _ (by omega) (by omega))

theorem siblingsAux (i j k : ℕ) (h : j < k) : OrderedPair (child i j) (child i k) := by
  apply OrderedPair.pull _ (Vchild (2*i+1) (2*j+1) (2*k+2) (by omega))
    (Vchild (2*i+1) (2*k+1) (2*k+2) (by omega))
  exact standard _ _ (by omega) (by omega)

theorem siblings (i : ℕ) {j k : ℕ} (h : j ≠ k) : Pair (child i j) (child i k) := by
  rcases lt_or_gt_of_ne h with l|l
  · exact Or.inl (siblingsAux _ _ _ l)
  · exact Or.inr (siblingsAux _ _ _ l)

theorem mixed {i k : ℕ} (j : ℕ) (h : i ≠ k) : Pair (child i j) (parent k) := by
  have u := Vchild (2*i+1) (2*j+1) (2*j+2) (by omega)
  rcases lt_or_gt_of_ne h with l|l
  · left
    apply OrderedPair.pull _ u (Vraise (show 2*i+1 < 2*k+1 by omega) (2*j+2))
    exact standard _ _ (by omega) (by omega)
  · right
    apply OrderedPair.pull _ (Vfix (show 2*k+1 < 2*i+1 by omega) (2*j+2)) u
    exact standard _ _ (by omega) (by omega)

end BinaryF

/- Lower bounds for signed finite sums of indicators -/

namespace BinaryF
noncomputable section
open scoped Classical

-- Finite indicator arithmetic on the entire power set. No countable
-- additivity is used, even when the possible values of a color are infinite.
structure Prob (X : Type) where
  mass : Set X → ℝ
  empty : mass ∅ = 0
  full : mass Set.univ = 1
  nn : ∀ S, 0 ≤ mass S
  add : ∀ S T, Disjoint S T → mass (S ∪ T) = mass S + mass T

variable {X : Type} (m : Prob X)

theorem Prob.split (S T : Set X) :
    m.mass (S ∩ T) + m.mass (S \ T) = m.mass S := by
  rw [← m.add _ _ (by rw [Set.disjoint_left]; tauto_set)]
  congr 1
  tauto_set

theorem Prob.restrict {A : Set X} (ha : m.mass A = 1) (S : Set X) :
    m.mass (A ∩ S) = m.mass S := by
  have h := m.split Set.univ A
  rw [Set.univ_inter,ha,m.full] at h
  have h' := m.split (Set.univ \ A) S
  have he : (Set.univ \ A) ∩ S = S \ A := by tauto_set
  rw [he] at h'
  rw [Set.inter_comm]
  linarith [m.split S A,m.nn (S \ A),m.nn ((Set.univ \ A) \ S)]

abbrev Term (X : Type) := Set X × ℝ

def test (x : X) (c : Term X) := if x ∈ c.1 then c.2 else 0

def weight (A : Set X) (c : Term X) := c.2 * m.mass (A ∩ c.1)

theorem weight_split (A S : Set X) (l : List (Term X)) :
    (l.map (weight m (A ∩ S))).sum + (l.map (weight m (A \ S))).sum =
    (l.map (weight m A)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons]
    have he : weight m (A ∩ S) c + weight m (A \ S) c = weight m A c := by
      unfold weight
      rw [← mul_add,show A ∩ S ∩ c.1 = (A ∩ c.1) ∩ S by tauto_set,
        show (A \ S) ∩ c.1 = (A ∩ c.1) \ S by tauto_set,m.split]
    linarith

theorem integrate_list (l : List (Term X)) (A : Set X) (b : ℝ)
    (h : ∀ x ∈ A, b ≤ (l.map (test x)).sum) :
    b * m.mass A ≤ (l.map (weight m A)).sum := by
  induction l generalizing A b with
  | nil =>
    by_cases he : A = ∅
    · simp [he,m.empty]
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    simpa using mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by simpa using h x hx) (m.nn A)
  | cons c l ih =>
    have h₁ := ih (A ∩ c.1) (b-c.2) (by
      intro x hx
      have p := h x hx.1
      simp only [List.map_cons,List.sum_cons,test,if_pos hx.2] at p
      exact sub_le_iff_le_add'.mpr p)
    have h₂ := ih (A \ c.1) b (by
      intro x hx
      simpa only [List.map_cons,List.sum_cons,test,if_neg hx.2,zero_add] using h x hx.1)
    rw [List.map_cons,List.sum_cons]
    change b * m.mass A ≤ c.2 * m.mass (A ∩ c.1) + _
    linarith [congrArg (b * ·) (m.split A c.1),weight_split m A c.1 l]

def Eval (f : X → ℝ) (v : ℝ) : Prop :=
  ∃ l : List (Term X), (∀ x, f x = (l.map (test x)).sum) ∧
    v = (l.map (weight m Set.univ)).sum

variable {m} {f g : X → ℝ} {u v : ℝ}

theorem Eval.lower (hf : Eval m f u) {A : Set X} (ha : m.mass A = 1) {b : ℝ}
    (hb : ∀ x ∈ A, b ≤ f x) : b ≤ u := by
  obtain ⟨l,h,rfl⟩ := hf
  have hp := integrate_list m l A b fun x hx => (hb x hx).trans_eq (h x)
  have he : weight m A = weight m Set.univ := by
    funext c
    simp only [weight,Set.univ_inter,m.restrict ha]
  simpa only [ha,mul_one,he] using hp

theorem Eval.zero (m : Prob X) : Eval m (fun _ => 0) 0 := ⟨[],by simp⟩

theorem Eval.single (m : Prob X) (s : Set X) (r : ℝ) :
    Eval m (fun x => if x ∈ s then r else 0) (r * m.mass s) := by
  exact ⟨[(s,r)],by simp [test,weight]⟩

theorem Eval.add (hf : Eval m f u) (hg : Eval m g v) :
    Eval m (fun x => f x + g x) (u+v) := by
  obtain ⟨l,h,rfl⟩ := hf
  obtain ⟨k,h',rfl⟩ := hg
  exact ⟨l ++ k,by simp [h,h']⟩

theorem Eval.neg (hf : Eval m f u) : Eval m (fun x => -f x) (-u) := by
  obtain ⟨l,h,rfl⟩ := hf
  refine ⟨l.map (fun c => (c.1,-c.2)),?_,?_⟩
  · intro x
    change -f x = _
    rw [h x]
    clear h
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons,List.sum_cons,neg_add,ih]
      by_cases ht : x ∈ c.1 <;> simp [test,ht]
  · clear h
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons,List.sum_cons,neg_add,ih]
      simp [weight]

theorem Eval.sub (hf : Eval m f u) (hg : Eval m g v) :
    Eval m (fun x => f x - g x) (u-v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Eval.sum {I : Type} {F : I → X → ℝ} {V : I → ℝ} (s : Finset I)
    (h : ∀ i, Eval m (F i) (V i)) :
    Eval m (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, V i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Eval.zero m
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Eval.cancel {I : Type} [Fintype I] {F : I → X → ℝ}
    (h : ∀ i, Eval m (F i) 0) : Eval m (fun x => ∑ i, F i x) 0 := by
  simpa using Eval.sum (V := fun _ => 0) Finset.univ h

end
end BinaryF

/- A cofinal law on finite sets of words

For each group element we first test membership in the fixed ultrafilter.
We then take the given mean of the resulting subset of the group. This
order gives every finite inclusion condition full mass. -/

namespace BinaryF
noncomputable section
open Filter

abbrev Sample := Finset Word

def act (g : G) (E : Sample) := E.map g.val.toEmbedding

theorem act_mul (g h : G) (E : Sample) : act (g*h) E = act g (act h E) := by
  unfold act
  rw [Finset.map_map]
  rfl

theorem mem_act (g : G) (E : Sample) (x : Word) : g.val x ∈ act g E ↔ x ∈ E := by
  exact Finset.mem_map' _

def cofinal : Ultrafilter Sample := Ultrafilter.of atTop

def liftSet (S : Set Sample) : Set G :=
  {g | {E | act g E ∈ S} ∈ cofinal}

theorem lift_inter (S T : Set Sample) : liftSet (S ∩ T) = liftSet S ∩ liftSet T := by
  ext g
  change {E | act g E ∈ S} ∩ {E | act g E ∈ T} ∈ cofinal ↔ _
  exact inter_mem_iff

theorem lift_union (S T : Set Sample) : liftSet (S ∪ T) = liftSet S ∪ liftSet T := by
  ext g
  change {E | act g E ∈ S} ∪ {E | act g E ∈ T} ∈ cofinal ↔ _
  exact Ultrafilter.union_mem_iff

theorem lift_empty : liftSet ∅ = ∅ := by
  ext g
  change (∅ : Set Sample) ∈ cofinal ↔ False
  simp

theorem lift_full : liftSet Set.univ = Set.univ := by
  ext g
  change (Set.univ : Set Sample) ∈ cofinal ↔ True
  exact iff_true_intro univ_mem

theorem lift_tail (K : Sample) : liftSet {E | K ⊆ E} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  change {E | K ⊆ act g E} ∈ cofinal
  apply Ultrafilter.of_le
  filter_upwards [eventually_ge_atTop (act g⁻¹ K)] with E h
  intro x hx
  have hm : g.val.symm x ∈ E := h ((mem_act g⁻¹ K x).mpr hx)
  simpa using (mem_act g E (g.val.symm x)).mpr hm

theorem lift_act (S : Set Sample) (h : G) :
    liftSet (act h ⁻¹' S) = (fun g => h⁻¹ * g) '' liftSet S := by
  have link (g : G) : g ∈ liftSet (act h ⁻¹' S) ↔ h*g ∈ liftSet S := by
    change {E | act h (act g E) ∈ S} ∈ cofinal ↔ {E | act (h*g) E ∈ S} ∈ cofinal
    simp only [act_mul]
  ext g
  rw [link]
  constructor
  · intro hc
    exact ⟨h*g,hc,inv_mul_cancel_left h g⟩
  · rintro ⟨k,hk,rfl⟩
    simpa using hk

structure Law extends Prob Sample where
  invariant : ∀ (g : G) (S : Set Sample), mass (act g ⁻¹' S) = mass S
  large : ∀ K : Sample, mass {E | K ⊆ E} = 1

theorem transfer (h : OMA.S_mo_488967.Amenable G) : Nonempty Law := by
  obtain ⟨m,he,hu,hn,ha,hi⟩ := h
  refine ⟨⟨⟨fun S => m (liftSet S),?_,?_,fun _ => hn _,?_⟩,?_,?_⟩⟩
  · rw [lift_empty,he]
  · rw [lift_full,hu]
  · intro S T hd
    rw [lift_union]
    apply ha
    rw [Set.disjoint_iff_inter_eq_empty,← lift_inter,Set.disjoint_iff_inter_eq_empty.mp hd,lift_empty]
  · intro g S
    change m (liftSet (act g ⁻¹' S)) = m (liftSet S)
    rw [lift_act,hi]
  · intro K
    change m (liftSet {E | K ⊆ E}) = 1
    rw [lift_tail,hu]

end
end BinaryF

/- Restriction to a cone and covariance under prefix substitution -/

namespace BinaryF
noncomputable section

def pre (p : Word) : Word ↪ Word where
  toFun := (p ++ ·)
  inj' := by intro x y h; exact List.append_cancel_left h

def cut (p : Word) (E : Sample) := E.preimage (pre p) (pre p).injective.injOn

theorem cut_mem (E : Sample) (p t : Word) : t ∈ cut p E ↔ p ++ t ∈ E :=
  Finset.mem_preimage

theorem cut_cut (p q : Word) (E : Sample) : cut q (cut p E) = cut (p ++ q) E := by
  ext t
  simp only [cut_mem,List.append_assoc]

theorem cut_act {g : G} {p q : Word} (h : Sends g p q) (E : Sample) :
    cut q (act g E) = cut p E := by
  ext t
  rw [cut_mem,cut_mem,← h t,mem_act]

theorem cut_lt {E : Sample} (he : [] ∈ E) (i : ℕ) :
    (cut (parent i) E).card < E.card := by
  have h : (cut (parent i) E).map (pre (parent i)) ⊂ E := by
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact (cut_mem _ _ _).mp hy
    · intro h
      obtain ⟨y,_,hy⟩ := Finset.mem_map.mp (h he)
      change C (2*i+1) ++ y = [] at hy
      simp [C] at hy
  simpa using Finset.card_lt_card h

end
end BinaryF

/- Finite Euclidean sums and the energy of a barycenter -/

namespace BinaryF
noncomputable section
open Finset

abbrev Vec := ℕ →₀ ℝ
def dot (x y : Vec) := ∑ k ∈ x.support, x k * y k
def en (x : Vec) := dot x x

theorem dot_on {x : Vec} (y : Vec) {s : Finset ℕ} (h : x.support ⊆ s) :
    dot x y = ∑ k ∈ s, x k * y k := by
  apply sum_subset h
  intro k _ hk
  rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

theorem en_on {x : Vec} {s : Finset ℕ} (h : x.support ⊆ s) :
    en x = ∑ k ∈ s, (x k)^2 := by
  simp only [en,dot_on x h,sq]

theorem en_nn (x : Vec) : 0 ≤ en x := by
  rw [en_on (Subset.rfl : x.support ⊆ x.support)]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem en_zero : en 0 = 0 := by simp [en,dot]

theorem dot_comm (x y : Vec) : dot x y = dot y x := by
  rw [dot_on y (subset_union_left (s₂ := y.support)),
      dot_on x (subset_union_right (s₁ := x.support))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_sub (x y z : Vec) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot, Finsupp.sub_apply, mul_sub, sum_sub_distrib]

theorem sub_dot (x y z : Vec) : dot (x-y) z = dot x z - dot y z := by
  rw [dot_comm, dot_sub, dot_comm z x, dot_comm z y]

theorem dot_scale (x y : Vec) (t : ℝ) : dot x (t • y) = t * dot x y := by
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finsupp.smul_apply, smul_eq_mul, mul_left_comm]

theorem scale_dot (x y : Vec) (t : ℝ) : dot (t • x) y = t * dot x y := by
  rw [dot_comm, dot_scale, dot_comm y x]

theorem dot_sum {I : Type} (x : Vec) (s : Finset I) (u : I → Vec) :
    dot x (∑ i ∈ s, u i) = ∑ i ∈ s, dot x (u i) := by
  simp only [dot,Finsupp.finsetSum_apply,mul_sum]
  rw [sum_comm]

theorem sum_dot {I : Type} (x : Vec) (s : Finset I) (u : I → Vec) :
    dot (∑ i ∈ s, u i) x = ∑ i ∈ s, dot (u i) x := by
  rw [dot_comm, dot_sum]
  exact sum_congr rfl fun i _ => dot_comm _ _

theorem en_scale (x : Vec) (t : ℝ) : en (t • x) = t^2 * en x := by
  rw [en,scale_dot,dot_scale,en,sq,mul_assoc]

theorem en_sub (x y : Vec) : en (x-y) = en x + en y - 2 * dot x y := by
  unfold en
  rw [sub_dot,dot_sub,dot_sub,dot_comm y x]
  ring

theorem en_add (x y : Vec) : en (x+y) = en x + en y + 2 * dot x y := by
  rw [← sub_neg_eq_add, ← neg_one_smul ℝ y, en_sub,en_scale,dot_scale]
  ring

theorem dot_bounds {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) :
    -1 ≤ dot x y ∧ dot x y ≤ 1 := by
  have hp := en_nn (x+y)
  have hm := en_nn (x-y)
  rw [en_add] at hp
  rw [en_sub] at hm
  constructor <;> linarith

variable {d : ℕ}

def avg (u : Fin d → Vec) := (d:ℝ)⁻¹ • ∑ i, u i

theorem total (hd : 0 < d) (u : Fin d → Vec) : ∑ i, u i = (d:ℝ) • avg u := by
  unfold avg
  rw [smul_smul, mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0), one_smul]

theorem avg_sub (u v : Fin d → Vec) :
    avg (fun i => u i - v i) = avg u - avg v := by
  simp only [avg,sum_sub_distrib,smul_sub]

theorem avg_const (hd : 0 < d) (v : Vec) : avg (fun _ : Fin d => v) = v := by
  simp only [avg,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul,inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0),one_smul]

theorem jensen (hd : 0 < d) (u : Fin d → Vec) :
    (d:ℝ) * en (avg u) ≤ ∑ i, en (u i) := by
  have h : 0 ≤ ∑ i, (en (u i) + en (avg u) - 2 * dot (u i) (avg u)) := by
    apply sum_nonneg
    intro i _
    rw [← en_sub]
    exact en_nn _
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,← sum_dot,total hd u,scale_dot] at h
  unfold en at *
  linarith

theorem avg_ball (hd : 0 < d) {u : Fin d → Vec} (hu : ∀ i, en (u i) ≤ 1) :
    en (avg u) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  apply (jensen hd u).trans
  simpa using (sum_le_sum (s := univ) fun i _ => hu i)

end
end BinaryF

/- Tail energy and the cutoff that selects coordinates of small remaining energy -/

namespace BinaryF
noncomputable section
open Finset

def tail (x : Vec) (n : ℕ) := ∑ k ∈ x.support with n ≤ k, (x k)^2

theorem tail_on {x : Vec} {s : Finset ℕ} (h : x.support ⊆ s) (n : ℕ) :
    tail x n = ∑ k ∈ s with n ≤ k, (x k)^2 := by
  apply sum_subset (filter_subset_filter _ h)
  intro k hk hk'
  have e : x k = 0 := Finsupp.notMem_support_iff.mp fun m =>
    hk' (mem_filter.mpr ⟨m,(mem_filter.mp hk).2⟩)
  simp [e]

theorem tail_nn (x : Vec) (n : ℕ) : 0 ≤ tail x n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem tail_le (x : Vec) (n : ℕ) : tail x n ≤ en x := by
  rw [en_on (Subset.rfl : x.support ⊆ x.support)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem tail_mono (x : Vec) {m n : ℕ} (h : m ≤ n) : tail x n ≤ tail x m := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro k hk
  obtain ⟨a,b⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨a,h.trans b⟩

theorem tail_zero (x : Vec) : ∃ n, tail x n ≤ 1/128 := by
  refine ⟨x.support.sup id + 1, ?_⟩
  have e : x.support.filter (fun k => x.support.sup id + 1 ≤ k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    have : k ≤ x.support.sup id := le_sup (f := id) h1
    omega
  rw [tail,e,sum_empty]
  norm_num

theorem ss_sub {x y : Vec} {s : Finset ℕ} (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    (x-y).support ⊆ s := by
  intro i hi
  by_contra he
  have h : x i = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hx h))
  have k : y i = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hy h))
  simp [h,k] at hi

theorem ss_add {x y : Vec} {s : Finset ℕ} (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    (x+y).support ⊆ s := by
  intro i hi
  by_contra he
  have h : x i = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hx h))
  have k : y i = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hy h))
  simp [h,k] at hi

theorem tail_diff {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) (n : ℕ) :
    (tail x n - tail y n)^2 ≤ 4 * en (x-y) := by
  let s := x.support ∪ y.support
  have h : x.support ⊆ s := subset_union_left
  have k : y.support ⊆ s := subset_union_right
  have e : tail x n - tail y n =
      ∑ i ∈ s with n ≤ i, (x-y) i * (x+y) i := by
    rw [tail_on h,tail_on k,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Finsupp.sub_apply,Finsupp.add_apply]
    ring
  rw [e]
  apply (sum_mul_sq_le_sq_mul_sq _ (fun i => (x-y) i) (fun i => (x+y) i)).trans
  rw [← tail_on (ss_sub h k),← tail_on (ss_add h k),mul_comm 4]
  refine mul_le_mul (tail_le _ _) ((tail_le _ _).trans ?_) (tail_nn _ _) (en_nn _)
  rw [en_add]
  linarith [(dot_bounds hx hy).2]

def gate (x : Vec) (n : ℕ) := max 0 (1 - 64 * tail x n)

theorem gate_nn (x : Vec) (n : ℕ) : 0 ≤ gate x n := le_max_left _ _

theorem gate_le (x : Vec) (n : ℕ) : gate x n ≤ 1 :=
  max_le zero_le_one (by linarith [tail_nn x n])

theorem gate_sq (x : Vec) (n : ℕ) : gate x n ^ 2 ≤ 1 := by
  nlinarith [gate_nn x n,gate_le x n]

theorem gate_large {x : Vec} {n : ℕ} (h : tail x n ≤ 1/128) : 1/2 ≤ gate x n :=
  le_max_of_le_right (by linarith)

theorem gate_diff {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) (n : ℕ) :
    (gate x n - gate y n)^2 ≤ 16384 * en (x-y) := by
  have contract (u v : ℝ) : (max 0 u - max 0 v)^2 ≤ (u-v)^2 := by
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
    · rw [max_eq_right hu,max_eq_right hv]
    · rw [max_eq_right hu,max_eq_left hv]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hv]
    · rw [max_eq_left hu,max_eq_right hv]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hv]
    · rw [max_eq_left hu,max_eq_left hv,sub_self]
      simpa using sq_nonneg (u-v)
  apply (contract _ _).trans
  linarith [tail_diff hx hy n]

end
end BinaryF

/- A gated shift with energy bounded away from zero

At the first tail of energy at most 1/128 the gate is at least one half
from then on. The preceding tail supplies enough energy to the shift.
If the first such tail starts at zero, the new initial coordinate suffices. -/

namespace BinaryF
noncomputable section
open Finset

def nextSet (s : Finset ℕ) := insert 0 (s.image Nat.succ)

def coord (x : Vec) : ℕ → ℝ
  | 0 => gate x 0
  | n+1 => x n * gate x (n+1)

def w (x : Vec) : Vec :=
  Finsupp.onFinset (nextSet x.support) (coord x) (by
    intro i hi
    cases i with
    | zero => simp [nextSet]
    | succ i =>
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr (fun e => hi (by simp [coord,e])),rfl⟩)

theorem wzero (x : Vec) : w x 0 = gate x 0 := rfl
theorem wsucc (x : Vec) (i : ℕ) : w x (i+1) = x i * gate x (i+1) := rfl

theorem w_subset {x : Vec} {s : Finset ℕ} (h : x.support ⊆ s) :
    (w x).support ⊆ nextSet s := by
  intro i hi
  cases i with
  | zero => simp [nextSet]
  | succ i =>
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨i,h (Finsupp.mem_support_iff.mpr ?_),rfl⟩
    intro e
    exact Finsupp.mem_support_iff.mp hi (by rw [wsucc,e,zero_mul])

theorem en_next {v : Vec} {s : Finset ℕ} (h : v.support ⊆ nextSet s) :
    en v = v 0 ^ 2 + ∑ i ∈ s, v (i+1)^2 := by
  rw [en_on h,nextSet,sum_insert (by simp),sum_image Nat.succ_injective.injOn]

theorem w_upper {x : Vec} (hx : en x ≤ 1) : en (w x) ≤ 2 := by
  have h : x.support ⊆ x.support := Subset.rfl
  rw [en_next (w_subset h),wzero]
  have hs : (∑ i ∈ x.support, w x (i+1)^2) ≤ en x := by
    rw [en_on h]
    apply sum_le_sum
    intro i _
    rw [wsucc, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (gate_sq _ _)
  linarith [gate_sq x 0]

theorem w_lower (x : Vec) : 1/512 ≤ en (w x) := by
  classical
  have h : x.support ⊆ x.support := Subset.rfl
  rw [en_next (w_subset h),wzero]
  obtain ⟨m,hm,hmin⟩ : ∃ m, tail x m ≤ 1/128 ∧ ∀ k < m, ¬ tail x k ≤ 1/128 :=
    ⟨Nat.find (tail_zero x),Nat.find_spec (tail_zero x),fun _ => Nat.find_min (tail_zero x)⟩
  cases m with
  | zero =>
    have hn : 0 ≤ ∑ i ∈ x.support, w x (i+1)^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [gate_large hm]
  | succ m =>
    have hl : (1/4) * tail x m ≤ ∑ i ∈ x.support, w x (i+1)^2 := by
      rw [tail,mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => m ≤ k) x.support)
        (fun _ _ _ => sq_nonneg _))
      apply sum_le_sum
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have hh := gate_large ((tail_mono x (Nat.succ_le_succ hi')).trans hm)
      rw [wsucc,mul_pow,mul_comm (1/4)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith [not_le.mp (hmin m (by omega)),sq_nonneg (gate x 0)]

theorem split_square (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem w_diff {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) :
    en (w x - w y) ≤ 49154 * en (x-y) := by
  let s := x.support ∪ y.support
  have h : x.support ⊆ s := subset_union_left
  have k : y.support ⊆ s := subset_union_right
  let D := en (x-y)
  have hD : 0 ≤ D := en_nn _
  have part : (∑ i ∈ s, (w x - w y) (i+1)^2) ≤
      2 * en (x-y) + (32768 * D) * en y := by
    rw [en_on (ss_sub h k),en_on k,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Finsupp.sub_apply,wsucc,wsucc,Finsupp.sub_apply]
    have e : x i * gate x (i+1) - y i * gate y (i+1) =
        (x i-y i)*gate x (i+1) + y i*(gate x (i+1)-gate y (i+1)) := by ring
    rw [e]
    apply (split_square _ _).trans
    rw [mul_pow,mul_pow]
    have u := mul_le_of_le_one_right (sq_nonneg (x i-y i)) (gate_sq x (i+1))
    have v := mul_le_mul_of_nonneg_left (gate_diff hx hy (i+1)) (sq_nonneg (y i))
    dsimp [D]
    linarith
  rw [en_next (ss_sub (w_subset h) (w_subset k)),Finsupp.sub_apply,wzero,wzero]
  have he := mul_le_of_le_one_right (show 0 ≤ 32768*D by positivity) hy
  dsimp [D] at *
  linarith [gate_diff hx hy 0]

end
end BinaryF

/- A rational rescaling of the shift into the unit ball

The output has energy at least 1/10 but starts where the input tail has
energy at most 1/64. The extra square in stereo_identity controls the
sensitivity of the rescaling without estimating each denominator separately. -/

namespace BinaryF
noncomputable section
open Finset

def denom (v : Vec) := 1 + 16 * en v
def stereo (v : Vec) := (8 / denom v) • v
def move (x : Vec) := stereo (w x)

theorem denom_ge (v : Vec) : 1 ≤ denom v := by
  unfold denom
  linarith [en_nn v]

theorem denom_pos (v : Vec) : 0 < denom v := lt_of_lt_of_le zero_lt_one (denom_ge v)

theorem stereo_en (v : Vec) : en (stereo v) = 64 * en v / (denom v)^2 := by
  rw [stereo,en_scale,div_pow,div_mul_eq_mul_div]
  norm_num

theorem move_ball (x : Vec) : en (move x) ≤ 1 := by
  have h := denom_pos (w x)
  rw [move, stereo_en,div_le_iff₀ (by positivity)]
  unfold denom
  linarith [sq_nonneg (1-16*en (w x))]

theorem move_lower {x : Vec} (hx : en x ≤ 1) : 1/10 ≤ en (move x) := by
  have h := denom_pos (w x)
  rw [move,stereo_en,le_div_iff₀ (by positivity)]
  unfold denom
  have u := w_upper hx
  have l := w_lower x
  linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

theorem small_tail {x : Vec} {i : ℕ} (hi : move x i ≠ 0) : tail x i ≤ 1/64 := by
  by_contra! h
  have e : gate x i = 0 := max_eq_left (by linarith)
  apply hi
  rw [move,stereo,Finsupp.smul_apply,smul_eq_mul]
  cases i with
  | zero => rw [wzero,e,mul_zero]
  | succ i => rw [wsucc,e,mul_zero,mul_zero]

theorem displacement {x : Vec} (hx : en x ≤ 1) : 1/32 ≤ en (x - move x) := by
  classical
  have lower := move_lower hx
  have ex : ∃ i, move x i ≠ 0 := by
    by_contra! h
    have he : move x = 0 := Finsupp.ext h
    rw [he,en_zero] at lower
    norm_num at lower
  let n := Nat.find ex
  have tn := small_tail (Nat.find_spec ex)
  have all : tail (move x) n = en (move x) := by
    unfold tail
    rw [filter_true_of_mem (fun i hi => Nat.find_min' ex (Finsupp.mem_support_iff.mp hi))]
    exact (en_on (Subset.rfl : (move x).support ⊆ (move x).support)).symm
  have h : tail (move x) n ≤ 2 * tail x n + 2 * tail (x-move x) n := by
    let s := x.support ∪ (move x).support
    have h : x.support ⊆ s := subset_union_left
    have k : (move x).support ⊆ s := subset_union_right
    rw [tail_on k,tail_on h,tail_on (ss_sub h k),mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Finsupp.sub_apply]
    linarith [sq_nonneg (2*x i - move x i)]
  change tail x n ≤ _ at tn
  linarith [tail_le (x - move x) n]

set_option maxHeartbeats 600000 in
theorem stereo_identity (x y : Vec) :
    (denom x * denom y)^2 * en (stereo x - stereo y) + 1024*(en x-en y)^2 =
      64*(denom x * denom y)*en (x-y) := by
  rw [en_sub,stereo,stereo,en_scale,en_scale,scale_dot,dot_scale,en_sub]
  have h := denom_pos x
  have k := denom_pos y
  field_simp
  unfold denom
  ring

theorem sensitivity {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) :
    en (move x - move y) ≤ 4194304 * en (x-y) := by
  have hh := stereo_identity (w x) (w y)
  let p := denom (w x) * denom (w y)
  have hp : 1 ≤ p := one_le_mul_of_one_le_of_one_le (denom_ge _) (denom_ge _)
  have hp' : 0 < p := by linarith
  have h : p^2 * en (move x - move y) ≤ 64*p*en (w x - w y) := by
    unfold p move
    linarith [sq_nonneg (en (w x) - en (w y))]
  have h' : en (move x - move y) ≤ 64 * en (w x - w y) := by
    apply le_of_mul_le_mul_left _ hp'
    have e := mul_le_mul_of_nonneg_right (show p ≤ p^2 by nlinarith) (en_nn (move x - move y))
    linarith
  linarith [w_diff hx hy,en_nn (x-y)]

end
end BinaryF

/- Recursive coloring and the pointwise lower bound on variance -/

namespace BinaryF
noncomputable section

variable {d : ℕ}

-- The empty word serves as a marker. Every recursive call in the marked
-- case has strictly fewer words, regardless of the branching factor d.
def color (d : ℕ) (E : Sample) : Vec :=
  if _h : [] ∈ E then
    move (avg (fun i : Fin d => color d (cut (parent i.val) E)))
  else 0
termination_by E.card
decreasing_by exact cut_lt _h _

theorem color_ball (d : ℕ) (E : Sample) : en (color d E) ≤ 1 := by
  rw [color]
  split
  · exact move_ball _
  · rw [en_zero]; exact zero_le_one

def atWord (d : ℕ) (E : Sample) (p : Word) := color d (cut p E)

def P (E : Sample) (i : Fin d) := atWord d E (parent i.val)
def Q (E : Sample) (i j : Fin d) := atWord d E (child i.val j.val)

def markers (d : ℕ) := Finset.univ.image (fun i : Fin d => parent i.val)

theorem recurse {E : Sample} (h : markers d ⊆ E) (i : Fin d) :
    P E i = move (avg (Q E i)) := by
  have hi : [] ∈ cut (parent i.val) E := by
    rw [cut_mem,List.append_nil]
    exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  unfold P atWord
  rw [color,dif_pos hi]
  simp only [cut_cut]
  rfl

theorem P_ball (E : Sample) (i : Fin d) : en (P E i) ≤ 1 := color_ball _ _
theorem Q_ball (E : Sample) (i j : Fin d) : en (Q E i j) ≤ 1 := color_ball _ _

theorem avg_gap (hd : 0 < d) {E : Sample} (h : markers d ⊆ E) :
    (d:ℝ) / 32 ≤ 4194304 * ∑ i : Fin d, en (avg (Q E i) - avg (d := d) (P E)) := by
  let u := avg (d := d) (P E)
  have hu : en u ≤ 1 := avg_ball hd (P_ball E)
  have J := jensen hd (fun i : Fin d => P E i - move u)
  rw [avg_sub,avg_const hd] at J
  have hd' : (0:ℝ) < d := by positivity
  calc
    (d:ℝ) / 32 = d * (1/32 : ℝ) := by ring
    _ ≤ d * en (u - move u) := mul_le_mul_of_nonneg_left (displacement hu) hd'.le
    _ ≤ ∑ i : Fin d, en (P E i - move u) := J
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [recurse h i]
      exact sensitivity (avg_ball hd (Q_ball E i)) hu

def variance (E : Sample) (i j k : Fin d) :=
  dot (Q E i j - P E j) (Q E i k - P E k)

theorem row_sum (hd : 0 < d) (E : Sample) (i : Fin d) :
    (∑ j, ∑ k, variance E i j k) = (d:ℝ)^2 * en (avg (Q E i) - avg (d := d) (P E)) := by
  unfold variance
  simp only [← dot_sum,← sum_dot]
  rw [total hd (fun j => Q E i j - P E j),avg_sub,← en, en_scale]

-- All calculations involving d stay symbolic. Only the last application
-- specializes this bound to the chosen branching factor.
theorem variance_lower (hd : 0 < d) (hd' : (d:ℝ) = 4294967296)
    {E : Sample} (h : markers d ⊆ E) :
    32 * (d:ℝ)^2 ≤ ∑ i : Fin d, ∑ j, ∑ k, variance E i j k := by
  simp only [row_sum hd,← Finset.mul_sum]
  have e := avg_gap hd h
  rw [mul_comm 32]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith

end
end BinaryF

/- Quantization and equality of the resulting finite expectations

The range includes the endpoint 2*d. Prefix substitution transports the
entire bucket event before we restrict any estimate to the marker event. -/

namespace BinaryF
noncomputable section
open Finset
open scoped Classical

variable {d : ℕ}

def bucket (d : ℕ) (x y : Vec) := ⌊(d:ℝ) * (1 + dot x y)⌋₊
def approxDot (d : ℕ) (x y : Vec) := (bucket d x y : ℝ) / d

theorem bucket_mem (d : ℕ) {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) :
    bucket d x y ∈ range (2*d+1) := by
  rw [mem_range,Nat.lt_succ_iff]
  have h : 0 ≤ (d:ℝ) * (1 + dot x y) :=
    mul_nonneg (by positivity) (by linarith [(dot_bounds hx hy).1])
  have e : (bucket d x y : ℝ) ≤ (↑(2*d) : ℝ) := by
    apply (Nat.floor_le h).trans
    push_cast
    nlinarith [(dot_bounds hx hy).2]
  exact_mod_cast e

theorem close (hd : 0 < d) {x y : Vec} (hx : en x ≤ 1) (hy : en y ≤ 1) :
    1 + dot x y - 1/(d:ℝ) ≤ approxDot d x y ∧ approxDot d x y ≤ 1 + dot x y := by
  have pos : (0:ℝ) < d := by positivity
  have h : 0 ≤ (d:ℝ) * (1 + dot x y) :=
    mul_nonneg pos.le (by linarith [(dot_bounds hx hy).1])
  rw [approxDot, bucket,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · rw [sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith [Nat.lt_floor_add_one ((d:ℝ) * (1 + dot x y))]
  · linarith [Nat.floor_le h]

def event (d : ℕ) (p q : Word) (t : ℕ) :=
  {E : Sample | bucket d (atWord d E p) (atWord d E q) = t}

theorem ordered_mass (m : Law) (d : ℕ) {p q : Word} (h : OrderedPair p q) (t : ℕ) :
    m.mass (event d p q t) = m.mass (event d (C 1) (C 3) t) := by
  obtain ⟨g,hp,hq⟩ := h
  rw [← m.invariant g (event d (C 1) (C 3) t)]
  congr 1
  ext E
  simp only [event,Set.mem_ofPred_eq,Set.mem_preimage,atWord,cut_act hp,cut_act hq]

theorem pair_mass (m : Law) (d : ℕ) {p q : Word} (h : Pair p q) (t : ℕ) :
    m.mass (event d p q t) = m.mass (event d (C 1) (C 3) t) := by
  rcases h with h|h
  · exact ordered_mass m d h t
  · have e : event d p q t = event d q p t := by
      ext E
      simp only [event,Set.mem_ofPred_eq,bucket,dot_comm (atWord d E p) (atWord d E q)]
    rw [e,ordered_mass m d h t]

def expected (m : Law) (d : ℕ) :=
  ∑ t ∈ range (2*d+1), (t:ℝ) / d * m.mass (event d (C 1) (C 3) t)

theorem eval_pair (m : Law) (d : ℕ) {p q : Word} (h : Pair p q) :
    Eval m.toProb (fun E => approxDot d (atWord d E p) (atWord d E q)) (expected m d) := by
  let F := fun (t : ℕ) (E : Sample) => if E ∈ event d p q t then (t:ℝ)/d else 0
  have he : (fun E => approxDot d (atWord d E p) (atWord d E q)) =
      fun E => ∑ t ∈ range (2*d+1), F t E := by
    funext E
    have hb : bucket d (atWord d E p) (atWord d E q) ∈ range (2*d+1) :=
      bucket_mem d (color_ball _ _) (color_ball _ _)
    rw [sum_eq_single_of_mem _ hb]
    · simp [F,event,approxDot]
    · intro t _ ht
      simp [F,event,Ne.symm ht]
  rw [he,expected]
  apply Eval.sum (F := F)
  intro t
  rw [← pair_mass m d h t]
  exact Eval.single m.toProb _ _

end
end BinaryF

/- Cancellation on distinct triples

Rounding costs at most 4*d^2 in total. Each equality between two indices
costs at most another 4*d^2. The three losses together with rounding still
leave a lower bound of 16*d^2, whereas the signed expectation vanishes. -/

namespace BinaryF
noncomputable section
open Finset

variable {d : ℕ}

-- Drop every triple for which a nested pair or a diagonal might occur.
def score (i j k : Fin d) (E : Sample) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then
    approxDot d (Q E i j) (Q E i k) - approxDot d (Q E i j) (P E k) -
    approxDot d (P E j) (Q E i k) + approxDot d (P E j) (P E k)
  else 0

theorem score_eval (m : Law) (i j k : Fin d) : Eval m.toProb (score i j k) 0 := by
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have hij := mt Fin.ext h.1
    have hik := mt Fin.ext h.2.1
    have hjk := mt Fin.ext h.2.2
    have h₁ := eval_pair m d (siblings i.val hjk)
    have h₂ := eval_pair m d (mixed j.val hik)
    have h₃ := eval_pair m d (show Pair (parent j.val) (child i.val k.val) from
      Or.symm (mixed k.val hij))
    have h₄ := eval_pair m d (parents hjk)
    have e := ((h₁.sub h₂).sub h₃).add h₄
    rw [sub_self,zero_sub,neg_add_cancel] at e
    unfold score
    simp only [if_pos h]
    exact e
  · unfold score
    simp only [if_neg h]
    exact Eval.zero _

theorem variance_eq (E : Sample) (i j k : Fin d) :
    variance E i j k = dot (Q E i j) (Q E i k) - dot (Q E i j) (P E k) -
      dot (P E j) (Q E i k) + dot (P E j) (P E k) := by
  rw [variance,sub_dot,dot_sub,dot_sub]
  ring

theorem score_bound (hd : 0 < d) (E : Sample) (i j k : Fin d) :
    variance E i j k ≤ score i j k E + 4/(d:ℝ) +
      (if i = j then 4 else 0) + (if i = k then 4 else 0) + (if j = k then 4 else 0) := by
  rw [variance_eq,score]
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · rw [if_pos h,if_neg h.1,if_neg h.2.1,if_neg h.2.2]
    have t₁ := (close hd (Q_ball E i j) (Q_ball E i k)).1
    have t₂ := (close hd (Q_ball E i j) (P_ball E k)).2
    have t₃ := (close hd (P_ball E j) (Q_ball E i k)).2
    have t₄ := (close hd (P_ball E j) (P_ball E k)).1
    have ht : 0 ≤ 1/(d:ℝ) := by positivity
    rw [show 4/(d:ℝ) = 4 * (1/d) by ring]
    linarith
  · rw [if_neg h]
    have he : (4:ℝ) ≤ (if i = j then 4 else 0) + (if i = k then 4 else 0) +
        (if j = k then 4 else 0) := by
      split_ifs <;> first | norm_num1; done | exact False.elim (h ⟨by assumption,by assumption,by assumption⟩)
    have hp : 0 ≤ 4/(d:ℝ) := by positivity
    linarith [(dot_bounds (Q_ball E i j) (Q_ball E i k)).2,
      (dot_bounds (Q_ball E i j) (P_ball E k)).1,
      (dot_bounds (P_ball E j) (Q_ball E i k)).1,
      (dot_bounds (P_ball E j) (P_ball E k)).2]

theorem score_lower (hd : 0 < d) (hd' : (d:ℝ) = 4294967296)
    {E : Sample} (h : markers d ⊆ E) :
    16 * (d:ℝ)^2 ≤ ∑ i : Fin d, ∑ j, ∑ k, score i j k E := by
  have he := (variance_lower hd hd' h).trans
    (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => score_bound hd E i j k)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,if_true,← mul_sum] at he
  have hp : (d:ℝ) ≠ 0 := by positivity
  have e : (d:ℝ) * (4/d) = 4 := by field_simp
  rw [e] at he
  linarith

theorem impossible (m : Law) (d : ℕ) (hd : 0 < d) (hd' : (d:ℝ) = 4294967296) :
    False := by
  have h : Eval m.toProb (fun E => ∑ i : Fin d, ∑ j, ∑ k, score i j k E) 0 :=
    Eval.cancel fun i => Eval.cancel fun j => Eval.cancel fun k => score_eval m i j k
  have bad : 16 * (d:ℝ)^2 ≤ 0 :=
    h.lower (m.large (markers d)) fun _ he => score_lower hd hd' he
  exact (not_le_of_gt (by positivity)) bad

theorem nonamenable : ¬ OMA.S_mo_488967.Amenable G := by
  intro h
  obtain ⟨m⟩ := transfer h
  exact impossible m 4294967296 (by norm_num) (by norm_num)

end
end BinaryF

open BinaryF in
theorem OMA.solution : OMA.R_mo_488967_R1.H1 := by
  exact ⟨G,inferInstance,ga,gb,generated,relOne,relTwo,nonamenable⟩
