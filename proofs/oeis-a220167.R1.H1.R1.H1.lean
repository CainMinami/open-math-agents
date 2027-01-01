import OMAReductions.R_oeis_a220167_R1_H1_R1

-- Source: https://oeis.org/A220167
-- Credit: @ckpxgfnksd-max for the recurrence reduction, @MonMothma1ABY for
-- the dart model, @Alienchisel for the statement.
open Equiv Equiv.Perm Finset
namespace Tetra

variable {D : Type} [Fintype D]

def near (p : Perm D) (x y : D) : Prop := y = x ∨ y = p x ∨ y = p (p x)

lemma orbit (p : Perm D) (h : ∀ i, p (p (p i)) = i) {x y : D}
    (e : p.SameCycle x y) : near p x y := by
  classical
  obtain ⟨i,_,_,hi⟩ := e.exists_pow_eq p
  suffices ∀ n : ℕ, near p x ((p ^ n) x) from hi ▸ this i
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [pow_succ', mul_apply]
    rcases ih with a|a|a <;> simp [near,a]
    exact Or.inl (h x)

-- Equality in the bound on cycles forces every orbit to have length three.
lemma count (p : Perm D) (h : ∀ i, p (p i) ≠ i) :
    Nat.card (Quot p.SameCycle) * 3 ≤ Fintype.card D ∧
    (Nat.card (Quot p.SameCycle) * 3 = Fintype.card D ↔ ∀ i, p (p (p i)) = i) := by
  classical
  let Q := Quot p.SameCycle
  let _ : Fintype Q := Fintype.ofFinite _
  let f : D → Q := Quot.mk _
  let S (q : Q) := univ.filter fun i => f i = q
  have step (i : D) : f (p i) = f i := Quot.sound (sameCycle_apply_left.mpr SameCycle.rfl)
  have incl (i : D) : ({i,p i,p (p i)} : Finset D) ⊆ S (f i) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> simp [S,step]
  have ne (i : D) : p i ≠ i := fun e => h i (by rw [e,e])
  have size (i : D) : ({i,p i,p (p i)} : Finset D).card = 3 := by
    simp [(ne i).symm, (h i).symm, (ne (p i)).symm]
  have lower (q : Q) (_ : q ∈ univ) : 3 ≤ (S q).card := by
    obtain ⟨i,rfl⟩ := (show Function.Surjective f from Quot.mk_surjective) q
    exact (size i).symm.le.trans (card_le_card (incl i))
  have total : ∑ q, (S q).card = Fintype.card D := by
    simpa [S] using sum_fiberwise univ f (fun _ => (1 : ℕ))
  have lhs : Nat.card (Quot p.SameCycle) * 3 = ∑ _ : Q, (3 : ℕ) := by
    change Nat.card Q * 3 = _
    simp [Nat.card_eq_fintype_card]
  rw [lhs, ← total, sum_eq_sum_iff_of_le lower]
  refine ⟨sum_le_sum lower, ?_, ?_⟩
  · intro eq i
    have e := eq_of_subset_of_card_le (incl i) ((eq _ (mem_univ _)).symm.le.trans (size i).ge)
    have mem : p (p (p i)) ∈ S (f i) := by simp [S,step]
    rw [← e] at mem
    simpa [h i,ne i] using mem
  · intro tri q _
    obtain ⟨i,rfl⟩ := (show Function.Surjective f from Quot.mk_surjective) q
    rw [← size i]
    apply congrArg Finset.card
    apply Subset.antisymm (incl i)
    intro j hj
    have e : f j = f i := (mem_filter.mp hj).2
    have cyc : p.SameCycle i j :=
      @Quotient.exact D ⟨_, SameCycle.equivalence p⟩ i j e.symm
    simpa [near] using orbit p tri cyc


abbrev Dart (n : ℕ) := Bool × Fin (n+1)
def reversal (n : ℕ) : Perm (Dart n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
abbrev root (n : ℕ) : Dart n := (false,0)

def Valid (n : ℕ) (p : Perm (Dart n)) : Prop :=
  let e := reversal n
  let q := p * e
  let V := p.SameCycle
  let F := q.SameCycle
  (∀ s : Dart n → Prop, s (root n) → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
  Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
  (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
  (∀ i j, V i j → F i j → i = j) ∧
  ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l

abbrev MapP (n : ℕ) := {p // Valid n p}
def rel (n : ℕ) (p q : MapP n) :=
  ∃ g : Perm (Dart n), g (root n) = root n ∧ g * reversal n = reversal n * g ∧ g*p.val = q.val*g

abbrev X := Dart 5
abbrev E := reversal 5
abbrev R := root 5

-- Vertex triples (0 1 2), (6 3 4), (7 10 5), (8 11 9), with reversal adding 6 mod 12.
def turn (x : X) : X :=
  if x.1 then ![(false,3),(true,4),(true,5),(true,2),(false,5),(true,3)] x.2
  else ![(false,1),(false,2),(false,0),(false,4),(true,0),(true,1)] x.2

lemma rot3 : ∀ i, turn (turn (turn i)) = i := by decide +kernel

def P : Perm X := ⟨turn,fun i => turn (turn i),rot3,rot3⟩
abbrev F := P * E

lemma face3 : ∀ i, F (F (F i)) = i := by decide +kernel

-- Use only the three possible positions in each vertex and face.

set_option maxRecDepth 4096 in
lemma check :
    (∀ i, P (P i) ≠ i ∧ F (F i) ≠ i) ∧
    (∀ i j, near P i j → near F i j → i = j) ∧
    ∀ i j k l, near P i j → near F j k → near P k l → near F l i →
      i ≠ j → j ≠ k → E i = k ∨ E j = l := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i j h
    rcases h with h₁ | h₁ | h₁ <;> subst j <;> unfold near <;> revert i <;> decide +kernel
  · intro i j k l a b c
    rcases a with h₁ | h₁ | h₁ <;> subst j <;>
      rcases b with h₁ | h₁ | h₁ <;> subst k <;>
      rcases c with h₁ | h₁ | h₁ <;> subst l <;>
      unfold near <;> revert i <;> decide +kernel


lemma ee : ∀ i, E (E i) = i := by decide +kernel

-- Representatives of the twelve rooted words. The second row is the
-- reversal of the first thanks to p E p = E p² E.
def label (p : Perm X) (x : X) : X :=
  if x.1 then ![E R,E (p R),E (p (p R)),p (p (E (p (p R)))),p (E (p R)),p (E (p (p R)))] x.2
  else ![R,p R,p (p R),p (E R),p (p (E R)),p (p (E (p R)))] x.2

lemma conn (s : X → Prop) (h : s R) (step : ∀ i, s i → s (P i) ∧ s (E i)) : ∀ i, s i := by
  have a {i} (hi : s i) := (step i hi).1
  have b {i} (hi : s i) := (step i hi).2
  rintro ⟨u,i⟩
  cases u <;> fin_cases i
  · exact h
  · exact a h
  · exact a (a h)
  · exact a (b h)
  · exact a (a (b h))
  · exact a (a (b (a h)))
  · exact b h
  · exact b (a h)
  · exact b (a (a h))
  · exact a (a (b (a (a h))))
  · exact a (b (a h))
  · exact a (b (a (a h)))

lemma moves (p : Perm X) (hp : ∀ x, p (p (p x)) = x)
    (hq : ∀ x, (p*E) ((p*E) ((p*E) x)) = x) :
    (∀ i, label p (P i) = p (label p i)) ∧ (∀ i, label p (E i) = E (label p i)) := by
  have braid (x : X) : p (E (p x)) = E (p (p (E x))) := by
    have e := hq (E x)
    simp only [mul_apply, ee] at e
    have f := congrArg (fun y => E (p (p y))) e
    simpa only [hp, ee] using f
  have rev (x : X) : p (p (E (p (p x)))) = E (p (E x)) := by
    -- Reverse the braid at p² x.
    have g := braid (p (p x))
    rw [hp] at g
    exact (by rw [g,ee] : E (p (E x)) = p (p (E (p (p x))))).symm
  constructor
  · rintro ⟨u,i⟩
    cases u <;> fin_cases i <;> first | rfl | exact (hp _).symm
  · suffices ∀ i : Fin 6, label p (true,i) = E (label p (false,i)) by
      rintro ⟨u,i⟩
      cases u
      · exact this i
      · change label p (false,i) = E (label p (true,i))
        rw [this, ee]
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact rev R
    · exact braid R
    · exact braid (p R)


lemma valid : Valid 5 P := by
  obtain ⟨h,hv,hf⟩ := check
  refine ⟨conn, ?_, h, fun i j a b => hv i j (orbit _ rot3 a) (orbit _ face3 b),
    fun i j k l a b c d => hf i j k l (orbit _ rot3 a) (orbit _ face3 b)
      (orbit _ rot3 c) (orbit _ face3 d)⟩
  have v := (count P (fun i => (h i).1)).2.mpr rot3
  have f := (count F (fun i => (h i).2)).2.mpr face3
  change Nat.card (Quot P.SameCycle) + Nat.card (Quot F.SameCycle) = 8
  have : Fintype.card X = 12 := by decide
  omega

lemma unique (p : MapP 5) : rel 5 ⟨P, valid⟩ p := by
  obtain ⟨reach,euler,sq,_⟩ := p.property
  obtain ⟨v,hv⟩ := count p.val (fun i => (sq i).1)
  obtain ⟨f,hf⟩ := count (p.val * E) (fun i => (sq i).2)
  have size : Fintype.card (Dart 5) = 12 := by decide
  change Nat.card (Quot p.val.SameCycle) + Nat.card (Quot (p.val * E).SameCycle) = 8 at euler
  obtain ⟨a,b⟩ := moves p.val (hv.mp (by omega)) (hf.mp (by omega))
  have onto : Function.Surjective (label p.val) := by
    refine reach (Set.range (label p.val)) ⟨R,rfl⟩ ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨P i,a i⟩,⟨E i,b i⟩⟩
  exact ⟨Equiv.ofBijective _ onto.bijective_of_finite,rfl,Equiv.ext b,Equiv.ext a⟩

end Tetra
open Tetra

theorem OMA.solution : OMA.R_oeis_a220167_R1_H1_R1.H1 := by
  change Nat.card (Quot (rel 4)) = 0 ∧ Nat.card (Quot (rel 5)) = 1
  constructor
  · have empty : IsEmpty (Quot (rel 4)) := by
      constructor
      intro q
      induction q using Quot.inductionOn with
      | _ p =>
        obtain ⟨_,euler,sq,_⟩ := p.property
        have v := (Tetra.count p.val (fun i => (sq i).1)).1
        have f := (Tetra.count (p.val * reversal 4) (fun i => (sq i).2)).1
        have size : Fintype.card (Dart 4) = 10 := by decide
        change Nat.card (Quot p.val.SameCycle) + Nat.card (Quot (p.val * reversal 4).SameCycle) = 7 at euler
        omega
    exact Nat.card_of_isEmpty
  · apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨Quot.mk _ ⟨P,valid⟩, ?_⟩
    exact Quot.ind fun p => (Quot.sound (Tetra.unique p)).symm
