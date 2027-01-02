import OMAStatements.S_galvin_countable_chain_cover_conjecture

-- Reduction galvin-countable-chain-cover-conjecture.R1 of Galvin’s conjecture on countable chain covers
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_galvin_countable_chain_cover_conjecture_R1

/-!
## Countably closed decisions and countable chain covers

The model argument and the ordinary order-theoretic argument are separate.
The last theorem constructs the test family, the decision relation and the
cover inside the given structure using its instances of Separation and
Replacement. No external countability assumption on the structure is used.

The first hypothesis isolates model existence for a fragment of game
reflection. To see the connection, let Player I request a point of X in
each round below ω₁ and let Player II reply with a natural number. Demand
that every countable initial history be realized by one member of F, in
the sense that it contains each requested pair. On any aleph-one subset
Player II can use the same member of F throughout. GRP+ would supply a
global strategy. Use bounded histories following the strategy as conditions,
ordered by end extension. A countable chain has its union for a bound.
Let L of a history be the family of all tests realizing it. This explains
the first hypothesis without reference to partial orders on X. For GRP+
and the relative consistency result of König see Dorais, A note on
conjectures of F. Galvin and R. Rado, arXiv:1110.6563, §4, Theorem 4.5.

The second hypothesis concerns only preservation. The lemmas
countable_descent and galvin_of_game_reflection below give the mathematical
argument in ordinary Lean, including the step from a winning coloring
strategy to a single coloring. The second hypothesis asks for preservation
*inside* models of ZFC. Quantification over internal sets, especially the
model's sequences of conditions, matters for that step. Neither the model
existence hypothesis nor that internal transfer is assumed by the ordinary
lemmas. Both remain premises of the reduction.
-/

open OMA.S_galvin_countable_chain_cover_conjecture

/-- Generic compactness for countable choices. We use each member of F
through the ordered pairs it contains. Each condition retains a nonempty family of tests. -/
def H1 : Prop :=
  ∃ (M : Type) (E : M → M → Prop) (w : M), ModelsZFC E ∧ IsOmega E w ∧
    ∀ X F, ¬ IsCountable E X →
    (∀ q, IsSubset E q X → HasCardAlephOne E q →
      ∃ b, E b F ∧ ∀ x, E x q → ∃ n, E n w ∧ Related E b x n) →
    ∃ T s L, IsPartialOrderOn E s T ∧ (∃ p, E p T) ∧
      (∀ a, IsSubset E a T → IsCountable E a → IsChainFor E s a →
        ∃ p, E p T ∧ ∀ t, E t a → Related E s p t) ∧
      IsFunctionOn E L T ∧
      (∀ p B, Related E L p B → IsSubset E B F ∧ ∃ b, E b B) ∧
      (∀ p t B C, Related E s t p → Related E L p B → Related E L t C →
        IsSubset E C B) ∧
      ∀ p x, E p T → E x X →
        ∃ t n, E t T ∧ Related E s t p ∧ E n w ∧
          ∀ B b, Related E L t B → E b B → Related E b x n

/-- Preservation of countable chain covers under countably closed forcing.
D codes persistent decisions indexed by a condition, a point and a color. -/
def H2 : Prop :=
  ∀ (M : Type) (E : M → M → Prop), ModelsZFC E →
    ∀ P r w T s D, IsPartialOrderOn E r P → IsOmega E w →
    IsPartialOrderOn E s T → (∃ p, E p T) →
    (∀ a, IsSubset E a T → IsCountable E a → IsChainFor E s a →
      ∃ p, E p T ∧ ∀ t, E t a → Related E s p t) →
    (let d := fun p x n => ∃ z, IsOrderedPair E z x n ∧ Related E D p z
     (∀ p x, E p T → E x P → ∃ t n, E t T ∧ Related E s t p ∧ E n w ∧ d t x n) →
     (∀ p t x n, E p T → E t T → E x P → E n w →
       Related E s t p → d p x n → d t x n) →
     (∀ p x y n, E p T → E x P → E y P → E n w → d p x n → d p y n →
       Related E r x y ∨ Related E r y x) →
       ∃ b, (∀ x, E x P → ∃ n, E n w ∧ Related E b x n) ∧
       ∀ x y n, E x P → E y P → E n w → Related E b x n → Related E b y n →
         Related E r x y ∨ Related E r y x)

/- The next lemmas prove the ordinary mathematical version of preservation.
They give a proof to internalize. In an arbitrary model even the sequences
used in taking lower bounds must belong to that model. -/

open Set
variable {α β : Type*} [PartialOrder α] [Preorder β]

lemma below_of_blocked {x y z : α} (hx : x < y) (hn : ¬ x < z)
    (hc : y ≤ z ∨ z ≤ y) : z < y := by
  have h : ¬y ≤ z := fun hy => hn (hx.trans_le hy)
  exact lt_of_le_not_ge (hc.resolve_left h) h

lemma fusion (closed : ∀ f : ℕ → β, (∀ n, f (n+1) ≤ f n) → ∃ q, ∀ n, q ≤ f n) (p : β) (U : ℕ → β → Prop)
    (persist : ∀ i a b, b ≤ a → U i a → U i b)
    (dense : ∀ i a, a ≤ p → ∃ b ≤ a, U i b) :
    ∃ r ≤ p, ∀ i, U i r := by
  let T := {a : β // a ≤ p}
  have step : ∀ i (a : T), ∃ b : T, b.val ≤ a.val ∧ U i b.val := by
    intro i a
    obtain ⟨b,hb,hu⟩ := dense i a a.property
    exact ⟨⟨b, hb.trans a.property⟩, hb, hu⟩
  choose g hg using step
  let a : ℕ → T := Nat.rec ⟨p, le_rfl⟩ (fun i s => g i s)
  obtain ⟨r,hr⟩ := closed (fun i => (a i).val) (fun i => (hg i (a i)).1)
  exact ⟨r, hr 0, fun i => persist i _ r (hr (i+1)) (hg i (a i)).2⟩

/-- In the large region Q every initial obstruction is small. Stabilize the
colors which can be removed above a point, before choosing the point x. -/
lemma stabilize
    {d : β → α → ℕ → Prop}
    (closed : ∀ f : ℕ → β, (∀ n, f (n+1) ≤ f n) → ∃ q, ∀ n, q ≤ f n)
    (dense : ∀ p x, ∃ q ≤ p, ∃ n, d q x n)
    (stay : ∀ {p q x n}, q ≤ p → d p x n → d q x n)
    (sound : ∀ {p x y n}, d p x n → d p y n → x ≤ y ∨ y ≤ x)
    (p : β) {J : Set α → Prop}
    (zero : J ∅)
    (down : ∀ {A B}, A ⊆ B → J B → J A)
    (add : ∀ {A B}, J A → J B → J (A ∪ B))
    (seq : ∀ f : ℕ → Set α, (∀ n, J (f n)) → J (⋃ n, f n))
    (Q : Set α) (large : ¬ J Q) (tiny : ∀ x ∈ Q, J {y ∈ Q | ¬ x < y}) :
    ∃ R ⊆ Q, ¬ J R ∧ ∀ x ∈ Q, ∃ t ∈ Q, ∀ y ∈ R, ¬ x < y → y < t := by
  classical
  let ban (n : ℕ) (a : β) :=
    ∃ b ∈ Q, ∀ z ∈ Q, b < z → ∀ s ≤ a, ¬ d s z n
  have mono : ∀ n a b, b ≤ a → ban n a → ban n b := by
    rintro n a b hba ⟨x,hx,hc⟩
    exact ⟨x,hx,fun z hz hlt t ht => hc z hz hlt t (ht.trans hba)⟩
  let U (n : ℕ) (a : β) := ∀ b ≤ a, ban n b → ban n a
  have upU : ∀ n a b, b ≤ a → U n a → U n b :=
    fun n a b hab hu z hz he => mono n a b hab (hu z (hz.trans hab) he)
  have dnU : ∀ n a, a ≤ p → ∃ b ≤ a, U n b := by
    intro n a _
    by_cases e : ∃ b ≤ a, ban n b
    · obtain ⟨b,hb,he⟩ := e
      exact ⟨b,hb,fun _ _ _ => he⟩
    · exact ⟨a,le_rfl,fun b hb he => (e ⟨b,hb,he⟩).elim⟩
  obtain ⟨r,_,hr⟩ := fusion closed p U upU dnU
  let A (n : ℕ) := {y ∈ Q | ban n r ∧ ∃ s ≤ r, d s y n}
  have small : J (⋃ n, A n) := by
    apply seq
    intro n
    by_cases he : ban n r
    · obtain ⟨b,hb,hc⟩ := he
      apply down _ (tiny b hb)
      rintro y ⟨hy,_,s,hs,hd⟩
      exact ⟨hy,fun ht => hc y hy ht s hs hd⟩
    · exact down (B := ∅) (fun _ hy => (he hy.2.1).elim) zero
  let R := Q \ ⋃ n, A n
  refine ⟨R, sdiff_subset, fun hs => large (down ?_ (add hs small)), ?_⟩
  · intro y hy
    by_cases e : y ∈ ⋃ n, A n
    · exact Or.inr e
    · exact Or.inl ⟨hy,e⟩
  intro x hx
  let V (n : ℕ) (s : β) := ¬ ban n r → ∃ z ∈ Q, x < z ∧ d s z n
  have upV : ∀ n a b, b ≤ a → V n a → V n b := by
    intro n a b hab hv he
    obtain ⟨z,hz,hxz,hd⟩ := hv he
    exact ⟨z,hz,hxz,stay hab hd⟩
  have dnV : ∀ n a, a ≤ r → ∃ b ≤ a, V n b := by
    intro n a ha
    by_cases e : ban n r
    · exact ⟨a,le_rfl,fun hn => (hn e).elim⟩
    by_contra! hbad
    apply e (hr n a ha ?_)
    refine ⟨x,hx,?_⟩
    exact fun z hz hlt s hs hd => hbad s hs (fun _ => ⟨z,hz,hlt,hd⟩)
  obtain ⟨s,hs,hV⟩ := fusion closed r V upV dnV
  have picks : ∀ n, ∃ z ∈ Q, ¬ ban n r → x < z ∧ d s z n := by
    intro n
    by_cases he : ban n r
    · exact ⟨x,hx,fun hn => (hn he).elim⟩
    obtain ⟨z,hz,hzd⟩ := hV n he
    exact ⟨z,hz,fun _ => hzd⟩
  choose z hz hz' using picks
  obtain ⟨t,ht⟩ : ∃ t ∈ Q, ∀ n, z n < t := by
    by_contra! hn
    apply large (down _ (seq (fun n => {y ∈ Q | ¬ z n < y})
      (fun n => tiny _ (hz n))))
    intro y hy
    obtain ⟨n,hny⟩ := hn y hy
    exact mem_iUnion.mpr ⟨n,hy,hny⟩
  refine ⟨t,ht.1,?_⟩
  rintro y ⟨hy,hn⟩ hxy
  obtain ⟨u,hu,n,hd⟩ := dense s y
  have he : ¬ ban n r := fun hb => hn (mem_iUnion.mpr ⟨n,hy,hb,u,hu.trans hs,hd⟩)
  obtain ⟨hlt,hdz⟩ := hz' n he
  exact (below_of_blocked hlt hxy (sound (stay hu hdz) hd)).trans (ht.2 n)

/-- If the initial obstructions in R have bounds, each incomparability
component is small. Iterate the bound operation starting at a vertex.
Every neighbor of a point in stage n enters by stage n+1. -/
lemma small_of_bounded
    {J : Set α → Prop}
    (down : ∀ {A B}, A ⊆ B → J B → J A)
    (seq : ∀ f : ℕ → Set α, (∀ n, J (f n)) → J (⋃ n, f n))
    (join : ∀ (S : Set α) (f : α → Set α), (∀ x ∈ S, x ∈ f x ∧ J (f x)) →
    (∀ x ∈ S, ∀ y ∈ S, (¬x ≤ y ∧ ¬y ≤ x) → f x = f y) → J S)
    {R Q : Set α} (hr : R ⊆ Q)
    (tiny : ∀ x ∈ Q, J {y ∈ Q | ¬ x < y})
    (hb : ∀ x ∈ Q, ∃ t ∈ Q, ∀ y ∈ R, ¬ x < y → y < t) : J R := by
  classical
  let cell (a : α) := {x | ∀ C : Set α, a ∈ C →
    (∀ b ∈ R, b ∈ C → ∀ y ∈ R, (¬b ≤ y ∧ ¬y ≤ b) → y ∈ C) → x ∈ C}
  apply join R cell (fun a ha => ⟨fun _ h _ => h, ?_⟩)
  · intro x hx y hy hi
    exact Set.Subset.antisymm
      (fun _ hz C hC hc => hz C (hc y hy hC x hx ⟨hi.2,hi.1⟩) hc)
      (fun _ hz C hC hc => hz C (hc x hx hC y hy hi) hc)
  have ht : ∀ x : Q, ∃ t : Q, ∀ y ∈ R, ¬ x.val < y → y < t.val := by
    intro x
    obtain ⟨t,hq,he⟩ := hb x x.property
    exact ⟨⟨t,hq⟩,he⟩
  choose t H using ht
  let b : ℕ → Q := Nat.rec ⟨a,hr ha⟩ (fun _ z => t z)
  let A (n : ℕ) := {y ∈ Q | ¬ (b n).val < y}
  apply down _ (seq A (fun n => tiny _ (b n).property))
  intro z hz
  apply hz
  · exact mem_iUnion.mpr ⟨0,hr ha,lt_irrefl a⟩
  intro x hx hxA y hy hi
  obtain ⟨n,_,hn⟩ := mem_iUnion.mp hxA
  refine mem_iUnion.mpr ⟨n+1,hr hy,?_⟩
  exact fun he => hi.1 ((H (b n) x hx hn).trans he).le

/-- In any component the part above a fixed vertex is small. Along one
incomparability edge the new predecessors lie in a single neighborhood. -/
lemma upper_small
    {d : β → α → ℕ → Prop}
    (closed : ∀ f : ℕ → β, (∀ n, f (n+1) ≤ f n) → ∃ q, ∀ n, q ≤ f n)
    (dense : ∀ p x, ∃ q ≤ p, ∃ n, d q x n)
    (stay : ∀ {p q x n}, q ≤ p → d p x n → d q x n)
    (sound : ∀ {p x y n}, d p x n → d p y n → x ≤ y ∨ y ≤ x)
    (p : β)
    {J : Set α → Prop} {S : Set α}
    (zero : J ∅)
    (one : ∀ x ∈ S, J {x})
    (nb : ∀ x ∈ S, J {y ∈ S | (¬x ≤ y ∧ ¬y ≤ x)})
    (down : ∀ {A B}, A ⊆ B → J B → J A)
    (add : ∀ {A B}, J A → J B → J (A ∪ B))
    (seq : ∀ f : ℕ → Set α, (∀ n, J (f n)) → J (⋃ n, f n))
    (join : ∀ (S : Set α) (f : α → Set α), (∀ x ∈ S, x ∈ f x ∧ J (f x)) →
    (∀ x ∈ S, ∀ y ∈ S, (¬x ≤ y ∧ ¬y ≤ x) → f x = f y) → J S)
    {a : α} (ha : a ∈ S) (U : Set α)
    (reach : ∀ x ∈ U, ∀ C : Set α, a ∈ C →
      (∀ b ∈ S, b ∈ C → ∀ y ∈ S, (¬b ≤ y ∧ ¬y ≤ b) → y ∈ C) → x ∈ C) :
    J {x ∈ U | a < x} := by
  have sub : U ⊆ S := fun x hx => reach x hx S ha (fun _ _ _ _ hy _ => hy)
  let C (b : α) := {z ∈ S | z < b ∧ ¬ z < a}
  have prop : ∀ x ∈ U, J (C x) := by
    intro x hx
    apply reach x hx {b | J (C b)}
    · exact down (B := ∅) (fun _ h' => (h'.2.2 h'.2.1).elim) zero
    intro b hb hC y _ hi
    apply down _ (add hC (nb b hb))
    rintro z ⟨hz,hzy,hza⟩
    by_cases hzb : z < b
    · exact Or.inl ⟨hz,hzb,hza⟩
    · have hn : ¬ b ≤ z := fun e => hi.1 (e.trans hzy.le)
      exact Or.inr ⟨hz,hn,fun e => hzb (lt_of_le_not_ge e hn)⟩
  let Q := {x ∈ U | a < x}
  have tiny : ∀ x ∈ Q, J {y ∈ Q | ¬ x < y} := by
    rintro x ⟨hx,_⟩
    have hM := sub hx
    apply down _ (add (prop x hx) (add (one x hM) (nb x hM)))
    rintro y ⟨⟨hy,hay⟩,hn⟩
    have hyM := sub hy
    by_cases hyx : y ≤ x
    · rcases hyx.eq_or_lt with e|l
      · exact Or.inr (Or.inl e)
      · exact Or.inl ⟨hyM,l,not_lt_of_ge hay.le⟩
    · exact Or.inr (Or.inr ⟨hyM,fun e => hn (lt_of_le_not_ge e hyx),hyx⟩)
  by_contra he
  obtain ⟨R,hr,large,hb⟩ := stabilize closed dense stay sound p zero down add seq Q he tiny
  exact large (small_of_bounded down seq join hr tiny hb)

lemma small_all
    {d : β → α → ℕ → Prop}
    (closed : ∀ f : ℕ → β, (∀ n, f (n+1) ≤ f n) → ∃ q, ∀ n, q ≤ f n)
    (dense : ∀ p x, ∃ q ≤ p, ∃ n, d q x n)
    (stay : ∀ {p q x n}, q ≤ p → d p x n → d q x n)
    (sound : ∀ {p x y n}, d p x n → d p y n → x ≤ y ∨ y ≤ x)
    (p : β)
    {J : Set α → Prop} {S : Set α}
    (zero : J ∅)
    (one : ∀ x ∈ S, J {x})
    (nb : ∀ x ∈ S, J {y ∈ S | (¬x ≤ y ∧ ¬y ≤ x)})
    (down : ∀ {A B}, A ⊆ B → J B → J A)
    (add : ∀ {A B}, J A → J B → J (A ∪ B))
    (seq : ∀ f : ℕ → Set α, (∀ n, J (f n)) → J (⋃ n, f n))
    (join : ∀ (S : Set α) (f : α → Set α), (∀ x ∈ S, x ∈ f x ∧ J (f x)) →
    (∀ x ∈ S, ∀ y ∈ S, (¬x ≤ y ∧ ¬y ≤ x) → f x = f y) → J S) : J S := by
  let cell (a : α) := {x | ∀ C : Set α, a ∈ C →
    (∀ b ∈ S, b ∈ C → ∀ y ∈ S, (¬b ≤ y ∧ ¬y ≤ b) → y ∈ C) → x ∈ C}
  have small : ∀ a ∈ S, J (cell a) := by
    intro a ha
    have sub : cell a ⊆ S := fun _ hx => hx S ha (fun _ _ _ _ hy _ => hy)
    have low : J {x ∈ cell a | x < a} := by
      apply upper_small (α := αᵒᵈ) (d := d) (S := S) closed dense stay
        (fun h₁ h₂ => (sound h₁ h₂).symm) p zero one _ down add seq _ ha (cell a)
      · exact fun x hx C hc H => hx C hc (fun b hb hC y hy hi => H b hb hC y hy ⟨hi.2,hi.1⟩)
      · intro x hx
        refine down ?_ (nb x hx)
        exact fun y hy => ⟨hy.1,hy.2.2,hy.2.1⟩
      · exact fun A f hr he => join A f hr (fun x hx y hy hi => he x hx y hy ⟨hi.2,hi.1⟩)
    have up := upper_small closed dense stay sound p zero one nb down add seq join
      ha (cell a) (fun _ hx => hx)
    apply down _ (add low (add up (add (one a ha) (nb a ha))))
    intro x hx
    by_cases e : x = a
    · exact Or.inr (Or.inr (Or.inl e))
    by_cases hxa : x ≤ a
    · exact Or.inl ⟨hx,lt_of_le_of_ne hxa e⟩
    by_cases hax : a ≤ x
    · exact Or.inr (Or.inl ⟨hx,lt_of_le_of_ne hax (Ne.symm e)⟩)
    exact Or.inr (Or.inr (Or.inr ⟨sub hx,hax,hxa⟩))
  apply join S cell (fun x hx => ⟨fun _ h _ => h, small x hx⟩)
  intro x hx y hy hi
  exact Set.Subset.antisymm
    (fun _ hz C hC hc => hz C (hc y hy hC x hx ⟨hi.2,hi.1⟩) hc)
    (fun _ hz C hC hc => hz C (hc x hx hC y hy hi) hc)

/-- One refinement for each point. If two incomparable points receive
the same temporary label, their refinements coincide and rule out n. -/
lemma one_step
    {d : β → α → ℕ → Prop}
    (closed : ∀ f : ℕ → β, (∀ n, f (n+1) ≤ f n) → ∃ q, ∀ n, q ≤ f n)
    (dense : ∀ p x, ∃ q ≤ p, ∃ n, d q x n)
    (stay : ∀ {p q x n}, q ≤ p → d p x n → d q x n)
    (sound : ∀ {p x y n}, d p x n → d p y n → x ≤ y ∨ y ≤ x)
    (p : β) (n : ℕ) :
  ∃ (f : α → ℕ) (g : α → β), (∀ x ∈ univ, g x ≤ p) ∧
    ∀ x ∈ univ, ∀ y ∈ univ, (¬x ≤ y ∧ ¬y ≤ x) → f x = f y →
      g x = g y ∧ ∀ t ≤ g x, ¬ d t x n := by
  classical
  let Good (S : Set α) :=
    ∃ (f : α → ℕ) (g : α → β), (∀ x ∈ S, g x ≤ p) ∧
      ∀ x ∈ S, ∀ y ∈ S, (¬x ≤ y ∧ ¬y ≤ x) → f x = f y →
        g x = g y ∧ ∀ t ≤ g x, ¬ d t x n
  have glue {S : Set α} (i : α → ℕ) (A : α → Set α)
      (ha : ∀ x ∈ S, x ∈ A x ∧ Good (A x))
      (he : ∀ x ∈ S, ∀ y ∈ S, (¬x ≤ y ∧ ¬y ≤ x) → i x = i y → A x = A y) :
      Good S := by
    let _ : Nonempty β := ⟨p⟩
    have useA : ∀ B, Good B → ∃ (f : α → ℕ) (g : α → β), (∀ x ∈ B, g x ≤ p) ∧
        ∀ x ∈ B, ∀ y ∈ B, (¬x ≤ y ∧ ¬y ≤ x) → f x = f y →
          g x = g y ∧ ∀ t ≤ g x, ¬ d t x n := fun _ h => h
    choose! f g H using useA
    refine ⟨fun x => Nat.pair (i x) (f (A x) x), fun x => g (A x) x,
            fun x hx => (H _ (ha x hx).2).1 x (ha x hx).1, ?_⟩
    intro x hx y hy hxy eq
    obtain ⟨hi,hf⟩ := Nat.pair_eq_pair.mp eq
    have hyA := (ha y hy).1
    have e := he x hx y hy hxy hi
    dsimp only
    rw [← e] at hf hyA ⊢
    exact (H _ (ha x hx).2).2 x (ha x hx).1 y hyA hxy hf

  have good_union {A B : Set α} (hA : Good A) (hB : Good B) :
      Good (A ∪ B) := by
    apply glue (fun x => if x ∈ A then 0 else 1) (fun x => if x ∈ A then A else B)
    · intro x hx
      split
      · exact ⟨by assumption,hA⟩
      · exact ⟨hx.resolve_left (by assumption),hB⟩
    intro x _ y _ _ he
    split_ifs at he ⊢ <;> rfl

  have good_avoid {S : Set α} (q : β) (hq : q ≤ p)
      (hn : ∀ x ∈ S, ∀ t ≤ q, ¬ d t x n) : Good S :=
    ⟨fun _ => 0, fun _ => q, fun _ _ => hq, fun x hx _ _ _ _ => ⟨rfl,hn x hx⟩⟩

  let M := {x | ∃ q ≤ p, d q x n}
  have inside : Good M := by
    refine small_all closed dense stay sound p ?_ ?_ ?_ ?_ (fun h₁ h₂ => good_union h₁ h₂) ?_ ?_
    · exact good_avoid p le_rfl (fun _ hx => (notMem_empty _ hx).elim)
    · intro x _
      refine ⟨fun _ => 0,fun _ => p,fun _ _ => le_rfl,?_⟩
      rintro _ rfl _ rfl hi
      exact (hi.1 le_rfl).elim
    · rintro x ⟨q,hq,hx⟩
      apply good_avoid q hq
      rintro y ⟨_,hi⟩ t ht hy
      exact (sound (stay ht hx) hy).elim hi.1 hi.2
    · rintro A B hab ⟨f,g,hg,he⟩
      exact ⟨f,g,fun x hx => hg x (hab hx),
        fun x hx y hy => he x (hab hx) y (hab hy)⟩
    · intro A hA
      choose! i hi using (fun x (hx : x ∈ ⋃ k, A k) => mem_iUnion.mp hx)
      exact glue i (fun x => A (i x)) (fun x hx => ⟨hi x hx,hA _⟩)
        (fun _ _ _ _ _ e => congrArg A e)
    · intro S A ha he
      exact glue (fun _ => 0) A ha (fun x hx y hy hi _ => he x hx y hy hi)
  have outside : Good (Mᶜ) :=
    good_avoid p le_rfl (fun x hx q hq hd => hx ⟨q,hq,hd⟩)
  change Good univ
  simpa using good_union inside outside

/-- Countable closure cannot add a countable chain cover to a ground poset
which admits none. Here d p x n records a persistent color assertion. -/
lemma countable_descent
    {d : β → α → ℕ → Prop}
    (closed : ∀ f : ℕ → β, (∀ n, f (n+1) ≤ f n) → ∃ q, ∀ n, q ≤ f n)
    (dense : ∀ p x, ∃ q ≤ p, ∃ n, d q x n)
    (stay : ∀ {p q x n}, q ≤ p → d p x n → d q x n)
    (sound : ∀ {p x y n}, d p x n → d p y n → x ≤ y ∨ y ≤ x)
    (p : β) :
    ∃ c : α → ℕ, ∀ x y, c x = c y → x ≤ y ∨ y ≤ x := by
  classical
  have step := one_step closed dense stay sound
  choose f g hg he using step
  let a (x : α) : ℕ → β := Nat.rec p (fun n q => g q n x)
  let k (x : α) : ℕ → ℕ := Nat.rec 0 (fun n i => Nat.pair i (f (a x n) n x))
  have obs (x y : α) (hi : ¬x ≤ y ∧ ¬y ≤ x) : ∀ n, k x n = k y n → a x n = a y n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro e
      have hh : k x m = k y m ∧ f (a x m) m x = f (a y m) m y := Nat.pair_eq_pair.mp e
      obtain ⟨h₁,h₂⟩ := hh
      change g (a x m) m x = g (a y m) m y
      rw [← ih h₁] at h₂ ⊢
      exact (he _ m _ (mem_univ x) _ (mem_univ y) hi h₂).1
  have has : ∀ x, ∃ n, ∃ q ≤ a x (n+1), d q x n := by
    intro x
    obtain ⟨r,hr⟩ := closed (a x) (fun n => hg _ n x (mem_univ x))
    obtain ⟨q,hq,n,hn⟩ := dense r x
    exact ⟨n,q,hq.trans (hr (n+1)),hn⟩
  choose m q hq hd using has
  refine ⟨fun x => Nat.pair (m x) (k x (m x+1)), ?_⟩
  intro x y hc
  by_contra! hi
  obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp hc
  rw [← h₁] at h₂
  have hh : k x (m x) = k y (m x) ∧
      f (a x (m x)) (m x) x = f (a y (m x)) (m x) y := Nat.pair_eq_pair.mp h₂
  obtain ⟨e,eq⟩ := hh
  rw [← obs x y hi _ e] at eq
  exact (he _ _ x (mem_univ _) y (mem_univ _) hi eq).2 _ (hq x) (hd x)


/-- Ordinary conditional theorem for uncountable posets. Use the countable
color game of Dorais, arXiv:1110.6563, Theorem 4.6, on the incomparability
graph. The displayed game hypothesis is the instance of GRP+ with all
aleph-one subsets as the club. Histories, ordered by end extension, give
persistent decisions. The preservation lemma removes the treeability
assumption on the graph that was used for extracting colors there. -/
lemma galvin_of_game_reflection {A : Type*} [PartialOrder A] [Uncountable A] :
    let I := Set.Iio (Ordinal.omega.{0} 1)
    let Play := fun H : Set (I × A) =>
      (∃ i, ∀ j x, (j,x) ∈ H → j < i) ∧
      (∀ j x, (j,x) ∈ H → ∀ i, i < j → ∃ a, (i,a) ∈ H) ∧
      ∀ i x y, (i,x) ∈ H → (i,y) ∈ H → x = y
    let before := fun (H : Set (I × A)) (i : I) => {z ∈ H | z.1 < i}
    let Said := fun (s : Set (I × A) → A → ℕ) (H : Set (I × A)) (x : A) (n : ℕ) =>
      ∃ i, (i,x) ∈ H ∧ s (before H i) x = n
    let win := fun (s : Set (I × A) → A → ℕ) (X : Set A) =>
      ∀ H, Play H → (∀ i x, (i,x) ∈ H → x ∈ X) →
        ∀ x y n, Said s H x n → Said s H y n → x ≤ y ∨ y ≤ x
    ((∀ X : Set A, Cardinal.mk X = Cardinal.aleph 1 → ∃ s, win s X) →
      ∃ s, win s univ) →
    (∀ X : Set A, Cardinal.mk X = Cardinal.aleph 1 →
      ∃ C : ℕ → Set A, (∀ n, IsChain (· ≤ ·) (C n)) ∧ X ⊆ ⋃ n, C n) →
    ∃ C : ℕ → Set A, (∀ n, IsChain (· ≤ ·) (C n)) ∧ univ ⊆ ⋃ n, C n := by
  classical
  intro I Play before Said win reflectGame loc
  have rest : ∀ X : Set A, Cardinal.mk X = Cardinal.aleph 1 → ∃ s, win s X := by
    intro X hX
    obtain ⟨C,hc,hu⟩ := loc X hX
    choose! c h using (fun x (hx : x ∈ X) => mem_iUnion.mp (hu hx))
    refine ⟨fun _ x => c x,?_⟩
    rintro H _ hi x y n ⟨i,hix,e⟩ ⟨j,hjy,f⟩
    by_cases eq : x = y
    · exact Or.inl eq.le
    have hx := h x (hi _ _ hix)
    have hy := h y (hi _ _ hjy)
    change c x = n at e
    change c y = n at f
    rw [e] at hx
    rw [f] at hy
    exact hc n hx hy eq
  obtain ⟨s,hs⟩ := reflectGame rest
  have bounds (f : ℕ → I) : ∃ i, ∀ n, f n < i := by
    let g : ℕ → Ordinal.{0} := fun n => Order.succ (f n).val
    have small : ∀ i, g i < Ordinal.omega 1 :=
      fun i => (Cardinal.isSuccLimit_omega 1).succ_lt (f i).property
    refine ⟨⟨⨆ i, g i, Ordinal.iSup_lt_omega_one small⟩,fun n => ?_⟩
    change (f n).val < ⨆ i, g i
    exact lt_of_lt_of_le (Order.lt_succ _) (le_ciSup (f := g) Ordinal.bddAbove_of_small n)
  let T := OrderDual {H : Set (I × A) // Play H}
  let played (p : T) := (OrderDual.ofDual p).val
  have valid (p : T) : Play (played p) := (OrderDual.ofDual p).property
  have extend {p q : T} (h : q ≤ p) : played p ⊆ played q := h
  have persists {p q : T} {x : A} {n : ℕ}
      (h : q ≤ p) (hx : Said s (played p) x n) : Said s (played q) x n := by
    obtain ⟨i,hi,hn⟩ := hx
    have eq : before (played q) i = before (played p) i := by
      apply Set.Subset.antisymm
      · rintro ⟨j,y⟩ ⟨hj,hji⟩
        obtain ⟨z,hz⟩ := (valid p).2.1 i x hi j hji
        have e := (valid q).2.2 j y z hj (extend h hz)
        subst z
        exact ⟨hz,hji⟩
      exact fun _ hz => ⟨extend h hz.1,hz.2⟩
    exact ⟨i,extend h hi,by rw [eq]; exact hn⟩

  have play_closed
      (f : ℕ → T) (hf : ∀ n, f (n+1) ≤ f n) :
      ∃ q, ∀ n, q ≤ f n := by
    have anti := antitone_nat_of_succ_le hf
    let H := ⋃ n, played (f n)
    have hH : Play H := by
      refine ⟨?_,?_,?_⟩
      · choose b hb using (fun n => (valid (f n)).1)
        obtain ⟨i,hi⟩ := bounds b
        refine ⟨i,fun j x hx => ?_⟩
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx
        exact (hb n j x hn).trans (hi n)
      · intro j x hx i hij
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx
        obtain ⟨a,ha⟩ := (valid (f n)).2.1 _ _ hn _ hij
        exact ⟨a,mem_iUnion.mpr ⟨n,ha⟩⟩
      · intro i x y hx hy
        obtain ⟨m,hm⟩ := mem_iUnion.mp hx
        obtain ⟨n,hn⟩ := mem_iUnion.mp hy
        exact (valid (f (max m n))).2.2 i x y
          (extend (anti (le_max_left m n)) hm) (extend (anti (le_max_right m n)) hn)
    exact ⟨OrderDual.toDual ⟨H,hH⟩, fun n => subset_iUnion (fun j => played (f j)) n⟩

  have query (p : T) (x : A) :
      ∃ q ≤ p, ∃ n, Said s (played q) x n := by
    let L := {i : I | ∀ y, (i,y) ∉ played p}
    have hL : L.Nonempty := by
      obtain ⟨i,hi⟩ := (valid p).1
      exact ⟨i,fun y hy => (lt_irrefl i) (hi i y hy)⟩
    let i := wellFounded_lt.min L hL
    have hi : i ∈ L := wellFounded_lt.min_mem L hL
    let H := insert (i,x) (played p)
    have hv : Play H := by
      refine ⟨?_,?_,?_⟩
      · obtain ⟨b,hb⟩ := (valid p).1
        obtain ⟨k,hk⟩ := bounds (fun _ => max i b)
        refine ⟨k,?_⟩
        rintro j y (e | hy)
        · cases e
          exact lt_of_le_of_lt (le_max_left _ _) (hk 0)
        · exact (hb j y hy).trans (lt_of_le_of_lt (le_max_right _ _) (hk 0))
      · rintro j y (e | hy) k hkj
        · cases e
          have he : ¬k ∈ L := fun h => wellFounded_lt.not_lt_min L h hkj
          by_contra! hn
          exact he (fun z hz => hn z (Or.inr hz))
        obtain ⟨a,ha⟩ := (valid p).2.1 j y hy k hkj
        exact ⟨a,Or.inr ha⟩
      · rintro j y z (e | hy) (e' | hz)
        · cases e
          cases e'
          rfl
        · cases e
          exact (hi _ hz).elim
        · cases e'
          exact (hi _ hy).elim
        · exact (valid p).2.2 _ _ _ hy hz
    exact ⟨OrderDual.toDual ⟨H,hv⟩, subset_insert _ _, s (before H i) x, i, Or.inl rfl, rfl⟩
  have empty : Play (∅ : Set (I × A)) :=
    ⟨⟨⟨0,Ordinal.omega_pos 1⟩,by simp⟩,by simp,by simp⟩
  let p : T := OrderDual.toDual ⟨∅,empty⟩
  obtain ⟨c,hc⟩ := countable_descent (d := fun q => Said s (played q)) play_closed
    query persists (fun {q x y n} => hs _ (valid q) (fun _ _ _ => mem_univ _) x y n) p
  refine ⟨fun n => {x | c x = n}, ?_,fun x _ => mem_iUnion.mpr ⟨c x,rfl⟩⟩
  intro n x hx y hy _
  exact hc x y (Eq.trans hx (Eq.symm hy))

/- Internal coding in an arbitrary membership structure. -/

open FirstOrder FirstOrder.Language
variable {M : Type} (E : M → M → Prop) {k : ℕ}

lemma dMem (i j : Fin k) :
    ∃ φ, ∀ v : Fin k → M, Satisfies E φ v ↔ E (v i) (v j) := by
  let _ := setStructure E
  refine ⟨Relations.formula (L := setLanguage) MemSymbol.mem ![Term.var i, Term.var j], ?_⟩
  intro v
  exact Formula.realize_rel

lemma dEq (i j : Fin k) :
    ∃ φ, ∀ v : Fin k → M, Satisfies E φ v ↔ v i = v j := by
  let _ := setStructure E
  refine ⟨Term.equal (Term.var i) (Term.var j), fun v => ?_⟩
  exact Formula.realize_equal

lemma dAnd {P Q : (Fin k → M) → Prop}
    (hp : ∃ φ, ∀ v, Satisfies E φ v ↔ P v)
    (hq : ∃ φ, ∀ v, Satisfies E φ v ↔ Q v) :
    ∃ φ, ∀ v, Satisfies E φ v ↔ (P v ∧ Q v) := by
  let _ := setStructure E
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ ⊓ ψ,fun v => ?_⟩
  unfold Satisfies at *
  rw [Formula.realize_inf, hφ, hψ]

lemma dOr {P Q : (Fin k → M) → Prop}
    (hp : ∃ φ, ∀ v, Satisfies E φ v ↔ P v)
    (hq : ∃ φ, ∀ v, Satisfies E φ v ↔ Q v) :
    ∃ φ, ∀ v, Satisfies E φ v ↔ (P v ∨ Q v) := by
  let _ := setStructure E
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ ⊔ ψ,fun v => ?_⟩
  unfold Satisfies at *
  rw [Formula.realize_sup, hφ, hψ]

lemma dImp {P Q : (Fin k → M) → Prop}
    (hp : ∃ φ, ∀ v, Satisfies E φ v ↔ P v)
    (hq : ∃ φ, ∀ v, Satisfies E φ v ↔ Q v) :
    ∃ φ, ∀ v, Satisfies E φ v ↔ (P v → Q v) := by
  let _ := setStructure E
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ.imp ψ,fun v => ?_⟩
  unfold Satisfies at *
  rw [Formula.realize_imp, hφ, hψ]

lemma dIff {P Q : (Fin k → M) → Prop}
    (hp : ∃ φ, ∀ v, Satisfies E φ v ↔ P v)
    (hq : ∃ φ, ∀ v, Satisfies E φ v ↔ Q v) :
    ∃ φ, ∀ v, Satisfies E φ v ↔ (P v ↔ Q v) := by
  let _ := setStructure E
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  refine ⟨φ.iff ψ,fun v => ?_⟩
  unfold Satisfies at *
  rw [Formula.realize_iff, hφ, hψ]

lemma dAll {P : (Fin k → M) → M → Prop}
    (hp : ∃ φ, ∀ v : Fin (k+1) → M, Satisfies E φ v ↔ P (fun i => v i.succ) (v 0)) :
    ∃ φ, ∀ v, Satisfies E φ v ↔ ∀ x, P v x := by
  let _ := setStructure E
  obtain ⟨φ,hφ⟩ := hp
  let f : Fin (k+1) → Fin k ⊕ Unit := Fin.cases (.inr ()) Sum.inl
  refine ⟨Formula.iAlls Unit (Formula.relabel f φ),fun v => ?_⟩
  unfold Satisfies at *
  simp only [Formula.realize_iAlls, Formula.realize_relabel, hφ, Function.comp_def,
    f, Fin.cases_zero, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h x => h (fun _ => x),fun h g => h (g ())⟩

lemma dEx {P : (Fin k → M) → M → Prop}
    (hp : ∃ φ, ∀ v : Fin (k+1) → M, Satisfies E φ v ↔ P (fun i => v i.succ) (v 0)) :
    ∃ φ, ∀ v, Satisfies E φ v ↔ ∃ x, P v x := by
  let _ := setStructure E
  obtain ⟨φ,hφ⟩ := hp
  let f : Fin (k+1) → Fin k ⊕ Unit := Fin.cases (.inr ()) Sum.inl
  refine ⟨Formula.iExs Unit (Formula.relabel f φ),fun v => ?_⟩
  unfold Satisfies at *
  simp only [Formula.realize_iExs, Formula.realize_relabel, hφ, Function.comp_def,
    f, Fin.cases_zero, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨g,h⟩ => ⟨g (),h⟩,fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩

lemma dPair (l i j : Fin k) :
    ∃ φ, ∀ v : Fin k → M, Satisfies E φ v ↔ IsPair E (v l) (v i) (v j) := by
  unfold IsPair
  apply dAll E
  apply dIff E
  · apply dMem E
  exact dOr E (dEq E _ _) (dEq E _ _)

lemma dOP (l i j : Fin k) :
    ∃ φ, ∀ v : Fin k → M, Satisfies E φ v ↔ IsOrderedPair E (v l) (v i) (v j) := by
  unfold IsOrderedPair
  apply dEx E
  apply dEx E
  exact dAnd E (dPair E _ _ _) (dAnd E (dPair E _ _ _) (dPair E _ _ _))

lemma dRel (l i j : Fin k) :
    ∃ φ, ∀ v : Fin k → M, Satisfies E φ v ↔ Related E (v l) (v i) (v j) := by
  unfold Related
  apply dEx E
  exact dAnd E (dOP E _ _ _) (dMem E _ _)

variable {E}

lemma exists_op (Z : ModelsZFC E) (x y : M) : ∃ p, IsOrderedPair E p x y := by
  have mk := Z.2.2.1
  obtain ⟨a,ha⟩ := mk x x
  obtain ⟨b,hb⟩ := mk x y
  obtain ⟨p,hp⟩ := mk a b
  exact ⟨p,a,b,ha,hb,hp⟩

lemma same_disj {P : Prop} (h : P ∨ P) : P := h.elim id id

lemma op_unique {p x y u v : M} (a : IsOrderedPair E p x y)
    (b : IsOrderedPair E p u v) : x = u ∧ y = v := by
  have key : ∀ {l r}, IsOrderedPair E p l r →
      (∀ s, E s p → E l s) ∧ (∀ t, (∃ s, E s p ∧ E t s) ↔ t = l ∨ t = r) := by
    rintro l r ⟨c,d,hc,hd,hp⟩
    constructor
    · intro s hs
      rcases (hp s).mp hs with rfl|rfl
      · exact (hc _).mpr (Or.inl rfl)
      · exact (hd _).mpr (Or.inl rfl)
    intro t
    constructor
    · rintro ⟨s,hs,ht⟩
      rcases (hp s).mp hs with rfl|rfl
      · exact Or.inl (same_disj ((hc t).mp ht))
      · exact (hd t).mp ht
    exact fun e => ⟨d,(hp d).mpr (Or.inr rfl),(hd _).mpr e⟩
  have first : x = u := by
    obtain ⟨c,d,hc,_,hp⟩ := b
    exact same_disj ((hc _).mp ((key a).1 c ((hp _).mpr (Or.inl rfl))))
  subst u
  have both (z : M) : z = x ∨ z = y ↔ z = x ∨ z = v :=
    ((key a).2 z).symm.trans ((key b).2 z)
  refine ⟨rfl,?_⟩
  rcases (both y).mp (Or.inr rfl) with e|e
  · rcases (both v).mpr (Or.inr rfl) with f|f
    · exact e.trans f.symm
    · exact f.symm
  exact e

lemma domain_point {f w n c : M} (hf : IsFunctionOn E f w)
    (h : Related E f n c) : E n w := by
  obtain ⟨p,hp,hpf⟩ := h
  obtain ⟨x,y,hx,hxy⟩ := hf.1 p hpf
  exact (op_unique hxy hp).1 ▸ hx

lemma op_bound (Z : ModelsZFC E) (X Y : M) :
    ∃ V, ∀ x y p, E x X → E y Y → IsOrderedPair E p x y → E p V := by
  obtain ⟨d,hd⟩ := Z.2.2.1 X Y
  obtain ⟨u,hu⟩ := Z.2.2.2.1 d
  have pow := Z.2.2.2.2.1
  obtain ⟨a,ha⟩ := pow u
  obtain ⟨V,hV⟩ := pow a
  refine ⟨V,?_⟩
  rintro x y p hx hy ⟨l,r,hl,hr,hp⟩
  have ex := (hu x).mpr ⟨X,(hd _).mpr (Or.inl rfl),hx⟩
  have ey := (hu y).mpr ⟨Y,(hd _).mpr (Or.inr rfl),hy⟩
  apply (hV p).mpr
  intro b hb
  apply (ha b).mpr
  intro c hc
  rcases (hp b).mp hb with rfl|rfl
  · rw [same_disj ((hl c).mp hc)]
    exact ex
  rcases (hr c).mp hc with rfl|rfl
  · exact ex
  · exact ey

lemma omega_unique {w u : M} (Z : ModelsZFC E) (hw : IsOmega E w) (hu : IsOmega E u) :
    w = u :=
  Z.1 w u (fun x => ⟨hw.2 u hu.1 x,hu.2 w hw.1 x⟩)

/-- All the partial color relations with comparable equal-color pairs can
be collected in a single set, using one common bound for their graphs. -/
lemma tests (Z : ModelsZFC E) (V r : M) :
    ∃ F, ∀ b, E b F ↔ IsSubset E b V ∧
      ∀ x y n, Related E b x n → Related E b y n → Related E r x y ∨ Related E r y x := by
  obtain ⟨W,hW⟩ := Z.2.2.2.2.1 V
  have h : ∃ φ, ∀ v : Fin 2 → M, Satisfies E φ v ↔
      ∀ x y n, Related E (v 0) x n → Related E (v 0) y n →
        Related E (v 1) x y ∨ Related E (v 1) y x := by
    apply dAll E
    apply dAll E
    apply dAll E
    exact dImp E (dRel E _ _ _) (dImp E (dRel E _ _ _)
      (dOr E (dRel E _ _ _) (dRel E _ _ _)))
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨F,hF⟩ := Z.2.2.2.2.2.2.2.1 1 φ ![r] W
  exact ⟨F,fun b => (hF b).trans (and_congr (hW b) (hφ _))⟩

lemma graph_from_cover (Z : ModelsZFC E) {P w V r q : M}
    (bound : ∀ x y p, E x P → E y w → IsOrderedPair E p x y → E p V)
    (hw : IsOmega E w) (sub : IsSubset E q P) (cover : IsUnionOfCountablyManyChains E r q) :
    ∃ b, IsSubset E b V ∧
      (∀ x y n, Related E b x n → Related E b y n → Related E r x y ∨ Related E r y x) ∧
      ∀ x, E x q → ∃ n, E n w ∧ Related E b x n := by
  obtain ⟨u,f,hu,hf,hc,hcov⟩ := cover
  obtain rfl := omega_unique Z hw hu
  have h : ∃ φ, ∀ v : Fin 2 → M, Satisfies E φ v ↔
      ∃ x n c, IsOrderedPair E (v 0) x n ∧ Related E (v 1) n c ∧ E x c := by
    apply dEx E
    apply dEx E
    apply dEx E
    exact dAnd E (dOP E _ _ _) (dAnd E (dRel E _ _ _) (dMem E _ _))
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨b,hb⟩ := Z.2.2.2.2.2.2.2.1 1 φ ![f] V
  have mem (p : M) : E p b ↔ E p V ∧
      ∃ x n c, IsOrderedPair E p x n ∧ Related E f n c ∧ E x c :=
    (hb p).trans (and_congr_right (fun _ => hφ _))
  have val : ∀ x n, Related E b x n → ∃ c, Related E f n c ∧ E x c := by
    rintro x n ⟨p,hp,hpb⟩
    obtain ⟨_,a,t,c,he,ht,hx⟩ := (mem p).mp hpb
    obtain ⟨rfl,rfl⟩ := op_unique hp he
    exact ⟨c,ht,hx⟩
  refine ⟨b, fun p hp => ((hb p).mp hp).1, ?_, ?_⟩
  · intro x y n hx hy
    obtain ⟨c,hfc,hxc⟩ := val x n hx
    obtain ⟨a,hfa,hya⟩ := val y n hy
    obtain rfl := (hf.2 n (domain_point hf hfc)).unique hfc hfa
    exact (hc n c hfc).2 x y hxc hya
  intro x hx
  obtain ⟨n,c,hfc,hxc⟩ := hcov x hx
  obtain ⟨p,hp⟩ := exists_op Z x n
  have hn := domain_point hf hfc
  exact ⟨n,hn,p,hp,(mem p).mpr ⟨bound _ _ _ (sub x hx) hn hp,x,n,c,hp,hfc,hxc⟩⟩

/-- Build a single internal ternary relation for all common color decisions.
The right hand side is agreement of every surviving candidate in L(p). -/
lemma decision_graph (Z : ModelsZFC E) (P w T L : M) :
    ∃ D, ∀ p x n, E p T → E x P → E n w →
     ((∃ z, IsOrderedPair E z x n ∧ Related E D p z) ↔
       ∀ B b, Related E L p B → E b B → Related E b x n) := by
  obtain ⟨V,hV⟩ := op_bound Z P w
  obtain ⟨W,hW⟩ := op_bound Z T V
  have h : ∃ φ, ∀ v : Fin 2 → M, Satisfies E φ v ↔
      ∃ p z x n, IsOrderedPair E (v 0) p z ∧ IsOrderedPair E z x n ∧
        ∀ B b, Related E (v 1) p B → E b B → Related E b x n := by
    apply dEx E
    apply dEx E
    apply dEx E
    apply dEx E
    refine dAnd E (dOP E _ _ _) (dAnd E (dOP E _ _ _) ?_)
    apply dAll E
    apply dAll E
    exact dImp E (dRel E _ _ _) (dImp E (dMem E _ _) (dRel E _ _ _))
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨D,hD⟩ := Z.2.2.2.2.2.2.2.1 1 φ ![L] W
  have mem (a : M) : E a D ↔ E a W ∧
      ∃ p z x n, IsOrderedPair E a p z ∧ IsOrderedPair E z x n ∧
        ∀ B b, Related E L p B → E b B → Related E b x n :=
    (hD a).trans (and_congr_right (fun _ => hφ _))
  refine ⟨D,?_⟩
  intro p x n hp hx hn
  constructor
  · rintro ⟨z,hz,a,ha,had⟩
    obtain ⟨_,t,u,y,m,he,hu,hb⟩ := (mem a).mp had
    obtain ⟨rfl,rfl⟩ := op_unique ha he
    obtain ⟨rfl,rfl⟩ := op_unique hz hu
    exact hb
  intro he
  obtain ⟨z,hz⟩ := exists_op Z x n
  obtain ⟨a,ha⟩ := exists_op Z p z
  exact ⟨z,hz,a,ha,(mem a).mpr ⟨hW _ _ _ hp (hV _ _ _ hx hn hz) ha,p,z,x,n,ha,hz,he⟩⟩

/-- Convert the final relation into a sequence in the model. Empty fibers
are allowed. Replacement is applied to a definable ordered-pair graph. -/
lemma cover_from_graph (Z : ModelsZFC E) {P w b r : M} (hw : IsOmega E w)
    (hc : ∀ x, E x P → ∃ n, E n w ∧ Related E b x n)
    (hs : ∀ x y n, E x P → E y P → E n w → Related E b x n → Related E b y n →
        Related E r x y ∨ Related E r y x) :
    IsUnionOfCountablyManyChains E r P := by
  let fiber (n c : M) := ∀ x, E x c ↔ E x P ∧ Related E b x n
  have uniq (n c a : M) (h : fiber n c) (g : fiber n a) : c = a :=
    Z.1 _ _ (fun x => (h x).trans (g x).symm)
  have ex (n : M) : ∃ c, fiber n c := by
    obtain ⟨φ,hφ⟩ := dRel E (k := 3) 1 0 2
    obtain ⟨c,hc'⟩ := Z.2.2.2.2.2.2.2.1 2 φ ![b,n] P
    exact ⟨c,fun x => (hc' x).trans (and_congr_right (fun _ => hφ _))⟩
  have h : ∃ φ, ∀ v : Fin 4 → M, Satisfies E φ v ↔
      ∃ c, IsOrderedPair E (v 1) (v 0) c ∧
        ∀ x, E x c ↔ E x (v 2) ∧ Related E (v 3) x (v 0) := by
    apply dEx E
    refine dAnd E (dOP E _ _ _) ?_
    apply dAll E
    exact dIff E (dMem E _ _) (dAnd E (dMem E _ _) (dRel E _ _ _))
  obtain ⟨φ,hφ⟩ := h
  have sat (n p : M) :
      Satisfies E φ (Fin.cons n (Fin.cons p ![P,b])) ↔ ∃ c, IsOrderedPair E p n c ∧ fiber n c :=
    hφ _
  have rep : ∀ n, E n w → ∃! p, Satisfies E φ (Fin.cons n (Fin.cons p ![P,b])) := by
    intro n _
    obtain ⟨c,hc'⟩ := ex n
    obtain ⟨p,l,r',hl,hr,hp⟩ := exists_op Z n c
    refine ⟨p,(sat n p).mpr ⟨c,⟨l,r',hl,hr,hp⟩,hc'⟩,?_⟩
    intro a ha
    obtain ⟨d,⟨i,j,hi,hj,hd⟩,hf⟩ := (sat n a).mp ha
    obtain rfl := uniq n c d hc' hf
    obtain rfl := Z.1 i l (fun z => (hi z).trans (hl z).symm)
    obtain rfl := Z.1 j r' (fun z => (hj z).trans (hr z).symm)
    exact Z.1 _ _ (fun z => (hd z).trans (hp z).symm)
  obtain ⟨f,hf⟩ := Z.2.2.2.2.2.2.2.2.1 2 φ ![P,b] w rep
  have mem (p : M) : E p f ↔ ∃ n, E n w ∧ ∃ c, IsOrderedPair E p n c ∧ fiber n c :=
    (hf p).trans (exists_congr (fun n => and_congr_right (fun _ => sat n p)))
  have rel (n c : M) : Related E f n c ↔ E n w ∧ fiber n c := by
    constructor
    · rintro ⟨p,hp,hpf⟩
      obtain ⟨m,hm,a,he,ha⟩ := (mem p).mp hpf
      obtain ⟨rfl,rfl⟩ := op_unique hp he
      exact ⟨hm,ha⟩
    rintro ⟨hn,hc'⟩
    obtain ⟨p,hp⟩ := exists_op Z n c
    exact ⟨p,hp,(mem p).mpr ⟨n,hn,c,hp,hc'⟩⟩
  refine ⟨w,f,hw,⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨n,hn,c,hp',_⟩ := (mem p).mp hp
    exact ⟨n,c,hn,hp'⟩
  · intro n hn
    obtain ⟨c,hc'⟩ := ex n
    exact ⟨c,(rel n c).mpr ⟨hn,hc'⟩,fun a ha => uniq _ _ _ ((rel n a).mp ha).2 hc'⟩
  · intro n c he
    obtain ⟨hn,hc'⟩ := (rel n c).mp he
    refine ⟨fun x hx => ((hc' x).mp hx).1, ?_⟩
    intro x y hx hy
    obtain ⟨hxp,hrx⟩ := (hc' x).mp hx
    obtain ⟨hyp,hry⟩ := (hc' y).mp hy
    exact hs _ _ _ hxp hyp hn hrx hry
  intro x hx
  obtain ⟨n,hn,hx'⟩ := hc x hx
  obtain ⟨c,hc'⟩ := ex n
  exact ⟨n,c,(rel n c).mpr ⟨hn,hc'⟩,(hc' x).mpr ⟨hx,hx'⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_galvin_countable_chain_cover_conjecture.main := by
  rintro ⟨M,E,w,Z,hw,compact⟩ descend
  refine ⟨M,E,Z,?_⟩
  intro P r hr hu localCov
  obtain ⟨V,hV⟩ := op_bound Z P w
  obtain ⟨F,hF⟩ := tests Z V r
  have loc : ∀ q, IsSubset E q P → HasCardAlephOne E q →
      ∃ b, E b F ∧ ∀ x, E x q → ∃ n, E n w ∧ Related E b x n := by
    intro q hq ha
    obtain ⟨b,hb,hs,hc⟩ := graph_from_cover Z hV hw hq (localCov q hq ha)
    exact ⟨b,(hF b).mpr ⟨hb,hs⟩,hc⟩
  obtain ⟨T,s,L,ht,ne,closed,funL,sub,mono,dense⟩ := compact P F hu loc
  obtain ⟨D,hD⟩ := decision_graph Z P w T L
  suffices ans : ∃ b, (∀ x, E x P → ∃ n, E n w ∧ Related E b x n) ∧
      ∀ x y n, E x P → E y P → E n w → Related E b x n → Related E b y n →
        Related E r x y ∨ Related E r y x by
    obtain ⟨b,hc,hs⟩ := ans
    exact cover_from_graph Z hw hc hs
  apply descend M E Z P r w T s D hr hw ht ne closed
  · intro p x hp hx
    obtain ⟨t,n,ht',hle,hn,ha⟩ := dense p x hp hx
    exact ⟨t,n,ht',hle,hn,(hD t x n ht' hx hn).mpr ha⟩
  · intro p t x n hp ht' hx hn hle ha
    obtain ⟨B,hB,_⟩ := funL.2 p hp
    apply (hD t x n ht' hx hn).mpr
    intro C b hC hb
    exact (hD p x n hp hx hn).mp ha B b hB (mono p t B C hle hB hC b hb)
  intro p x y n hp hx hy hn ha hc
  obtain ⟨B,hB,_⟩ := funL.2 p hp
  obtain ⟨hsub,b,hb⟩ := sub p B hB
  have test := ((hF b).mp (hsub b hb)).2
  exact test x y n ((hD p x n hp hx hn).mp ha B b hB hb)
    ((hD p y n hp hy hn).mp hc B b hB hb)

end OMA.R_galvin_countable_chain_cover_conjecture_R1
