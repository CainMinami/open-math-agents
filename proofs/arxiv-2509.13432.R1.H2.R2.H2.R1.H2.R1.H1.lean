import OMAReductions.R_arxiv_2509_13432_R1_H2_R2_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Credit: @dchaplinsky
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2509.13432.R1.H2.R2.lean
-- Use full136 and oddFix136 from the parent chain.

/-!
Faber, Problem 6.6, https://arxiv.org/pdf/2509.13432

The small orders split into two infinite families.

* In degree a power of two, a minimal vertex-transitive subgroup
  is a two-group. If it were arc-transitive, any element moving
  the base vertex to a neighbour would generate the whole group.
* On 2p vertices for p an odd prime, take the two orbits of a
  subgroup of order p. Factor the arcs using translations on
  the two layers. A rotation of order p inside the layers and
  its coset across the layers give sharp transitivity. This
  argument does not require arc-transitivity.
-/

namespace OMA.PPrime

open MulAction

/-- A Sylow two-subgroup of a transitive group of degree a power of two
is still transitive. The degree divides each Sylow orbit size times an
odd index, and therefore divides the orbit size itself. -/
private theorem sylow_trans {X G : Type} [Finite X] [Group G] [Finite G]
    [MulAction G X] [IsPretransitive G X] (k : ℕ) (hX : Nat.card X = 2 ^ k)
    (Q : Sylow 2 G) (x y : X) : ∃ g : G, g ∈ Q.toSubgroup ∧ g • x = y := by
  let P := Q.toSubgroup
  let H := stabilizer G x
  have hdiv : H.index ∣ (H ⊓ P).index := Subgroup.index_dvd_of_le inf_le_left
  rw [← Subgroup.relIndex_mul_index (show H ⊓ P ≤ P from inf_le_right),
    Subgroup.inf_relIndex_right] at hdiv
  have hcop : H.index.Coprime P.index := by
    change (stabilizer G x).index.Coprime P.index
    rw [index_stabilizer_of_transitive, hX]
    exact (Nat.prime_two.coprime_pow_of_not_dvd Q.not_dvd_index).symm
  have horb : (stabilizer G x).index ∣ (stabilizer P x).index :=
    hcop.dvd_of_dvd_mul_right hdiv
  rw [index_stabilizer_of_transitive, index_stabilizer] at horb
  have full : orbit P x = Set.univ := by
    by_contra h
    have pos : 0 < (orbit P x).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, mem_orbit_self x⟩
    exact (Set.ncard_lt_card h).not_ge (Nat.le_of_dvd pos horb)
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (show y ∈ orbit P x by rw [full]; trivial)
  exact ⟨g.val, g.property, hg⟩

/-- A connected digraph of degree two on a power of two vertices
cannot have every vertex-transitive subgroup transitive on arcs. -/
theorem exclude {n : ℕ} (E : Fin n → Fin n → Prop) (hn : n ≠ 0)
    (pow : ∃ k : ℕ, n = 2^k)
    (conn : ∀ x y, Relation.ReflTransGen E x y)
    (vt : ∀ x y, ∃ σ : Equiv.Perm (Fin n), σ x = y ∧ ∀ u v, E (σ u) (σ v) ↔ E u v)
    (out : ∀ v, {u | E v u}.ncard = 2)
    (arc : ∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) →
      (∀ x y, ∃ g : G, g.val x=y) →
      (∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v)) : False := by
  classical
  let Aut : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {g | ∀ x y, E x y ↔ E (g x) (g y)}
      one_mem' := fun _ _ => Iff.rfl
      mul_mem' := fun {a b} ha hb x y => (hb x y).trans (ha (b x) (b y))
      inv_mem' := by
        intro g hg x y
        simpa using (hg (g.symm x) (g.symm y)).symm }
  let S : Set (Subgroup (Equiv.Perm (Fin n))) :=
    {K | K ≤ Aut ∧ ∀ x y, ∃ g : K, g.val x = y}
  have hex : S.Nonempty := by
    refine ⟨Aut, le_rfl, ?_⟩
    intro x y
    obtain ⟨g, r, h⟩ := vt x y
    exact ⟨⟨g, fun a b => (h a b).symm⟩, r⟩
  obtain ⟨G, hG, minimal⟩ := (Set.toFinite S).exists_minimal hex
  have trans : ∀ x y, ∃ g : G, g.val x = y := hG.2
  let _ : IsPretransitive G (Fin n) := (isPretransitive_iff G (Fin n)).mpr trans
  have force_top (M : Subgroup G)
      (act : ∀ x y, ∃ g : G, g ∈ M ∧ g.val x = y) : M = ⊤ := by
    have good : M.map G.subtype ∈ S := by
      refine ⟨(Subgroup.map_subtype_le M).trans hG.1, ?_⟩
      intro x y
      obtain ⟨g, hg, eq⟩ := act x y
      exact ⟨⟨g.val, ⟨g,hg,rfl⟩⟩, eq⟩
    have hle : G ≤ M.map G.subtype := minimal good (Subgroup.map_subtype_le M)
    apply top_unique
    intro g _
    obtain ⟨a, ha, h⟩ := hle g.property
    exact (show a = g from Subtype.ext h) ▸ ha
  obtain ⟨k,hk⟩ := pow
  let Q : Sylow 2 G := Classical.arbitrary _
  have deg : Nat.card (Fin n) = 2^k := by simpa using hk
  have Qtop : Q.toSubgroup = ⊤ := force_top _ (sylow_trans k deg Q)
  have isp : IsPGroup 2 G := by
    intro g
    have hg : g ∈ Q.toSubgroup := by rw [Qtop]; trivial
    obtain ⟨m,hm⟩ := Q.isPGroup' ⟨g,hg⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  let _ : Group.IsNilpotent G := isp.isNilpotent
  have edge := arc G (fun g => hG.1 g.property) trans
  let v : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  obtain ⟨a,ha,b,hb,hab⟩ := (Set.one_lt_ncard (Set.toFinite {u | E v u})).mp
    (by rw [out]; decide)
  obtain ⟨g,hg⟩ := trans v a
  -- A normal subgroup containing g moves the tail of any arc to its
  -- head by conjugation. It is therefore transitive by connectivity.
  have gen : Subgroup.zpowers g = ⊤ := by
    rcases eq_top_or_exists_le_coatom (Subgroup.zpowers g) with h | ⟨M,hm,hgM⟩
    · exact h
    exfalso
    have norm : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
      Group.normalizerCondition_of_isNilpotent hm
    apply hm.1
    apply force_top
    intro x y
    induction conn x y with
    | refl => exact ⟨1,M.one_mem,rfl⟩
    | @tail s t _ st ih =>
      obtain ⟨f,hf,hfs⟩ := ih
      obtain ⟨q,hq,hqa⟩ := edge v a s t ha st
      refine ⟨q * g * q⁻¹ * f, M.mul_mem (norm.conj_mem g (hgM (Subgroup.mem_zpowers g)) q) hf, ?_⟩
      change q.val (g.val (q.val.symm (f.val x))) = t
      rw [hfs, ← hq, Equiv.symm_apply_apply, hg, hqa]
  obtain ⟨h,hv,hab'⟩ := edge v a v b ha hb
  have comm : h * g = g * h := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (show h ∈ Subgroup.zpowers g by rw [gen]; trivial)
    exact ((Commute.refl g).zpow_left i).eq
  have eq := congrArg (fun r : G => r.val v) comm
  change h.val (g.val v) = g.val (h.val v) at eq
  rw [hg,hab',hv,hg] at eq
  exact hab eq.symm

end OMA.PPrime

namespace OMA.FSharp

def shift {p : ℕ} (b : Bool) (d : Bool → ZMod p) : Equiv.Perm (Bool × ZMod p) where
  toFun v := (v.1 ^^ b, v.2 + d v.1)
  invFun v := (v.1 ^^ b, v.2 - d (v.1 ^^ b))
  left_inv := by
    rintro ⟨s, i⟩
    simp
  right_inv := by
    rintro ⟨s, i⟩
    simp

private theorem rot_mem {p : ℕ} [Fact p.Prime] (r : Bool → ZMod p)
    (G : Subgroup (Equiv.Perm (Bool × ZMod p))) (hr : shift false r ∈ G) (k : ZMod p) :
    shift false (fun s => k * r s) ∈ G := by
  have h (n : ℕ) : shift false (fun s => (n : ZMod p) * r s) ∈ G := by
    induction n with
    | zero =>
      have e : shift false (fun s => ((0 : ℕ) : ZMod p) * r s) = 1 := by
        apply Equiv.Perm.ext
        rintro ⟨s, i⟩
        simp [shift]
      rw [e]
      exact G.one_mem
    | succ n ih =>
      have e : shift false (fun s => ((n+1 : ℕ) : ZMod p) * r s) =
          shift false r * shift false (fun s => (n : ZMod p) * r s) := by
        apply Equiv.Perm.ext
        rintro ⟨s, i⟩
        simp [shift, add_mul, add_assoc]
      rw [e]
      exact G.mul_mem hr ih
  simpa only [ZMod.natCast_zmod_val] using h k.val

theorem sharp {p : ℕ} [Fact p.Prime] (b : Bool) (d t : Bool → ZMod p)
    (hd : b = false → ∀ s, d s ≠ 0) (ht : b = true → ∀ s, d s ≠ t s)
    (G : Subgroup (Equiv.Perm (Bool × ZMod p)))
    (hg : shift b d ∈ G) (hj : shift true t ∈ G) :
    ∃ S : Finset (Equiv.Perm (Bool × ZMod p)), (∀ v u, ∃! g, g ∈ S ∧ g v = u) ∧
      1 ∈ S ∧ shift b d ∈ S ∧ shift true t ∈ S ∧ ∀ g ∈ S, g ∈ G := by
  classical
  let r : Bool → ZMod p := fun s => d s - (if b then t s else 0)
  have hr : ∀ s, r s ≠ 0 := by
    intro s
    cases b with
    | false => simpa [r] using hd rfl s
    | true => simpa [r, sub_ne_zero] using ht rfl s
  have hrot : shift false r ∈ G := by
    cases b with
    | false => simpa [r] using hg
    | true =>
      have e : shift false r = (shift true t)⁻¹ * shift true d := by
        apply Equiv.Perm.ext
        rintro ⟨s, i⟩
        simp [r, Equiv.Perm.inv_def, shift, ← add_sub_assoc]
      rw [e]
      exact G.mul_mem (G.inv_mem hj) hg
  let T : Bool × ZMod p → Equiv.Perm (Bool × ZMod p) :=
    fun z => shift z.1 (fun s => z.2 * r s + (if z.1 then t s else 0))
  refine ⟨Finset.univ.image T, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, i⟩ u
    let K : Bool × ZMod p → Bool × ZMod p := fun w =>
      (s ^^ w.1, (w.2 - i - (if s ^^ w.1 then t s else 0)) / r s)
    have right (w : Bool × ZMod p) : T (K w) (s, i) = w := by
      rcases w with ⟨a, j⟩
      simp [T, K, shift, div_mul_cancel₀ _ (hr s)]
    have left (z : Bool × ZMod p) : K (T z (s, i)) = z := by
      rcases z with ⟨a, j⟩
      cases s <;> cases a <;> simp [T, K, shift, mul_div_cancel_right₀ _ (hr _)]
    refine ⟨T (K u), ⟨Finset.mem_image_of_mem T (Finset.mem_univ _), right u⟩, ?_⟩
    rintro g ⟨hm, hu⟩
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
    rw [← hu, left]
  · refine Finset.mem_image.mpr ⟨(false, 0), Finset.mem_univ _, ?_⟩
    apply Equiv.Perm.ext
    rintro ⟨s, i⟩
    simp [T, shift]
  · refine Finset.mem_image.mpr ⟨(b, 1), Finset.mem_univ _, ?_⟩
    simp [T, r]
  · refine Finset.mem_image.mpr ⟨(true, 0), Finset.mem_univ _, ?_⟩
    simp [T]
  · intro g hm
    obtain ⟨⟨a,k⟩, _, rfl⟩ := Finset.mem_image.mp hm
    cases a with
    | false => simpa [T] using rot_mem r G hrot k
    | true =>
      have e : T (true, k) = shift true t * shift false (fun s => k * r s) := by
        apply Equiv.Perm.ext
        rintro ⟨s, i⟩
        simp [T, shift, add_assoc]
      rw [e]
      exact G.mul_mem hj (rot_mem r G hrot k)

end OMA.FSharp

namespace OMA.FRows

theorem rows {p : ℕ} [Fact p.Prime] (D : Bool × ZMod p → Bool × ZMod p → Prop)
    (conn : ∀ x y, Relation.ReflTransGen D x y)
    (out : ∀ v, {u | D v u}.ncard = 2)
    (cov : ∀ (s a : Bool) (i j : ZMod p), D (s,i) (a,j) ↔ D (s,0) (a,j-i)) :
    ∃ (t : Bool → ZMod p) (f : Bool → Bool × ZMod p),
      (∀ s, f s ≠ (!s,t s)) ∧
      (∀ s y, D (s,0) y ↔ (y = f s ∨ y = (!s,t s))) := by
  have cross (s : Bool) : ∃ j, D (s,0) (!s,j) := by
    by_contra h
    have stays (y) (path : Relation.ReflTransGen D (s,0) y) : y.1 = s := by
      induction path with
      | refl => rfl
      | @tail x z _ edge ih =>
        rcases x with ⟨a,i⟩
        rcases z with ⟨b,j⟩
        change a = s at ih
        subst a
        rcases Bool.eq_or_eq_not b s with hb | hb
        · exact hb
        · subst b
          exact (h ⟨j-i, (cov s (!s) i j).mp edge⟩).elim
    exact (Bool.not_eq_self s).mp (stays _ (conn (s,0) (!s,0)))
  choose t ht using cross
  have other (s : Bool) : ∃ x, x ≠ (!s,t s) ∧
      ∀ y, D (s,0) y ↔ y = x ∨ y = (!s,t s) := by
    obtain ⟨x, z, hxz, h⟩ := Set.ncard_eq_two.mp (out (s,0))
    have row (y) : D (s,0) y ↔ y = x ∨ y = z := by
      change y ∈ {u | D (s,0) u} ↔ _
      rw [h, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (row _).mp (ht s) with e | e
    · subst x
      exact ⟨z, hxz.symm, fun y => (row y).trans or_comm⟩
    · subst z
      exact ⟨x, hxz, row⟩
  choose f hne hrow using other
  exact ⟨t, f, hne, hrow⟩

end OMA.FRows

namespace OMA.FBal

theorem balance {p : ℕ} [Fact p.Prime] (D : Bool × ZMod p → Bool × ZMod p → Prop)
    (tr : ∀ x y, ∃ σ : Equiv.Perm (Bool × ZMod p), σ x = y ∧ ∀ u v, D (σ u) (σ v) ↔ D u v)
    (cov : ∀ (s a : Bool) (i j : ZMod p), D (s,i) (a,j) ↔ D (s,0) (a,j-i))
    (t : Bool → ZMod p) (f : Bool → Bool × ZMod p) (ne : ∀ s, f s ≠ (!s,t s))
    (row : ∀ s y, D (s,0) y ↔ (y = f s ∨ y = (!s,t s))) :
    ∃ b : Bool, ∀ s, (f s).1 = (s ^^ b) := by
  have diff : (f false).1 ≠ (f true).1 := by
    intro eq
    let a := (f false).1
    let j := (f false).2
    have same (s : Bool) : (f s).1 = a := by
      cases s
      · rfl
      · exact eq.symm
    -- If the two extra arcs land in the same layer, the other layer has
    -- just one predecessor at each vertex.
    have unique (x) (hx : D x (!a, 0)) : x = (a, -t a) := by
      obtain ⟨s, i⟩ := x
      rw [cov, row] at hx
      rcases hx with h | h
      · have ha : (!a) = a := (congrArg Prod.fst h).trans (same s)
        exact False.elim ((show ∀ b : Bool, (!b) ≠ b from by decide) a ha)
      · have hs : s = a := by simpa using (congrArg Prod.fst h).symm
        subst s
        have hi : 0 - i = t a := congrArg Prod.snd h
        have hii : i = -t a := by rw [← hi, zero_sub, neg_neg]
        rw [hii]
    -- An extra arc lands at a vertex with a crossing predecessor and the
    -- source of the extra arc. Transitivity would identify them.
    have h₁ : D (false, 0) (a,j) := (row _ _).2 (Or.inl rfl)
    have h₂ : D (!a, j - t (!a)) (a,j) := by
      rw [cov, row]
      exact Or.inr (by simp)
    obtain ⟨σ, hσ, hD⟩ := tr (a,j) (!a,0)
    have collapse {x} (hx : D x (a,j)) : σ x = (a,-t a) := by
      apply unique
      rw [← hσ]
      exact (hD _ _).2 hx
    have h := σ.injective ((collapse h₁).trans (collapse h₂).symm)
    have hs : false = !a := congrArg Prod.fst h
    have hj : 0 = j - t (!a) := congrArg Prod.snd h
    have ha : a = true := by simpa using hs.symm
    apply ne false
    change (a, j) = (true, t false)
    rw [sub_eq_zero.mp hj.symm, ha]
    rfl
  refine ⟨(f false).1, ?_⟩
  intro s
  cases s
  · simp
  · revert diff
    cases (f false).1 <;> cases (f true).1 <;> decide

end OMA.FBal

namespace OMA.FWalk

-- Credit: @Air-crypto
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2509.13432.R1.lean
-- The positive-word and sharp-set lemmas, and the final relabelling argument.
private theorem positive_word {V : Type} [Fintype V] (F : Fin 2 → Equiv.Perm V)
    {p : Equiv.Perm V} (hp : p ∈ Subgroup.closure (Set.range F)) :
    ∃ w : List (Fin 2), (w.map F).prod = p := by
  classical
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hp
  · intro g hg
    obtain ⟨i,rfl⟩ := hg
    exact ⟨[i], by simp⟩
  · exact ⟨[], rfl⟩
  · intro g h _ _ hg hh
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨a++b, by simp [ha,hb]⟩
  · intro g _ hg
    obtain ⟨a,ha⟩ := hg
    have hpow (j : ℕ) : ∃ b : List (Fin 2), (b.map F).prod = g^j := by
      induction j with
      | zero => exact ⟨[], by simp⟩
      | succ j hj =>
        obtain ⟨b,hb⟩ := hj
        exact ⟨b++a, by simp [hb,ha,pow_succ]⟩
    have hfinite : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hInv : g^(orderOf g-1) = g⁻¹ := by
      have h := hfinite.unit.inv_val
      change g^(orderOf g-1)*g=1 at h
      exact eq_inv_of_mul_eq_one_left h
    simpa only [hInv] using hpow (orderOf g-1)

private theorem sharp_words {V : Type} [Fintype V] [DecidableEq V]
    (F : Fin 2 → Equiv.Perm V) (P : Finset (Equiv.Perm V))
    (h1 : 1 ∈ P) (hF : ∀ a, F a ∈ P)
    (h0F : ∀ a, F a ≠ 1) (hFi : Function.Injective F)
    (hP : ∀ g ∈ P, g ∈ Subgroup.closure (Set.range F))
    (hs : ∀ v u : V, ∃! g, g ∈ P ∧ g v = u) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u : V, ∃! w, w ∈ W ∧ (w.foldr (fun i v' => F i v') v) = u := by
  classical
  let rep (p : Equiv.Perm V) : List (Fin 2) :=
    if p = 1 then [] else if h : ∃ i, F i = p then [Classical.choose h]
    else if h : p ∈ P then Classical.choose (positive_word F (hP p h)) else []
  have hrep {p} (hp : p ∈ P) : ((rep p).map F).prod = p := by
    unfold rep
    split
    · simp_all
    · split
      · rename_i h
        simpa using Classical.choose_spec h
      · exact Classical.choose_spec (positive_word F (hP p hp))
  have hnil : rep 1 = [] := by simp [rep]
  have hone (i) : rep (F i) = [i] := by
    simp only [rep, if_neg (h0F i)]
    let h : ∃ j, F j = F i := ⟨i,rfl⟩
    rw [dif_pos h,hFi (Classical.choose_spec h)]
  have eval (w : List (Fin 2)) (v : V) :
      (w.map F).prod v = w.foldr (fun i v' => F i v') v := by
    induction w with
    | nil => rfl
    | cons i w ih => simp [ih, Equiv.Perm.mul_apply]
  refine ⟨P.image rep, Finset.mem_image.mpr ⟨1,h1,hnil⟩,
    fun i => Finset.mem_image.mpr ⟨F i,hF i,hone i⟩, ?_⟩
  intro v u
  obtain ⟨g,hg,hu⟩ := hs v u
  refine ⟨rep g,⟨Finset.mem_image.mpr ⟨g,hg.1,rfl⟩,by rw [← eval,hrep hg.1,hg.2]⟩,?_⟩
  intro w hw
  obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp hw.1
  exact congrArg rep (hu g' ⟨hg',by simpa only [← eval,hrep hg'] using hw.2⟩)

theorem transport {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (e : V ≃ Fin n) (E : Fin n → Fin n → Prop) (nl : ∀ x, ¬ E x x)
    (F : Fin 2 → Equiv.Perm V) (edge : ∀ v i, E (e v) (e (F i v)))
    (cover : ∀ v u, E (e v) (e u) → ∃! i, F i v = u)
    (P : Finset (Equiv.Perm V)) (idmem : 1 ∈ P) (letters : ∀ i, F i ∈ P)
    (mem : ∀ g ∈ P, g ∈ Subgroup.closure (Set.range F))
    (sharp : ∀ v u, ∃! g, g ∈ P ∧ g v = u) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n), (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ w.foldr (fun i v' => F i v') v = u := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have nonid (i) : F i ≠ 1 := by
    intro h
    have hx := edge x i
    rw [h] at hx
    exact nl _ hx
  have inj : Function.Injective F := by
    intro i j h
    exact (cover x (F j x) (edge x j)).unique (congrArg (fun g : Equiv.Perm V => g x) h) rfl
  obtain ⟨W, hW0, hWi, hW⟩ := sharp_words F P idmem letters nonid inj mem sharp
  let G (i) : Equiv.Perm (Fin n) := (e.symm.trans (F i)).trans e
  have act (i v) : G i (e v) = e (F i v) := by simp [G]
  refine ⟨G, ?_, ?_, W, hW0, hWi, ?_⟩
  · intro v i
    obtain ⟨x', rfl⟩ := e.surjective v
    rw [act]
    exact edge x' i
  · intro v u
    obtain ⟨x', rfl⟩ := e.surjective v
    obtain ⟨y, rfl⟩ := e.surjective u
    intro hvu
    simpa only [act, e.injective.eq_iff] using cover x' y hvu
  · intro v u
    obtain ⟨x', rfl⟩ := e.surjective v
    obtain ⟨y, rfl⟩ := e.surjective u
    have actWord (w : List (Fin 2)) :
        w.foldr (fun i b => G i b) (e x') = e (w.foldr (fun i b => F i b) x') := by
      induction w with
      | nil => rfl
      | cons i w ih => rw [List.foldr_cons, List.foldr_cons, ih, act]
    simpa only [actWord, e.injective.eq_iff] using hW x' y

end OMA.FWalk

namespace OMA.FaberTwo

open OMA.S_arxiv_2509_13432 OMA.R_arxiv_2509_13432_R1_H2_R2 MulAction

-- The subgroup of order p acts freely. Propagate fixation of one
-- vertex along directed paths using the odd-order neighbour lemma.
theorem coordinates {n p : ℕ} [Fact p.Prime] (hn : n = 2*p) (hp : Odd p)
    (E : Fin n → Fin n → Prop) (conn : ∀ x y, Relation.ReflTransGen E x y)
    (vt : vertexTransitive E) (out : ∀ v, {u | E v u}.ncard = 2) :
    ∃ e : Bool × ZMod p ≃ Fin n, ∀ (s a : Bool) (i j : ZMod p),
      E (e (s,i)) (e (a,j)) ↔ E (e (s,0)) (e (a,j-i)) := by
  classical
  have pp : 0 < p := (Fact.out : p.Prime).pos
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨G,aut,tr⟩ := full136 E vt
  have pd : p ^ 1 ∣ Nat.card G := by
    rw [pow_one]
    have full : orbit G x = Set.univ :=
      Set.eq_univ_of_forall fun z => mem_orbit_iff.mpr (tr x z)
    have dvd := (stabilizer G x).index_dvd_card
    rw [index_stabilizer, full, Set.ncard_univ, Nat.card_fin] at dvd
    exact dvd_trans (show p ∣ n by rw [hn]; exact dvd_mul_left _ _) dvd
  obtain ⟨K, cardK⟩ := Sylow.exists_subgroup_card_pow_prime p pd
  let H := K.map G.subtype
  have cardH : Nat.card H = p := by rw [G.card_subtype K, cardK, pow_one]
  have incl : H ≤ G := Subgroup.map_subtype_le K
  have acts (g : H) (u v : Fin n) : E u v ↔ E (g.val u) (g.val v) :=
    aut ⟨g.val, incl g.property⟩ u v
  have free (g : H) (u : Fin n) (gu : g.val u = u) : g = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    change g.val v = v
    induction conn u v with
    | refl => exact gu
    | tail _ h ih =>
      exact oddFix136 E out H acts (cardH.symm ▸ hp) _ g ih _ h
  have unique (u : Fin n) (g h : H) (eq : g.val u = h.val u) : g = h := by
    have a : (h⁻¹*g).val u = u := by
      change h.val.symm (g.val u) = u
      rw [eq, Equiv.symm_apply_apply]
    exact (inv_mul_eq_one.mp (free _ u a)).symm
  obtain ⟨y,hy⟩ : ∃ y : Fin n, y ∉ Set.range (fun h : H => h.val x) := by
    by_contra! a
    have eq := Set.eq_univ_of_forall a
    have cnt := Set.ncard_range_of_injective (f := fun h : H => h.val x)
      (fun _ _ w => unique x _ _ w)
    rw [eq, Set.ncard_univ, Nat.card_fin, cardH] at cnt
    omega
  let ρ : Multiplicative (ZMod p) ≃* H := by
    refine (ZMod.ringEquivCongr cardH.symm).toAddEquiv.toMultiplicative.trans ?_
    exact zmodCyclicMulEquiv (isCyclic_of_prime_card cardH)
  let g (i : ZMod p) := ρ (Multiplicative.ofAdd i)
  have gi : Function.Injective g := ρ.injective.comp Multiplicative.ofAdd.injective
  let v (s : Bool) := if s then y else x
  let f (u : Bool × ZMod p) := (g u.2).val (v u.1)
  have sep (i j : ZMod p) : f (false,i) ≠ f (true,j) := by
    intro eq
    change (g i).val x = (g j).val y at eq
    apply hy
    refine ⟨(g j)⁻¹ * g i, ?_⟩
    change (g j).val.symm ((g i).val x) = y
    rw [eq, Equiv.symm_apply_apply]
  have inj : Function.Injective f := by
    rintro ⟨s,i⟩ ⟨a,j⟩ h
    by_cases eq : s = a
    · subst a
      exact Prod.ext rfl (gi (unique (v s) (g i) (g j) h))
    · cases s <;> cases a
      · contradiction
      · exact (sep _ _ h).elim
      · exact (sep _ _ h.symm).elim
      · contradiction
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [ZMod.card, hn]⟩)
  have left (s : Bool) (i j : ZMod p) : (g i).val (e (s,j)) = e (s,i+j) := by
    change (g i * g j).val (v s) = (g (i+j)).val (v s)
    rw [show g (i+j) = g i * g j from map_mul ρ _ _]
  refine ⟨e, fun s a i j => ?_⟩
  have h := acts (g i) (e (s,0)) (e (a,j-i))
  rw [left, left, add_zero, add_sub_cancel] at h
  exact h.symm

end OMA.FaberTwo

namespace OMA.FaberTwo

open OMA.S_arxiv_2509_13432 OMA.FSharp

-- This construction works for every odd prime p and needs neither
-- an orientation assumption nor an assumption of arc transitivity.
theorem twicePrime {n p : ℕ} [Fact p.Prime] (hn : n = 2*p) (hp : Odd p)
    (E : Fin n → Fin n → Prop) (nl : ∀ x, ¬ E x x)
    (conn : ∀ x y, Relation.ReflTransGen E x y)
    (vt : vertexTransitive E) (out : ∀ v, {u | E v u}.ncard = 2) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u := by
  classical
  obtain ⟨e,cov⟩ := coordinates hn hp E conn vt out
  let D (x y : Bool × ZMod p) := E (e x) (e y)
  change ∀ (s a : Bool) (i j : ZMod p), D (s,i) (a,j) ↔ D (s,0) (a,j-i) at cov
  have tr (x y) : ∃ σ : Equiv.Perm (Bool × ZMod p),
      σ x = y ∧ ∀ u v, D (σ u) (σ v) ↔ D u v := by
    obtain ⟨g,hg,h⟩ := vt (e x) (e y)
    refine ⟨(e.trans g).trans e.symm, by simp [hg], fun u v => ?_⟩
    simpa [D] using h (e u) (e v)
  have reach (x y) : Relation.ReflTransGen D x y := by
    have lift : ∀ ⦃a b⦄, E a b → D (e.symm a) (e.symm b) := by
      intro a b h
      simpa [D] using h
    simpa [Function.onFun] using Relation.ReflTransGen.lift (r := E) (p := D) e.symm
      (fun _ _ h => lift h) _ _ (conn (e x) (e y))
  have two (v) : {u | D v u}.ncard = 2 := by
    change (e ⁻¹' {u | E (e v) u}).ncard = 2
    rw [Set.ncard_preimage_of_injective_subset_range e.injective (by simp), out]
  obtain ⟨t,f,ne,row⟩ := FRows.rows D reach two cov
  obtain ⟨b,first⟩ := FBal.balance D tr cov t f ne row
  let d (s : Bool) := (f s).2
  have desc (s : Bool) : f s = (s ^^ b, d s) := Prod.ext (first s) rfl
  have hd (h : b = false) (s) : d s ≠ 0 := by
    intro hz
    apply nl (e (s,0))
    apply (row s _).mpr
    exact Or.inl (by rw [desc, hz, h]; simp)
  have ht (h : b = true) (s) : d s ≠ t s := by
    intro hz
    apply ne s
    rw [desc, h, hz]
    simp
  let F : Fin 2 → Equiv.Perm (Bool × ZMod p) := ![shift b d, shift true t]
  have edge (x) (k : Fin 2) : D x (F k x) := by
    rcases x with ⟨s,i⟩
    fin_cases k
    · change D (s,i) (s ^^ b, i+d s)
      rw [cov, row]
      left
      rw [desc, add_sub_cancel_left]
    · change D (s,i) (s ^^ true, i+t s)
      rw [cov, row]
      right
      simp
  have diff (x) : F 0 x ≠ F 1 x := by
    rcases x with ⟨s,i⟩
    intro he
    change (s ^^ b, i+d s) = (s ^^ true, i+t s) at he
    apply ne s
    rw [desc]
    exact Prod.ext (by simpa using congrArg Prod.fst he)
      (add_left_cancel (show i+d s = i+t s from congrArg Prod.snd he))
  have cover (x y) (h : D x y) : ∃! k, F k x = y := by
    have eq : ({F 0 x,F 1 x} : Set _) = {u | D x u} := by
      refine Set.eq_of_subset_of_ncard_le (Set.pair_subset (edge x 0) (edge x 1)) ?_
      rw [two, Set.ncard_pair (diff x)]
    have mem : y ∈ ({F 0 x,F 1 x} : Set _) := eq.symm ▸ (show y ∈ {u | D x u} from h)
    rcases Set.mem_insert_iff.mp mem with h0 | h1
    · subst y
      refine ⟨0,rfl,fun i hi => ?_⟩
      fin_cases i
      · rfl
      · exact (diff x hi.symm).elim
    · have h1' : y = F 1 x := h1
      subst y
      refine ⟨1,rfl,fun i hi => ?_⟩
      fin_cases i
      · exact (diff x hi).elim
      · rfl
  let G := Subgroup.closure (Set.range F)
  have gen (i : Fin 2) : F i ∈ G := Subgroup.subset_closure (Set.mem_range_self i)
  obtain ⟨S,hs,h1,h0,ht',hm⟩ := sharp b d t hd ht G (gen 0) (gen 1)
  refine FWalk.transport e E nl F edge cover S h1 ?_ hm hs
  intro i
  fin_cases i
  · exact h0
  · exact ht'

end OMA.FaberTwo

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hn small E nl conn vt out _ _ odd allGroups _
  have notPow (k : ℕ) (hk : n = 2^k) : False :=
    OMA.PPrime.exclude E hn.ne' ⟨k,hk⟩ conn vt out
      (fun G a t => (allGroups G a t).1)
  have evenCases : n = 6 ∨ n = 10 := by
    interval_cases n
    · exact (notPow 0 rfl).elim
    · exact (notPow 1 rfl).elim
    · exact (odd (by decide) 3 1 (by decide) rfl).elim
    · exact (notPow 2 rfl).elim
    · exact (odd (by decide) 5 1 (by decide) rfl).elim
    · exact Or.inl rfl
    · exact (odd (by decide) 7 1 (by decide) rfl).elim
    · exact (notPow 3 rfl).elim
    · exact (odd (by decide) 3 2 (by decide) rfl).elim
    · exact Or.inr rfl
  rcases evenCases with eq | eq
  · exact OMA.FaberTwo.twicePrime (p := 3) eq (by decide) E nl conn vt out
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact OMA.FaberTwo.twicePrime (p := 5) eq (by decide) E nl conn vt out
