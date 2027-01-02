import OMAStatements.S_arxiv_2306_17787_c2
import Mathlib

/-!
Proof of arxiv-2306.17787-c2. The question is the one left open in R. D. Gray and M. Kambites, Subgroups of E-unitary
and R1-injective special inverse monoids (https://arxiv.org/abs/2306.17787); the construction below is our own.

Let `K = G × ℤ`, `P` the submonoid of the pairs of positive level together with `H × 0`, and take as generators all
elements of `K`, as relators all closed words whose path from `1` in the Cayley graph of `K` stays in `P`. Two words
readable in `P` from `1` with the same end point are equal in the monoid, so the right units are exactly `P`. Hence the
monoid is R1-injective and its units are `P ∩ P⁻¹ = H`. For representatives `t` of the cosets `t H`, let `e` be the
product of the idempotents `k k'` with `k = (t, 1) (1, -1)`: its R-class is the union of the translates `t P`, that is
all pairs of level at least `0`, and the H-class of `e` is `G × 0`.
-/

open OMA.S_arxiv_2306_17787_c2

namespace OMA.P_arxiv_2306_17787_c2

/-- value of a letter in the group -/
def lv {K : Type*} [Group K] (l : K × Bool) : K := if l.2 then l.1 else l.1⁻¹

/-- value of a word in the group -/
def val {K : Type*} [Group K] : SignedWord K →* K := FreeMonoid.lift lv

/-- readability of a word along a symmetric edge relation -/
def reads {K : Type*} [Group K] (E : K → K → Prop) : K → List (K × Bool) → Prop
  | _, [] => True
  | q, l :: w => E q (q * lv l) ∧ reads E (q * lv l) w

section basics
variable {K : Type*} [Group K]

theorem val_ofList_cons (l : K × Bool) (w : List (K × Bool)) :
    val (FreeMonoid.ofList (l :: w)) = lv l * val (FreeMonoid.ofList w) := by
  simp [val, FreeMonoid.lift_apply]

theorem lv_flip (l : K × Bool) : lv (l.1, !l.2) = (lv l)⁻¹ := by
  rcases l with ⟨k, b⟩; cases b <;> simp [lv]

theorem reads_append (E : K → K → Prop) (u v : SignedWord K) (q : K) :
    reads E q (FreeMonoid.toList (u * v)) ↔
      reads E q (FreeMonoid.toList u) ∧ reads E (q * val u) (FreeMonoid.toList v) := by
  rw [FreeMonoid.toList_mul]
  obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective u
  induction u generalizing q with
  | nil => simp [reads]
  | cons l w ih =>
    have := ih (q * lv l)
    simp only [FreeMonoid.toList_ofList] at this ⊢
    rw [val_ofList_cons, List.cons_append]
    simp only [reads]
    rw [this, ← mul_assoc, and_assoc]

theorem fi_mul (u v : SignedWord K) :
    formalInverse (u * v) = formalInverse v * formalInverse u := by
  simp [formalInverse]

theorem fi_fi (u : SignedWord K) : formalInverse (formalInverse u) = u := by
  simp [formalInverse, List.map_reverse, Function.comp_def]

theorem val_fi (u : SignedWord K) : val (formalInverse u) = (val u)⁻¹ := by
  obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective u
  induction u with
  | nil => simp [formalInverse]
  | cons l w ih =>
    rw [FreeMonoid.ofList_cons, fi_mul, map_mul, map_mul, ih, mul_inv_rev]
    congr 1
    simp [formalInverse, val, lv_flip]

theorem reads_fi (E : K → K → Prop) (hE : ∀ a b, E a b → E b a) (u : SignedWord K) (q : K)
    (h : reads E q (FreeMonoid.toList u)) :
    reads E (q * val u) (FreeMonoid.toList (formalInverse u)) := by
  obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective u
  induction u generalizing q with
  | nil => simp [formalInverse, reads]
  | cons l w ih =>
    simp only [FreeMonoid.toList_ofList, reads] at h
    have h2 := ih (q * lv l) (by simpa using h.2)
    rw [FreeMonoid.ofList_cons, fi_mul, reads_append, map_mul, val_fi]
    have e1 : val (FreeMonoid.of l) = lv l := by simp [val]
    have e2 : FreeMonoid.toList (formalInverse (FreeMonoid.of l)) = [(l.1, !l.2)] := by
      simp [formalInverse]
    rw [e1, e2]
    refine ⟨by rw [← mul_assoc]; exact h2, ?_⟩
    simp only [reads, lv_flip, and_true]
    have e3 : q * (lv l * val (FreeMonoid.ofList w)) * (val (FreeMonoid.ofList w))⁻¹ = q * lv l := by group
    rw [e3, mul_inv_cancel_right]
    exact hE _ _ h.1

theorem reads_left (E E' : K → K → Prop) (g : K) (hE : ∀ a b, E a b → E' (g * a) (g * b))
    (w : List (K × Bool)) (q : K) (h : reads E q w) : reads E' (g * q) w := by
  induction w generalizing q with
  | nil => trivial
  | cons l w ih =>
    refine ⟨?_, ?_⟩
    · have := hE _ _ h.1; rwa [← mul_assoc] at this
    · have := ih _ h.2; rwa [← mul_assoc] at this

theorem reads_mem (E : K → K → Prop) (Q : Set K) (hQ : ∀ a b, E a b → b ∈ Q)
    (u : SignedWord K) (q : K) (hq : q ∈ Q) (h : reads E q (FreeMonoid.toList u)) : q * val u ∈ Q := by
  obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective u
  induction u generalizing q with
  | nil => simpa using hq
  | cons l w ih =>
    simp only [FreeMonoid.toList_ofList, reads] at h
    rw [val_ofList_cons, ← mul_assoc]
    exact ih _ (hQ _ _ h.1) (by simpa using h.2)

/-- Soundness: equality in the presented monoid preserves the value and readability. -/
theorem sound (R : Set (SignedWord K)) (E : K → K → Prop) (hE : ∀ a b, E a b → E b a)
    (Q : Set K) (hQ : ∀ a b, E a b → b ∈ Q)
    (hR : ∀ r ∈ R, val r = 1 ∧ ∀ q ∈ Q, reads E q (FreeMonoid.toList r))
    (u v : SignedWord K) (h : conGen (DefiningRel R) u v) :
    val u = val v ∧ ∀ q ∈ Q, (reads E q (FreeMonoid.toList u) ↔ reads E q (FreeMonoid.toList v)) := by
  let c : Con (SignedWord K) :=
    { r := fun u v => val u = val v ∧
        ∀ q ∈ Q, (reads E q (FreeMonoid.toList u) ↔ reads E q (FreeMonoid.toList v))
      iseqv := ⟨fun _ => ⟨rfl, fun _ _ => Iff.rfl⟩, fun h => ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩,
        fun h1 h2 => ⟨h1.1.trans h2.1, fun q hq => (h1.2 q hq).trans (h2.2 q hq)⟩⟩
      mul' := by
        intro a b c d h1 h2
        refine ⟨by rw [map_mul, map_mul, h1.1, h2.1], fun q hq => ?_⟩
        rw [reads_append, reads_append, h1.2 q hq, h1.1]
        constructor
        · rintro ⟨h3, h4⟩
          exact ⟨h3, (h2.2 _ (reads_mem E Q hQ _ q hq h3)).1 h4⟩
        · rintro ⟨h3, h4⟩
          exact ⟨h3, (h2.2 _ (reads_mem E Q hQ _ q hq h3)).2 h4⟩ }
  have hle : conGen (DefiningRel R) ≤ c := by
    refine Con.conGen_le.2 ?_
    intro a b hab
    cases hab with
    | regular u =>
      refine ⟨by simp [val_fi], fun q hq => ?_⟩
      rw [reads_append, reads_append]
      constructor
      · exact fun h => h.1.1
      · intro h
        refine ⟨⟨h, reads_fi E hE _ _ h⟩, ?_⟩
        rw [map_mul, val_fi, mul_inv_cancel, mul_one]; exact h
    | commute u v =>
      refine ⟨by simp [val_fi], fun q hq => ?_⟩
      have key : ∀ w : SignedWord K, reads E q (FreeMonoid.toList (w * formalInverse w)) ↔
          reads E q (FreeMonoid.toList w) := by
        intro w
        rw [reads_append]
        exact ⟨fun h => h.1, fun h => ⟨h, reads_fi E hE _ _ h⟩⟩
      have v1 : ∀ w : SignedWord K, q * val (w * formalInverse w) = q := by
        intro w; simp [val_fi]
      rw [reads_append, reads_append _ (v * _), v1, v1, key, key, and_comm]
    | relator _ hw =>
      refine ⟨by simpa using (hR _ hw).1, fun q hq => ?_⟩
      exact ⟨fun _ => trivial, fun _ => (hR _ hw).2 q hq⟩
  exact hle h

end basics

section construction
variable {K : Type*} [Group K] (P : Submonoid K)

/-- full edges on `P` -/
def EP (a b : K) : Prop := a ∈ P ∧ b ∈ P

/-- relators: words readable in `P` from `1` and closed -/
def Rel : Set (SignedWord K) := {w | val w = 1 ∧ reads (EP P) 1 (FreeMonoid.toList w)}

/-- class of a word -/
def cl : SignedWord K →* SpecialInverseMonoid K (Rel P) := (conGen (DefiningRel (Rel P))).mk'

theorem cl_eq {u v : SignedWord K} : cl P u = cl P v ↔ conGen (DefiningRel (Rel P)) u v :=
  Con.eq _

theorem cl_surj (s : SpecialInverseMonoid K (Rel P)) : ∃ u, cl P u = s := Con.mk'_surjective s

theorem cl_reg (u : SignedWord K) : cl P u * cl P (formalInverse u) * cl P u = cl P u := by
  rw [← map_mul, ← map_mul, cl_eq]; exact ConGen.Rel.of _ _ (.regular u)

theorem cl_comm (u v : SignedWord K) :
    (cl P u * cl P (formalInverse u)) * (cl P v * cl P (formalInverse v)) =
    (cl P v * cl P (formalInverse v)) * (cl P u * cl P (formalInverse u)) := by
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, cl_eq]; exact ConGen.Rel.of _ _ (.commute u v)

theorem cl_comm' (u v : SignedWord K) :
    (cl P (formalInverse u) * cl P u) * (cl P (formalInverse v) * cl P v) =
    (cl P (formalInverse v) * cl P v) * (cl P (formalInverse u) * cl P u) := by
  have := cl_comm P (formalInverse u) (formalInverse v)
  rwa [fi_fi, fi_fi] at this

/-- readable in `P` from 1 -/
def PR (u : SignedWord K) : Prop := reads (EP P) 1 (FreeMonoid.toList u)

theorem EP_symm (a b : K) (h : EP P a b) : EP P b a := ⟨h.2, h.1⟩

theorem cl_fi_one {u v : SignedWord K} (hu : PR P u) (hv : PR P v) (h : val u = val v) :
    cl P u * cl P (formalInverse v) = 1 := by
  rw [← map_mul, ← map_one (cl P), cl_eq]
  refine ConGen.Rel.of _ _ (.relator _ ⟨by rw [map_mul, val_fi, h, mul_inv_cancel], ?_⟩)
  rw [reads_append]
  refine ⟨hu, ?_⟩
  rw [h]
  exact reads_fi _ (EP_symm P) _ _ hv

theorem cl_ext {u v : SignedWord K} (hu : PR P u) (hv : PR P v) (h : val u = val v) :
    cl P u = cl P v := by
  have h1 := cl_fi_one P hu hv h
  have h2 := cl_fi_one P hv hu h.symm
  calc cl P u = (cl P v * cl P (formalInverse u)) * cl P u := by rw [h2, one_mul]
    _ = (cl P v * cl P (formalInverse v) * cl P v) * (cl P (formalInverse u) * cl P u) := by
        rw [cl_reg, mul_assoc]
    _ = cl P v * ((cl P (formalInverse v) * cl P v) * (cl P (formalInverse u) * cl P u)) := by
        simp only [mul_assoc]
    _ = cl P v * ((cl P (formalInverse u) * cl P u) * (cl P (formalInverse v) * cl P v)) := by
        rw [cl_comm']
    _ = (cl P v * cl P (formalInverse u)) * (cl P u * cl P (formalInverse v)) * cl P v := by
        simp only [mul_assoc]
    _ = cl P v := by rw [h1, h2, one_mul, one_mul]

theorem soundP {u v : SignedWord K} (h : cl P u = cl P v) :
    val u = val v ∧ ∀ q ∈ P, (reads (EP P) q (FreeMonoid.toList u) ↔ reads (EP P) q (FreeMonoid.toList v)) := by
  refine sound (Rel P) (EP P) (EP_symm P) (P : Set K) (fun _ _ h => h.2) ?_ u v ((cl_eq P).1 h)
  intro r hr
  refine ⟨hr.1, fun q hq => ?_⟩
  have := reads_left (EP P) (EP P) q (fun a b h => ⟨P.mul_mem hq h.1, P.mul_mem hq h.2⟩) _ _ hr.2
  rwa [mul_one] at this

theorem PR_of_right {u v : SignedWord K} (h : cl P u * cl P v = 1) : PR P u := by
  rw [← map_mul, ← map_one (cl P)] at h
  have := ((soundP P h).2 1 P.one_mem).2 trivial
  exact ((reads_append _ _ _ _).1 this).1

theorem PR_mem {u : SignedWord K} (h : PR P u) : val u ∈ P := by
  have := reads_mem (EP P) (P : Set K) (fun _ _ h => h.2) u 1 P.one_mem h
  rwa [one_mul] at this

/-- value of an element of the monoid -/
def vl : SpecialInverseMonoid K (Rel P) →* K :=
  Con.lift _ val (fun u v h => (soundP P ((cl_eq P).2 h)).1)

theorem vl_cl (u : SignedWord K) : vl P (cl P u) = val u := rfl

/-- one-letter word -/
def lt (k : K) : SignedWord K := FreeMonoid.of (k, true)

theorem val_lt (k : K) : val (lt k) = k := by simp [val, lt, lv]

theorem reads_lt (E : K → K → Prop) (q k : K) : reads E q (FreeMonoid.toList (lt k)) ↔ E q (q * k) := by
  simp [lt, reads, lv]

theorem PR_lt {k : K} (h : k ∈ P) : PR P (lt k) := by
  unfold PR; rw [reads_lt, one_mul]; exact ⟨P.one_mem, h⟩

theorem PR_lt2 {k l : K} (h : k ∈ P) (h2 : k * l ∈ P) : PR P (lt k * lt l) := by
  unfold PR; rw [reads_append, reads_lt, reads_lt, one_mul, val_lt, one_mul]
  exact ⟨⟨P.one_mem, h⟩, h, h2⟩

theorem roi : R1Injective (SpecialInverseMonoid K (Rel P)) := by
  rintro r s ⟨⟨x, hx⟩, -⟩ ⟨⟨y, hy⟩, -⟩ hrs
  have hv : vl P r = vl P s := by
    have : groupCongruence (SpecialInverseMonoid K (Rel P)) ≤ Con.ker (vl P) := by
      refine sInf_le ?_
      intro a
      obtain ⟨u, rfl⟩ := cl_surj P a
      refine ⟨cl P (formalInverse u), ?_, ?_⟩ <;>
      · rw [Con.ker_rel]; simp [vl_cl, val_fi]
    exact this hrs
  obtain ⟨u, rfl⟩ := cl_surj P r
  obtain ⟨v, rfl⟩ := cl_surj P s
  obtain ⟨x, rfl⟩ := cl_surj P x
  obtain ⟨y, rfl⟩ := cl_surj P y
  exact cl_ext P (PR_of_right P hx) (PR_of_right P hy) hv

/-- the embedding of `P` as the right units -/
def rho : P →* SpecialInverseMonoid K (Rel P) where
  toFun p := cl P (lt p.1)
  map_one' := by
    rw [← map_one (cl P)]
    exact cl_ext P (PR_lt P P.one_mem) trivial (by rw [val_lt, map_one]; rfl)
  map_mul' p q := by
    rw [← map_mul]
    exact cl_ext P (PR_lt P (p * q).2) (PR_lt2 P p.2 (p * q).2) (by rw [map_mul, val_lt, val_lt, val_lt]; rfl)

theorem units (H : Type*) [Group H] (i : H →* P) (hi : Function.Injective i)
    (hH : ∀ k ∈ P, k⁻¹ ∈ P → ∃ h, (i h : K) = k) :
    Nonempty ((SpecialInverseMonoid K (Rel P))ˣ ≃* H) := by
  refine ⟨(MulEquiv.ofBijective ((rho P).comp i).toHomUnits ⟨?_, ?_⟩).symm⟩
  · intro a b hab
    have h2 : val (lt (i a : K)) = val (lt (i b : K)) :=
      congrArg (fun z : (SpecialInverseMonoid K (Rel P))ˣ => vl P z.1) hab
    rw [val_lt, val_lt] at h2
    exact hi (Subtype.ext h2)
  · intro s
    obtain ⟨u, hu⟩ := cl_surj P s
    obtain ⟨v, hv⟩ := cl_surj P ((s⁻¹ : (SpecialInverseMonoid K (Rel P))ˣ) : SpecialInverseMonoid K (Rel P))
    have huv : cl P u * cl P v = 1 := by rw [hu, hv]; simp
    have hvu : cl P v * cl P u = 1 := by rw [hu, hv]; simp
    have pu := PR_of_right P huv
    have pv := PR_of_right P hvu
    have e1 : val u * val v = 1 := by
      have := congrArg (vl P) huv
      simpa [vl_cl] using this
    obtain ⟨h, hh⟩ := hH (val u) (PR_mem P pu) (by
      rw [← eq_inv_of_mul_eq_one_right e1]; exact PR_mem P pv)
    refine ⟨h, Units.ext ?_⟩
    change cl P (lt (i h : K)) = s
    rw [← hu]
    exact cl_ext P (PR_lt P (i h).2) pu (by rw [val_lt, hh])

end construction

section maxsub
variable {K : Type*} [Group K] (P : Submonoid K) (N : Subgroup K) (x : K)

/-- edges lying in a common translate of `P` by `N` -/
def EO (a b : K) : Prop := ∃ g ∈ N, g⁻¹ * a ∈ P ∧ g⁻¹ * b ∈ P

theorem EO_symm (a b : K) (h : EO P N a b) : EO P N b a := by
  obtain ⟨g, hg, h1, h2⟩ := h; exact ⟨g, hg, h2, h1⟩

theorem EO_left (n : K) (hn : n ∈ N) (a b : K) (h : EO P N a b) : EO P N (n * a) (n * b) := by
  obtain ⟨g, hg, h1, h2⟩ := h
  refine ⟨n * g, N.mul_mem hn hg, ?_, ?_⟩
  · simpa [mul_assoc] using h1
  · simpa [mul_assoc] using h2

/-- union of the translates -/
def QO : Set K := {q | ∃ g ∈ N, g⁻¹ * q ∈ P}

theorem soundO {u v : SignedWord K} (h : cl P u = cl P v) :
    val u = val v ∧ ∀ q ∈ QO P N, (reads (EO P N) q (FreeMonoid.toList u) ↔
      reads (EO P N) q (FreeMonoid.toList v)) := by
  refine sound (Rel P) (EO P N) (EO_symm P N) (QO P N) (fun _ _ h => ?_) ?_ u v ((cl_eq P).1 h)
  · obtain ⟨g, hg, _, h2⟩ := h; exact ⟨g, hg, h2⟩
  intro r hr
  refine ⟨hr.1, fun q hq => ?_⟩
  obtain ⟨g, hg, hp⟩ := hq
  have := reads_left (EP P) (EO P N) (g * (g⁻¹ * q)) (fun a b h => ⟨g, hg, ?_, ?_⟩) _ _ hr.2
  · simpa using this
  · have := P.mul_mem hp h.1; simpa [mul_assoc] using this
  · have := P.mul_mem hp h.2; simpa [mul_assoc] using this

/-- canonical word for a vertex `q` -/
def kw (q : K) : SignedWord K := lt (q * x) * lt x⁻¹

theorem val_kw (q : K) : val (kw x q) = q := by simp [kw, val_lt]

/-- the idempotent word -/
def W : List K → SignedWord K
  | [] => 1
  | t :: T => kw x t * formalInverse (kw x t) * W T

theorem W_comm (T : List K) (u : SignedWord K) :
    cl P (W x T) * (cl P u * cl P (formalInverse u)) = (cl P u * cl P (formalInverse u)) * cl P (W x T) := by
  induction T with
  | nil => simp [W]
  | cons t T ih =>
    simp only [W, map_mul]
    rw [mul_assoc, ih, ← mul_assoc, cl_comm, mul_assoc]

theorem W_abs (T : List K) (t : K) (ht : t ∈ T) :
    cl P (W x T) * (cl P (kw x t) * cl P (formalInverse (kw x t))) = cl P (W x T) := by
  induction T with
  | nil => simp at ht
  | cons s T ih =>
    have e : cl P (W x (s :: T)) = (cl P (kw x s) * cl P (formalInverse (kw x s))) * cl P (W x T) := by
      simp only [W, map_mul]
    rcases List.mem_cons.1 ht with rfl | h
    · rw [e, mul_assoc, W_comm, ← mul_assoc, ← mul_assoc (cl P (kw x t) * _), cl_reg]
    · rw [e, mul_assoc, ih h]

theorem val_W (T : List K) : val (W x T) = 1 := by
  induction T with
  | nil => simp [W]
  | cons s T ih => simp [W, val_fi, ih]

variable (hx : ∀ g ∈ N, ∀ p ∈ P, g * p * x ∈ P)

include hx in
theorem reads_kw (g : K) (hg : g ∈ N) : reads (EO P N) 1 (FreeMonoid.toList (kw x g)) := by
  have h1 : g * x ∈ P := by simpa using hx g hg 1 P.one_mem
  have h2 : x ∈ P := by simpa using hx 1 N.one_mem 1 P.one_mem
  rw [kw, reads_append, reads_lt, reads_lt, val_lt]
  refine ⟨⟨1, N.one_mem, by simp, by simpa using h1⟩, ⟨g, hg, by simpa using h2, by simp⟩⟩

include hx in
theorem reads_W (T : List K) (hT : ∀ t ∈ T, t ∈ N) :
    reads (EO P N) 1 (FreeMonoid.toList (W x T)) := by
  induction T with
  | nil => trivial
  | cons s T ih =>
    have h1 := reads_kw P N x hx s (hT s (by simp))
    have h2 := reads_fi _ (EO_symm P N) _ _ h1
    rw [W, reads_append, reads_append]
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [map_mul, val_fi, mul_inv_cancel, mul_one]
    exact ih fun t ht => hT t (by simp [ht])

include hx in
/-- the block lemma -/
theorem block (T : List K) (hT : ∀ t ∈ T, t ∈ N) (t : K) (ht : t ∈ T) (p : K) (hp : p ∈ P) :
    cl P (W x T) * cl P (kw x (t * p)) = cl P (W x T) * cl P (kw x t) * cl P (lt p) := by
  have htx : t * x ∈ P := by simpa using hx t (hT t ht) 1 P.one_mem
  have hxP : x ∈ P := by simpa using hx 1 N.one_mem 1 P.one_mem
  have hpx : p * x ∈ P := P.mul_mem hp hxP
  have a1 : cl P (lt (t * p * x)) = cl P (lt (t * x)) * cl P (lt (x⁻¹ * p * x)) := by
    rw [← map_mul]
    refine cl_ext P (PR_lt P (hx t (hT t ht) p hp)) (PR_lt2 P htx ?_) ?_
    · have := hx t (hT t ht) p hp
      have e : t * x * (x⁻¹ * p * x) = t * p * x := by group
      rwa [e]
    · rw [map_mul, val_lt, val_lt, val_lt]; group
  have a2 : cl P (lt x⁻¹) = cl P (formalInverse (lt x)) := by
    have : cl P (formalInverse (lt x⁻¹)) = cl P (lt x) := by
      refine cl_ext P ?_ (PR_lt P hxP) (by rw [val_fi, val_lt, val_lt, inv_inv])
      have e : (1 : K) * lv (x⁻¹, !true) = x := by simp [lv]
      refine ⟨?_, trivial⟩
      change EP P 1 (1 * lv (x⁻¹, !true))
      rw [e]; exact ⟨P.one_mem, hxP⟩
    have b1 : cl P (lt x) * cl P (lt x⁻¹) = 1 := by
      rw [← map_mul, ← map_one (cl P)]
      exact cl_ext P (PR_lt2 P hxP (by simp)) trivial (by rw [map_mul, val_lt, val_lt, map_one, mul_inv_cancel])
    have b2 : cl P (lt x) * cl P (formalInverse (lt x)) = 1 :=
      cl_fi_one P (PR_lt P hxP) (PR_lt P hxP) rfl
    have b3 := cl_comm P (lt x⁻¹) (formalInverse (lt x))
    rw [this, fi_fi] at b3
    calc cl P (lt x⁻¹) = (cl P (lt x⁻¹) * cl P (lt x)) * (cl P (formalInverse (lt x)) * cl P (lt x)) *
            cl P (formalInverse (lt x)) := by
          simp only [mul_assoc, b2, mul_one]
      _ = cl P (formalInverse (lt x)) * (cl P (lt x) * cl P (lt x⁻¹)) *
            (cl P (lt x) * cl P (formalInverse (lt x))) := by
          rw [b3]; simp only [mul_assoc]
      _ = _ := by rw [b1, b2, mul_one, mul_one]
  have a3 : cl P (lt x) * cl P (lt (x⁻¹ * p * x)) = cl P (lt (p * x)) := by
    rw [← map_mul]
    refine cl_ext P (PR_lt2 P hxP ?_) (PR_lt P hpx) ?_
    · have e : x * (x⁻¹ * p * x) = p * x := by group
      rwa [e]
    · rw [map_mul, val_lt, val_lt, val_lt]; group
  have a4 : cl P (lt (p * x)) * cl P (lt x⁻¹) = cl P (lt p) := by
    rw [← map_mul]
    refine cl_ext P (PR_lt2 P hpx ?_) (PR_lt P hp) ?_
    · simpa using hp
    · rw [map_mul, val_lt, val_lt, val_lt]; group
  have a5 : cl P (W x T) * cl P (lt (t * x)) =
      cl P (W x T) * cl P (lt (t * x)) * (cl P (formalInverse (lt x)) * cl P (lt x)) := by
    have c1 := W_abs P x T t ht
    have c2 : cl P (formalInverse (kw x t)) = cl P (lt x) * cl P (formalInverse (lt (t * x))) := by
      rw [kw, fi_mul, map_mul]
      congr 1
      refine cl_ext P ?_ (PR_lt P hxP) (by rw [val_fi, val_lt, val_lt, inv_inv])
      have e : (1 : K) * lv (x⁻¹, !true) = x := by simp [lv]
      refine ⟨?_, trivial⟩
      change EP P 1 (1 * lv (x⁻¹, !true))
      rw [e]; exact ⟨P.one_mem, hxP⟩
    have c3 : cl P (kw x t) = cl P (lt (t * x)) * cl P (formalInverse (lt x)) := by
      rw [kw, map_mul, a2]
    rw [c2, c3] at c1
    have c4 := cl_comm' P (lt x) (lt (t * x))
    have c5 : cl P (W x T) * cl P (lt (t * x)) = cl P (W x T) * cl P (lt (t * x)) *
        ((cl P (formalInverse (lt x)) * cl P (lt x)) *
          (cl P (formalInverse (lt (t * x))) * cl P (lt (t * x)))) := by
      conv_lhs => rw [← c1]
      simp only [mul_assoc]
    rw [c4] at c5
    have c8 : (cl P (formalInverse (lt x)) * cl P (lt x)) * (cl P (formalInverse (lt x)) * cl P (lt x)) =
        cl P (formalInverse (lt x)) * cl P (lt x) := by
      have c6 := cl_reg P (lt x)
      rw [mul_assoc, ← mul_assoc (cl P (lt x)), c6]
    have gen : ∀ A D C : SpecialInverseMonoid K (Rel P), A = A * (D * C) → C * C = C → A = A * C := by
      intro A D C h h'
      have h3 : A * C = A * (D * C) * C := congrArg (fun z => z * C) h
      rw [mul_assoc A, mul_assoc D, h', ← h] at h3
      exact h3.symm
    exact gen _ _ _ c5 c8
  calc cl P (W x T) * cl P (kw x (t * p))
      = cl P (W x T) * cl P (lt (t * x)) * cl P (lt (x⁻¹ * p * x)) * cl P (lt x⁻¹) := by
        rw [kw, map_mul, a1]; simp only [mul_assoc]
    _ = cl P (W x T) * cl P (lt (t * x)) * cl P (formalInverse (lt x)) *
          ((cl P (lt x) * cl P (lt (x⁻¹ * p * x))) * cl P (lt x⁻¹)) := by
        rw [show cl P (W x T) * cl P (lt (t * x)) * cl P (formalInverse (lt x)) *
          ((cl P (lt x) * cl P (lt (x⁻¹ * p * x))) * cl P (lt x⁻¹)) =
          cl P (W x T) * cl P (lt (t * x)) * (cl P (formalInverse (lt x)) * cl P (lt x)) *
            cl P (lt (x⁻¹ * p * x)) * cl P (lt x⁻¹) by simp only [mul_assoc], ← a5]
    _ = _ := by rw [a3, a4, ← a2, kw, map_mul]; simp only [mul_assoc]

include hx in
theorem canon (T : List K) (hT : ∀ t ∈ T, t ∈ N) (hTc : ∀ g ∈ N, ∃ t ∈ T, t⁻¹ * g ∈ P)
    (u : SignedWord K) (q : K) (h : reads (EO P N) q (FreeMonoid.toList u)) :
    cl P (W x T) * cl P (kw x q) * cl P u = cl P (W x T) * cl P (kw x (q * val u)) := by
  obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective u
  induction u generalizing q with
  | nil => simp
  | cons l w ih =>
    simp only [FreeMonoid.toList_ofList, reads] at h
    have h2 := ih (q * lv l) (by simpa using h.2)
    rw [val_ofList_cons, ← mul_assoc q, ← h2, FreeMonoid.ofList_cons, map_mul, ← mul_assoc]
    congr 1
    obtain ⟨⟨g, hg, h3, h4⟩, -⟩ := h
    obtain ⟨t, ht, htg⟩ := hTc g hg
    have p1 : t⁻¹ * q ∈ P := by
      have := P.mul_mem htg h3; simpa [mul_assoc] using this
    have p2 : t⁻¹ * (q * lv l) ∈ P := by
      have := P.mul_mem htg h4; simpa [mul_assoc] using this
    have b1 := block P N x hx T hT t ht _ p1
    have b2 := block P N x hx T hT t ht _ p2
    rw [mul_inv_cancel_left] at b1 b2
    rw [b1, b2, mul_assoc]
    congr 1
    rw [← map_mul]
    refine cl_ext P ?_ (PR_lt P p2) ?_
    · unfold PR
      rw [reads_append, reads_lt, val_lt, one_mul]
      refine ⟨⟨P.one_mem, p1⟩, ?_⟩
      simp only [FreeMonoid.toList_of, reads, and_true]
      exact ⟨p1, by rwa [mul_assoc]⟩
    · rw [map_mul, val_lt, val_lt]
      simp [val, mul_assoc]

include hx in
theorem kw_one : cl P (kw x 1) = 1 := by
  have hxP : x ∈ P := by simpa using hx 1 N.one_mem 1 P.one_mem
  rw [← map_one (cl P)]
  refine cl_ext P ?_ trivial (by rw [val_kw, map_one])
  rw [kw, one_mul]
  exact PR_lt2 P hxP (by simp)

include hx in
theorem canon1 (T : List K) (hT : ∀ t ∈ T, t ∈ N) (hTc : ∀ g ∈ N, ∃ t ∈ T, t⁻¹ * g ∈ P)
    (u : SignedWord K) (h : reads (EO P N) 1 (FreeMonoid.toList u)) :
    cl P (W x T) * cl P u = cl P (W x T) * cl P (kw x (val u)) := by
  have := canon P N x hx T hT hTc u 1 h
  rwa [kw_one P N x hx, mul_one, one_mul] at this

include hx in
theorem maxsub (G : Type*) [Group G] (j : G →* K) (hj : Function.Injective j)
    (hjN : ∀ k, k ∈ N ↔ ∃ g, j g = k)
    (hQ : ∀ k, k ∈ QO P N → k⁻¹ ∈ QO P N → k ∈ N)
    (T : List K) (hT : ∀ t ∈ T, t ∈ N) (hTc : ∀ g ∈ N, ∃ t ∈ T, t⁻¹ * g ∈ P) :
    ∃ φ : G →ₙ* SpecialInverseMonoid K (Rel P),
      Function.Injective φ ∧ Set.range φ = {s | GreenH s (φ 1)} := by
  have hjm : ∀ g, j g ∈ N := fun g => (hjN _).2 ⟨g, rfl⟩
  have rW := reads_W P N x hx T hT
  have tr : ∀ n ∈ N, ∀ u : SignedWord K, reads (EO P N) 1 (FreeMonoid.toList u) →
      reads (EO P N) n (FreeMonoid.toList u) := by
    intro n hn u hu
    have := reads_left (EO P N) (EO P N) n (EO_left P N n hn) _ _ hu
    rwa [mul_one] at this
  let φ : G →ₙ* SpecialInverseMonoid K (Rel P) :=
    { toFun := fun g => cl P (W x T) * cl P (kw x (j g))
      map_mul' := by
        intro a b
        have h := canon1 P N x hx T hT hTc (kw x (j a) * (W x T * kw x (j b))) (by
          rw [reads_append, reads_append, one_mul, val_kw, val_W, mul_one]
          exact ⟨reads_kw P N x hx _ (hjm a), tr _ (hjm a) _ rW, tr _ (hjm a) _ (reads_kw P N x hx _ (hjm b))⟩)
        rw [map_mul val, map_mul val, val_kw, val_W, val_kw, one_mul, ← map_mul j] at h
        rw [← h]
        simp only [map_mul, mul_assoc] }
  have φa : ∀ g, φ g = cl P (W x T) * cl P (kw x (j g)) := fun _ => rfl
  have φ1 : φ 1 = cl P (W x T) := by rw [φa, map_one, kw_one P N x hx, mul_one]
  have vφ : ∀ g, vl P (φ g) = j g := by
    intro g; rw [φa, map_mul, vl_cl, vl_cl, val_W, val_kw, one_mul]
  have one_Q : (1 : K) ∈ QO P N := ⟨1, N.one_mem, by simp⟩
  refine ⟨φ, fun a b hab => hj (by rw [← vφ, ← vφ, hab]), ?_⟩
  ext s
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨⟨φ g⁻¹, ?_⟩, ⟨φ g, ?_⟩⟩, ⟨⟨φ g⁻¹, ?_⟩, ⟨φ g, ?_⟩⟩⟩ <;> rw [← map_mul] <;> simp
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨c, hc⟩, -⟩⟩
    have idem : φ 1 * φ 1 = φ 1 := by rw [← map_mul, mul_one]
    have es : φ 1 * s = s := by rw [← hb, ← mul_assoc, idem]
    have esa : φ 1 * s * a = φ 1 := by rw [es, ha]
    have ecs : φ 1 * c * s = φ 1 := by rw [mul_assoc, hc, idem]
    have key : ∀ y z, φ 1 * y * z = φ 1 → ∀ u, cl P u = y →
        reads (EO P N) 1 (FreeMonoid.toList u) := by
      intro y z h u hu
      obtain ⟨v, rfl⟩ := cl_surj P z
      subst hu
      rw [φ1, ← map_mul, ← map_mul] at h
      have := ((soundO P N h).2 1 one_Q).2 rW
      rw [reads_append, reads_append, val_W, mul_one] at this
      exact this.1.2
    obtain ⟨u, rfl⟩ := cl_surj P s
    obtain ⟨v, rfl⟩ := cl_surj P c
    have ru := key _ _ esa u rfl
    have rv := key _ _ ecs v rfl
    have hQE : ∀ a b, EO P N a b → b ∈ QO P N := by
      rintro a b ⟨g, hg, _, h2⟩; exact ⟨g, hg, h2⟩
    have qu := reads_mem _ _ hQE _ _ one_Q ru
    have qv := reads_mem _ _ hQE _ _ one_Q rv
    rw [one_mul] at qu qv
    have e : val v * val u = 1 := by
      have := congrArg (vl P) hc
      rw [map_mul, vl_cl, vl_cl, φ1, vl_cl, val_W] at this
      exact this
    have hN := hQ _ qu (by rw [← eq_inv_of_mul_eq_one_left e]; exact qv)
    obtain ⟨g, hg⟩ := (hjN _).1 hN
    refine ⟨g, ?_⟩
    rw [φa, hg, ← canon1 P N x hx T hT hTc u ru, ← φ1, es]

end maxsub

end OMA.P_arxiv_2306_17787_c2

open OMA.P_arxiv_2306_17787_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17787_c2.main := by
  intro G _ H _
  let K := G × Multiplicative ℤ
  let P : Submonoid K :=
    { carrier := {k | 0 ≤ k.2.toAdd ∧ (k.2.toAdd = 0 → k.1 ∈ H)}
      one_mem' := ⟨le_refl _, fun _ => H.one_mem⟩
      mul_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨?_, fun h => ?_⟩
        · change 0 ≤ a.2.toAdd + b.2.toAdd; omega
        · change a.2.toAdd + b.2.toAdd = 0 at h
          exact H.mul_mem (h2 (by omega)) (h4 (by omega)) }
  have memP : ∀ k : K, k ∈ P ↔ 0 ≤ k.2.toAdd ∧ (k.2.toAdd = 0 → k.1 ∈ H) := fun _ => Iff.rfl
  let j : G →* K := MonoidHom.inl G (Multiplicative ℤ)
  let N : Subgroup K := j.range
  have memN : ∀ k : K, k ∈ N ↔ k.2.toAdd = 0 := by
    intro k
    constructor
    · rintro ⟨g, rfl⟩; rfl
    · intro h; exact ⟨k.1, Prod.ext rfl (congrArg Multiplicative.ofAdd h).symm⟩
  let i : H →* P := (j.comp H.subtype).codRestrict P (fun h => ⟨le_refl _, fun _ => h.2⟩)
  refine ⟨K, Rel P, roi P, units P H i ?_ ?_, ?_⟩
  · intro a b hab
    have := congrArg (fun z : P => (z : K).1) hab
    exact Subtype.ext this
  · intro k hk hk'
    rw [memP] at hk hk'
    have hk2 : 0 ≤ -k.2.toAdd := hk'.1
    have h0 : k.2.toAdd = 0 := by omega
    exact ⟨⟨k.1, hk.2 h0⟩, Prod.ext rfl (congrArg Multiplicative.ofAdd h0).symm⟩
  · have : Fintype (G ⧸ H) := Fintype.ofFinite _
    refine maxsub P N ((1, Multiplicative.ofAdd 1) : K) ?_ G j (fun a b h => congrArg Prod.fst h)
      (fun k => Iff.rfl) ?_ ((Finset.univ : Finset (G ⧸ H)).toList.map fun c => j c.out) ?_ ?_
    · intro g hg p hp
      rw [memN] at hg
      rw [memP] at hp ⊢
      have e : ((g * p * ((1, Multiplicative.ofAdd 1) : K) : K)).2.toAdd = g.2.toAdd + p.2.toAdd + 1 := rfl
      rw [e]
      refine ⟨by omega, fun h => by omega⟩
    · rintro k ⟨g, hg, h1, -⟩ ⟨g', hg', h2, -⟩
      rw [memN] at hg hg' ⊢
      have h3 : 0 ≤ -g.2.toAdd + k.2.toAdd := h1
      have h4 : 0 ≤ -g'.2.toAdd + -k.2.toAdd := h2
      omega
    · intro t ht
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨_, rfl⟩
    · rintro _ ⟨g, rfl⟩
      refine ⟨j (QuotientGroup.mk (s := H) g).out, List.mem_map.2 ⟨_, by simp, rfl⟩, ?_⟩
      rw [memP]
      refine ⟨le_refl _, fun _ => ?_⟩
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
