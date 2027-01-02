import OMAStatements.S_mo_108949_c2
import Mathlib

/-!
Proof of mo-108949-c2. Source of the argument: the author's own; the source (https://mathoverflow.net/questions/108949)
has no answer. The idea is the one behind Moschovakis witnesses in E-recursion theory (Sacks, Higher Recursion Theory).

Let `κ` be the least recursively regular ordinal above `ω₁`. The function is the diagonal one: on a program code `e` and
an ordinal `y` it returns `v + 1` if the `(∞,0)`-machine `e` on the inputs `y, e, y` halts with value `v`, and `0` if it does
not halt. At `y = ω₁` no `(∞,0)`-machine with parameter `ω₁` can agree with it. It is computed by a `(∞,κ)`-machine by a search
below `κ` for a stage at which the computation has halted or a certificate of divergence. Such a certificate exists
below `κ`: every ordinal below `κ` is named by a countable ordinal (ordinals between `ω₁` and `κ` are not recursively
regular), a diverging computation has an infinite descending path of subcomputations, and the collapse of a countable
elementary substructure describes the set of diverging names below a countable ordinal by countable parameters.
-/

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P
abbrev Od := Ordinal.{0}

noncomputable def pr (a b : Od) : Od := gpair (a, b)
noncomputable def l (o : Od) : Od := (gunpair o).1
noncomputable def r (o : Od) : Od := (gunpair o).2

theorem gpair_eq (p : Od × Od) : gpair p = sInf {o : Od | ∀ q : Od × Od, gkey q < gkey p → gpair q < o} := by
  unfold gpair; rw [WellFounded.fix_eq]

theorem gkey_lt (p q : Od × Od) : gkey p < gkey q ↔ max p.1 p.2 < max q.1 q.2 ∨
    (max p.1 p.2 = max q.1 q.2 ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp [gkey, Prod.Lex.toLex_lt_toLex]

theorem gkey_inj : Injective gkey := by
  intro p q h
  simp only [gkey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 h.2.2

noncomputable def HH (m : Od) (q : Od × Od) : Od := m * (m * max q.1 q.2 + q.1) + q.2

theorem lexlt {m a b c d : Od} (hb : b < m) (h : a < c ∨ (a = c ∧ b < d)) : m * a + b < m * c + d := by
  rcases h with h | ⟨rfl, h⟩
  · calc m * a + b < m * a + m := by gcongr
      _ = m * (a + 1) := by rw [mul_add, mul_one]
      _ ≤ m * c := by gcongr; exact Order.add_one_le_of_lt h
      _ ≤ m * c + d := le_self_add
  · gcongr

theorem HH_lt {m : Od} {p q : Od × Od} (h1 : q.1 < m) (h2 : q.2 < m) (h : gkey q < gkey p) : HH m q < HH m p := by
  rw [gkey_lt] at h
  unfold HH
  apply lexlt h2
  rcases h with h | ⟨h, h'⟩
  · left; exact lexlt h1 (Or.inl h)
  · rcases h' with h' | ⟨h', h''⟩
    · left; exact lexlt h1 (Or.inr ⟨h, h'⟩)
    · right; exact ⟨by rw [h, h'], h''⟩

theorem gkey_comp {p q : Od × Od} (h : gkey q < gkey p) : max q.1 q.2 ≤ max p.1 p.2 := by
  rw [gkey_lt] at h; rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem gpair_le_HH (m : Od) (p : Od × Od) : p.1 < m → p.2 < m → gpair p ≤ HH m p := by
  induction p using (InvImage.wf gkey wellFounded_lt).induction with
  | _ p ih =>
  intro h1 h2
  rw [gpair_eq]
  apply csInf_le'
  intro q hq
  have := gkey_comp hq
  have h3 : max q.1 q.2 < m := lt_of_le_of_lt this (max_lt h1 h2)
  have h4 : q.1 < m := lt_of_le_of_lt (le_max_left _ _) h3
  have h5 : q.2 < m := lt_of_le_of_lt (le_max_right _ _) h3
  exact lt_of_le_of_lt (ih q hq h4 h5) (HH_lt h4 h5 hq)

theorem gpair_lt {p q : Od × Od} (h : gkey q < gkey p) : gpair q < gpair p := by
  rw [gpair_eq p]
  have hne : {o : Od | ∀ q : Od × Od, gkey q < gkey p → gpair q < o}.Nonempty := by
    refine ⟨HH (max p.1 p.2 + 1) p, ?_⟩
    intro q hq
    have h3 : max q.1 q.2 < max p.1 p.2 + 1 := Order.lt_add_one_iff.2 (gkey_comp hq)
    have h4 := lt_of_le_of_lt (le_max_left _ _) h3
    have h5 := lt_of_le_of_lt (le_max_right _ _) h3
    exact lt_of_le_of_lt (gpair_le_HH _ q h4 h5) (HH_lt h4 h5 hq)
  exact csInf_mem hne q h

theorem gpair_lt_iff {p q : Od × Od} : gpair q < gpair p ↔ gkey q < gkey p := by
  refine ⟨fun h => ?_, gpair_lt⟩
  rcases lt_trichotomy (gkey q) (gkey p) with h' | h' | h'
  · exact h'
  · rw [gkey_inj h'] at h; exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (gpair_lt h')) (lt_irrefl _)

theorem gpair_inj : Injective gpair := by
  intro p q h
  rcases lt_trichotomy (gkey p) (gkey q) with h' | h' | h'
  · exact absurd h (gpair_lt h').ne
  · exact gkey_inj h'
  · exact absurd h (gpair_lt h').ne'

theorem le_gpair (p : Od × Od) : max p.1 p.2 ≤ gpair p := by
  have h1 : StrictMono (fun m : Od => gpair (0, m)) := by
    intro a b h
    apply gpair_lt; rw [gkey_lt]; left; simpa using h
  refine (h1.le_apply (x := max p.1 p.2)).trans ?_
  by_contra hc
  rw [not_le, gpair_lt_iff, gkey_lt] at hc
  obtain ⟨a, b⟩ := p
  simp at hc
  obtain ⟨rfl, h⟩ := hc
  simp at h

theorem gpair_surj : Surjective gpair := by
  intro o
  have hex : ∃ p : Od × Od, o ≤ gpair p := ⟨(o, o), by simpa using le_gpair (o, o)⟩
  obtain ⟨p, hp, hmin⟩ := (InvImage.wf gkey wellFounded_lt).has_min {p : Od × Od | o ≤ gpair p} hex
  refine ⟨p, le_antisymm ?_ hp⟩
  rw [gpair_eq]
  apply csInf_le'
  intro q hq
  by_contra hc
  exact hmin q (not_lt.1 hc) hq

@[simp] theorem gunpair_gpair (p : Od × Od) : gunpair (gpair p) = p := leftInverse_invFun gpair_inj p
@[simp] theorem gpair_gunpair (o : Od) : gpair (gunpair o) = o := rightInverse_invFun gpair_surj o
@[simp] theorem l_pr (a b : Od) : l (pr a b) = a := by simp [l, pr]
@[simp] theorem r_pr (a b : Od) : r (pr a b) = b := by simp [r, pr]
@[simp] theorem pr_lr (o : Od) : pr (l o) (r o) = o := by simp [l, r, pr]
theorem le_pr_left (a b : Od) : a ≤ pr a b := (le_max_left _ _).trans (le_gpair (a, b))
theorem le_pr_right (a b : Od) : b ≤ pr a b := (le_max_right _ _).trans (le_gpair (a, b))
theorem l_le (o : Od) : l o ≤ o := by conv_rhs => rw [← pr_lr o]
                                      exact le_pr_left _ _
theorem r_le (o : Od) : r o ≤ o := by conv_rhs => rw [← pr_lr o]
                                      exact le_pr_right _ _
theorem lt_pr_right {a : Od} (b : Od) (h : 0 < a) : b < pr a b := by
  refine lt_of_le_of_lt (le_pr_right 0 b) (gpair_lt ?_)
  rw [gkey_lt]
  rcases lt_or_ge b a with h' | h'
  · left; simp [h', h]
  · right; simp [h', h]
theorem r_lt {o : Od} (h : 0 < l o) : r o < o := by
  conv_rhs => rw [← pr_lr o]
  exact lt_pr_right _ h
@[simp] theorem pr_zero : pr 0 0 = 0 := by
  have := gpair_surj 0
  obtain ⟨⟨a, b⟩, h⟩ := this
  have h2 := le_gpair (a, b)
  rw [h] at h2
  have h3 : a = 0 := by simpa using (le_max_left a b).trans h2
  have h4 : b = 0 := by simpa using (le_max_right a b).trans h2
  subst h3 h4; exact h
@[simp] theorem l_zero : l 0 = 0 := by simpa using l_le 0
@[simp] theorem r_zero : r 0 = 0 := by simpa using r_le 0

theorem pr_lt_of_closed {κ a b : Od} (h1 : ∀ x < κ, x + 1 < κ) (h2 : ∀ x < κ, ∀ y < κ, x + y < κ)
    (h3 : ∀ x < κ, ∀ y < κ, x * y < κ) (ha : a < κ) (hb : b < κ) : pr a b < κ := by
  have hm : max a b < κ := max_lt ha hb
  have hm1 := h1 _ hm
  refine lt_of_le_of_lt (gpair_le_HH (max a b + 1) (a, b) (Order.lt_add_one_iff.2 (le_max_left _ _))
    (Order.lt_add_one_iff.2 (le_max_right _ _))) ?_
  exact h2 _ (h3 _ hm1 _ (h2 _ (h3 _ hm1 _ hm) _ ha)) _ hb

@[simp] theorem opred_succ (a : Od) : opred (a + 1) = a := by
  apply le_antisymm
  · exact csInf_le' (by simp)
  · refine le_csInf ⟨a, by simp⟩ ?_
    intro b hb
    simpa using hb
theorem opred_le (o : Od) : opred o ≤ o := csInf_le' (by simp)
@[simp] theorem opred_zero : opred 0 = 0 := by simpa using opred_le 0
theorem opred_lim {o : Od} (h : IsLim o) : opred o = o := by
  apply le_antisymm (opred_le o)
  refine le_csInf ⟨o, by simp⟩ ?_
  intro b hb
  by_contra hc
  exact absurd (h.2 b (not_le.1 hc)) (not_lt.2 hb)
theorem zsl (o : Od) : o = 0 ∨ (∃ a, o = a + 1) ∨ IsLim o := by
  by_cases h0 : o = 0
  · exact Or.inl h0
  · right
    by_cases h : ∃ a, o = a + 1
    · exact Or.inl h
    · right
      refine ⟨h0, fun γ hγ => ?_⟩
      refine lt_of_le_of_ne (Order.add_one_le_of_lt hγ) ?_
      exact fun h' => h ⟨γ, h'.symm⟩
theorem opred_lt {o : Od} : opred o < o ↔ ∃ a, o = a + 1 := by
  constructor
  · intro h
    rcases zsl o with rfl | h' | h'
    · simp at h
    · exact h'
    · rw [opred_lim h'] at h; exact absurd h (lt_irrefl _)
  · rintro ⟨a, rfl⟩; simp

/-! limsup facts -/
theorem olim_le {u : Od → Od} {β δ o : Od} (hδ : δ < β) (h : ∀ γ, δ ≤ γ → γ < β → u γ ≤ o) : olimsup u β ≤ o :=
  csInf_le' ⟨δ, hδ, h⟩
theorem olim_spec {u : Od → Od} {β : Od} (h0 : β ≠ 0) : ∃ δ < β, ∀ γ, δ ≤ γ → γ < β → u γ ≤ olimsup u β := by
  have : {o : Od | ∃ δ < β, ∀ γ, δ ≤ γ → γ < β → u γ ≤ o}.Nonempty := by
    refine ⟨⨆ x : Set.Iio β, u x, 0, pos_iff_ne_zero.2 h0, fun γ _ hγ => ?_⟩
    exact Ordinal.le_iSup (fun x : Set.Iio β => u x) ⟨γ, hγ⟩
  exact csInf_mem this
@[simp] theorem olim_zero (u : Od → Od) : olimsup u 0 = 0 := by
  unfold olimsup; convert Ordinal.sInf_empty using 2
  ext; simp
theorem olim_succ (u : Od → Od) (β : Od) : olimsup u (β + 1) = u β := by
  apply le_antisymm
  · refine olim_le (δ := β) (by simp) ?_
    intro γ h1 h2
    have : γ = β := le_antisymm (Order.lt_add_one_iff.1 h2) h1
    rw [this]
  · obtain ⟨δ, h1, h2⟩ := olim_spec (u := u) (β := β + 1) (by simp)
    exact h2 β (Order.lt_add_one_iff.1 h1) (by simp)
theorem olim_congr {u v : Od → Od} {β : Od} (h : ∀ γ < β, u γ = v γ) : olimsup u β = olimsup v β := by
  unfold olimsup; congr 1; ext o
  constructor <;> rintro ⟨δ, h1, h2⟩ <;> refine ⟨δ, h1, fun γ h3 h4 => ?_⟩
  · rw [← h γ h4]; exact h2 γ h3 h4
  · rw [h γ h4]; exact h2 γ h3 h4
theorem olim_ev {u : Od → Od} {β δ c : Od} (hδ : δ < β) (h : ∀ γ, δ ≤ γ → γ < β → u γ = c) : olimsup u β = c := by
  apply le_antisymm
  · exact olim_le hδ fun γ h1 h2 => (h γ h1 h2).le
  · obtain ⟨δ', h1, h2⟩ := olim_spec (u := u) (β := β) (by rintro rfl; simp at hδ)
    rw [← h (max δ δ') (le_max_left _ _) (max_lt hδ h1)]
    exact h2 _ (le_max_right _ _) (max_lt hδ h1)
theorem olim_const {β : Od} (h : β ≠ 0) (c : Od) : olimsup (fun _ => c) β = c :=
  olim_ev (δ := 0) (pos_iff_ne_zero.2 h) (by simp)
theorem olim_olim {u : Od → Od} {β : Od} (h : IsLim β) : olimsup (fun γ => olimsup u γ) β = olimsup u β := by
  apply le_antisymm
  · obtain ⟨δ, h1, h2⟩ := olim_spec (u := u) h.1
    refine olim_le (h.2 δ h1) fun γ h3 h4 => olim_le (lt_of_lt_of_le (by simp) h3) fun γ' h5 h6 => h2 γ' h5 (h6.trans h4)
  · obtain ⟨δ, h1, h2⟩ := olim_spec (u := fun γ => olimsup u γ) h.1
    refine olim_le h1 fun γ h3 h4 => ?_
    have := h2 (γ + 1) (h3.trans (by simp)) (h.2 γ h4)
    simpa only [olim_succ] using this
theorem olim_lt_of {u : Od → Od} {β δ : Od} (h : ∀ γ < β, u γ ≤ δ) : olimsup u β ≤ δ := by
  by_cases h0 : β = 0
  · subst h0; simp
  · exact olim_le (pos_iff_ne_zero.2 h0) fun γ _ h2 => h γ h2
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P

theorem lim_ne_succ {a : Od} (h : IsLim (a + 1)) : False := absurd (h.2 a (by simp)) (lt_irrefl _)

theorem seq_unique {s s' : Od → State} {b : Od} {R : Od → State → State → Prop} (h0 : s 0 = s' 0)
    (hs : ∀ β < b, ∀ τ', R β (s β) τ' → s (β + 1) = τ')
    (hs' : ∀ β < b, R β (s' β) (s' (β + 1)))
    (hl : ∀ β ≤ b, IsLim β → s β = limState s β) (hl' : ∀ β ≤ b, IsLim β → s' β = limState s' β) :
    ∀ β ≤ b, s β = s' β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  intro hb
  rcases zsl β with rfl | ⟨a, rfl⟩ | h
  · exact h0
  · have ha : a < b := lt_of_lt_of_le (by simp) hb
    have := ih a (by simp) ha.le
    apply hs a ha
    rw [this]; exact hs' a ha
  · rw [hl β hb h, hl' β hb h]
    funext v
    exact olim_congr fun γ hγ => by rw [ih γ hγ (hγ.le.trans hb)]

theorem det {lam : Od} {P : List Cmd} {c : Cmd} {σ τ : State} (h : Exec lam P c σ τ) :
    ∀ τ', Exec lam P c σ τ' → τ = τ' := by
  induction h with
  | const x n σ => intro τ' h'; cases h'; rfl
  | op o x y z σ => intro τ' h'; cases h'; rfl
  | seq _ _ ih1 ih2 =>
    intro τ' h'
    cases h' with
    | seq a b => have := ih1 _ a; subst this; exact ih2 _ b
  | ifTrue hlt _ ih =>
    intro τ' h'
    cases h' with
    | ifTrue _ b => exact ih _ b
    | ifFalse a _ => exact absurd hlt a
  | ifFalse hlt _ ih =>
    intro τ' h'
    cases h' with
    | ifTrue a b => exact absurd a hlt
    | ifFalse a b => exact ih _ b
  | @forLoop i y c σ s h0 hs hl ih =>
    intro τ' h'
    cases h' with
    | forLoop s' h0' hs' hl' =>
    exact seq_unique (R := fun β t t' => Exec lam P c (update t i β) t') (h0.trans h0'.symm) ih hs' hl hl' _ le_rfl
  | @lamLoop i w c σ s θ hθ h0 hs hl hz hw ih =>
    intro τ' h'
    cases h' with
    | lamLoop s' θ' hθ' h0' hs' hl' hz' hw' =>
    have hlt : ∀ β < min θ θ' + 1, β ≤ θ ∧ β ≤ θ' := by
      intro β h; rw [Order.lt_add_one_iff] at h; exact le_min_iff.1 h
    have hlt' : ∀ β ≤ min θ θ' + 1, IsLim β → β ≤ θ ∧ β ≤ θ' := by
      intro β h hl; apply hlt; refine lt_of_le_of_ne h ?_
      rintro rfl; exact lim_ne_succ hl
    have key := seq_unique (b := min θ θ' + 1) (R := fun β t t' => Exec lam P c (update t i β) t')
      (h0.trans h0'.symm) (fun β h => ih β (hlt β h).1) (fun β h => hs' β (hlt β h).2)
      (fun β h h' => hl β (hlt' β h h').1 h') (fun β h h' => hl' β (hlt' β h h').2 h') _ le_rfl
    rcases lt_trichotomy θ θ' with h | h | h
    · rw [min_eq_left h.le] at key
      exact absurd (by rw [key]; exact hz' θ h) hw
    · subst h; simpa using key
    · rw [min_eq_right h.le] at key
      exact absurd (by rw [← key]; exact hz θ' h) hw'
  | @call x f y body σ τ hb _ ih =>
    intro τ' h'
    cases h' with
    | call hb' h'' =>
    rw [hb] at hb'; cases hb'
    rw [ih _ h'']

theorem comp_det {lam : Od} {P : List Cmd} {f : ℕ} {a : List Od} {u v : Od} (h : Computes lam P f a u)
    (h' : Computes lam P f a v) : u = v := by
  obtain ⟨b, τ, h1, h2, h3⟩ := h
  obtain ⟨b', τ', h1', h2', h3'⟩ := h'
  rw [h1] at h1'; cases h1'
  rw [← h3, ← h3', det h2 _ h2']

open Classical in
noncomputable def mkS (σ0 : State) (step : Od → State → State) : Od → State :=
  wellFounded_lt.fix fun β ih => if β = 0 then σ0 else if h' : opred β < β then step (opred β) (ih _ h')
    else fun v => olimsup (fun γ => if hγ : γ < β then ih γ hγ v else 0) β

theorem mkS_zero (σ0 step) : mkS σ0 step 0 = σ0 := by unfold mkS; rw [WellFounded.fix_eq]; simp
theorem mkS_succ (σ0 step) (a : Od) : mkS σ0 step (a + 1) = step a (mkS σ0 step a) := by
  unfold mkS; rw [WellFounded.fix_eq]; simp; rw [opred_succ]
theorem mkS_lim (σ0 step) {β : Od} (h : IsLim β) : mkS σ0 step β = limState (mkS σ0 step) β := by
  conv_lhs => unfold mkS
  rw [WellFounded.fix_eq, if_neg h.1, dif_neg (by rw [opred_lim h]; exact lt_irrefl _)]
  funext v
  exact olim_congr fun γ hγ => by rw [dif_pos hγ]; rfl

theorem loop_ex {lam : Od} {P : List Cmd} {c : Cmd} {i : ℕ} (Inv : Od → State → Prop) (b : Od) (σ0 : State)
    (h0 : Inv 0 σ0)
    (hs : ∀ β < b, ∀ t, Inv β t → ∃ t', Exec lam P c (update t i β) t' ∧ Inv (β + 1) t')
    (hl : ∀ β ≤ b, IsLim β → ∀ s : Od → State, (∀ γ < β, Inv γ (s γ)) → Inv β (limState s β)) :
    ∃ s : Od → State, s 0 = σ0 ∧ (∀ β < b, Exec lam P c (update (s β) i β) (s (β + 1))) ∧
      (∀ β ≤ b, IsLim β → s β = limState s β) ∧ ∀ β ≤ b, Inv β (s β) := by
  classical
  let step : Od → State → State := fun β t =>
    if h : ∃ t', Exec lam P c (update t i β) t' ∧ Inv (β + 1) t' then Classical.choose h else t
  have hI : ∀ β ≤ b, Inv β (mkS σ0 step β) := by
    intro β
    induction β using WellFoundedLT.induction with
    | _ β ih =>
    intro hb
    rcases zsl β with rfl | ⟨a, rfl⟩ | h
    · rw [mkS_zero]; exact h0
    · have ha : a < b := lt_of_lt_of_le (by simp) hb
      have h1 := hs a ha _ (ih a (by simp) ha.le)
      rw [mkS_succ]
      simp only [step, dif_pos h1]
      exact (Classical.choose_spec h1).2
    · rw [mkS_lim _ _ h]
      exact hl β hb h _ fun γ hγ => ih γ hγ (hγ.le.trans hb)
  refine ⟨mkS σ0 step, mkS_zero _ _, fun β hβ => ?_, fun β _ h => mkS_lim _ _ h, hI⟩
  have h1 := hs β hβ _ (hI β hβ.le)
  rw [mkS_succ]
  simp only [step, dif_pos h1]
  exact (Classical.choose_spec h1).1

/-! expressions -/
inductive Ex | var (n : ℕ) | num (n : ℕ) | op (o : Op) (a b : Ex) | ite (a b c d : Ex)
  | find (n : ℕ) (b e : Ex) | lims (n : ℕ) (b e : Ex) | call (f : ℕ) (a : Ex)

noncomputable def fnd (b : Od) (u : Od → Od) : Od := sInf {i | b ≤ i ∨ u i ≠ 0}
theorem fnd_le (b : Od) (u : Od → Od) : fnd b u ≤ b := csInf_le' (Or.inl le_rfl)
theorem fnd_mem (b : Od) (u : Od → Od) : b ≤ fnd b u ∨ u (fnd b u) ≠ 0 :=
  csInf_mem (s := {i | b ≤ i ∨ u i ≠ 0}) ⟨b, Or.inl le_rfl⟩
theorem fnd_min {b : Od} {u : Od → Od} {i : Od} (h : i < fnd b u) : u i = 0 := by
  by_contra h'
  exact absurd (csInf_le' (Or.inr h') : fnd b u ≤ i) (not_le.2 h)
theorem fnd_spec {b : Od} {u : Od → Od} (h : fnd b u < b) : u (fnd b u) ≠ 0 :=
  (fnd_mem b u).resolve_left (not_le.2 h)
theorem fnd_lt {b : Od} {u : Od → Od} : fnd b u < b ↔ ∃ i < b, u i ≠ 0 :=
  ⟨fun h => ⟨_, h, fnd_spec h⟩, fun ⟨_, h1, h2⟩ => lt_of_le_of_lt (csInf_le' (Or.inr h2)) h1⟩
theorem fnd_eq_of {b : Od} {u : Od → Od} {i : Od} (h1 : i < b) (h2 : u i ≠ 0) (h3 : ∀ j < i, u j = 0) : fnd b u = i := by
  have h4 : fnd b u ≤ i := csInf_le' (Or.inr h2)
  refine le_antisymm h4 ?_
  by_contra hc
  rw [not_le] at hc
  exact fnd_spec (hc.trans h1) (h3 _ hc)
theorem fnd_eq_bd {b : Od} {u : Od → Od} (h3 : ∀ j < b, u j = 0) : fnd b u = b := by
  by_contra hc
  obtain ⟨i, h1, h2⟩ := fnd_lt.1 (lt_of_le_of_ne (fnd_le b u) hc)
  exact h2 (h3 i h1)
theorem fnd_congr {b : Od} {u v : Od → Od} (h : ∀ i < b, u i = v i) : fnd b u = fnd b v := by
  unfold fnd; congr 1; ext i
  rcases lt_or_ge i b with h' | h'
  · simp [h i h']
  · simp [h']

noncomputable def ev (O : ℕ → Od → Od) : Ex → State → Od
  | .var n, σ => σ n
  | .num n, _ => n
  | .op o a b, σ => o.val (ev O a σ) (ev O b σ)
  | .ite a b c d, σ => if ev O a σ < ev O b σ then ev O c σ else ev O d σ
  | .find n b e, σ => fnd (ev O b σ) fun i => ev O e (update σ n i)
  | .lims n b e, σ => olimsup (fun i => ev O e (update σ n i)) (ev O b σ)
  | .call f a, σ => O f (ev O a σ)

def Ok (O : ℕ → Od → Od) (H : ℕ → Od → Prop) : Ex → State → Prop
  | .var _, _ => True
  | .num _, _ => True
  | .op _ a b, σ => Ok O H a σ ∧ Ok O H b σ
  | .ite a b c d, σ => Ok O H a σ ∧ Ok O H b σ ∧ (ev O a σ < ev O b σ → Ok O H c σ) ∧ (¬ ev O a σ < ev O b σ → Ok O H d σ)
  | .find n b e, σ => Ok O H b σ ∧ ∀ i < ev O b σ, Ok O H e (update σ n i)
  | .lims n b e, σ => Ok O H b σ ∧ ∀ i < ev O b σ, Ok O H e (update σ n i)
  | .call f a, σ => Ok O H a σ ∧ H f (ev O a σ)

def vb : Ex → ℕ → Prop
  | .var n, k => n < k
  | .num _, _ => True
  | .op _ a b, k => vb a k ∧ vb b k
  | .ite a b c d, k => vb a k ∧ vb b k ∧ vb c k ∧ vb d k
  | .find n b e, k => n < k ∧ vb b k ∧ vb e k
  | .lims n b e, k => n < k ∧ vb b k ∧ vb e k
  | .call _ a, k => vb a k

theorem upd_congr {k : ℕ} {σ σ' : State} (h : ∀ j < k, σ j = σ' j) (n : ℕ) (i : Od) :
    ∀ j < k, update σ n i j = update σ' n i j := by
  intro j hj; by_cases h' : j = n
  · subst h'; simp
  · simp [h', h j hj]

theorem ev_congr {O : ℕ → Od → Od} {k : ℕ} : ∀ (e : Ex) {σ σ' : State}, vb e k → (∀ j < k, σ j = σ' j) → ev O e σ = ev O e σ'
  | .var n, σ, σ', hv, h => h n hv
  | .num _, _, _, _, _ => rfl
  | .op o a b, σ, σ', hv, h => by simp only [ev]; rw [ev_congr a hv.1 h, ev_congr b hv.2 h]
  | .ite a b c d, σ, σ', hv, h => by
      simp only [ev]; rw [ev_congr a hv.1 h, ev_congr b hv.2.1 h, ev_congr c hv.2.2.1 h, ev_congr d hv.2.2.2 h]
  | .find n b e, σ, σ', hv, h => by
      simp only [ev]; rw [ev_congr b hv.2.1 h]; congr 1; funext i; exact ev_congr e hv.2.2 (upd_congr h n i)
  | .lims n b e, σ, σ', hv, h => by
      simp only [ev]; rw [ev_congr b hv.2.1 h]; congr 1; funext i; exact ev_congr e hv.2.2 (upd_congr h n i)
  | .call f a, σ, σ', hv, h => by simp only [ev]; rw [ev_congr a hv h]

theorem ok_congr {O : ℕ → Od → Od} {H : ℕ → Od → Prop} {k : ℕ} : ∀ (e : Ex) {σ σ' : State}, vb e k → (∀ j < k, σ j = σ' j) →
    Ok O H e σ → Ok O H e σ'
  | .var n, σ, σ', hv, h => fun _ => trivial
  | .num _, _, _, _, _ => fun _ => trivial
  | .op o a b, σ, σ', hv, h => fun h1 => ⟨ok_congr a hv.1 h h1.1, ok_congr b hv.2 h h1.2⟩
  | .ite a b c d, σ, σ', hv, h => fun h1 => by
      refine ⟨ok_congr a hv.1 h h1.1, ok_congr b hv.2.1 h h1.2.1, ?_, ?_⟩
      · rw [← ev_congr a hv.1 h, ← ev_congr b hv.2.1 h]; exact fun h' => ok_congr c hv.2.2.1 h (h1.2.2.1 h')
      · rw [← ev_congr a hv.1 h, ← ev_congr b hv.2.1 h]; exact fun h' => ok_congr d hv.2.2.2 h (h1.2.2.2 h')
  | .find n b e, σ, σ', hv, h => fun h1 => by
      refine ⟨ok_congr b hv.2.1 h h1.1, ?_⟩
      rw [← ev_congr b hv.2.1 h]; exact fun i hi => ok_congr e hv.2.2 (upd_congr h n i) (h1.2 i hi)
  | .lims n b e, σ, σ', hv, h => fun h1 => by
      refine ⟨ok_congr b hv.2.1 h h1.1, ?_⟩
      rw [← ev_congr b hv.2.1 h]; exact fun i hi => ok_congr e hv.2.2 (upd_congr h n i) (h1.2 i hi)
  | .call f a, σ, σ', hv, h => fun h1 => ⟨ok_congr a hv h h1.1, by rw [← ev_congr a hv h]; exact h1.2⟩

theorem vb_mono {k k' : ℕ} (hk : k ≤ k') : ∀ e : Ex, vb e k → vb e k'
  | .var n, h => lt_of_lt_of_le h hk
  | .num _, _ => trivial
  | .op _ a b, h => ⟨vb_mono hk a h.1, vb_mono hk b h.2⟩
  | .ite a b c d, h => ⟨vb_mono hk a h.1, vb_mono hk b h.2.1, vb_mono hk c h.2.2.1, vb_mono hk d h.2.2.2⟩
  | .find n b e, h => ⟨lt_of_lt_of_le h.1 hk, vb_mono hk b h.2.1, vb_mono hk e h.2.2⟩
  | .lims n b e, h => ⟨lt_of_lt_of_le h.1 hk, vb_mono hk b h.2.1, vb_mono hk e h.2.2⟩
  | .call _ a, h => vb_mono hk a h

def skip : Cmd := .op .copy 0 0 0
def cp (x y : ℕ) : Cmd := .op .copy x y y

def cmp : Ex → ℕ → Cmd
  | .var n, k => cp k n
  | .num m, k => .const k m
  | .op o a b, k => .seq (cmp a k) (.seq (cmp b (k+1)) (.op o k k (k+1)))
  | .ite a b c d, k => .seq (cmp a k) (.seq (cmp b (k+1)) (.ifLt k (k+1) (cmp c k) (cmp d k)))
  | .find n b e, k => .seq (cmp b k) (.seq (cp (k+1) n) (.seq (cp (k+2) k) (.seq
      (.forLoop n k (.seq (cmp e (k+3)) (.seq (.const (k+4) 0) (.ifLt (k+4) (k+3) (.ifLt (k+2) k skip (cp (k+2) n)) skip))))
      (.seq (cp n (k+1)) (cp k (k+2))))))
  | .lims n b e, k => .seq (cmp b k) (.seq (cp (k+1) n) (.seq (.const (k+2) 0) (.seq
      (.forLoop n k (.seq (cmp e (k+3)) (cp (k+2) (k+3))))
      (.seq (cp n (k+1)) (cp k (k+2))))))
  | .call f a, k => .seq (cmp a k) (.call k f k)

section
variable {lam : Od} {P : List Cmd}
theorem ex_cp (x y : ℕ) (σ : State) : Exec lam P (cp x y) σ (update σ x (σ y)) := Exec.op .copy x y y σ
theorem ex_skip (σ : State) : Exec lam P skip σ σ := by
  have := Exec.op (lam := lam) (P := P) .copy 0 0 0 σ
  simpa [Op.val, skip] using this

theorem cmp_ok {O : ℕ → Od → Od} {H : ℕ → Od → Prop} (hH : ∀ f a, H f a → Computes lam P f [a] (O f a)) :
    ∀ (e : Ex) (k : ℕ) (σ : State), vb e k → Ok O H e σ →
      ∃ τ, Exec lam P (cmp e k) σ τ ∧ τ k = ev O e σ ∧ ∀ j < k, τ j = σ j
  | .var n, k, σ, hv, _ => ⟨_, ex_cp _ _ _, by simp [ev], fun j hj => by simp [hj.ne]⟩
  | .num m, k, σ, hv, _ => ⟨_, Exec.const _ _ _, by simp [ev], fun j hj => by simp [hj.ne]⟩
  | .op o a b, k, σ, hv, hok => by
      obtain ⟨τ1, h1, h2, h3⟩ := cmp_ok hH a k σ hv.1 hok.1
      obtain ⟨τ2, h4, h5, h6⟩ := cmp_ok hH b (k+1) τ1 (vb_mono (by omega) _ hv.2) (ok_congr b hv.2 (fun j hj => (h3 j hj).symm) hok.2)
      refine ⟨_, .seq h1 (.seq h4 (.op _ _ _ _ _)), ?_, ?_⟩
      · simp only [update_self, ev]
        rw [h5, h6 k (by omega), h2, ev_congr b hv.2 h3]
      · intro j hj
        rw [update_of_ne (by omega), h6 j (by omega), h3 j hj]
  | .ite a b c d, k, σ, hv, hok => by
      obtain ⟨τ1, h1, h2, h3⟩ := cmp_ok hH a k σ hv.1 hok.1
      obtain ⟨τ2, h4, h5, h6⟩ := cmp_ok hH b (k+1) τ1 (vb_mono (by omega) _ hv.2.1) (ok_congr b hv.2.1 (fun j hj => (h3 j hj).symm) hok.2.1)
      have h7 : ∀ j < k, τ2 j = σ j := fun j hj => by rw [h6 j (by omega), h3 j hj]
      have h8 : τ2 k = ev O a σ := by rw [h6 k (by omega), h2]
      have h9 : τ2 (k+1) = ev O b σ := by rw [h5, ev_congr b hv.2.1 h3]
      by_cases hc : ev O a σ < ev O b σ
      · obtain ⟨τ3, g1, g2, g3⟩ := cmp_ok hH c k τ2 hv.2.2.1 (ok_congr c hv.2.2.1 (fun j hj => (h7 j hj).symm) (hok.2.2.1 hc))
        refine ⟨_, .seq h1 (.seq h4 (.ifTrue (by rw [h8, h9]; exact hc) g1)), ?_, fun j hj => by rw [g3 j hj, h7 j hj]⟩
        simp only [ev, if_pos hc]; rw [g2, ev_congr c hv.2.2.1 h7]
      · obtain ⟨τ3, g1, g2, g3⟩ := cmp_ok hH d k τ2 hv.2.2.2 (ok_congr d hv.2.2.2 (fun j hj => (h7 j hj).symm) (hok.2.2.2 hc))
        refine ⟨_, .seq h1 (.seq h4 (.ifFalse (by rw [h8, h9]; exact hc) g1)), ?_, fun j hj => by rw [g3 j hj, h7 j hj]⟩
        simp only [ev, if_neg hc]; rw [g2, ev_congr d hv.2.2.2 h7]
  | .call f a, k, σ, hv, hok => by
      obtain ⟨τ1, h1, h2, h3⟩ := cmp_ok hH a k σ hv hok.1
      obtain ⟨body, τ, g1, g2, g3⟩ := hH f _ hok.2
      refine ⟨_, .seq h1 (.call g1 (by rw [h2]; exact g2)), ?_, fun j hj => ?_⟩
      · simp [ev, g3]
      · rw [update_of_ne (by omega), h3 j hj]
  | .find n b e, k, σ, hv, hok => by
      obtain ⟨hn, hvb, hve⟩ := hv
      obtain ⟨τ1, h1, h2, h3⟩ := cmp_ok hH b k σ hvb hok.1
      set B := ev O b σ with hB
      set u : Od → Od := fun i => ev O e (update σ n i) with hu
      let σ0 : State := update (update τ1 (k+1) (τ1 n)) (k+2) (update τ1 (k+1) (τ1 n) k)
      let Inv : Od → State → Prop := fun β t => (∀ j < k, j ≠ n → t j = σ j) ∧ t k = B ∧ t (k+1) = σ n ∧
        ((t (k+2) = B ∧ ∀ i < β, u i = 0) ∨ (∃ i < β, u i ≠ 0 ∧ (∀ j < i, u j = 0) ∧ t (k+2) = i))
      have hI0 : Inv 0 σ0 := by
        refine ⟨fun j hj hjn => ?_, ?_, ?_, Or.inl ⟨?_, by simp⟩⟩
        · simp only [σ0]; rw [update_of_ne (by omega), update_of_ne (by omega), h3 j hj]
        · simp only [σ0]; rw [update_of_ne (by omega), update_of_ne (by omega), h2]
        · simp only [σ0]; rw [update_of_ne (by omega), update_self, h3 n hn]
        · simp only [σ0]; rw [update_self, update_of_ne (by omega), h2]
      obtain ⟨s, s1, s2, s3, s4⟩ := loop_ex (lam := lam) (P := P) (i := n)
        (c := .seq (cmp e (k+3)) (.seq (.const (k+4) 0) (.ifLt (k+4) (k+3) (.ifLt (k+2) k skip (cp (k+2) n)) skip)))
        Inv B σ0 hI0 (by
          rintro β hβ t ⟨i1, i2, i3, i4⟩
          have hag : ∀ j < k, update t n β j = update σ n β j := by
            intro j hj; by_cases hjn : j = n
            · subst hjn; simp
            · rw [update_of_ne hjn, update_of_ne hjn, i1 j hj hjn]
          obtain ⟨τ2, g1, g2, g3⟩ := cmp_ok hH e (k+3) (update t n β) (vb_mono (by omega) _ hve)
            (ok_congr e hve (fun j hj => (hag j hj).symm) (hok.2 β hβ))
          rw [ev_congr e hve hag] at g2
          have e2 : τ2 (k+2) = t (k+2) := by rw [g3 _ (by omega), update_of_ne (by omega)]
          have e0 : τ2 k = B := by rw [g3 _ (by omega), update_of_ne (by omega), i2]
          have e1 : τ2 (k+1) = σ n := by rw [g3 _ (by omega), update_of_ne (by omega), i3]
          have en : τ2 n = β := by rw [g3 _ (by omega), update_self]
          have ej : ∀ j < k, j ≠ n → τ2 j = σ j := fun j hj hjn => by
            rw [g3 _ (by omega), update_of_ne hjn, i1 j hj hjn]
          by_cases hz : u β = 0
          · refine ⟨update τ2 (k+4) ((0:ℕ):Od), .seq g1 (.seq (.const _ _ _) (.ifFalse ?_ (ex_skip _))), ?_, ?_, ?_, ?_⟩
            · rw [update_self, update_of_ne (by omega), g2]; simpa [u] using hz
            · intro j hj hjn; rw [update_of_ne (by omega), ej j hj hjn]
            · rw [update_of_ne (by omega), e0]
            · rw [update_of_ne (by omega), e1]
            · rw [update_of_ne (by omega), e2]
              rcases i4 with ⟨a1, a2⟩ | ⟨i, a1, a2, a3, a4⟩
              · left; refine ⟨a1, fun i hi => ?_⟩
                rcases (Order.lt_add_one_iff.1 hi).lt_or_eq with h | h
                · exact a2 i h
                · rw [h]; exact hz
              · right; exact ⟨i, a1.trans (by simp), a2, a3, a4⟩
          · have hpos : update τ2 (k+4) ((0:ℕ):Od) (k+4) < update τ2 (k+4) ((0:ℕ):Od) (k+3) := by
              rw [update_self, update_of_ne (by omega), g2]
              simpa [u, pos_iff_ne_zero] using hz
            rcases i4 with ⟨a1, a2⟩ | ⟨i, a1, a2, a3, a4⟩
            · refine ⟨_, .seq g1 (.seq (.const _ _ _) (.ifTrue hpos (.ifFalse ?_ (ex_cp _ _ _)))), ?_, ?_, ?_, ?_⟩
              · rw [update_of_ne (by omega), update_of_ne (by omega), e0, e2, a1]; exact lt_irrefl _
              · intro j hj hjn; rw [update_of_ne (by omega), update_of_ne (by omega), ej j hj hjn]
              · rw [update_of_ne (by omega), update_of_ne (by omega), e0]
              · rw [update_of_ne (by omega), update_of_ne (by omega), e1]
              · right; refine ⟨β, by simp, hz, a2, ?_⟩
                rw [update_self, update_of_ne (by omega), en]
            · refine ⟨_, .seq g1 (.seq (.const _ _ _) (.ifTrue hpos (.ifTrue ?_ (ex_skip _)))), ?_, ?_, ?_, ?_⟩
              · rw [update_of_ne (by omega), update_of_ne (by omega), e0, e2, a4]; exact a1.trans hβ
              · intro j hj hjn; rw [update_of_ne (by omega), ej j hj hjn]
              · rw [update_of_ne (by omega), e0]
              · rw [update_of_ne (by omega), e1]
              · rw [update_of_ne (by omega), e2]
                right; exact ⟨i, a1.trans (by simp), a2, a3, a4⟩) (by
          intro β hβ hlim s hs
          have h0 : β ≠ 0 := hlim.1
          have hp : 0 < β := pos_iff_ne_zero.2 h0
          refine ⟨fun j hj hjn => ?_, ?_, ?_, ?_⟩
          · exact olim_ev hp fun γ _ h => (hs γ h).1 j hj hjn
          · exact olim_ev hp fun γ _ h => (hs γ h).2.1
          · exact olim_ev hp fun γ _ h => (hs γ h).2.2.1
          · by_cases hall : ∀ i < β, u i = 0
            · left; refine ⟨olim_ev hp fun γ _ h => ?_, hall⟩
              rcases (hs γ h).2.2.2 with a | ⟨i, a1, a2, _⟩
              · exact a.1
              · exact absurd (hall i (a1.trans h)) a2
            · right
              push Not at hall
              obtain ⟨i, hi, hi2⟩ := hall
              refine ⟨fnd β u, fnd_lt.2 ⟨i, hi, hi2⟩, fnd_spec (fnd_lt.2 ⟨i, hi, hi2⟩), fun j hj => fnd_min hj, ?_⟩
              refine olim_ev (hlim.2 i hi) fun γ h1 h2 => ?_
              have h3 : i < γ := lt_of_lt_of_le (by simp) h1
              rcases (hs γ h2).2.2.2 with a | ⟨i', a1, a2, a3, a4⟩
              · exact absurd (a.2 i h3) hi2
              · rw [a4]; exact (fnd_eq_of (a1.trans h2) a2 a3).symm)
      obtain ⟨i1, i2, i3, i4⟩ := s4 B le_rfl
      have hk : σ0 k = B := hI0.2.1
      have hfor := Exec.forLoop (lam := lam) (P := P) (i := n) (y := k) s s1 (by rw [hk]; exact s2) (by rw [hk]; exact s3)
      rw [hk] at hfor
      refine ⟨_, .seq h1 (.seq (ex_cp _ _ _) (.seq (ex_cp _ _ _) (.seq hfor (.seq (ex_cp _ _ _) (ex_cp _ _ _))))), ?_, ?_⟩
      · rw [update_self, update_of_ne (by omega)]
        simp only [ev]
        rcases i4 with ⟨a1, a2⟩ | ⟨i, a1, a2, a3, a4⟩
        · rw [a1]; exact (fnd_eq_bd a2).symm
        · rw [a4]; exact (fnd_eq_of a1 a2 a3).symm
      · intro j hj
        rw [update_of_ne (by omega)]
        by_cases hjn : j = n
        · subst hjn; rw [update_self, i3]
        · rw [update_of_ne hjn, i1 j hj hjn]
  | .lims n b e, k, σ, hv, hok => by
      obtain ⟨hn, hvb, hve⟩ := hv
      obtain ⟨τ1, h1, h2, h3⟩ := cmp_ok hH b k σ hvb hok.1
      set B := ev O b σ with hB
      set u : Od → Od := fun i => ev O e (update σ n i) with hu
      let σ0 : State := update (update τ1 (k+1) (τ1 n)) (k+2) ((0:ℕ):Od)
      let Inv : Od → State → Prop := fun β t => (∀ j < k, j ≠ n → t j = σ j) ∧ t k = B ∧ t (k+1) = σ n ∧
        t (k+2) = olimsup u β
      have hI0 : Inv 0 σ0 := by
        refine ⟨fun j hj hjn => ?_, ?_, ?_, ?_⟩
        · simp only [σ0]; rw [update_of_ne (by omega), update_of_ne (by omega), h3 j hj]
        · simp only [σ0]; rw [update_of_ne (by omega), update_of_ne (by omega), h2]
        · simp only [σ0]; rw [update_of_ne (by omega), update_self, h3 n hn]
        · simp only [σ0]; rw [update_self]; simp
      obtain ⟨s, s1, s2, s3, s4⟩ := loop_ex (lam := lam) (P := P) (i := n)
        (c := .seq (cmp e (k+3)) (cp (k+2) (k+3)))
        Inv B σ0 hI0 (by
          rintro β hβ t ⟨i1, i2, i3, i4⟩
          have hag : ∀ j < k, update t n β j = update σ n β j := by
            intro j hj; by_cases hjn : j = n
            · subst hjn; simp
            · rw [update_of_ne hjn, update_of_ne hjn, i1 j hj hjn]
          obtain ⟨τ2, g1, g2, g3⟩ := cmp_ok hH e (k+3) (update t n β) (vb_mono (by omega) _ hve)
            (ok_congr e hve (fun j hj => (hag j hj).symm) (hok.2 β hβ))
          rw [ev_congr e hve hag] at g2
          refine ⟨_, .seq g1 (ex_cp _ _ _), ?_, ?_, ?_, ?_⟩
          · intro j hj hjn; rw [update_of_ne (by omega), g3 _ (by omega), update_of_ne hjn, i1 j hj hjn]
          · rw [update_of_ne (by omega), g3 _ (by omega), update_of_ne (by omega), i2]
          · rw [update_of_ne (by omega), g3 _ (by omega), update_of_ne (by omega), i3]
          · rw [update_self, g2, olim_succ]) (by
          intro β hβ hlim s hs
          have h0 : β ≠ 0 := hlim.1
          have hp : 0 < β := pos_iff_ne_zero.2 h0
          refine ⟨fun j hj hjn => ?_, ?_, ?_, ?_⟩
          · exact olim_ev hp fun γ _ h => (hs γ h).1 j hj hjn
          · exact olim_ev hp fun γ _ h => (hs γ h).2.1
          · exact olim_ev hp fun γ _ h => (hs γ h).2.2.1
          · rw [← olim_olim hlim]
            exact olim_congr fun γ h => (hs γ h).2.2.2)
      obtain ⟨i1, i2, i3, i4⟩ := s4 B le_rfl
      have hk : σ0 k = B := hI0.2.1
      have hfor := Exec.forLoop (lam := lam) (P := P) (i := n) (y := k) s s1 (by rw [hk]; exact s2) (by rw [hk]; exact s3)
      rw [hk] at hfor
      refine ⟨_, .seq h1 (.seq (ex_cp _ _ _) (.seq (.const _ _ _) (.seq hfor (.seq (ex_cp _ _ _) (ex_cp _ _ _))))), ?_, ?_⟩
      · rw [update_self, update_of_ne (by omega), i4]
        simp only [ev]; rfl
      · intro j hj
        rw [update_of_ne (by omega)]
        by_cases hjn : j = n
        · subst hjn; rw [update_self, i3]
        · rw [update_of_ne hjn, i1 j hj hjn]
end
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P
namespace E
abbrev v (n : ℕ) : Ex := .var n
abbrev n (k : ℕ) : Ex := .num k
def L (e : Ex) : Ex := .op .fst e e
def R (e : Ex) : Ex := .op .snd e e
def P (a b : Ex) : Ex := .op .pair a b
def S (a : Ex) : Ex := .op .succ a a
def D (a : Ex) : Ex := .op .pred a a
def ifz (a b c : Ex) : Ex := .ite a (.num 1) b c
def nlt (a b : Ex) : Ex := .ite a b (.num 0) (.num 1)
end E
open E

def opx (o a b : Ex) : Ex :=
  ifz o a (.ite o (n 2) (S a) (.ite o (n 3) (D a) (.ite o (n 4) (.op .add a b) (.ite o (n 5) (.op .mul a b)
    (.ite o (n 6) (P a b) (.ite o (n 7) (L a) (R a)))))))

def nthB : Ex := let k := L (v 0); let s := R (v 0)
  ifz k (L s) (.ite (D k) k (.call 0 (P (D k) (R s))) (n 0))
def updB : Ex := let k := L (v 0); let w := L (R (v 0)); let s := R (R (v 0))
  ifz k (P w (R s)) (.ite (D k) k (P (L s) (.call 1 (P (D k) (P w (R s))))) (n 0))
def runB : Ex := let σ := L (v 0); let c := L (R (v 0)); let s := L (R (R (v 0))); let x := R (R (R (v 0)))
  let t := L c; let p := R c
  let nt := fun a b => Ex.call 0 (P a b)
  let up := fun a b d => Ex.call 1 (P a (P b d))
  ifz t (n 0) (.ite t (n 2) (S (up (L p) (R p) s))
   (.ite t (n 3) (S (up (L (R p)) (opx (L p) (nt (L (R (R p))) s) (nt (R (R (R p))) s)) s))
   (.ite t (n 4) (ifz (.call 2 (P σ (P (L p) (P s x)))) (n 0) (.call 2 (P σ (P (R p) (P (D (.call 2 (P σ (P (L p) (P s x))))) x)))))
   (.ite t (n 5) (.ite (nt (L p) s) (nt (L (R p)) s) (.call 2 (P σ (P (L (R (R p))) (P s x)))) (.call 2 (P σ (P (R (R (R p))) (P s x)))))
   (.ite t (n 6) (.call 3 (P σ (P (nt (L (R p)) s) (P (R (R p)) (P (L p) (P s x))))))
   (.ite t (n 7)
      (let lp := fun b => Ex.call 3 (P σ (P (S b) (P (R (R p)) (P (L p) (P s x)))))
       let θ := Ex.find 1 (L x) (ifz (lp (v 1)) (n 1) (nt (L (R p)) (D (lp (v 1)))))
       .ite θ (L x) (lp θ) (n 0))
      (let bd := nt (L (R p)) (L (R x))
       let ru := fun b => Ex.call 2 (P b (P (D bd) (P (P (nt (R (R p)) s) (n 0)) x)))
       let τ := Ex.find 1 σ (ru (v 1))
       ifz bd (n 0) (.ite τ σ (S (up (L p) (nt (n 0) (D (ru τ))) s)) (n 0)))))))))
/-- args: σ, β, c, i, s, x -/
def lpB : Ex := let σ := L (v 0); let β := L (R (v 0)); let rs := R (R (v 0)); let c := L rs; let i := L (R rs)
  let s := L (R (R rs)); let x := R (R (R rs))
  let lp := fun b => Ex.call 3 (P σ (P b rs))
  ifz β (S s) (.ite (D β) β
    (ifz (lp (D β)) (n 0) (.call 2 (P σ (P c (P (.call 1 (P i (P (D β) (D (lp (D β)))))) x)))))
    (.ite (.find 1 β (ifz (lp (v 1)) (n 1) (n 0))) β (n 0) (S (.call 4 (P σ (P (R (R x)) (P β rs)))))))
/-- args: σ, k, β, c, i, s, x -/
def lsB : Ex := let σ := L (v 0); let k := L (R (v 0)); let β := L (R (R (v 0))); let rs := R (R (R (v 0)))
  ifz k (L (R (R rs))) (.ite (D k) k
    (.call 1 (P (D k) (P (.lims 1 β (.call 0 (P (D k) (D (.call 3 (P σ (P (v 1) rs)))))))
      (.call 4 (P σ (P (D k) (P β rs))))))) (n 0))
/-- args: ξ, ρ, σ, α -/
def gB : Ex := let ξ := L (v 0); let ρ := L (R (v 0)); let σ := L (R (R (v 0))); let α := R (R (R (v 0)))
  let t := Ex.find 1 σ (.call 7 (P (v 1) ρ))
  let ρ' := L (R (R (R (R t))))
  let U := Ex.call 5 (P (L ξ) (P ρ' (P σ α)))
  let o := Ex.call 6 (P t (P ρ (D U)))
  .ite α ρ (.ite t σ (.ite ρ' ρ (ifz U (n 0) (.ite (D U) ρ' (.ite o ρ
    (ifz (L (R ξ)) (S o) (.call 5 (P (R (R ξ)) (P o (P σ α))))) (n 0)) (n 0))) (n 0)) (n 0)) (S ξ)
/-- args: t, ρ, π -/
def valB : Ex := let t := L (v 0); let ρ := L (R (v 0)); let π := R (R (v 0))
  let c := L (R t); let E := L (R (R t)); let N := L (R (R (R t))); let p := R (R (R (R (R t))))
  let ru := Ex.call 2 (P (L t) (P c (P (P π p) (P ρ (P E N)))))
  ifz ru ρ (.call 0 (P (n 0) (D ru)))
/-- args: t, ρ -/
def wB : Ex := let t := L (v 0); let ρ := R (v 0); let ρ' := L (R (R (R (R t))))
  .ite ρ' ρ (.ite (.find 1 ρ' (nlt (.call 6 (P t (P ρ (v 1)))) ρ)) ρ' (n 0)
    (.ite (.find 1 ρ (.ite (.find 2 ρ' (nlt (.call 6 (P t (P ρ (v 2)))) (v 1))) ρ' (n 0) (n 1))) ρ (n 0) (n 1))) (n 0)
/-- args: ξ, σ, α, c, s, x -/
def chB : Ex := let ξ := L (v 0); let σ := L (R (v 0)); let α := L (R (R (v 0))); let c := L (R (R (R (v 0))))
  let s := L (R (R (R (R (v 0))))); let x := R (R (R (R (R (v 0)))))
  let t := L c; let p := R c
  let nt := fun a b => Ex.call 0 (P a b)
  .ite t (n 3) (n 0)
   (.ite t (n 4) (ifz ξ (S (P (L p) s)) (ifz (.call 2 (P σ (P (L p) (P s x)))) (n 0) (S (P (R p) (D (.call 2 (P σ (P (L p) (P s x)))))))))
   (.ite t (n 5) (.ite (nt (L p) s) (nt (L (R p)) s) (S (P (L (R (R p))) s)) (S (P (R (R (R p))) s)))
   (.ite t (n 6)
      (let b := nt (L (R p)) s
       let g := Ex.call 5 (P ξ (P b (P σ α)))
       let lp := Ex.call 3 (P σ (P (D g) (P (R (R p)) (P (L p) (P s x)))))
       ifz g (n 0) (.ite (D g) b (ifz lp (n 0) (S (P (R (R p)) (.call 1 (P (L p) (P (D g) (D lp))))))) (n 0)))
   (.ite t (n 7) (S (P c s))
      (let bd := nt (L (R p)) (L (R x))
       ifz bd (S (P c s)) (S (P (D bd) (P (nt (R (R p)) s) (n 0)))))))))
/-- args: q, σ, α, c, s, x -/
def ndB : Ex := let q := L (v 0); let σ := L (R (v 0)); let α := L (R (R (v 0))); let x := R (R (R (R (R (v 0)))))
  let m := Ex.call 9 (P (L (D q)) (R (v 0)))
  ifz q (S (P (L (R (R (R (v 0))))) (L (R (R (R (R (v 0)))))))) (.ite (L (D q)) q (ifz m (n 0)
    (.call 8 (P (R (D q)) (P σ (P α (P (L (D m)) (P (R (D m)) x))))))) (n 0))
/-- args: q, κ', γ, c, s, x -/
def kB : Ex := let m := Ex.call 9 (v 0)
  ifz m (n 0) (ifz (.call 2 (P (L (R (v 0))) (P (L (D m)) (P (R (D m)) (R (R (R (R (R (v 0)))))))))) (n 1) (n 0))
/-- args: t, c, s, x;  t = σ, α, κ', γ, s' -/
def certB : Ex := let t := L (v 0); let c := L (R (v 0)); let s := L (R (R (v 0))); let x := R (R (R (v 0)))
  let σ := L t; let α := L (R t); let κ' := L (R (R t)); let γ := L (R (R (R t))); let s' := R (R (R (R t)))
  let K := fun q => Ex.call 10 (P q (P κ' (P γ (P c (P s' x)))))
  ifz γ (n 0) (ifz (K (n 0)) (n 0) (.ite (.find 1 γ (ifz (K (v 1)) (n 0) (ifz (.call 9 (P (v 1) (P σ (P α (P c (P s x)))))) (n 1)
    (.ite (.find 2 γ (.ite (S (P (v 1) (v 2))) γ (K (S (P (v 1) (v 2)))) (n 0))) γ (n 0) (n 1))))) γ (n 0) (n 1)))
def mainArg : Ex := let x0 := L (R (v 0)); let x1 := R (R (v 0))
  P (L (v 0)) (P (L x0) (P (P x1 (P x0 (P x1 (n 0)))) (P (n 0) (R x0))))
/-- args: c, N : is `c` a valid code of a command that writes only variables below `N`? -/
def vcB : Ex := let c := L (v 0); let N := R (v 0); let t := L c; let p := R c
  let vc := fun a => Ex.call 21 (P a N)
  ifz t (n 0) (.ite t (n 2) (.ite (L p) N (n 1) (n 0)) (.ite t (n 3) (.ite (L p) (n 8) (.ite (L (R p)) N (n 1) (n 0)) (n 0))
    (.ite t (n 4) (ifz (vc (L p)) (n 0) (vc (R p))) (.ite t (n 5) (ifz (vc (L (R (R p)))) (n 0) (vc (R (R (R p)))))
    (.ite t (n 7) (.ite (L p) N (vc (R (R p))) (n 0)) (.ite t (n 8) (.ite (L p) N (n 1) (n 0)) (n 0)))))))
def vlB : Ex := let e := L (v 0); let N := R (v 0)
  ifz e (n 1) (ifz (L e) (n 0) (ifz (.call 21 (P (D (L e)) N)) (n 0) (.call 22 (P (R e) N))))
def vdB : Ex := let x0 := v 0
  .ite (.find 1 (S x0) (ifz (v 1) (n 0) (.ite (D (v 1)) (v 1) (n 0) (n 1)))) (S x0) (n 0)
    (ifz (.call 21 (P (L x0) (R (R x0)))) (n 0) (.call 22 (P (L (R x0)) (R (R x0)))))
def testB : Ex := ifz (.call 23 (L (R (v 0)))) (n 1) (ifz (.call 2 mainArg) (.call 11 mainArg) (n 1))
def outB : Ex := ifz (.call 23 (L (R (v 0)))) (n 0) (ifz (.call 2 mainArg) (n 0) (S (.call 0 (P (n 0) (D (.call 2 mainArg))))))
/-- args: i, q, α, c, s, x, κ', γ, s' -/
def tkB : Ex := let i := L (v 0); let q := L (R (v 0)); let α := L (R (R (v 0))); let w := R (R (R (v 0)))
  let c := L w; let s := L (R w); let x := L (R (R w)); let κ' := L (R (R (R w))); let γ := L (R (R (R (R w)))); let s' := R (R (R (R (R w))))
  ifz (.call 10 (P q (P κ' (P γ (P c (P s' x)))))) (n 1) (.call 9 (P q (P i (P α (P c (P s x))))))

def B : ℕ → Ex
  | 0 => nthB | 1 => updB | 2 => runB | 3 => lpB | 4 => lsB | 5 => gB | 6 => valB | 7 => wB | 8 => chB | 9 => ndB
  | 10 => kB | 11 => certB | 12 => testB | 13 => outB | 14 => L (v 0) | 15 => tkB
  | 16 => .call 3 (P (L (R (R (v 0)))) (P (L (R (v 0))) (R (R (R (v 0))))))
  | 17 => n 1
  | 18 => .op .add (R (R (v 0))) (L (R (v 0)))
  | 19 => .op .mul (R (R (v 0))) (L (R (v 0)))
  | 20 => .call 2 (P (L (v 0)) (P (L (R (R (v 0)))) (P (P (L (R (v 0))) (L (R (R (R (v 0)))))) (R (R (R (R (v 0))))))))
  | 21 => vcB | 22 => vlB | 23 => vdB
  | _ => n 0

def nP : ℕ := 24
def base : List Cmd := (List.range nP).map fun f => .seq (cmp (B f) 20) (cp 0 20)

theorem base_get {f : ℕ} (h : f < nP) : base[f]? = some (.seq (cmp (B f) 20) (cp 0 20)) := by
  simp [base, h]

theorem vbB (f : ℕ) : vb (B f) 20 := by
  unfold B
  split <;> simp [vb, nthB, updB, runB, lpB, lsB, gB, valB, wB, chB, ndB, kB, certB, testB, outB, tkB, mainArg, vcB, vlB, vdB, opx, L, R, P, S, D, ifz, nlt, v]

open Classical in
noncomputable def O (f : ℕ) (a : Od) : Od :=
  if h : ∃ w, Computes 0 base f [a] w then Classical.choose h else 0

theorem O_eq {f : ℕ} {a w : Od} (h : Computes 0 base f [a] w) : O f a = w := by
  have h' : ∃ w, Computes 0 base f [a] w := ⟨w, h⟩
  unfold O; rw [dif_pos h']; exact comp_det (Classical.choose_spec h') h

structure T (f : ℕ) (a : Od) : Prop where
  h : ∀ H : ℕ → Od → Prop, (∀ f a, f < nP → Ok O H (B f) (initState [a]) → H f a) → H f a

theorem ok_mono {O : ℕ → Od → Od} {H H' : ℕ → Od → Prop} (hh : ∀ f a, H f a → H' f a) : ∀ (e : Ex) (σ : State), Ok O H e σ → Ok O H' e σ
  | .var _, _ => fun _ => trivial
  | .num _, _ => fun _ => trivial
  | .op _ a b, σ => fun h => ⟨ok_mono hh a σ h.1, ok_mono hh b σ h.2⟩
  | .ite a b c d, σ => fun h => ⟨ok_mono hh a σ h.1, ok_mono hh b σ h.2.1, fun h' => ok_mono hh c σ (h.2.2.1 h'), fun h' => ok_mono hh d σ (h.2.2.2 h')⟩
  | .find _ b e, σ => fun h => ⟨ok_mono hh b σ h.1, fun i hi => ok_mono hh e _ (h.2 i hi)⟩
  | .lims _ b e, σ => fun h => ⟨ok_mono hh b σ h.1, fun i hi => ok_mono hh e _ (h.2 i hi)⟩
  | .call _ a, σ => fun h => ⟨ok_mono hh a σ h.1, hh _ _ h.2⟩

theorem T_intro {f : ℕ} {a : Od} (hf : f < nP) (h : Ok O T (B f) (initState [a])) : T f a :=
  ⟨fun H hH => hH f a hf (ok_mono (fun _ _ h => h.h H hH) _ _ h)⟩

theorem T_key {f : ℕ} {a : Od} (h : T f a) : O f a = ev O (B f) (initState [a]) ∧
    ∀ lam P', (∀ f < nP, P'[f]? = base[f]?) → Computes lam P' f [a] (O f a) := by
  refine h.h (fun f a => O f a = ev O (B f) (initState [a]) ∧
    ∀ lam P', (∀ f < nP, P'[f]? = base[f]?) → Computes lam P' f [a] (O f a)) ?_
  intro f a hf hok
  have key : ∀ lam P', (∀ f < nP, P'[f]? = base[f]?) → Computes lam P' f [a] (ev O (B f) (initState [a])) := by
    intro lam P' hP'
    obtain ⟨τ, h1, h2, h3⟩ := cmp_ok (lam := lam) (P := P') (fun f a h => h.2 lam P' hP') (B f) 20 _ (vbB f) hok
    exact ⟨_, _, (hP' f hf).trans (base_get hf), .seq h1 (ex_cp _ _ _), by rw [update_self, h2]⟩
  have h1 := O_eq (key 0 base fun _ _ => rfl)
  exact ⟨h1, fun lam P' h => by rw [h1]; exact key lam P' h⟩

@[simp] theorem init0 (a : Od) : initState [a] 0 = a := rfl
@[simp] theorem ev_var (σ : State) (k) : ev O (.var k) σ = σ k := rfl
@[simp] theorem ev_num (σ : State) (k) : ev O (.num k) σ = k := rfl
@[simp] theorem ev_L (σ : State) (e) : ev O (L e) σ = l (ev O e σ) := rfl
@[simp] theorem ev_R (σ : State) (e) : ev O (R e) σ = r (ev O e σ) := rfl
@[simp] theorem ev_P (σ : State) (e e') : ev O (P e e') σ = pr (ev O e σ) (ev O e' σ) := rfl
@[simp] theorem ev_S (σ : State) (e) : ev O (S e) σ = ev O e σ + 1 := rfl
@[simp] theorem ev_D (σ : State) (e) : ev O (D e) σ = opred (ev O e σ) := rfl
@[simp] theorem ev_add (σ : State) (e e') : ev O (.op .add e e') σ = ev O e σ + ev O e' σ := rfl
@[simp] theorem ev_mul (σ : State) (e e') : ev O (.op .mul e e') σ = ev O e σ * ev O e' σ := rfl
@[simp] theorem ev_ite (σ : State) (a b c d) : ev O (.ite a b c d) σ = if ev O a σ < ev O b σ then ev O c σ else ev O d σ := rfl
@[simp] theorem ev_ifz (σ : State) (a b c) : ev O (ifz a b c) σ = if ev O a σ = 0 then ev O b σ else ev O c σ := by
  simp [ifz, ev]
@[simp] theorem ev_nlt (σ : State) (a b) : ev O (nlt a b) σ = if ev O a σ < ev O b σ then 0 else 1 := by
  simp [nlt, ev]
@[simp] theorem ev_find (σ : State) (k b e) : ev O (.find k b e) σ = fnd (ev O b σ) fun i => ev O e (update σ k i) := rfl
@[simp] theorem ev_lims (σ : State) (k b e) : ev O (.lims k b e) σ = olimsup (fun i => ev O e (update σ k i)) (ev O b σ) := rfl
@[simp] theorem ev_call (σ : State) (f a) : ev O (.call f a) σ = O f (ev O a σ) := rfl
section
variable {H : ℕ → Od → Prop}
@[simp] theorem ok_var (σ : State) (k) : Ok O H (.var k) σ ↔ True := Iff.rfl
@[simp] theorem ok_num (σ : State) (k) : Ok O H (.num k) σ ↔ True := Iff.rfl
@[simp] theorem ok_L (σ : State) (e) : Ok O H (L e) σ ↔ Ok O H e σ := by simp [L, Ok]
@[simp] theorem ok_R (σ : State) (e) : Ok O H (R e) σ ↔ Ok O H e σ := by simp [R, Ok]
@[simp] theorem ok_S (σ : State) (e) : Ok O H (S e) σ ↔ Ok O H e σ := by simp [S, Ok]
@[simp] theorem ok_D (σ : State) (e) : Ok O H (D e) σ ↔ Ok O H e σ := by simp [D, Ok]
@[simp] theorem ok_P (σ : State) (e e') : Ok O H (P e e') σ ↔ Ok O H e σ ∧ Ok O H e' σ := Iff.rfl
@[simp] theorem ok_op (σ : State) (o e e') : Ok O H (.op o e e') σ ↔ Ok O H e σ ∧ Ok O H e' σ := Iff.rfl
@[simp] theorem ok_ite (σ : State) (a b c d) : Ok O H (.ite a b c d) σ ↔ Ok O H a σ ∧ Ok O H b σ ∧
  (ev O a σ < ev O b σ → Ok O H c σ) ∧ (¬ ev O a σ < ev O b σ → Ok O H d σ) := Iff.rfl
@[simp] theorem ok_ifz (σ : State) (a b c) : Ok O H (ifz a b c) σ ↔ Ok O H a σ ∧
  (ev O a σ = 0 → Ok O H b σ) ∧ (ev O a σ ≠ 0 → Ok O H c σ) := by simp [ifz, Ok, ev]
@[simp] theorem ok_nlt (σ : State) (a b) : Ok O H (nlt a b) σ ↔ Ok O H a σ ∧ Ok O H b σ := by simp [nlt, Ok]
@[simp] theorem ok_find (σ : State) (k b e) : Ok O H (.find k b e) σ ↔ Ok O H b σ ∧ ∀ i < ev O b σ, Ok O H e (update σ k i) := Iff.rfl
@[simp] theorem ok_lims (σ : State) (k b e) : Ok O H (.lims k b e) σ ↔ Ok O H b σ ∧ ∀ i < ev O b σ, Ok O H e (update σ k i) := Iff.rfl
@[simp] theorem ok_call (σ : State) (f a) : Ok O H (.call f a) σ ↔ Ok O H a σ ∧ H f (ev O a σ) := Iff.rfl
end

theorem u10 (σ : State) (i : Od) : update σ 1 i 0 = σ 0 := by simp
theorem u20 (σ : State) (i : Od) : update σ 2 i 0 = σ 0 := by simp
theorem lr_lt {c : Od} (h : l c ≠ 0) : r c < c ∧ l (r c) < c ∧ r (r c) < c ∧ l (r (r c)) < c ∧ r (r (r c)) < c ∧ l (r (r (r c))) < c ∧ r (r (r (r c))) < c := by
  have h1 := r_lt (pos_iff_ne_zero.2 h)
  have h2 := (r_le (r c)).trans_lt h1
  have h3 := (r_le (r (r c))).trans_lt h2
  exact ⟨h1, (l_le _).trans_lt h1, h2, (l_le _).trans_lt h2, h3, (l_le _).trans_lt h3, (r_le _).trans_lt h3⟩

theorem T0 : ∀ a, T 0 a := by
  have : ∀ k s : Od, T 0 (pr k s) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ih =>
    intro s
    refine T_intro (by decide) ?_
    simp [B, nthB]
    exact fun _ h => ih _ h _
  intro a; rw [← pr_lr a]; exact this _ _
theorem T1 : ∀ a, T 1 a := by
  have : ∀ k s : Od, T 1 (pr k s) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ih =>
    intro s
    refine T_intro (by decide) ?_
    simp [B, updB]
    exact fun _ h => ih _ h _
  intro a; rw [← pr_lr a]; exact this _ _

theorem T3_of {σ c : Od} (h : ∀ s x, T 2 (pr σ (pr c (pr s x)))) : ∀ β i s x, T 3 (pr σ (pr β (pr c (pr i (pr s x))))) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  intro i s x
  have T4 : ∀ k, T 4 (pr σ (pr k (pr β (pr c (pr i (pr s x)))))) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ihk =>
    refine T_intro (by decide) ?_
    simp [B, lsB, T0, T1]
    exact fun _ h => ⟨fun i' hi => ih _ hi _ _ _, ihk _ h⟩
  refine T_intro (by decide) ?_
  simp [B, lpB, T1]
  refine fun _ => ⟨fun h1 => ⟨ih _ h1 _ _ _, fun _ => ⟨ih _ h1 _ _ _, h _ _⟩⟩, fun h1 => ⟨fun _ hi => ih _ hi _ _ _, fun _ => T4 _⟩⟩

theorem T2' : ∀ σ c s x, T 2 (pr σ (pr c (pr s x))) := by
  intro σ
  induction σ using WellFoundedLT.induction with
  | _ σ ihσ =>
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro s x
  have ih3 := fun c' (h : c' < c) => T3_of (σ := σ) (c := c') (ih c' h)
  refine T_intro (by decide) ?_
  simp only [B, runB, opx, ok_ite, ok_ifz, ok_var, ok_num, ok_L, ok_R, ok_S, ok_D, ok_P, ok_op, ok_find, ok_call, ev_var, ev_L, ev_R, ev_P, init0,
    l_pr, r_pr, ev_num, and_true, true_and, implies_true, T0, T1, ev_find, ev_call, ev_ifz, ev_S, ev_D, update_self, ev_ite, ne_eq, u10]
  intro h0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lr_lt h0
  (repeat' (first | refine ⟨?_, ?_⟩ | intro _)) <;>
  first
  | exact trivial
  | exact T0 _
  | exact T1 _
  | exact ihσ _ (by assumption) _ _ _
  | exact ih _ (by assumption) _ _
  | exact ih3 _ (by assumption) _ _ _ _
  | skip
theorem T2 : ∀ a, T 2 a := by
  intro a; rw [← pr_lr a, ← pr_lr (r a), ← pr_lr (r (r a))]; exact T2' _ _ _ _
theorem T3 : ∀ a, T 3 a := by
  intro a; rw [← pr_lr a, ← pr_lr (r a), ← pr_lr (r (r a)), ← pr_lr (r (r (r a))), ← pr_lr (r (r (r (r a))))]
  exact T3_of (T2' _ _) _ _ _ _
theorem T4 : ∀ a, T 4 a := by
  have : ∀ k σ y, T 4 (pr σ (pr k y)) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ihk =>
    intro σ y
    refine T_intro (by decide) ?_
    simp [B, lsB, T0, T1, T3]
    exact fun _ h => ihk _ h _ _
  intro a; rw [← pr_lr a, ← pr_lr (r a)]; exact this _ _ _
theorem T6 : ∀ a, T 6 a := by
  intro a; refine T_intro (by decide) ?_
  simp [B, valB, T0, T2]
theorem T7 : ∀ a, T 7 a := by
  intro a; refine T_intro (by decide) ?_
  simp [B, wB, T6]
theorem T5 : ∀ a, T 5 a := by
  have : ∀ ρ ξ y, T 5 (pr ξ (pr ρ y)) := by
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | _ k ihk =>
    intro ξ y
    refine T_intro (by decide) ?_
    simp only [B, gB, ok_ite, ok_ifz, ok_var, ok_num, ok_L, ok_R, ok_S, ok_D, ok_P, ok_op, ok_find, ok_call, ev_var, ev_L, ev_R, ev_P, init0,
      l_pr, r_pr, ev_num, and_true, true_and, implies_true, T6, T7, ev_find, ev_call, ev_ifz, ev_S, ev_D, update_self, ev_ite, ne_eq, u10]
    (repeat' (first | refine ⟨?_, ?_⟩ | intro _)) <;>
    first
    | exact trivial
    | exact ihk _ (by assumption) _ _
    | skip
  intro a; rw [← pr_lr a, ← pr_lr (r a)]; exact this _ _ _
theorem T8 : ∀ a, T 8 a := by
  intro a; refine T_intro (by decide) ?_
  simp [B, chB, T0, T1, T2, T3, T5]
theorem T9 : ∀ a, T 9 a := by
  have : ∀ k y, T 9 (pr k y) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ihk =>
    intro y
    refine T_intro (by decide) ?_
    simp [B, ndB, T8]
    exact fun _ h => ⟨ihk _ h _, fun _ => ihk _ h _⟩
  intro a; rw [← pr_lr a]; exact this _ _
theorem T10 : ∀ a, T 10 a := by
  intro a; refine T_intro (by decide) ?_
  simp [B, kB, T2, T9]
theorem T11 : ∀ a, T 11 a := by
  intro a; refine T_intro (by decide) ?_
  simp [B, certB, T10, T9]
theorem T21 : ∀ a, T 21 a := by
  have : ∀ c N, T 21 (pr c N) := by
    intro c
    induction c using WellFoundedLT.induction with
    | _ c ih =>
    intro N
    refine T_intro (by decide) ?_
    simp only [B, vcB, ok_ite, ok_ifz, ok_var, ok_num, ok_L, ok_R, ok_S, ok_D, ok_P, ok_op, ok_find, ok_call, ev_var, ev_L, ev_R, ev_P, init0,
      l_pr, r_pr, ev_num, and_true, true_and, implies_true, ev_call, ev_ifz, ev_S, ev_D, ev_ite, ne_eq]
    intro h0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lr_lt h0
    (repeat' (first | refine ⟨?_, ?_⟩ | intro _)) <;>
    first
    | exact trivial
    | exact ih _ (by assumption) _
  intro a; rw [← pr_lr a]; exact this _ _
theorem T22 : ∀ a, T 22 a := by
  have : ∀ c N, T 22 (pr c N) := by
    intro c
    induction c using WellFoundedLT.induction with
    | _ c ih =>
    intro N
    refine T_intro (by decide) ?_
    simp [B, vlB, T21]
    exact fun _ h _ => ih _ (r_lt (pos_iff_ne_zero.2 h)) _
  intro a; rw [← pr_lr a]; exact this _ _
theorem T23 : ∀ a, T 23 a := by
  intro a; refine T_intro (by decide) ?_
  simp [B, vdB, T21, T22]
theorem TT : ∀ f < nP, ∀ a, T f a := by
  intro f hf a
  unfold nP at hf
  interval_cases f
  · exact T0 a
  · exact T1 a
  · exact T2 a
  · exact T3 a
  · exact T4 a
  · exact T5 a
  · exact T6 a
  · exact T7 a
  · exact T8 a
  · exact T9 a
  · exact T10 a
  · exact T11 a
  case «21» => exact T21 a
  case «22» => exact T22 a
  case «23» => exact T23 a
  all_goals refine T_intro (by decide) ?_
  all_goals simp [B, T23, testB, outB, tkB, mainArg, T2, T11, T0, T10, T9, T3]
theorem Oe (f : ℕ) (hf : f < nP) (a : Od) : O f a = ev O (B f) (initState [a]) := (T_key (TT f hf a)).1

/-! equations -/
noncomputable def dec (s : Od) : State := fun k => O 0 (pr k s)
theorem nt0 (s : Od) : O 0 (pr 0 s) = l s := by rw [Oe 0 (by decide)]; simp [B, nthB]
theorem ntS (k s : Od) : O 0 (pr (k + 1) s) = O 0 (pr k (r s)) := by rw [Oe 0 (by decide)]; simp [B, nthB]
theorem up0 (w s : Od) : O 1 (pr 0 (pr w s)) = pr w (r s) := by rw [Oe 1 (by decide)]; simp [B, updB]
theorem upS (k w s : Od) : O 1 (pr (k + 1) (pr w s)) = pr (l s) (O 1 (pr k (pr w (r s)))) := by rw [Oe 1 (by decide)]; simp [B, updB]
theorem dec_zero (s : Od) : dec s 0 = l s := by simp only [dec, Nat.cast_zero, nt0]
theorem dec_succ (s : Od) (k : ℕ) : dec s (k + 1) = dec (r s) k := by simp only [dec, Nat.cast_add, Nat.cast_one, ntS]
theorem dec_up (k : ℕ) (w : Od) : ∀ s, dec (O 1 (pr k (pr w s))) = update (dec s) k w := by
  induction k with
  | zero =>
    intro s; funext j
    rw [Nat.cast_zero, up0]
    cases j with
    | zero => simp [dec_zero]
    | succ j => rw [dec_succ, r_pr, update_of_ne (by omega), dec_succ]
  | succ k ih =>
    intro s; funext j
    rw [Nat.cast_succ, upS]
    cases j with
    | zero => rw [dec_zero, l_pr, update_of_ne (by omega), dec_zero]
    | succ j =>
      rw [dec_succ, r_pr, ih]
      by_cases h : j = k
      · subst h; simp
      · rw [update_of_ne h, update_of_ne (by omega), dec_succ]
theorem dec_le (s : Od) (k : ℕ) : dec s k ≤ s := by
  induction k generalizing s with
  | zero => rw [dec_zero]; exact l_le s
  | succ k ih => rw [dec_succ]; exact (ih _).trans (r_le s)
theorem dec_init (a : Od) : dec (pr a 0) = initState [a] := by
  funext j
  cases j with
  | zero => rw [dec_zero]; simp
  | succ j =>
    rw [dec_succ, r_pr]
    have := dec_le 0 j
    simpa [initState] using this

def onum : Op → ℕ
  | .copy => 0 | .succ => 1 | .pred => 2 | .add => 3 | .mul => 4 | .pair => 5 | .fst => 6 | .snd => 7
noncomputable def enc : Cmd → Od
  | .const x n => pr (1:ℕ) (pr x n)
  | .op o x y z => pr (2:ℕ) (pr (onum o) (pr x (pr y z)))
  | .seq c d => pr (3:ℕ) (pr (enc c) (enc d))
  | .ifLt x y c d => pr (4:ℕ) (pr x (pr y (pr (enc c) (enc d))))
  | .forLoop i y c => pr (5:ℕ) (pr i (pr y (enc c)))
  | .lamLoop i w c => pr (6:ℕ) (pr i (pr w (enc c)))
  | .call x f y => pr (7:ℕ) (pr x (pr f y))
noncomputable def encP : List Cmd → Od
  | [] => 0
  | c :: q => pr (enc c + 1) (encP q)
theorem dec_encP (q : List Cmd) (f : ℕ) : dec (encP q) f = match q[f]? with | some c => enc c + 1 | none => 0 := by
  induction q generalizing f with
  | nil => have := dec_le 0 f; simpa [encP] using this
  | cons c q ih =>
    cases f with
    | zero => simp [encP, dec_zero]
    | succ f => rw [dec_succ, encP, r_pr, ih]; simp

noncomputable def RU (σ : Od) (c : Cmd) (s x : Od) : Od := O 2 (pr σ (pr (enc c) (pr s x)))
noncomputable def LP (σ β : Od) (c : Cmd) (i : ℕ) (s x : Od) : Od := O 3 (pr σ (pr β (pr (enc c) (pr i (pr s x)))))

theorem opx_val (o : Op) (a b : Ex) (e : Ex) (σ : State) (h : ev O e σ = (onum o : Od)) :
    ev O (opx e a b) σ = o.val (ev O a σ) (ev O b σ) := by
  cases o <;>
  simp only [opx, ev_ifz, h, onum, ev_ite, ev_num, Nat.cast_lt, Nat.cast_eq_zero, Op.val] <;> norm_num <;> rfl

theorem RU_const (σ s x : Od) (y n : ℕ) : RU σ (.const y n) s x = O 1 (pr y (pr n s)) + 1 := by
  unfold RU; rw [Oe 2 (by decide), enc]; simp [B, runB]
theorem RU_op (σ s x : Od) (o) (y a b : ℕ) : RU σ (.op o y a b) s x = O 1 (pr y (pr (o.val (dec s a) (dec s b)) s)) + 1 := by
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P]
  rw [opx_val o]
  · norm_num; simp [dec]
  · simp
theorem RU_seq (σ s x : Od) (c d) : RU σ (.seq c d) s x = if RU σ c s x = 0 then 0 else RU σ d (opred (RU σ c s x)) x := by
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P, ev_D]
  norm_num
theorem RU_if (σ s x : Od) (a b : ℕ) (c d) : RU σ (.ifLt a b c d) s x = if dec s a < dec s b then RU σ c s x else RU σ d s x := by
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P, ev_D]
  norm_num [dec]; rfl
theorem RU_for (σ s x : Od) (i y : ℕ) (c) : RU σ (.forLoop i y c) s x = LP σ (dec s y) c i s x := by
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P, ev_D]
  norm_num [dec, LP]
theorem RU_lam (σ s z y : Od) (i w : ℕ) (c) : RU σ (.lamLoop i w c) s (pr z y) =
    if fnd z (fun θ => if LP σ (θ + 1) c i s (pr z y) = 0 then 1 else dec (opred (LP σ (θ + 1) c i s (pr z y))) w) < z then
      LP σ (fnd z (fun θ => if LP σ (θ + 1) c i s (pr z y) = 0 then 1 else dec (opred (LP σ (θ + 1) c i s (pr z y))) w) + 1) c i s (pr z y) else 0 := by
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P, ev_D, ev_find, u10, update_self]
  norm_num [dec, LP]; rfl
theorem RU_call_none (σ s z N : Od) (x f y : ℕ) (q : List Cmd) (h : q[f]? = none) :
    RU σ (.call x f y) s (pr z (pr (encP q) N)) = 0 := by
  have := dec_encP q f; rw [h] at this; simp only [dec] at this
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P, ev_D, ev_find, u10, update_self, this]
  norm_num
theorem RU_call (σ s z N : Od) (x f y : ℕ) (q : List Cmd) (bd : Cmd) (h : q[f]? = some bd) :
    RU σ (.call x f y) s (pr z (pr (encP q) N)) =
    if fnd σ (fun τ => RU τ bd (pr (dec s y) 0) (pr z (pr (encP q) N))) < σ then
      O 1 (pr x (pr (dec (opred (RU (fnd σ (fun τ => RU τ bd (pr (dec s y) 0) (pr z (pr (encP q) N)))) bd (pr (dec s y) 0) (pr z (pr (encP q) N)))) 0) s)) + 1
    else 0 := by
  have := dec_encP q f; rw [h] at this; simp only [dec] at this
  unfold RU; rw [Oe 2 (by decide), enc]
  simp only [B, runB, ev_ifz, ev_ite, ev_L, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, Nat.cast_eq_zero, ev_R, ev_S, ev_call, ev_P, ev_D, ev_find, u10, update_self, this,
    opred_succ]
  norm_num [dec]
theorem LP0 (σ c i s x) : LP σ 0 c i s x = s + 1 := by
  unfold LP; rw [Oe 3 (by decide)]; simp [B, lpB]
theorem LPS (σ β c s x) (i : ℕ) : LP σ (β + 1) c i s x = if LP σ β c i s x = 0 then 0 else RU σ c (O 1 (pr i (pr β (opred (LP σ β c i s x))))) x := by
  unfold LP RU; rw [Oe 3 (by decide)]; simp [B, lpB]
theorem LPlim (σ c s z e N) (i : ℕ) {β : Od} (h : IsLim β) (hh : ∀ γ < β, LP σ γ c i s (pr z (pr e N)) ≠ 0) :
    LP σ β c i s (pr z (pr e N)) = O 4 (pr σ (pr N (pr β (pr (enc c) (pr i (pr s (pr z (pr e N)))))))) + 1 := by
  have h1 : fnd β (fun γ => if O 3 (pr σ (pr γ (pr (enc c) (pr i (pr s (pr z (pr e N))))))) = 0 then 1 else 0) = β :=
    fnd_eq_bd fun j hj => if_neg (hh j hj)
  unfold LP; rw [Oe 3 (by decide)]; simp [B, lpB, h.1, opred_lim h, h1]
theorem LPlim0 (σ c s z e N) (i : ℕ) {β : Od} (h : IsLim β) {γ : Od} (hγ : γ < β) (hh : LP σ γ c i s (pr z (pr e N)) = 0) :
    LP σ β c i s (pr z (pr e N)) = 0 := by
  have h1 : fnd β (fun γ => if O 3 (pr σ (pr γ (pr (enc c) (pr i (pr s (pr z (pr e N))))))) = 0 then 1 else 0) < β :=
    fnd_lt.2 ⟨γ, hγ, by unfold LP at hh; simp [hh]⟩
  unfold LP; rw [Oe 3 (by decide)]; simp [B, lpB, h.1, opred_lim h, h1]
theorem LS0 (σ β c i s x) : O 4 (pr σ (pr 0 (pr β (pr c (pr i (pr s x)))))) = s := by
  rw [Oe 4 (by decide)]; simp [B, lsB]
theorem LSS (σ β) (k i : ℕ) (c s x) : O 4 (pr σ (pr (k + 1) (pr β (pr (enc c) (pr i (pr s x)))))) =
    O 1 (pr k (pr (olimsup (fun γ => dec (opred (LP σ γ c i s x)) k) β) (O 4 (pr σ (pr k (pr β (pr (enc c) (pr i (pr s x))))))))) := by
  rw [Oe 4 (by decide)]; simp [B, lsB, dec, LP]
theorem LSdec (σ β) (N i : ℕ) (c s x) : dec (O 4 (pr σ (pr N (pr β (pr (enc c) (pr i (pr s x))))))) =
    fun j => if j < N then olimsup (fun γ => dec (opred (LP σ γ c i s x)) j) β else dec s j := by
  induction N with
  | zero => rw [Nat.cast_zero, LS0]; simp
  | succ N ih =>
    rw [Nat.cast_succ, LSS, dec_up, ih]
    funext j
    by_cases h : j = N
    · subst h; simp
    · rw [update_of_ne h]
      by_cases h' : j < N
      · simp [h', show j < N + 1 by omega]
      · simp [h', show ¬ j < N + 1 by omega]
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P

def wr (N : ℕ) : Cmd → Prop
  | .const x _ => x < N
  | .op _ x _ _ => x < N
  | .seq c d => wr N c ∧ wr N d
  | .ifLt _ _ c d => wr N c ∧ wr N d
  | .forLoop i _ c => i < N ∧ wr N c
  | .lamLoop i _ c => i < N ∧ wr N c
  | .call x _ _ => x < N

theorem seq_frame {s : Od → State} {b : Od} {i j : ℕ} (hij : j ≠ i)
    (hs : ∀ β < b, s (β + 1) j = update (s β) i β j) (hl : ∀ β ≤ b, IsLim β → s β = limState s β) :
    ∀ β ≤ b, s β j = s 0 j := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  intro hb
  rcases zsl β with rfl | ⟨a, rfl⟩ | h
  · rfl
  · rw [hs a (lt_of_lt_of_le (by simp) hb), update_of_ne hij]
    exact ih a (by simp) (le_trans (by simp) hb)
  · rw [hl β hb h]
    exact olim_ev (pos_iff_ne_zero.2 h.1) fun γ _ hγ => ih γ hγ (hγ.le.trans hb)

theorem frame {lam : Od} {P : List Cmd} {N : ℕ} {c : Cmd} {σ τ : State} (h : Exec lam P c σ τ) :
    wr N c → ∀ j, N ≤ j → τ j = σ j := by
  induction h with
  | const x n σ => intro hw j hj; exact update_of_ne (by simp only [wr] at hw; omega) _ _
  | op o x y z σ => intro hw j hj; exact update_of_ne (by simp only [wr] at hw; omega) _ _
  | seq _ _ ih1 ih2 => intro hw j hj; rw [ih2 hw.2 j hj, ih1 hw.1 j hj]
  | ifTrue _ _ ih => intro hw j hj; exact ih hw.1 j hj
  | ifFalse _ _ ih => intro hw j hj; exact ih hw.2 j hj
  | @forLoop i y c σ s h0 hs hl ih =>
    intro hw j hj
    have := seq_frame (i := i) (j := j) (by have := hw.1; omega) (fun β hβ => ih β hβ hw.2 j hj) hl _ le_rfl
    rw [this, h0]
  | @lamLoop i w c σ s θ hθ h0 hs hl hz hw' ih =>
    intro hw j hj
    have := seq_frame (b := θ + 1) (i := i) (j := j) (by have := hw.1; omega)
      (fun β hβ => ih β (Order.lt_add_one_iff.1 hβ) hw.2 j hj)
      (fun β hβ h => hl β (Order.lt_add_one_iff.1 (lt_of_le_of_ne hβ (by rintro rfl; exact lim_ne_succ h))) h) _ le_rfl
    rw [this, h0]
  | call _ _ ih => intro hw j hj; exact update_of_ne (by simp only [wr] at hw; omega) _ _

noncomputable def cx (z : Od) (q : List Cmd) (N : ℕ) : Od := pr z (pr (encP q) N)

theorem LP_down {σ : Od} {c : Cmd} {i : ℕ} {s z e N : Od} (b : Od) : LP σ b c i s (pr z (pr e N)) ≠ 0 →
    ∀ β ≤ b, LP σ β c i s (pr z (pr e N)) ≠ 0 := by
  induction b using WellFoundedLT.induction with
  | _ b ih =>
  intro h β hβ
  rcases hβ.lt_or_eq with h1 | rfl
  swap
  · exact h
  rcases zsl b with rfl | ⟨a, rfl⟩ | hl
  · exact absurd h1 (by simp)
  · rw [LPS] at h
    refine ih a (by simp) (fun h' => h (by rw [if_pos h'])) β (Order.lt_add_one_iff.1 h1)
  · exact fun h' => h (LPlim0 _ _ _ _ _ _ _ hl h1 h')

theorem LP_snd {σ z : Od} {q : List Cmd} {N : ℕ} {c : Cmd} {i : ℕ} {s : Od} (hi : i < N) (hc : wr N c)
    (hR : ∀ s, RU σ c s (cx z q N) ≠ 0 → ∃ t, RU σ c s (cx z q N) = t + 1 ∧ Exec z q c (dec s) (dec t))
    {b : Od} (hb : LP σ b c i s (cx z q N) ≠ 0) :
    (∀ β ≤ b, LP σ β c i s (cx z q N) = opred (LP σ β c i s (cx z q N)) + 1) ∧
    dec (opred (LP σ 0 c i s (cx z q N))) = dec s ∧
    (∀ β < b, Exec z q c (update (dec (opred (LP σ β c i s (cx z q N)))) i β) (dec (opred (LP σ (β + 1) c i s (cx z q N))))) ∧
    (∀ β ≤ b, IsLim β → dec (opred (LP σ β c i s (cx z q N))) = limState (fun β => dec (opred (LP σ β c i s (cx z q N)))) β) := by
  have hd := LP_down (e := encP q) b hb
  have h0 : dec (opred (LP σ 0 c i s (cx z q N))) = dec s := by rw [LP0]; simp
  have h1 : ∀ β < b, LP σ (β + 1) c i s (cx z q N) = opred (LP σ (β + 1) c i s (cx z q N)) + 1 ∧
      Exec z q c (update (dec (opred (LP σ β c i s (cx z q N)))) i β) (dec (opred (LP σ (β + 1) c i s (cx z q N)))) := by
    intro β hβ
    have h2 := hd (β + 1) (Order.add_one_le_of_lt hβ)
    have h3 := LPS σ β c s (cx z q N) i
    rw [if_neg (show LP σ β c i s (cx z q N) ≠ 0 from hd β hβ.le)] at h3
    have h4 : LP σ (β + 1) c i s (cx z q N) ≠ 0 := h2
    rw [h3] at h4 ⊢
    obtain ⟨t, h5, h6⟩ := hR _ h4
    rw [dec_up] at h6
    rw [h5]; simp; exact h6
  have hfr : ∀ β ≤ b, ∀ j, N ≤ j → dec (opred (LP σ β c i s (cx z q N))) j = dec s j := by
    intro β
    induction β using WellFoundedLT.induction with
    | _ β ih =>
    intro hβ j hj
    rcases zsl β with rfl | ⟨a, rfl⟩ | hl
    · rw [h0]
    · have ha : a < b := lt_of_lt_of_le (by simp) hβ
      rw [frame (h1 a ha).2 hc j hj, update_of_ne (by omega), ih a (by simp) ha.le j hj]
    · have := LPlim σ c s z (encP q) N i hl (fun γ hγ => hd γ (hγ.le.trans hβ))
      unfold cx; rw [this, opred_succ, LSdec]; simp [show ¬ j < N by omega]
  refine ⟨?_, h0, fun β hβ => (h1 β hβ).2, ?_⟩
  · intro β hβ
    rcases zsl β with rfl | ⟨a, rfl⟩ | hl
    · rw [LP0]; simp
    · exact (h1 a (lt_of_lt_of_le (by simp) hβ)).1
    · have := LPlim σ c s z (encP q) N i hl (fun γ hγ => hd γ (hγ.le.trans hβ))
      unfold cx; rw [this, opred_succ]
  · intro β hβ hl
    have := LPlim σ c s z (encP q) N i hl (fun γ hγ => hd γ (hγ.le.trans hβ))
    funext j
    by_cases hj : j < N
    · conv_lhs => unfold cx
      rw [this, opred_succ, LSdec]; simp [hj, limState, cx]
    · rw [hfr β hβ j (by omega)]
      symm
      exact olim_ev (pos_iff_ne_zero.2 hl.1) fun γ _ hγ => hfr γ (hγ.le.trans hβ) j (by omega)

theorem RU_snd {z : Od} {q : List Cmd} {N : ℕ} (hq : ∀ c ∈ q, wr N c) : ∀ (σ : Od) (c : Cmd), wr N c → ∀ s,
    RU σ c s (cx z q N) ≠ 0 → ∃ t, RU σ c s (cx z q N) = t + 1 ∧ Exec z q c (dec s) (dec t) := by
  intro σ
  induction σ using WellFoundedLT.induction with
  | _ σ ihσ =>
  intro c
  induction c with
  | const x n => intro _ s _; rw [RU_const]; exact ⟨_, rfl, by rw [dec_up]; exact .const _ _ _⟩
  | op o x y z => intro _ s _; rw [RU_op]; exact ⟨_, rfl, by rw [dec_up]; exact .op _ _ _ _ _⟩
  | seq c d ih1 ih2 =>
    intro hw s h
    rw [RU_seq] at h ⊢
    split_ifs at h ⊢ with h1
    · exact absurd rfl h
    · obtain ⟨t, h2, h3⟩ := ih1 hw.1 s h1
      obtain ⟨t', h4, h5⟩ := ih2 hw.2 _ h
      refine ⟨t', h4, .seq h3 ?_⟩
      rw [h2, opred_succ] at h5; exact h5
  | ifLt x y c d ih1 ih2 =>
    intro hw s h
    rw [RU_if] at h ⊢
    split_ifs at h ⊢ with h1
    · obtain ⟨t, h2, h3⟩ := ih1 hw.1 s h
      exact ⟨t, h2, .ifTrue h1 h3⟩
    · obtain ⟨t, h2, h3⟩ := ih2 hw.2 s h
      exact ⟨t, h2, .ifFalse h1 h3⟩
  | forLoop i y c ih =>
    intro hw s h
    rw [RU_for] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := LP_snd hw.1 hw.2 (ih hw.2) h
    exact ⟨_, h1 _ le_rfl, .forLoop (fun β => dec (opred (LP σ β c i s (cx z q N)))) h2 h3 h4⟩
  | lamLoop i w c ih =>
    intro hw s h
    have e := RU_lam σ s z (pr (encP q) N) i w c
    change RU σ _ s (cx z q N) = _ at e
    rw [e] at h ⊢
    split_ifs at h ⊢ with h0
    swap
    · exact absurd rfl h
    set u : Od → Od := (fun θ => if LP σ (θ + 1) c i s (pr z (pr (encP q) N)) = 0 then 1 else dec (opred (LP σ (θ + 1) c i s (pr z (pr (encP q) N)))) w) with hu
    obtain ⟨h1, h2, h3, h4⟩ := LP_snd hw.1 hw.2 (ih hw.2) h
    have hsp := fnd_spec h0
    refine ⟨_, h1 _ le_rfl, .lamLoop (fun β => dec (opred (LP σ β c i s (cx z q N)))) (fnd z u) h0 h2
      (fun β hβ => h3 β (Order.lt_add_one_iff.2 hβ)) (fun β hβ => h4 β (hβ.trans (by simp))) (fun β hβ => ?_) ?_⟩
    · have := fnd_min hβ
      simp only [hu] at this
      split_ifs at this with h5
      · simp at this
      · exact this
    · simp only [hu] at hsp
      rw [if_neg h] at hsp
      exact hsp
  | call x f y =>
    intro hw s h
    cases hf : q[f]? with
    | none => exact absurd (RU_call_none σ s z N x f y q hf) h
    | some bd =>
      have e := RU_call σ s z N x f y q bd hf
      change RU σ _ s (cx z q N) = _ at e
      rw [e] at h ⊢
      split_ifs at h ⊢ with h0
      swap
      · exact absurd rfl h
      obtain ⟨t, h1, h2⟩ := ihσ _ h0 bd (hq bd (List.mem_of_getElem? hf)) _ (fnd_spec h0)
      refine ⟨_, rfl, ?_⟩
      unfold cx at h1
      rw [dec_up, h1, opred_succ]
      refine .call hf ?_
      rw [← dec_init]; exact h2

theorem LS_congr {σ σ' β : Od} {c : Cmd} {i : ℕ} {s x : Od} (h : ∀ γ < β, LP σ γ c i s x = LP σ' γ c i s x) (N : ℕ) :
    O 4 (pr σ (pr N (pr β (pr (enc c) (pr i (pr s x)))))) = O 4 (pr σ' (pr N (pr β (pr (enc c) (pr i (pr s x)))))) := by
  induction N with
  | zero => rw [Nat.cast_zero, LS0, LS0]
  | succ N ih => rw [Nat.cast_succ, LSS, LSS, ih, olim_congr fun γ hγ => by rw [h γ hγ]]

theorem LP_mono {σ σ' z : Od} {q : List Cmd} {N : ℕ} {c : Cmd} {i : ℕ} {s : Od}
    (hR : ∀ s, RU σ c s (cx z q N) ≠ 0 → RU σ' c s (cx z q N) = RU σ c s (cx z q N)) :
    ∀ β, LP σ β c i s (cx z q N) ≠ 0 → LP σ' β c i s (cx z q N) = LP σ β c i s (cx z q N) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  intro h
  have hd := LP_down (e := encP q) β h
  rcases zsl β with rfl | ⟨a, rfl⟩ | hl
  · rw [LP0, LP0]
  · have h1 := ih a (by simp) (hd a (by simp))
    rw [LPS] at h ⊢
    rw [LPS, h1]
    have h2 : LP σ a c i s (cx z q N) ≠ 0 := hd a (by simp)
    rw [if_neg h2] at h ⊢
    rw [if_neg h2]
    exact hR _ h
  · have h1 : ∀ γ < β, LP σ γ c i s (cx z q N) ≠ 0 := fun γ hγ => hd γ hγ.le
    have h2 : ∀ γ < β, LP σ' γ c i s (cx z q N) = LP σ γ c i s (cx z q N) := fun γ hγ => ih γ hγ (h1 γ hγ)
    have h3 := LPlim σ c s z (encP q) N i hl h1
    have h4 := LPlim σ' c s z (encP q) N i hl (fun γ hγ => by have := h2 γ hγ; unfold cx at this; rw [this]; exact h1 γ hγ)
    have h5 := LS_congr h2 N
    unfold cx at h5 ⊢; rw [h3, h4, h5]

theorem RU_mono {σ σ' z : Od} (hσ : σ ≤ σ') {q : List Cmd} {N : ℕ} : ∀ (c : Cmd) (s),
    RU σ c s (cx z q N) ≠ 0 → RU σ' c s (cx z q N) = RU σ c s (cx z q N) := by
  intro c
  induction c with
  | const x n => intro s _; rw [RU_const, RU_const]
  | op o x y z => intro s _; rw [RU_op, RU_op]
  | seq c d ih1 ih2 =>
    intro s h
    rw [RU_seq] at h
    rw [RU_seq σ, RU_seq σ']
    by_cases h1 : RU σ c s (cx z q N) = 0
    · rw [if_pos h1] at h; exact absurd rfl h
    · rw [if_neg h1] at h ⊢
      rw [if_neg (by rw [ih1 s h1]; exact h1), ih1 s h1, ih2 _ h]
  | ifLt x y c d ih1 ih2 =>
    intro s h
    rw [RU_if] at h ⊢
    rw [RU_if]
    split_ifs at h ⊢ with h1
    · exact ih1 s h
    · exact ih2 s h
  | forLoop i y c ih =>
    intro s h
    rw [RU_for] at h ⊢
    rw [RU_for]
    exact LP_mono ih _ h
  | lamLoop i w c ih =>
    intro s h
    have e := RU_lam σ s z (pr (encP q) N) i w c
    have e' := RU_lam σ' s z (pr (encP q) N) i w c
    change RU σ _ s (cx z q N) = _ at e
    change RU σ' _ s (cx z q N) = _ at e'
    rw [e] at h; rw [e, e']
    split_ifs at h with h0
    swap
    · exact absurd rfl h
    rw [if_pos h0]
    have hm := fun β => LP_mono (i := i) (s := s) ih β
    unfold cx at hm
    have hsp := fnd_spec h0
    have hmin := fun j hj => fnd_min (i := j) hj (b := z) (u := (fun θ => if LP σ (θ + 1) c i s (pr z (pr (encP q) N)) = 0 then 1 else dec (opred (LP σ (θ + 1) c i s (pr z (pr (encP q) N)))) w))
    have key := fnd_eq_of (b := z) (u := (fun θ => if LP σ' (θ + 1) c i s (pr z (pr (encP q) N)) = 0 then 1 else dec (opred (LP σ' (θ + 1) c i s (pr z (pr (encP q) N)))) w)) h0
      (by simp only [hm _ h]; exact hsp)
      (fun j hj => by
        have h5 := hmin j hj
        have h6 : LP σ (j + 1) c i s (pr z (pr (encP q) N)) ≠ 0 := by
          intro h7; simp [h7] at h5
        simp only [hm _ h6]; exact h5)
    rw [key, if_pos h0, hm _ h]
  | call x f y =>
    intro s h
    cases hf : q[f]? with
    | none => exact absurd (RU_call_none σ s z N x f y q hf) h
    | some bd =>
      have e := RU_call σ s z N x f y q bd hf
      have e' := RU_call σ' s z N x f y q bd hf
      change RU σ _ s (cx z q N) = _ at e
      change RU σ' _ s (cx z q N) = _ at e'
      rw [e] at h; rw [e, e']
      split_ifs at h with h0
      swap
      · exact absurd rfl h
      have key := fnd_eq_of (b := σ') (h0.trans_le hσ) (fnd_spec h0) (fun j hj => fnd_min (b := σ) (u := fun τ => RU τ bd (pr (dec s y) 0) (pr z (pr (encP q) N))) hj)
      rw [key, if_pos (h0.trans_le hσ), if_pos h0]

theorem RU_eq {σ σ' z : Od} {q : List Cmd} {N : ℕ} {c : Cmd} {s : Od} (h : RU σ c s (cx z q N) ≠ 0) (h' : RU σ' c s (cx z q N) ≠ 0) :
    RU σ c s (cx z q N) = RU σ' c s (cx z q N) := by
  rcases le_total σ σ' with hh | hh
  · exact (RU_mono hh _ _ h).symm
  · exact RU_mono hh _ _ h'
theorem LP_le {σ σ' z : Od} (hh : σ ≤ σ') {q : List Cmd} {N : ℕ} {c : Cmd} {i : ℕ} {s β : Od} (h : LP σ β c i s (cx z q N) ≠ 0) :
    LP σ' β c i s (cx z q N) = LP σ β c i s (cx z q N) := LP_mono (RU_mono hh _) _ h
theorem LP_eq {σ σ' z : Od} {q : List Cmd} {N : ℕ} {c : Cmd} {i : ℕ} {s β : Od} (h : LP σ β c i s (cx z q N) ≠ 0) (h' : LP σ' β c i s (cx z q N) ≠ 0) :
    LP σ β c i s (cx z q N) = LP σ' β c i s (cx z q N) := by
  rcases le_total σ σ' with hh | hh
  · exact (LP_le hh h).symm
  · exact LP_le hh h'

/-! search programs and regularity -/
def wrap (f1 f2 : ℕ) : Cmd := .seq (.op .pair 10 0 1) (.seq (.lamLoop 11 12 (.seq (.op .pair 13 11 10) (.call 12 f1 13)))
  (.seq (.op .pair 13 11 10) (.call 0 f2 13)))

theorem base_len : base.length = nP := by simp [base]

theorem wrap_ok {κ : Od} {f1 f2 : ℕ} (h1 : f1 < nP) (h2 : f2 < nP) {a b i0 : Od} (hi : i0 < κ)
    (hne : O f1 (pr i0 (pr a b)) ≠ 0) (hz : ∀ i < i0, O f1 (pr i (pr a b)) = 0) :
    Computes κ (base ++ [wrap f1 f2]) nP [a, b] (O f2 (pr i0 (pr a b))) := by
  have hext : ∀ f < nP, (base ++ [wrap f1 f2])[f]? = base[f]? := by
    intro f hf; exact List.getElem?_append_left (by rw [base_len]; exact hf)
  have hc : ∀ f < nP, ∀ a, ∃ body τ, (base ++ [wrap f1 f2])[f]? = some body ∧ Exec κ (base ++ [wrap f1 f2]) body (initState [a]) τ ∧ τ 0 = O f a :=
    fun f hf a => (T_key (TT f hf a)).2 κ _ hext
  set Q := base ++ [wrap f1 f2] with hQ
  let σ0 : State := update (initState [a, b]) 10 (pr a b)
  obtain ⟨s, s1, s2, s3, s4⟩ := loop_ex (lam := κ) (P := Q) (i := 11) (c := (.seq (.op .pair 13 11 10) (.call 12 f1 13)))
    (fun β t => t 10 = pr a b ∧ ∀ γ, β = γ + 1 → t 12 = O f1 (pr γ (pr a b)) ∧ t 11 = γ) (i0 + 1) σ0
    ⟨update_self _ _ _, fun γ h => absurd h (ne_of_lt (Order.lt_add_one_iff.2 (zero_le)))⟩ (by
      rintro β _ t ⟨i1, _⟩
      obtain ⟨body, τ, g1, g2, g3⟩ := hc f1 h1 (pr β (pr a b))
      refine ⟨_, .seq (.op _ _ _ _ _) (.call g1 (τ := τ) ?_), ?_, ?_⟩
      · rw [update_self, update_self, update_of_ne (by omega), i1]; exact g2
      · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega), i1]
      · intro γ hγ
        have : β = γ := by simpa using hγ
        subst this
        exact ⟨by rw [update_self, g3], by rw [update_of_ne (by omega), update_of_ne (by omega), update_self]⟩) (by
      intro β _ hl s hs
      refine ⟨olim_ev (pos_iff_ne_zero.2 hl.1) fun γ _ hγ => (hs γ hγ).1, fun γ hγ => ?_⟩
      subst hγ; exact (lim_ne_succ hl).elim)
  obtain ⟨body, τ, g1, g2, g3⟩ := hc f2 h2 (pr i0 (pr a b))
  have hl := Exec.lamLoop (lam := κ) (P := Q) (i := 11) (w := 12) s i0 hi s1 (fun β hβ => s2 β (Order.lt_add_one_iff.2 hβ))
    (fun β hβ => s3 β (hβ.trans (by simp))) (fun β hβ => by
      rw [((s4 (β + 1) (by simpa using hβ.le)).2 β rfl).1]; exact hz β hβ)
    (by rw [((s4 (i0 + 1) le_rfl).2 i0 rfl).1]; exact hne)
  have e1 := (s4 (i0 + 1) le_rfl).1
  have e2 := ((s4 (i0 + 1) le_rfl).2 i0 rfl).2
  refine ⟨wrap f1 f2, _, ?_, .seq (.op _ _ _ _ _) (.seq hl (.seq (.op _ _ _ _ _) (.call g1 (τ := τ) ?_))), ?_⟩
  · rw [hQ, List.getElem?_append_right (by rw [base_len]), base_len]; simp
  · rw [update_self, e1, e2]; exact g2
  · rw [update_self, g3]

theorem REG {κ : Od} (hκ : RecReg κ) {f1 f2 : ℕ} (h1 : f1 < nP) (h2 : f2 < nP) {ρ p : Od} (hρ : ρ < κ) (hp : p < κ)
    (hex : ∀ π < ρ, ∃ i < κ, O f1 (pr i (pr π p)) ≠ 0)
    (hlt : ∀ π < ρ, ∀ i < κ, O f1 (pr i (pr π p)) ≠ 0 → (∀ j < i, O f1 (pr j (pr π p)) = 0) → O f2 (pr i (pr π p)) < κ) :
    ∃ δ < κ, ∀ π < ρ, ∀ i < κ, O f1 (pr i (pr π p)) ≠ 0 → (∀ j < i, O f1 (pr j (pr π p)) = 0) → O f2 (pr i (pr π p)) < δ := by
  have hm : ∀ π < ρ, fnd κ (fun i => O f1 (pr i (pr π p))) < κ := fun π hπ => fnd_lt.2 (by
    obtain ⟨i, h, h'⟩ := hex π hπ; exact ⟨i, h, h'⟩)
  obtain ⟨δ, hδ, h⟩ := hκ.2 (base ++ [wrap f1 f2]) nP [p] ρ (fun π => O f2 (pr (fnd κ (fun i => O f1 (pr i (pr π p)))) (pr π p))) hρ
    (by simpa using hp) (fun π hπ => ⟨hlt π hπ _ (hm π hπ) (fnd_spec (hm π hπ)) fun j hj => fnd_min (b := κ) (u := fun i => O f1 (pr i (pr π p))) hj,
      wrap_ok h1 h2 (hm π hπ) (fnd_spec (hm π hπ)) fun j hj => fnd_min (b := κ) (u := fun i => O f1 (pr i (pr π p))) hj⟩)
  refine ⟨δ, hδ, fun π hπ i hi h3 h4 => ?_⟩
  have := h π hπ
  rwa [fnd_eq_of (u := fun i => O f1 (pr i (pr π p))) hi h3 h4] at this

theorem O14 (a : Od) : O 14 a = l a := by rw [Oe 14 (by decide)]; simp [B]
theorem O16 (j β σ w : Od) : O 16 (pr j (pr β (pr σ w))) = O 3 (pr σ (pr β w)) := by rw [Oe 16 (by decide)]; simp [B]
theorem O17 (a : Od) : O 17 a = 1 := by rw [Oe 17 (by decide)]; simp [B]
theorem O18 (j b a : Od) : O 18 (pr j (pr b a)) = a + b := by rw [Oe 18 (by decide)]; simp [B]
theorem O19 (j b a : Od) : O 19 (pr j (pr b a)) = a * b := by rw [Oe 19 (by decide)]; simp [B]
theorem O20 (i π c p x : Od) : O 20 (pr i (pr π (pr c (pr p x)))) = O 2 (pr i (pr c (pr (pr π p) x))) := by
  rw [Oe 20 (by decide)]; simp [B]

section
variable {κ : Od} (hκ : RecReg κ)
include hκ
theorem natlt (n : ℕ) : (n : Od) < κ := lt_of_lt_of_le (Ordinal.natCast_lt_omega0 n) hκ.1
theorem kpos : 0 < κ := by simpa using natlt hκ 0
/-- regularity for a procedure without search -/
theorem REG0 {f2 : ℕ} (h2 : f2 < nP) {ρ p : Od} (hρ : ρ < κ) (hp : p < κ)
    (hlt : ∀ π < ρ, O f2 (pr 0 (pr π p)) < κ) : ∃ δ < κ, ∀ π < ρ, O f2 (pr 0 (pr π p)) < δ := by
  have hi0 : ∀ i π, (∀ j < i, O 17 (pr j (pr π p)) = 0) → i = 0 := by
    intro i π h; by_contra hc
    have := h 0 (pos_iff_ne_zero.2 hc); rw [O17] at this; simp at this
  obtain ⟨δ, h1, h3⟩ := REG hκ (f1 := 17) (by decide) h2 hρ hp (fun π _ => ⟨0, kpos hκ, by rw [O17]; simp⟩)
    (fun π hπ i _ _ h => by rw [hi0 i π h]; exact hlt π hπ)
  exact ⟨δ, h1, fun π hπ => h3 π hπ 0 (kpos hκ) (by rw [O17]; simp) (by simp)⟩
theorem c1 : ∀ x < κ, x + 1 < κ := by
  intro x hx
  by_contra hc
  have he : κ = x + 1 := le_antisymm (not_lt.1 hc) (Order.add_one_le_of_lt hx)
  have h1 : (1 : Od) < κ := by simpa using natlt hκ 1
  obtain ⟨δ, h2, h3⟩ := REG0 hκ (f2 := 18) (by decide) h1 hx (fun π hπ => by
    rw [O18]; have : π = 0 := by simpa using hπ
    rw [this, add_zero]; exact hx)
  have := h3 0 (by simp)
  rw [O18, add_zero] at this
  rw [he, Order.lt_add_one_iff] at h2
  exact absurd this (not_lt.2 h2)
theorem c2 : ∀ x < κ, ∀ y < κ, x + y < κ := by
  intro x hx y
  induction y using WellFoundedLT.induction with
  | _ y ih =>
  intro hy
  obtain ⟨δ, h2, h3⟩ := REG0 hκ (f2 := 18) (by decide) hy hx (fun π hπ => by rw [O18]; exact ih π hπ (hπ.trans hy))
  by_cases h0 : y = 0
  · rw [h0, add_zero]; exact hx
  refine lt_of_le_of_lt (le_of_forall_lt fun c hc => ?_) h2
  obtain ⟨d, hd, hd'⟩ := (Ordinal.lt_add_iff h0).1 hc
  have := h3 d hd; rw [O18] at this
  exact lt_of_le_of_lt hd' this
theorem c3 : ∀ x < κ, ∀ y < κ, x * y < κ := by
  intro x hx y
  induction y using WellFoundedLT.induction with
  | _ y ih =>
  intro hy
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact kpos hκ
  obtain ⟨δ, h2, h3⟩ := REG0 hκ (f2 := 19) (by decide) hy hx (fun π hπ => by rw [O19]; exact ih π hπ (hπ.trans hy))
  rcases zsl y with rfl | ⟨a, rfl⟩ | h
  · rw [mul_zero]; exact kpos hκ
  · rw [mul_add, mul_one]; exact c2 hκ _ (ih a (by simp) (lt_of_le_of_lt (by simp) hy)) _ hx
  · refine lt_of_le_of_lt (le_of_forall_lt fun c hc => ?_) h2
    have h4 : c / x < y := (Ordinal.div_lt hx0).2 hc
    have h5 := h3 _ (h.2 _ h4); rw [O19] at h5
    refine lt_trans ?_ h5
    have := Ordinal.lt_mul_succ_div c hx0
    simpa using this
theorem cp' {a b : Od} (ha : a < κ) (hb : b < κ) : pr a b < κ := pr_lt_of_closed (c1 hκ) (c2 hκ) (c3 hκ) ha hb
theorem cup (k : ℕ) {w : Od} (hw : w < κ) : ∀ {s : Od}, s < κ → O 1 (pr k (pr w s)) < κ := by
  induction k with
  | zero => intro s hs; rw [Nat.cast_zero, up0]; exact cp' hκ hw ((r_le s).trans_lt hs)
  | succ k ih => intro s hs; rw [Nat.cast_succ, upS]; exact cp' hκ ((l_le s).trans_lt hs) (ih ((r_le s).trans_lt hs))
theorem cval (o : Op) {a b : Od} (ha : a < κ) (hb : b < κ) : o.val a b < κ := by
  cases o
  · exact ha
  · exact c1 hκ _ ha
  · exact (opred_le a).trans_lt ha
  · exact c2 hκ _ ha _ hb
  · exact c3 hκ _ ha _ hb
  · exact cp' hκ ha hb
  · exact (l_le a).trans_lt ha
  · exact (r_le a).trans_lt ha
theorem cenc (c : Cmd) : enc c < κ := by
  have h := natlt hκ
  induction c with
  | const x n => exact cp' hκ (h _) (cp' hκ (h _) (h _))
  | op o x y z => exact cp' hκ (h _) (cp' hκ (h _) (cp' hκ (h _) (cp' hκ (h _) (h _))))
  | seq c d ih1 ih2 => exact cp' hκ (h _) (cp' hκ ih1 ih2)
  | ifLt x y c d ih1 ih2 => exact cp' hκ (h _) (cp' hκ (h _) (cp' hκ (h _) (cp' hκ ih1 ih2)))
  | forLoop i y c ih => exact cp' hκ (h _) (cp' hκ (h _) (cp' hκ (h _) ih))
  | lamLoop i w c ih => exact cp' hκ (h _) (cp' hκ (h _) (cp' hκ (h _) ih))
  | call x f y => exact cp' hκ (h _) (cp' hκ (h _) (cp' hκ (h _) (h _)))
theorem cencP (q : List Cmd) : encP q < κ := by
  induction q with
  | nil => exact kpos hκ
  | cons c q ih => exact cp' hκ (c1 hκ _ (cenc hκ c)) ih
theorem ccx {z : Od} (hz : z < κ) (q : List Cmd) (N : ℕ) : cx z q N < κ := cp' hκ hz (cp' hκ (cencP hκ q) (natlt hκ N))
theorem cLS {σ β : Od} (i : ℕ) (c : Cmd) {s x δ : Od} (hs : s < κ) (hδ : δ < κ) (h : ∀ γ < β, LP σ γ c i s x ≤ δ) (N : ℕ) :
    O 4 (pr σ (pr N (pr β (pr (enc c) (pr i (pr s x)))))) < κ := by
  induction N with
  | zero => rw [Nat.cast_zero, LS0]; exact hs
  | succ N ih =>
    rw [Nat.cast_succ, LSS]
    exact cup hκ _ (lt_of_le_of_lt (olim_lt_of fun γ hγ => (dec_le _ _).trans ((opred_le _).trans (h γ hγ))) hδ) ih
end
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P
section
variable {κ : Od} (hκ : RecReg κ)
include hκ

theorem loopcpl {z : Od} {q : List Cmd} {N : ℕ} (hz : z < κ) (hq : ∀ c ∈ q, wr N c) {c : Cmd} {i : ℕ} (hi : i < N) (hc : wr N c)
    {S : Od → State} {b : Od} (hb : b < κ) {s : Od} (hs : s < κ) (h0 : S 0 = dec s)
    (hst : ∀ β < b, ∀ t < κ, dec t = update (S β) i β → ∃ σ < κ, ∃ s' < κ, RU σ c t (cx z q N) = s' + 1 ∧ dec s' = S (β + 1))
    (hl : ∀ β ≤ b, IsLim β → S β = limState S β) :
    ∀ β ≤ b, ∃ σ < κ, ∃ s' < κ, LP σ β c i s (cx z q N) = s' + 1 ∧ dec s' = S β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  intro hβ
  rcases zsl β with rfl | ⟨a, rfl⟩ | h
  · exact ⟨0, kpos hκ, s, hs, LP0 _ _ _ _ _, h0.symm⟩
  · have ha : a < b := lt_of_lt_of_le (by simp) hβ
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih a (by simp) ha.le
    obtain ⟨σ2, k1, s2, k2, k3, k4⟩ := hst a ha _ (cup hκ i (ha.trans hb) g2) (by rw [dec_up, g4])
    refine ⟨max σ1 σ2, max_lt g1 k1, s2, k2, ?_, k4⟩
    have e1 := LP_le (le_max_left σ1 σ2) (show LP σ1 a c i s (cx z q N) ≠ 0 by rw [g3]; simp)
    have e2 := RU_mono (le_max_right σ1 σ2) c _ (show RU σ2 c _ (cx z q N) ≠ 0 by rw [k3]; simp)
    rw [LPS, e1, g3, if_neg (by simp), opred_succ, e2, k3]
  · have hx := ccx hκ hz q N
    have hp : pr (enc c) (pr i (pr s (cx z q N))) < κ := cp' hκ (cenc hκ c) (cp' hκ (natlt hκ i) (cp' hκ hs hx))
    obtain ⟨δ, h1, h2⟩ := REG hκ (f1 := 3) (f2 := 14) (by decide) (by decide) (hβ.trans_lt hb) hp (fun γ hγ => by
      obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih γ hγ (hγ.le.trans hβ)
      refine ⟨σ1, g1, ?_⟩
      change LP σ1 γ c i s (cx z q N) ≠ 0
      rw [g3]; simp) (fun γ hγ j hj _ _ => by rw [O14, l_pr]; exact hj)
    have h3 : ∀ γ < β, ∃ s' < κ, LP δ γ c i s (cx z q N) = s' + 1 ∧ dec s' = S γ := by
      intro γ hγ
      obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih γ hγ (hγ.le.trans hβ)
      have h4 : fnd κ (fun j => O 3 (pr j (pr γ (pr (enc c) (pr i (pr s (cx z q N))))))) < κ := fnd_lt.2 ⟨σ1, g1, by
        change LP σ1 γ c i s (cx z q N) ≠ 0
        rw [g3]; simp⟩
      have h5 := h2 γ hγ _ h4 (fnd_spec h4) (fun j hj => fnd_min (b := κ) (u := (fun j => O 3 (pr j (pr γ (pr (enc c) (pr i (pr s (cx z q N)))))))) hj)
      rw [O14, l_pr] at h5
      have h6 : LP (fnd κ (fun j => O 3 (pr j (pr γ (pr (enc c) (pr i (pr s (cx z q N)))))))) γ c i s (cx z q N) ≠ 0 := fnd_spec h4
      have h7 := LP_le h5.le h6
      refine ⟨s1, g2, ?_, g4⟩
      rw [h7, LP_eq h6 (show LP σ1 γ c i s (cx z q N) ≠ 0 by rw [g3]; simp), g3]
    obtain ⟨δ2, h8, h9⟩ := REG0 hκ (f2 := 16) (by decide) (hβ.trans_lt hb) (cp' hκ h1 hp) (fun γ hγ => by
      obtain ⟨s', k1, k2, _⟩ := h3 γ hγ
      rw [O16]; change LP δ γ c i s (cx z q N) < κ
      rw [k2]; exact c1 hκ _ k1)
    have h10 : ∀ γ < β, LP δ γ c i s (cx z q N) ≤ δ2 := fun γ hγ => by
      have := h9 γ hγ; rw [O16] at this; exact le_of_lt this
    have h11 := LPlim δ c s z (encP q) N i h (fun γ hγ => by
      obtain ⟨s', k1, k2, _⟩ := h3 γ hγ
      unfold cx at k2; rw [k2]; simp)
    have h12 : LP δ β c i s (cx z q N) ≠ 0 := by unfold cx; rw [h11]; simp
    obtain ⟨j1, j2, j3, j4⟩ := LP_snd hi hc (RU_snd hq δ c hc) h12
    refine ⟨δ, h1, _, cLS hκ i c hs h8 h10 N, h11, ?_⟩
    have h13 := j4 β le_rfl h
    conv at h13 => lhs; unfold cx
    rw [h11, opred_succ] at h13
    unfold cx; rw [h13, hl β hβ h]
    funext v
    refine olim_congr fun γ hγ => ?_
    obtain ⟨s', k1, k2, k3⟩ := h3 γ hγ
    show dec (opred (LP δ γ c i s (cx z q N))) v = S γ v
    rw [k2, opred_succ, k3]

theorem cpl {z : Od} {q : List Cmd} {N : ℕ} (hz : z < κ) (hq : ∀ c ∈ q, wr N c) {c : Cmd} {σ0 τ : State} (h : Exec z q c σ0 τ) :
    wr N c → ∀ s < κ, dec s = σ0 → ∃ σ < κ, ∃ s' < κ, RU σ c s (cx z q N) = s' + 1 ∧ dec s' = τ := by
  induction h with
  | const x n σ =>
    intro _ s hs he
    exact ⟨0, kpos hκ, _, cup hκ x (natlt hκ n) hs, RU_const _ _ _ _ _, by rw [dec_up, he]⟩
  | op o x y w σ =>
    intro _ s hs he
    exact ⟨0, kpos hκ, _, cup hκ x (cval hκ o ((dec_le s y).trans_lt hs) ((dec_le s w).trans_lt hs)) hs, RU_op _ _ _ _ _ _ _, by rw [dec_up, he]⟩
  | @seq c d _ _ _ _ _ ih1 ih2 =>
    intro hw s hs he
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih1 hw.1 s hs he
    obtain ⟨σ2, k1, s2, k2, k3, k4⟩ := ih2 hw.2 s1 g2 g4
    refine ⟨max σ1 σ2, max_lt g1 k1, s2, k2, ?_, k4⟩
    have e1 := RU_mono (le_max_left σ1 σ2) c _ (show RU σ1 c _ (cx z q N) ≠ 0 by rw [g3]; simp)
    have e2 := RU_mono (le_max_right σ1 σ2) d _ (show RU σ2 d _ (cx z q N) ≠ 0 by rw [k3]; simp)
    rw [RU_seq, e1, g3, if_neg (by simp), opred_succ, e2, k3]
  | ifTrue hlt _ ih =>
    intro hw s hs he
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih hw.1 s hs he
    exact ⟨σ1, g1, s1, g2, by rw [RU_if, he, if_pos hlt, g3], g4⟩
  | ifFalse hlt _ ih =>
    intro hw s hs he
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih hw.2 s hs he
    exact ⟨σ1, g1, s1, g2, by rw [RU_if, he, if_neg hlt, g3], g4⟩
  | @forLoop i y c σ S h0 hs' hl ih =>
    intro hw s hs he
    have hb : σ y < κ := by rw [← he]; exact (dec_le s y).trans_lt hs
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := loopcpl hκ hz hq hw.1 hw.2 hb hs (h0.trans he.symm)
      (fun β hβ t ht hte => ih β hβ hw.2 t ht hte) hl _ le_rfl
    exact ⟨σ1, g1, s1, g2, by rw [RU_for, he, g3], g4⟩
  | @lamLoop i w c σ S θ hθ h0 hs' hl hz' hw' ih =>
    intro hw s hs he
    have key := loopcpl hκ hz hq hw.1 hw.2 (c1 hκ _ (hθ.trans hz)) hs (h0.trans he.symm)
      (fun β hβ t ht hte => ih β (Order.lt_add_one_iff.1 hβ) hw.2 t ht hte)
      (fun β hβ h => hl β (Order.lt_add_one_iff.1 (lt_of_le_of_ne hβ (by rintro rfl; exact lim_ne_succ h))) h)
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := key _ le_rfl
    have hnz : LP σ1 (θ + 1) c i s (cx z q N) ≠ 0 := by rw [g3]; simp
    have hv : ∀ β ≤ θ, LP σ1 (β + 1) c i s (cx z q N) ≠ 0 ∧ dec (opred (LP σ1 (β + 1) c i s (cx z q N))) = S (β + 1) := by
      intro β hβ
      have hβ' : β + 1 ≤ θ + 1 := by simpa using hβ
      have h1 : LP σ1 (β + 1) c i s (cx z q N) ≠ 0 := LP_down _ hnz _ hβ'
      obtain ⟨σ2, k1, s2, k2, k3, k4⟩ := key _ hβ'
      refine ⟨h1, ?_⟩
      rw [LP_eq h1 (show LP σ2 (β + 1) c i s (cx z q N) ≠ 0 by rw [k3]; simp), k3, opred_succ, k4]
    refine ⟨σ1, g1, s1, g2, ?_, g4⟩
    have e := RU_lam σ1 s z (pr (encP q) N) i w c
    have hf := fnd_eq_of (b := z) (u := (fun θ => if LP σ1 (θ + 1) c i s (cx z q N) = 0 then 1 else dec (opred (LP σ1 (θ + 1) c i s (cx z q N))) w)) hθ
      (by simp only [if_neg (hv θ le_rfl).1, (hv θ le_rfl).2]; exact hw')
      (fun β hβ => by simp only [if_neg (hv β hβ.le).1, (hv β hβ.le).2]; exact hz' β hβ)
    unfold cx at hf
    rw [hf, if_pos hθ] at e
    exact e.trans g3
  | @call x f y bd σ τ hf _ ih =>
    intro hw s hs he
    have hy : dec s y < κ := (dec_le s y).trans_lt hs
    obtain ⟨σ1, g1, s1, g2, g3, g4⟩ := ih (hq bd (List.mem_of_getElem? hf)) (pr (dec s y) 0) (cp' hκ hy (kpos hκ)) (by rw [dec_init, he])
    have hlt : fnd (σ1 + 1) (fun τ => RU τ bd (pr (dec s y) 0) (cx z q N)) < σ1 + 1 := fnd_lt.2 ⟨σ1, by simp, by rw [g3]; simp⟩
    have h2 := RU_eq (fnd_spec hlt) (show RU σ1 bd (pr (dec s y) 0) (cx z q N) ≠ 0 by rw [g3]; simp)
    have e := RU_call (σ1 + 1) s z N x f y q bd hf
    unfold cx at hlt h2 g3
    rw [if_pos hlt, h2, g3, opred_succ] at e
    refine ⟨σ1 + 1, c1 hκ _ g1, _, cup hκ x ((dec_le s1 0).trans_lt g2) hs, e, ?_⟩
    rw [dec_up, he, g4]

theorem cpl' {z : Od} {q : List Cmd} {N : ℕ} (hz : z < κ) (hq : ∀ c ∈ q, wr N c) {c : Cmd} (hw : wr N c) {s : Od} (hs : s < κ)
    {σ : Od} (h : RU σ c s (cx z q N) ≠ 0) : ∃ σ' < κ, ∃ s' < κ, RU σ' c s (cx z q N) = s' + 1 ∧ RU σ c s (cx z q N) = s' + 1 := by
  obtain ⟨t, _, h2⟩ := RU_snd hq σ c hw s h
  obtain ⟨σ', g1, s', g2, g3, g4⟩ := cpl hκ hz hq h2 hw s hs rfl
  exact ⟨σ', g1, s', g2, g3, by rw [RU_eq h (by rw [g3]; simp : RU σ' c s (cx z q N) ≠ 0), g3]⟩

theorem cplLP {z : Od} {q : List Cmd} {N : ℕ} (hz : z < κ) (hq : ∀ c ∈ q, wr N c) {c : Cmd} (hw : wr N c) {i : ℕ} (hi : i < N) {s : Od} (hs : s < κ)
    {σ β : Od} (hβ : β < κ) (h : LP σ β c i s (cx z q N) ≠ 0) : ∃ σ' < κ, ∃ s' < κ, LP σ' β c i s (cx z q N) = s' + 1 ∧ LP σ β c i s (cx z q N) = s' + 1 := by
  obtain ⟨_, h2, h3, h4⟩ := LP_snd hi hw (RU_snd hq σ c hw) h
  obtain ⟨σ', g1, s', g2, g3, g4⟩ := loopcpl hκ hz hq hi hw hβ hs (S := fun β => dec (opred (LP σ β c i s (cx z q N)))) h2
    (fun β hβ t ht hte => cpl hκ hz hq (h3 β hβ) hw t ht hte) h4 β le_rfl
  exact ⟨σ', g1, s', g2, g3, by rw [LP_eq h (by rw [g3]; simp : LP σ' β c i s (cx z q N) ≠ 0), g3]⟩
end

/-! naming ordinals -/
noncomputable def GG (ξ ρ σ α : Od) : Od := O 5 (pr ξ (pr ρ (pr σ α)))
noncomputable def VL (t ρ π : Od) : Od := O 6 (pr t (pr ρ π))
noncomputable def WW (t ρ : Od) : Od := O 7 (pr t ρ)
noncomputable def rh (t : Od) : Od := l (r (r (r (r t))))

theorem G_le {ξ ρ σ α : Od} (h : ρ ≤ α) : GG ξ ρ σ α = ξ + 1 := by
  unfold GG; rw [Oe 5 (by decide)]; simp [B, gB, not_lt.2 h]
theorem G_gt {ξ ρ σ α t : Od} (h : α < ρ) (ht : fnd σ (fun t => WW t ρ) = t) : GG ξ ρ σ α =
    if t < σ then (if rh t < ρ then (if GG (l ξ) (rh t) σ α = 0 then 0 else
      if opred (GG (l ξ) (rh t) σ α) < rh t then
        (if VL t ρ (opred (GG (l ξ) (rh t) σ α)) < ρ then
          (if l (r ξ) = 0 then VL t ρ (opred (GG (l ξ) (rh t) σ α)) + 1 else GG (r (r ξ)) (VL t ρ (opred (GG (l ξ) (rh t) σ α))) σ α) else 0)
      else 0) else 0) else 0 := by
  subst ht
  unfold GG; rw [Oe 5 (by decide)]
  simp only [B, gB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_find, ev_call, ev_P, ev_ifz, ev_D, ev_S, ev_num, u10, update_self, if_pos h, Nat.cast_zero]
  rfl
theorem WW_ne {t ρ : Od} : WW t ρ ≠ 0 ↔ rh t < ρ ∧ (∀ π < rh t, VL t ρ π < ρ) ∧ ∀ δ < ρ, ∃ π < rh t, δ ≤ VL t ρ π := by
  have h21 : ∀ (σ : State) (i j : Od), update (update σ 1 i) 2 j 1 = i := by intros; simp
  have e : WW t ρ = if rh t < ρ then (if fnd (rh t) (fun π => if VL t ρ π < ρ then 0 else 1) < rh t then 0 else
    if fnd ρ (fun δ => if fnd (rh t) (fun π => if VL t ρ π < δ then 0 else 1) < rh t then 0 else 1) < ρ then 0 else 1) else 0 := by
    unfold WW; rw [Oe 7 (by decide)]
    simp only [B, wB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_find, ev_call, ev_P, ev_nlt, ev_num, u10, u20, h21, update_self, Nat.cast_zero, Nat.cast_one]
    rfl
  rw [e]
  by_cases h1 : rh t < ρ
  swap
  · simp [h1]
  by_cases h2 : ∀ π < rh t, VL t ρ π < ρ
  swap
  · rw [if_pos h1, if_pos (fnd_lt.2 (by
      push Not at h2; obtain ⟨π, h3, h4⟩ := h2; exact ⟨π, h3, by simp [not_lt.2 h4]⟩))]
    simp [h2]
  rw [if_pos h1, if_neg (fun h => fnd_spec h (by simp [h2 _ h]))]
  constructor
  · intro h
    refine ⟨h1, h2, fun δ hδ => ?_⟩
    by_contra hc
    push Not at hc
    apply h
    rw [if_pos (fnd_lt.2 ⟨δ, hδ, ?_⟩)]
    rw [if_neg (fun h => fnd_spec h (by simp [hc _ h]))]; simp
  · rintro ⟨_, _, h⟩
    rw [if_neg]; · simp
    intro h'
    apply fnd_spec h'
    obtain ⟨π, h3, h4⟩ := h _ h'
    rw [if_pos (fnd_lt.2 ⟨π, h3, by simp [not_lt.2 h4]⟩)]

theorem G_mono {σ σ' α : Od} (hh : σ ≤ σ') : ∀ ρ ξ, GG ξ ρ σ α ≠ 0 → GG ξ ρ σ' α = GG ξ ρ σ α := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | _ ρ ih =>
  intro ξ h
  rcases le_or_gt ρ α with h0 | h0
  · rw [G_le h0, G_le h0]
  rw [G_gt h0 rfl] at h
  rw [G_gt (σ := σ) h0 rfl]
  set t := fnd σ (fun t => WW t ρ) with ht
  split_ifs at h with h1 h2 h3 h4 h5 h6
  all_goals try exact absurd rfl h
  all_goals
    have e : fnd σ' (fun t => WW t ρ) = t := fnd_eq_of (h1.trans_le hh) (fnd_spec h1) fun j hj => fnd_min (b := σ) (u := fun t => WW t ρ) hj
    rw [G_gt h0 e, if_pos (h1.trans_le hh), if_pos h1, if_pos h2, if_pos h2, ih _ h2 _ h3, if_neg h3, if_neg h3, if_pos h4, if_pos h4, if_pos h5, if_pos h5]
  · rw [if_pos h6, if_pos h6]
  · rw [if_neg h6, if_neg h6]; exact ih _ h5 _ h

theorem G_cont {κ α : Od} (h1κ : ∀ x < κ, x + 1 < κ) (h0κ : 0 < κ) : ∀ ρ ξ, GG ξ ρ κ α ≠ 0 → ∃ σ < κ, GG ξ ρ σ α = GG ξ ρ κ α := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | _ ρ ih =>
  intro ξ h
  rcases le_or_gt ρ α with h0 | h0
  · exact ⟨0, h0κ, by rw [G_le h0, G_le h0]⟩
  rw [G_gt h0 rfl] at h
  rw [G_gt (σ := κ) h0 rfl]
  set t := fnd κ (fun t => WW t ρ) with ht
  have e : ∀ σ, t < σ → t < κ → fnd σ (fun t => WW t ρ) = t := fun σ h h1 => fnd_eq_of h (fnd_spec h1) fun j hj => fnd_min (b := κ) (u := fun t => WW t ρ) hj
  split_ifs at h with h1 h2 h3 h4 h5 h6
  all_goals try exact absurd rfl h
  · obtain ⟨σ1, k1, k2⟩ := ih _ h2 _ h3
    have hσ : max (t + 1) σ1 < κ := max_lt (h1κ _ h1) k1
    have ht' : t < max (t + 1) σ1 := lt_of_lt_of_le (by simp) (le_max_left _ _)
    have k3 := G_mono (le_max_right (t+1) σ1) _ _ (by rw [k2]; exact h3)
    refine ⟨_, hσ, ?_⟩
    rw [G_gt h0 (e _ ht' h1), if_pos ht', if_pos h1, k3, k2]; simp [h2, h3, h4, h5, h6]
  · obtain ⟨σ1, k1, k2⟩ := ih _ h2 _ h3
    obtain ⟨σ2, k4, k5⟩ := ih _ h5 _ h
    have hσ : max (max (t + 1) σ1) σ2 < κ := max_lt (max_lt (h1κ _ h1) k1) k4
    have ht' : t < max (max (t + 1) σ1) σ2 := lt_of_lt_of_le (by simp) ((le_max_left _ _).trans (le_max_left _ _))
    have k3 := G_mono ((le_max_right (t+1) σ1).trans (le_max_left _ σ2)) _ _ (by rw [k2]; exact h3)
    have k6 := G_mono (le_max_right (max (t+1) σ1) σ2) _ _ (by rw [k5]; exact h)
    refine ⟨_, hσ, ?_⟩
    rw [G_gt h0 (e _ ht' h1), if_pos ht', if_pos h1, k3, k2]; simp [h2, h3, h4, h5, h6, k6, k5]

noncomputable def encL : List Od → Od
  | [] => 0
  | a :: q => pr a (encL q)
theorem dec_encL (q : List Od) : dec (encL q) = initState q := by
  induction q with
  | nil => funext j; have := dec_le 0 j; simpa [encL, initState] using this
  | cons c q ih =>
    funext j
    cases j with
    | zero => simp [encL, dec_zero, initState]
    | succ j => rw [dec_succ, encL, r_pr, ih]; simp [initState]
theorem wr_mono {N N' : ℕ} (h : N ≤ N') : ∀ c, wr N c → wr N' c
  | .const _ _, hw => lt_of_lt_of_le hw h
  | .op _ _ _ _, hw => lt_of_lt_of_le hw h
  | .seq c d, hw => ⟨wr_mono h c hw.1, wr_mono h d hw.2⟩
  | .ifLt _ _ c d, hw => ⟨wr_mono h c hw.1, wr_mono h d hw.2⟩
  | .forLoop _ _ c, hw => ⟨lt_of_lt_of_le hw.1 h, wr_mono h c hw.2⟩
  | .lamLoop _ _ c, hw => ⟨lt_of_lt_of_le hw.1 h, wr_mono h c hw.2⟩
  | .call _ _ _, hw => lt_of_lt_of_le hw h
theorem ex_wr : ∀ c, ∃ N, wr N c
  | .const x _ => ⟨x + 1, Nat.lt_succ_self x⟩
  | .op _ x _ _ => ⟨x + 1, Nat.lt_succ_self x⟩
  | .seq c d => by
      obtain ⟨a, ha⟩ := ex_wr c; obtain ⟨b, hb⟩ := ex_wr d
      exact ⟨max a b, wr_mono (le_max_left _ _) c ha, wr_mono (le_max_right _ _) d hb⟩
  | .ifLt _ _ c d => by
      obtain ⟨a, ha⟩ := ex_wr c; obtain ⟨b, hb⟩ := ex_wr d
      exact ⟨max a b, wr_mono (le_max_left _ _) c ha, wr_mono (le_max_right _ _) d hb⟩
  | .forLoop i _ c => by
      obtain ⟨a, ha⟩ := ex_wr c
      exact ⟨max a (i+1), lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _), wr_mono (le_max_left _ _) c ha⟩
  | .lamLoop i _ c => by
      obtain ⟨a, ha⟩ := ex_wr c
      exact ⟨max a (i+1), lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _), wr_mono (le_max_left _ _) c ha⟩
  | .call x _ _ => ⟨x + 1, Nat.lt_succ_self x⟩
theorem ex_wrP (q : List Cmd) : ∃ N, ∀ c ∈ q, wr N c := by
  induction q with
  | nil => exact ⟨0, by simp⟩
  | cons c q ih =>
    obtain ⟨a, ha⟩ := ex_wr c; obtain ⟨b, hb⟩ := ih
    refine ⟨max a b, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | h
    · exact wr_mono (le_max_left _ _) _ ha
    · exact wr_mono (le_max_right _ _) _ (hb d h)

theorem VL_eq (σ ρ ρ' p π : Od) (bd : Cmd) (q : List Cmd) (N : ℕ) {s' : Od} (h : RU σ bd (pr π p) (cx ρ q N) = s' + 1) :
    VL (pr σ (pr (enc bd) (pr (encP q) (pr N (pr ρ' p))))) ρ π = dec s' 0 := by
  unfold VL; rw [Oe 6 (by decide)]
  unfold RU cx at h
  simp [B, valB, h, dec]

theorem W_ex {κ ρ : Od} (hκ : RecReg κ) (hρ : ρ < κ) (hω : Ordinal.omega0 ≤ ρ) (hn : ¬ RecReg ρ) : ∃ t < κ, WW t ρ ≠ 0 := by
  have h0 : (0 : Od) < ρ := lt_of_lt_of_le Ordinal.omega0_pos hω
  have hn' : ∃ (P : List Cmd) (f : ℕ) (ps : List Od) (ρ' : Od) (g : Od → Od), ρ' < ρ ∧ (∀ p ∈ ps, p < ρ) ∧
      (∀ π < ρ', g π < ρ ∧ Computes ρ P f (π :: ps) (g π)) ∧ ∀ δ < ρ, ∃ π < ρ', δ ≤ g π := by
    by_contra hc
    apply hn
    refine ⟨hω, fun P f ps ρ' g h1 h2 h3 => ?_⟩
    by_contra hc'
    apply hc
    refine ⟨P, f, ps, ρ', g, h1, h2, h3, fun δ hδ => ?_⟩
    by_contra hc''
    push Not at hc''
    exact hc' ⟨δ, hδ, hc''⟩
  obtain ⟨P, f, ps, ρ', g, h1, h2, h3, h4⟩ := hn'
  have hp : encL ps < κ := by
    clear h3 h4
    induction ps with
    | nil => exact kpos hκ
    | cons a q ih => exact cp' hκ ((h2 a (by simp)).trans hρ) (ih fun p hp => h2 p (by simp [hp]))
  obtain ⟨π0, h5, _⟩ := h4 0 h0
  obtain ⟨bd, _, hbd, _, _⟩ := (h3 π0 h5).2
  obtain ⟨N, hN⟩ := ex_wrP P
  have hw := hN bd (List.mem_of_getElem? hbd)
  have h6 : ∀ π < ρ', ∃ σ < κ, ∃ s' < κ, RU σ bd (pr π (encL ps)) (cx ρ P N) = s' + 1 ∧ dec s' 0 = g π := by
    intro π hπ
    obtain ⟨_, bd', τ, k1, k2, k3⟩ := h3 π hπ
    rw [hbd] at k1; cases k1
    obtain ⟨σ, g1, s', g2, g3, g4⟩ := cpl hκ hρ hN k2 hw (encL (π :: ps)) (cp' hκ (hπ.trans (h1.trans hρ)) hp) (dec_encL _)
    exact ⟨σ, g1, s', g2, g3, by rw [g4, k3]⟩
  have h20 : ∀ σ π, O 20 (pr σ (pr π (pr (enc bd) (pr (encL ps) (cx ρ P N))))) = RU σ bd (pr π (encL ps)) (cx ρ P N) := fun σ π => O20 _ _ _ _ _
  obtain ⟨δ, h7, h8⟩ := REG hκ (f1 := 20) (f2 := 14) (by decide) (by decide) (h1.trans hρ) (p := pr (enc bd) (pr (encL ps) (cx ρ P N)))
    (cp' hκ (cenc hκ bd) (cp' hκ hp (ccx hκ hρ P N))) (fun π hπ => by
      obtain ⟨σ, g1, s', g2, g3, g4⟩ := h6 π hπ
      exact ⟨σ, g1, by rw [h20, g3]; simp⟩) (fun π hπ j hj _ _ => by rw [O14, l_pr]; exact hj)
  have h9 : ∀ π < ρ', VL (pr δ (pr (enc bd) (pr (encP P) (pr N (pr ρ' (encL ps)))))) ρ π = g π := by
    intro π hπ
    obtain ⟨σ, g1, s', g2, g3, g4⟩ := h6 π hπ
    have k4 : fnd κ (fun j => O 20 (pr j (pr π (pr (enc bd) (pr (encL ps) (cx ρ P N)))))) < κ := fnd_lt.2 ⟨σ, g1, by rw [h20, g3]; simp⟩
    have k5 := h8 π hπ _ k4 (fnd_spec k4) (fun j hj => fnd_min (b := κ) (u := (fun j => O 20 (pr j (pr π (pr (enc bd) (pr (encL ps) (cx ρ P N))))))) hj)
    rw [O14, l_pr] at k5
    have k6 := fnd_spec k4
    simp only [h20] at k5 k6
    have k7 := RU_mono k5.le _ _ k6
    rw [← g4]
    apply VL_eq
    rw [k7, RU_eq k6 (by rw [g3]; simp : RU σ bd (pr π (encL ps)) (cx ρ P N) ≠ 0), g3]
  refine ⟨pr δ (pr (enc bd) (pr (encP P) (pr N (pr ρ' (encL ps))))), ?_, ?_⟩
  · exact cp' hκ h7 (cp' hκ (cenc hκ bd) (cp' hκ (cencP hκ P) (cp' hκ (natlt hκ N) (cp' hκ (h1.trans hρ) hp))))
  · have e : rh (pr δ (pr (enc bd) (pr (encP P) (pr N (pr ρ' (encL ps)))))) = ρ' := by simp [rh]
    rw [WW_ne, e]
    refine ⟨h1, fun π hπ => by rw [h9 π hπ]; exact (h3 π hπ).1, fun δ' hδ' => ?_⟩
    obtain ⟨π, k1, k2⟩ := h4 δ' hδ'
    exact ⟨π, k1, by rw [h9 π k1]; exact k2⟩

theorem G_surj {κ α : Od} (hκ : RecReg κ) (hα : Ordinal.omega0 ≤ α) (hpr : ∀ a < α, ∀ b < α, pr a b < α)
    (hn : ∀ ρ, α < ρ → ρ < κ → ¬ RecReg ρ) : ∀ ρ < κ, ∀ β < ρ, ∃ ξ < α, GG ξ ρ κ α = β + 1 := by
  intro ρ
  have h0 : (0 : Od) < α := lt_of_lt_of_le Ordinal.omega0_pos hα
  have h1' : (1 : Od) < α := lt_of_lt_of_le Ordinal.one_lt_omega0 hα
  induction ρ using WellFoundedLT.induction with
  | _ ρ ih =>
  intro hρ β hβ
  rcases le_or_gt ρ α with h | h
  · exact ⟨β, hβ.trans_le h, G_le h⟩
  obtain ⟨t, h1, h2⟩ := W_ex hκ hρ (hα.trans h.le) (hn ρ h hρ)
  have ht : fnd κ (fun t => WW t ρ) < κ := fnd_lt.2 ⟨t, h1, h2⟩
  obtain ⟨k1, k2, k3⟩ := WW_ne.1 (fnd_spec (b := κ) (u := fun t => WW t ρ) ht)
  set t' := fnd κ (fun t => WW t ρ) with ht'
  obtain ⟨π, hπ, hv⟩ := k3 β hβ
  obtain ⟨ξ1, j1, j2⟩ := ih _ k1 (k1.trans hρ) π hπ
  rcases hv.lt_or_eq with hv | hv
  · obtain ⟨ξ3, j3, j4⟩ := ih _ (k2 π hπ) ((k2 π hπ).trans hρ) β hv
    refine ⟨pr ξ1 (pr 1 ξ3), hpr _ j1 _ (hpr _ h1' _ j3), ?_⟩
    rw [G_gt h ht'.symm]; simp [ht, k1, j2, hπ, k2 π hπ, j4]
  · refine ⟨pr ξ1 (pr 0 0), hpr _ j1 _ (hpr _ h0 _ h0), ?_⟩
    rw [G_gt h ht'.symm]; simp [ht, k1, j2, hπ, k2 π hπ, hv]
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P

noncomputable def CH (ξ σ α : Od) (c : Cmd) (s x : Od) : Od := O 8 (pr ξ (pr σ (pr α (pr (enc c) (pr s x)))))

theorem CH_const (ξ σ α s x y n) : CH ξ σ α (.const y n) s x = 0 := by
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt]; norm_num
theorem CH_op (ξ σ α s x o y a b) : CH ξ σ α (.op o y a b) s x = 0 := by
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt]; norm_num
theorem CH_seq (ξ σ α s x c d) : CH ξ σ α (.seq c d) s x = if ξ = 0 then pr (enc c) s + 1 else
    if RU σ c s x = 0 then 0 else pr (enc d) (opred (RU σ c s x)) + 1 := by
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, ev_ifz, ev_call, ev_P, ev_S, ev_D]; norm_num; rfl
theorem CH_if (ξ σ α s x) (a b : ℕ) (c d) : CH ξ σ α (.ifLt a b c d) s x = if dec s a < dec s b then pr (enc c) s + 1 else pr (enc d) s + 1 := by
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, ev_ifz, ev_call, ev_P, ev_S, ev_D]; norm_num; rfl
theorem CH_for (ξ σ α s x) (i y : ℕ) (c) : CH ξ σ α (.forLoop i y c) s x =
    if GG ξ (dec s y) σ α = 0 then 0 else if opred (GG ξ (dec s y) σ α) < dec s y then
      (if LP σ (opred (GG ξ (dec s y) σ α)) c i s x = 0 then 0 else
        pr (enc c) (O 1 (pr i (pr (opred (GG ξ (dec s y) σ α)) (opred (LP σ (opred (GG ξ (dec s y) σ α)) c i s x))))) + 1) else 0 := by
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, ev_ifz, ev_call, ev_P, ev_S, ev_D]; norm_num; rfl
theorem CH_lam (ξ σ α s x) (i w : ℕ) (c) : CH ξ σ α (.lamLoop i w c) s x = pr (enc (.lamLoop i w c)) s + 1 := by
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, ev_ifz, ev_call, ev_P, ev_S, ev_D]; norm_num
theorem CH_none (ξ σ α s z N : Od) (x f y : ℕ) (q : List Cmd) (h : q[f]? = none) :
    CH ξ σ α (.call x f y) s (pr z (pr (encP q) N)) = pr (enc (.call x f y)) s + 1 := by
  have := dec_encP q f; rw [h] at this; simp only [dec] at this
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, ev_ifz, ev_call, ev_P, ev_S, ev_D, this]; norm_num
theorem CH_some (ξ σ α s z N : Od) (x f y : ℕ) (q : List Cmd) (bd) (h : q[f]? = some bd) :
    CH ξ σ α (.call x f y) s (pr z (pr (encP q) N)) = pr (enc bd) (pr (dec s y) 0) + 1 := by
  have := dec_encP q f; rw [h] at this; simp only [dec] at this
  unfold CH; rw [Oe 8 (by decide), enc]
  simp only [B, chB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, Nat.cast_lt, ev_ifz, ev_call, ev_P, ev_S, ev_D, this, opred_succ]; norm_num; rfl

noncomputable def ND (q σ α c s x : Od) : Od := O 9 (pr q (pr σ (pr α (pr c (pr s x)))))
theorem ND_0 (σ α c s x) : ND 0 σ α c s x = pr c s + 1 := by
  unfold ND; rw [Oe 9 (by decide)]; simp [B, ndB]
theorem ND_ne (q σ α c s x : Od) (h : q ≠ 0) : ND q σ α c s x = if l (opred q) < q then (if ND (l (opred q)) σ α c s x = 0 then 0 else
    O 8 (pr (r (opred q)) (pr σ (pr α (pr (l (opred (ND (l (opred q)) σ α c s x))) (pr (r (opred (ND (l (opred q)) σ α c s x))) x)))))) else 0 := by
  unfold ND; rw [Oe 9 (by decide)]; simp [B, ndB, h]
theorem ND_S (q ξ σ α c0 s0 x s : Od) (c : Cmd) (h : ND q σ α c0 s0 x = pr (enc c) s + 1) : ND (pr q ξ + 1) σ α c0 s0 x = CH ξ σ α c s x := by
  rw [ND_ne _ _ _ _ _ _ (by simp)]
  simp [h, CH]
  intro h'
  exact absurd (le_pr_left q ξ) (not_le.2 h')

noncomputable def KK (q κ' γ c s x : Od) : Od := O 10 (pr q (pr κ' (pr γ (pr c (pr s x)))))
theorem KK_eq (q κ' γ c s x : Od) : KK q κ' γ c s x = if ND q κ' γ c s x = 0 then 0 else
    if O 2 (pr κ' (pr (l (opred (ND q κ' γ c s x))) (pr (r (opred (ND q κ' γ c s x))) x))) = 0 then 1 else 0 := by
  unfold KK ND; rw [Oe 10 (by decide)]; simp [B, kB]
theorem cert_ne (σ α κ' γ s' c s x : Od) : O 11 (pr (pr σ (pr α (pr κ' (pr γ s')))) (pr c (pr s x))) ≠ 0 ↔
    γ ≠ 0 ∧ KK 0 κ' γ c s' x ≠ 0 ∧ ∀ q < γ, KK q κ' γ c s' x ≠ 0 → ND q σ α c s x ≠ 0 ∧
      ∃ ξ < γ, pr q ξ + 1 < γ ∧ KK (pr q ξ + 1) κ' γ c s' x ≠ 0 := by
  have h21 : ∀ (σ : State) (i j : Od), update (update σ 1 i) 2 j 1 = i := by intros; simp
  have e : O 11 (pr (pr σ (pr α (pr κ' (pr γ s')))) (pr c (pr s x))) = if γ = 0 then 0 else if KK 0 κ' γ c s' x = 0 then 0 else
      if fnd γ (fun q => if KK q κ' γ c s' x = 0 then 0 else if ND q σ α c s x = 0 then 1 else
        if fnd γ (fun ξ => if pr q ξ + 1 < γ then KK (pr q ξ + 1) κ' γ c s' x else 0) < γ then 0 else 1) < γ then 0 else 1 := by
    rw [Oe 11 (by decide)]
    simp only [B, certB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_find, ev_call, ev_P, ev_num, u10, u20, h21, update_self, Nat.cast_zero, Nat.cast_one, ev_ifz, ev_S]
    rfl
  rw [e]
  by_cases h1 : γ = 0
  · simp [h1]
  by_cases h2 : KK 0 κ' γ c s' x = 0
  · simp [h2]
  rw [if_neg h1, if_neg h2]
  constructor
  · intro h
    refine ⟨h1, h2, fun q hq hK => ?_⟩
    have h3 : ¬ fnd γ (fun q => if KK q κ' γ c s' x = 0 then 0 else if ND q σ α c s x = 0 then 1 else
        if fnd γ (fun ξ => if pr q ξ + 1 < γ then KK (pr q ξ + 1) κ' γ c s' x else 0) < γ then 0 else 1) < γ := fun h' => h (if_pos h')
    rw [fnd_lt] at h3
    push Not at h3
    have h4 := h3 q hq
    rw [if_neg hK] at h4
    by_cases h5 : ND q σ α c s x = 0
    · simp [h5] at h4
    refine ⟨h5, ?_⟩
    rw [if_neg h5] at h4
    by_cases h6 : fnd γ (fun ξ => if pr q ξ + 1 < γ then KK (pr q ξ + 1) κ' γ c s' x else 0) < γ
    · obtain ⟨ξ, h7, h8⟩ := fnd_lt.1 h6
      by_cases h9 : pr q ξ + 1 < γ
      · exact ⟨ξ, h7, h9, by simpa [h9] using h8⟩
      · simp [h9] at h8
    · simp [h6] at h4
  · rintro ⟨_, _, h⟩
    rw [if_neg]
    · simp
    intro h'
    apply fnd_spec h'
    set q := fnd γ (fun q => if KK q κ' γ c s' x = 0 then 0 else if ND q σ α c s x = 0 then 1 else
        if fnd γ (fun ξ => if pr q ξ + 1 < γ then KK (pr q ξ + 1) κ' γ c s' x else 0) < γ then 0 else 1)
    by_cases h3 : KK q κ' γ c s' x = 0
    · simp [h3]
    obtain ⟨h4, ξ, h5, h6, h7⟩ := h q h' h3
    have h8 : fnd γ (fun ξ => if pr q ξ + 1 < γ then KK (pr q ξ + 1) κ' γ c s' x else 0) < γ := fnd_lt.2 ⟨ξ, h5, by simpa [h6] using h7⟩
    simp only [if_neg h3, if_neg h4, if_pos h8]

/-- soundness of a divergence certificate -/
theorem cert_snd {q : List Cmd} {N : ℕ} (hq : ∀ c ∈ q, wr N c) {σ α κ' γ s' c0 s0 : Od}
    (hc : O 11 (pr (pr σ (pr α (pr κ' (pr γ s')))) (pr c0 (pr s0 (cx 0 q N)))) ≠ 0) {c : Cmd} {σ0 τ : State} (h : Exec 0 q c σ0 τ) :
    wr N c → ∀ j < γ, ∀ s, KK j κ' γ c0 s' (cx 0 q N) ≠ 0 → ND j σ α c0 s0 (cx 0 q N) = pr (enc c) s + 1 → dec s = σ0 → False := by
  rw [cert_ne] at hc
  obtain ⟨hγ, hK0, hst⟩ := hc
  have step : ∀ (c : Cmd), ∀ j < γ, ∀ s, KK j κ' γ c0 s' (cx 0 q N) ≠ 0 → ND j σ α c0 s0 (cx 0 q N) = pr (enc c) s + 1 →
      ∃ ξ, ∃ j' < γ, KK j' κ' γ c0 s' (cx 0 q N) ≠ 0 ∧ ND j' σ α c0 s0 (cx 0 q N) = CH ξ σ α c s (cx 0 q N) ∧ CH ξ σ α c s (cx 0 q N) ≠ 0 := by
    intro c j hj s h1 h2
    obtain ⟨_, ξ, _, h3, h4⟩ := hst j hj h1
    have h5 := ND_S j ξ σ α c0 s0 (cx 0 q N) s c h2
    exact ⟨ξ, _, h3, h4, h5, by rw [← h5]; exact (hst _ h3 h4).1⟩
  induction h with
  | const x n σ1 =>
    intro _ j hj s h1 h2 _
    obtain ⟨ξ, j', _, _, _, h5⟩ := step _ j hj s h1 h2
    exact h5 (CH_const _ _ _ _ _ _ _)
  | op o x y w σ1 =>
    intro _ j hj s h1 h2 _
    obtain ⟨ξ, j', _, _, _, h5⟩ := step _ j hj s h1 h2
    exact h5 (CH_op _ _ _ _ _ _ _ _ _)
  | @seq c d σ1 σ2 τ hc1 _ ih1 ih2 =>
    intro hw j hj s h1 h2 h3
    obtain ⟨ξ, j', g1, g2, g3, g4⟩ := step _ j hj s h1 h2
    rw [CH_seq] at g3 g4
    split_ifs at g3 g4 with h5 h6
    · exact ih1 hw.1 j' g1 s g2 g3 h3
    · exact g4 rfl
    · obtain ⟨t, k1, k2⟩ := RU_snd hq σ c hw.1 s h6
      rw [k1, opred_succ] at g3
      rw [h3] at k2
      exact ih2 hw.2 j' g1 t g2 g3 (det k2 _ hc1)
  | @ifTrue x y c d σ1 τ hlt _ ih =>
    intro hw j hj s h1 h2 h3
    obtain ⟨ξ, j', g1, g2, g3, g4⟩ := step _ j hj s h1 h2
    rw [CH_if, h3, if_pos hlt] at g3
    exact ih hw.1 j' g1 s g2 g3 h3
  | @ifFalse x y c d σ1 τ hlt _ ih =>
    intro hw j hj s h1 h2 h3
    obtain ⟨ξ, j', g1, g2, g3, g4⟩ := step _ j hj s h1 h2
    rw [CH_if, h3, if_neg hlt] at g3
    exact ih hw.2 j' g1 s g2 g3 h3
  | @forLoop i y c σ1 S h0 hs hl ih =>
    intro hw j hj s h1 h2 h3
    obtain ⟨ξ, j', g1, g2, g3, g4⟩ := step _ j hj s h1 h2
    rw [CH_for] at g3 g4
    split_ifs at g3 g4 with h5 h6 h7
    · exact g4 rfl
    · exact g4 rfl
    · set β := opred (GG ξ (dec s y) σ α)
      obtain ⟨k1, k2, k3, k4⟩ := LP_snd hw.1 hw.2 (RU_snd hq σ c hw.2) h7
      have hb : β < σ1 y := by rw [← h3]; exact h6
      have key := seq_unique (b := β) (s := S) (s' := fun β => dec (opred (LP σ β c i s (cx 0 q N)))) (R := fun β t t' => Exec 0 q c (update t i β) t')
        (by rw [h0, k2, h3]) (fun β' hβ' τ' h' => det (hs β' (hβ'.trans hb)) _ h') k3 (fun β' hβ' => hl β' (hβ'.trans hb.le)) k4 β le_rfl
      exact ih β hb hw.2 j' g1 _ g2 g3 (by rw [dec_up, key])
    · exact g4 rfl
  | lamLoop s θ hθ => exact absurd hθ (by simp)
  | @call x f y bd σ1 τ hf _ ih =>
    intro hw j hj s h1 h2 h3
    obtain ⟨ξ, j', g1, g2, g3, g4⟩ := step _ j hj s h1 h2
    unfold cx at g3
    rw [CH_some _ _ _ _ _ _ _ _ _ _ bd hf] at g3
    exact ih (hq bd (List.mem_of_getElem? hf)) j' g1 _ g2 g3 (by rw [dec_init, h3])

section
variable {κ α : Od} (hκ : RecReg κ) {q : List Cmd} {N : ℕ} (hq : ∀ c ∈ q, wr N c)
include hκ hq

theorem CHc {c : Cmd} (hw : wr N c) {s : Od} (hs : s < κ) {ξ : Od} (h : CH ξ κ α c s (cx 0 q N) ≠ 0) :
    (∃ c' s', CH ξ κ α c s (cx 0 q N) = pr (enc c') s' + 1 ∧ wr N c' ∧ s' < κ) ∧
    ∃ σ < κ, ∀ σ', σ ≤ σ' → CH ξ σ' α c s (cx 0 q N) = CH ξ κ α c s (cx 0 q N) := by
  have h0 := kpos hκ
  cases c with
  | const x n => exact absurd (CH_const _ _ _ _ _ _ _) h
  | op o x y w => exact absurd (CH_op _ _ _ _ _ _ _ _ _) h
  | seq c d =>
    by_cases h5 : ξ = 0
    · simp only [CH_seq, if_pos h5]
      exact ⟨⟨c, s, rfl, hw.1, hs⟩, 0, h0, fun _ _ => trivial⟩
    · simp only [CH_seq, if_neg h5] at h ⊢
      split_ifs at h with h6
      · exact absurd rfl h
      obtain ⟨σ1, k1, s1, k2, k3, k4⟩ := cpl' hκ h0 hq hw.1 hs h6
      rw [k4, opred_succ, if_neg (by simp)]
      refine ⟨⟨d, s1, rfl, hw.2, k2⟩, σ1, k1, fun σ' hσ' => ?_⟩
      rw [RU_mono hσ' c s (by rw [k3]; simp), k3, if_neg (by simp), opred_succ]
  | ifLt a b c d =>
    simp only [CH_if]
    split_ifs
    · exact ⟨⟨c, s, rfl, hw.1, hs⟩, 0, h0, fun _ _ => trivial⟩
    · exact ⟨⟨d, s, rfl, hw.2, hs⟩, 0, h0, fun _ _ => trivial⟩
  | forLoop i y c =>
    simp only [CH_for] at h ⊢
    split_ifs at h with h5 h6 h7
    · exact absurd rfl h
    · exact absurd rfl h
    · have hy : dec s y < κ := (dec_le s y).trans_lt hs
      obtain ⟨σ1, k1, k2⟩ := G_cont (c1 hκ) h0 _ _ h5
      obtain ⟨σ2, k3, s1, k4, k5, k6⟩ := cplLP hκ h0 hq hw.2 hw.1 hs (h6.trans hy) h7
      refine ⟨⟨c, _, by rw [if_neg h5, if_pos h6, if_neg h7], hw.2, cup hκ i (h6.trans hy) (by rw [k6, opred_succ]; exact k4)⟩, max σ1 σ2, max_lt k1 k3, fun σ' hσ' => ?_⟩
      have e1 := G_mono ((le_max_left _ _).trans hσ') _ _ (by rw [k2]; exact h5)
      have e2 := LP_le ((le_max_right _ _).trans hσ') (by rw [k5]; simp : LP σ2 _ c i s (cx 0 q N) ≠ 0)
      rw [e1, k2, e2, k5, k6]
    · exact absurd rfl h
  | lamLoop i w c =>
    simp only [CH_lam]
    exact ⟨⟨_, s, rfl, hw, hs⟩, 0, h0, fun _ _ => trivial⟩
  | call x f y =>
    unfold cx
    cases hf : q[f]? with
    | none =>
      simp only [CH_none _ _ _ _ _ _ _ _ _ _ hf]
      exact ⟨⟨_, s, rfl, hw, hs⟩, 0, h0, fun _ _ => trivial⟩
    | some bd =>
      simp only [CH_some _ _ _ _ _ _ _ _ _ _ bd hf]
      exact ⟨⟨_, _, rfl, hq bd (List.mem_of_getElem? hf), cp' hκ ((dec_le s y).trans_lt hs) h0⟩, 0, h0, fun _ _ => trivial⟩

theorem NDc {c0 : Cmd} (hw : wr N c0) {s0 : Od} (hs : s0 < κ) : ∀ j, ND j κ α (enc c0) s0 (cx 0 q N) ≠ 0 →
    (∃ c' s', ND j κ α (enc c0) s0 (cx 0 q N) = pr (enc c') s' + 1 ∧ wr N c' ∧ s' < κ) ∧
    ∃ σ < κ, ∀ σ', σ ≤ σ' → ND j σ' α (enc c0) s0 (cx 0 q N) = ND j κ α (enc c0) s0 (cx 0 q N) := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  intro h
  by_cases hj : j = 0
  · subst hj; simp only [ND_0]
    exact ⟨⟨c0, s0, rfl, hw, hs⟩, 0, kpos hκ, fun _ _ => trivial⟩
  · simp only [ND_ne _ _ _ _ _ _ hj] at h ⊢
    split_ifs at h with h1 h2
    · exact absurd rfl h
    · obtain ⟨⟨c1', s1, g1, g2, g3⟩, σ1, g4, g5⟩ := ih _ h1 h2
      simp only [if_pos h1]
      rw [if_neg h2] at *
      rw [g1, opred_succ, l_pr, r_pr] at h ⊢
      obtain ⟨⟨c2, s2, k1, k2, k3⟩, σ2, k4, k5⟩ := CHc hκ hq g2 g3 h
      refine ⟨⟨c2, s2, k1, k2, k3⟩, max σ1 σ2, max_lt g4 k4, fun σ' hσ' => ?_⟩
      rw [g5 σ' ((le_max_left _ _).trans hσ'), g1, if_neg (by simp), opred_succ, l_pr, r_pr]
      exact k5 σ' ((le_max_right _ _).trans hσ')
    · exact absurd rfl h

theorem div_iff {c : Cmd} (hw : wr N c) {s : Od} (hs : s < κ) : RU κ c s (cx 0 q N) = 0 ↔ ¬ ∃ τ, Exec 0 q c (dec s) τ := by
  constructor
  · rintro h ⟨τ, h1⟩
    obtain ⟨σ, g1, s', g2, g3, g4⟩ := cpl hκ (kpos hκ) hq h1 hw s hs rfl
    have := RU_mono g1.le c s (by rw [g3]; simp : RU σ c s (cx 0 q N) ≠ 0)
    rw [h, g3] at this; exact absurd this.symm (by simp)
  · intro h
    by_contra hc
    obtain ⟨t, _, h2⟩ := RU_snd hq κ c hw s hc
    exact h ⟨_, h2⟩

theorem child_ex (hα0 : 1 < α) (hG : ∀ ρ < κ, ∀ β < ρ, ∃ ξ < α, GG ξ ρ κ α = β + 1) {c : Cmd} (hw : wr N c) {s : Od} (hs : s < κ)
    (hd : ¬ ∃ τ, Exec 0 q c (dec s) τ) :
    ∃ ξ < α, ∃ c' s', CH ξ κ α c s (cx 0 q N) = pr (enc c') s' + 1 ∧ wr N c' ∧ s' < κ ∧ ¬ ∃ τ, Exec 0 q c' (dec s') τ := by
  have h0 := kpos hκ
  have hα1 : 0 < α := lt_trans (by simp) hα0
  cases c with
  | const x n => exact absurd ⟨_, Exec.const _ _ _⟩ hd
  | op o x y w => exact absurd ⟨_, Exec.op _ _ _ _ _⟩ hd
  | seq c d =>
    by_cases h1 : ∃ τ, Exec 0 q c (dec s) τ
    · refine ⟨1, hα0, ?_⟩
      have h2 : RU κ c s (cx 0 q N) ≠ 0 := fun h => (div_iff hκ hq hw.1 hs).1 h h1
      obtain ⟨σ1, k1, s1, k2, k3, k4⟩ := cpl' hκ h0 hq hw.1 hs h2
      refine ⟨d, s1, by rw [CH_seq, if_neg (by simp), if_neg h2, k4, opred_succ], hw.2, k2, ?_⟩
      rintro ⟨τ, h3⟩
      obtain ⟨t, h4, h5⟩ := RU_snd hq κ c hw.1 s h2
      have : t = s1 := by rw [k4] at h4; simpa using h4.symm
      subst this
      exact hd ⟨τ, .seq h5 h3⟩
    · exact ⟨0, hα1, c, s, by rw [CH_seq, if_pos rfl], hw.1, hs, h1⟩
  | ifLt a b c d =>
    by_cases h1 : dec s a < dec s b
    · exact ⟨0, hα1, c, s, by rw [CH_if, if_pos h1], hw.1, hs, fun ⟨τ, h⟩ => hd ⟨τ, .ifTrue h1 h⟩⟩
    · exact ⟨0, hα1, d, s, by rw [CH_if, if_neg h1], hw.2, hs, fun ⟨τ, h⟩ => hd ⟨τ, .ifFalse h1 h⟩⟩
  | forLoop i y c =>
    have hy : dec s y < κ := (dec_le s y).trans_lt hs
    have h1 : ∃ β, β ≤ dec s y ∧ LP κ β c i s (cx 0 q N) = 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨_, k2, k3, k4⟩ := LP_snd hw.1 hw.2 (RU_snd hq κ c hw.2) (hc _ le_rfl)
      exact hd ⟨_, .forLoop (fun β => dec (opred (LP κ β c i s (cx 0 q N)))) k2 k3 k4⟩
    obtain ⟨β, ⟨h2, h3⟩, h4⟩ := wellFounded_lt.has_min {β | β ≤ dec s y ∧ LP κ β c i s (cx 0 q N) = 0} h1
    have h5 : ∀ γ < β, LP κ γ c i s (cx 0 q N) ≠ 0 := fun γ hγ h => h4 γ ⟨hγ.le.trans h2, h⟩ hγ
    rcases zsl β with rfl | ⟨a, rfl⟩ | hl
    · rw [LP0] at h3; exact absurd h3 (by simp)
    · have ha : a < dec s y := lt_of_lt_of_le (by simp) h2
      obtain ⟨ξ, g1, g2⟩ := hG _ hy a ha
      have h6 := h5 a (by simp)
      obtain ⟨σ2, k3, s1, k4, k5, k6⟩ := cplLP hκ h0 hq hw.2 hw.1 hs (ha.trans hy) h6
      have h7 : O 1 (pr i (pr a s1)) < κ := cup hκ i (ha.trans hy) k4
      refine ⟨ξ, g1, c, O 1 (pr i (pr a s1)), ?_, hw.2, h7, ?_⟩
      · rw [CH_for, g2, opred_succ, if_neg (by simp), if_pos ha, if_neg h6, k6, opred_succ]
      · rw [← div_iff hκ hq hw.2 h7]
        rw [LPS, if_neg h6, k6, opred_succ] at h3
        exact h3
    · exfalso
      have := LPlim κ c s 0 (encP q) N i hl h5
      unfold cx at h3; rw [h3] at this; exact absurd this.symm (by simp)
  | lamLoop i w c => exact ⟨0, hα1, _, s, CH_lam _ _ _ _ _ _ _ _, hw, hs, hd⟩
  | call x f y =>
    cases hf : q[f]? with
    | none => exact ⟨0, hα1, _, s, CH_none _ _ _ _ _ _ _ _ _ _ hf, hw, hs, hd⟩
    | some bd =>
      exact ⟨0, hα1, bd, _, CH_some _ _ _ _ _ _ _ _ _ _ bd hf, hq bd (List.mem_of_getElem? hf), cp' hκ ((dec_le s y).trans_lt hs) h0,
        fun ⟨τ, h⟩ => hd ⟨_, .call hf (by rw [← dec_init]; exact h)⟩⟩

theorem KK_zero {c0 : Cmd} (hw : wr N c0) {s0 : Od} (hs : s0 < κ) (hd : ¬ ∃ τ, Exec 0 q c0 (dec s0) τ) :
    KK 0 κ α (enc c0) s0 (cx 0 q N) ≠ 0 := by
  rw [KK_eq, ND_0, if_neg (by simp), opred_succ, l_pr, r_pr]
  have := (div_iff hκ hq hw hs).2 hd
  unfold RU at this; rw [if_pos this]; simp

theorem KK_step (hα0 : 1 < α) (hG : ∀ ρ < κ, ∀ β < ρ, ∃ ξ < α, GG ξ ρ κ α = β + 1) {c0 : Cmd} (hw : wr N c0) {s0 : Od} (hs : s0 < κ) {j : Od}
    (h : KK j κ α (enc c0) s0 (cx 0 q N) ≠ 0) : ND j κ α (enc c0) s0 (cx 0 q N) ≠ 0 ∧ ∃ ξ < α, KK (pr j ξ + 1) κ α (enc c0) s0 (cx 0 q N) ≠ 0 := by
  rw [KK_eq] at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · refine ⟨h1, ?_⟩
    obtain ⟨⟨c, s, g1, g2, g3⟩, _⟩ := NDc hκ hq hw hs j h1
    rw [g1, opred_succ, l_pr, r_pr] at h2
    obtain ⟨ξ, k1, c', s', k2, k3, k4, k5⟩ := child_ex hκ hq hα0 hG g2 g3 ((div_iff hκ hq g2 g3).1 h2)
    refine ⟨ξ, k1, ?_⟩
    rw [KK_eq, ND_S _ _ _ _ _ _ _ _ _ g1, k2, if_neg (by simp), opred_succ, l_pr, r_pr]
    have := (div_iff hκ hq k3 k4).2 k5
    unfold RU at this; rw [if_pos this]; simp
  · exact absurd rfl h
end
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P

theorem onum_inj : Injective onum := by intro a b h; cases a <;> cases b <;> simp [onum] at h ⊢
instance : Countable Op := onum_inj.countable

noncomputable def exc : Ex → List ℕ
  | .var n => [0, n]
  | .num n => [1, n]
  | .op o a b => 2 :: onum o :: (exc a).length :: (exc a ++ exc b)
  | .ite a b c d => 3 :: (exc a).length :: (exc b).length :: (exc c).length :: (exc a ++ (exc b ++ (exc c ++ exc d)))
  | .find n b e => 4 :: n :: (exc b).length :: (exc b ++ exc e)
  | .lims n b e => 5 :: n :: (exc b).length :: (exc b ++ exc e)
  | .call f a => 6 :: f :: exc a
theorem exc_inj : Injective exc := by
  intro a
  induction a with
  | var n => intro b h; cases b <;> simp [exc] at h ⊢; exact h
  | num n => intro b h; cases b <;> simp [exc] at h ⊢; exact h
  | op o a b iha ihb =>
    intro x h; cases x <;> simp only [exc, List.cons.injEq] at h
    all_goals try (simp at h; done)
    obtain ⟨_, h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := List.append_inj h3 h2
    rw [onum_inj h1, iha h4, ihb h5]
  | ite a b c d iha ihb ihc ihd =>
    intro x h; cases x <;> simp only [exc, List.cons.injEq] at h
    all_goals try (simp at h; done)
    obtain ⟨_, h1, h2, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := List.append_inj h4 h1
    obtain ⟨h7, h8⟩ := List.append_inj h6 h2
    obtain ⟨h9, h10⟩ := List.append_inj h8 h3
    rw [iha h5, ihb h7, ihc h9, ihd h10]
  | find n a b iha ihb =>
    intro x h; cases x <;> simp only [exc, List.cons.injEq] at h
    all_goals try (simp at h; done)
    obtain ⟨_, h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := List.append_inj h3 h2
    rw [h1, iha h4, ihb h5]
  | lims n a b iha ihb =>
    intro x h; cases x <;> simp only [exc, List.cons.injEq] at h
    all_goals try (simp at h; done)
    obtain ⟨_, h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := List.append_inj h3 h2
    rw [h1, iha h4, ihb h5]
  | call f a iha =>
    intro x h; cases x <;> simp only [exc, List.cons.injEq] at h
    all_goals try (simp at h; done)
    obtain ⟨_, h1, h2⟩ := h
    rw [h1, iha h2]
instance : Countable Ex := exc_inj.countable

/-! countable closure -/
def Mn {ι : Type} (F : ι → List Od → Od) (S0 : Set Od) : ℕ → Set Od
  | 0 => S0
  | n + 1 => Mn F S0 n ∪ Set.range fun p : ι × List (Mn F S0 n) => F p.1 (p.2.map Subtype.val)
theorem ex_closure {ι : Type} [Countable ι] (F : ι → List Od → Od) (S0 : Set Od) (hS : S0.Countable) :
    ∃ M : Set Od, M.Countable ∧ S0 ⊆ M ∧ ∀ i L, (∀ x ∈ L, x ∈ M) → F i L ∈ M := by
  have hc : ∀ n, (Mn F S0 n).Countable := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      have : Countable (Mn F S0 n) := ih.to_subtype
      exact ih.union (Set.countable_range _)
  have hm : Monotone (Mn F S0) := monotone_nat_of_le_succ fun n => Set.subset_union_left
  refine ⟨⋃ n, Mn F S0 n, Set.countable_iUnion hc, Set.subset_iUnion (Mn F S0) 0, fun i L hL => ?_⟩
  have : ∃ n, ∀ x ∈ L, x ∈ Mn F S0 n := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨n, hn⟩ := ih fun x hx => hL x (by simp [hx])
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.1 (hL a (by simp))
      refine ⟨max n m, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | h
      · exact hm (le_max_right _ _) hm'
      · exact hm (le_max_left _ _) (hn x h)
  obtain ⟨n, hn⟩ := this
  refine Set.mem_iUnion.2 ⟨n + 1, Or.inr ⟨(i, L.attach.map fun x => ⟨x.1, hn x.1 x.2⟩), ?_⟩⟩
  simp [List.map_map, Function.comp_def]

/-! collapse -/
noncomputable def col (M : Set Od) : Od → Od :=
  wellFounded_lt.fix fun o ih => sInf {u : Od | ∀ a, a ∈ M → ∀ h : a < o, ih a h < u}
theorem col_eq' (M : Set Od) (o : Od) : col M o = sInf {u : Od | ∀ a, a ∈ M → a < o → col M a < u} := by
  unfold col; rw [WellFounded.fix_eq]
section
variable {M : Set Od}
theorem col_le (o : Od) : col M o ≤ o := by
  induction o using WellFoundedLT.induction with
  | _ o ih => rw [col_eq']; exact csInf_le' fun a _ h => (ih a h).trans_lt h
theorem col_lt {a o : Od} (ha : a ∈ M) (h : a < o) : col M a < col M o := by
  rw [col_eq' M o]
  exact csInf_mem (s := {u : Od | ∀ a, a ∈ M → a < o → col M a < u}) ⟨o, fun a _ h => (col_le a).trans_lt h⟩ a ha h
theorem col_mono {a b : Od} (h : a ≤ b) : col M a ≤ col M b := by
  rw [col_eq' M a]; exact csInf_le' fun c hc h' => col_lt hc (h'.trans_le h)
theorem col_lt_iff {a b : Od} (ha : a ∈ M) : col M a < col M b ↔ a < b :=
  ⟨fun h => by by_contra hc; exact absurd h (not_lt.2 (col_mono (not_lt.1 hc))), col_lt ha⟩
theorem col_inj {a b : Od} (ha : a ∈ M) (hb : b ∈ M) (h : col M a = col M b) : a = b := by
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (col_lt ha h').ne
  · exact h'
  · exact absurd h (col_lt hb h').ne'
theorem col_surj {o v : Od} (h : v < col M o) : ∃ a ∈ M, a < o ∧ col M a = v := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  have : ∃ a ∈ M, a < o ∧ v ≤ col M a := by
    by_contra hc
    push Not at hc
    rw [col_eq'] at h
    have h5 : v ∈ {u : Od | ∀ a, a ∈ M → a < o → col M a < u} := fun a ha h' => hc a ha h'
    exact absurd (csInf_le' h5) (not_le.2 h)
  obtain ⟨a, h1, h2, h3⟩ := this
  rcases h3.lt_or_eq with h4 | h4
  · obtain ⟨b, g1, g2, g3⟩ := ih a h2 h4
    exact ⟨b, g1, g2.trans h2, g3⟩
  · exact ⟨a, h1, h2, h4.symm⟩
theorem col_eq_of {o v : Od} (h1 : ∀ a ∈ M, a < o → col M a < v) (h2 : ∀ w < v, ∃ a ∈ M, a < o ∧ w = col M a) : col M o = v := by
  apply le_antisymm
  · rw [col_eq']; exact csInf_le' fun a ha h => h1 a ha h
  · refine le_of_forall_lt fun w hw => ?_
    obtain ⟨a, g1, g2, rfl⟩ := h2 w hw
    exact col_lt g1 g2
theorem col_id {o : Od} (h : ∀ a < o, a ∈ M) : col M o = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  exact col_eq_of (fun a _ h' => by rw [ih a h' fun b hb => h b (hb.trans h')]; exact h')
    fun w hw => ⟨w, h w hw, hw, (ih w hw fun b hb => h b (hb.trans hw)).symm⟩

theorem ctb_iff (o : Od) : o < Ordinal.omega 1 ↔ (Set.Iio o).Countable := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_Iio_ordinal, Cardinal.lift_lt_aleph_one]
theorem col_ctb (hM : M.Countable) (o : Od) : col M o < Ordinal.omega 1 := by
  rw [ctb_iff]
  refine (hM.image (col M)).mono fun v hv => ?_
  obtain ⟨a, h1, _, h3⟩ := col_surj hv
  exact ⟨a, h1, h3⟩
end
theorem w1_succ {x : Od} (h : x < Ordinal.omega 1) : x + 1 < Ordinal.omega 1 := by
  rw [ctb_iff] at h ⊢
  refine (h.union (Set.countable_singleton x)).mono fun v hv => ?_
  have hv' : v < x + 1 := hv
  rcases (Order.lt_add_one_iff.1 hv').lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
theorem w1_pr {a b : Od} (ha : a < Ordinal.omega 1) (hb : b < Ordinal.omega 1) : pr a b < Ordinal.omega 1 := by
  have h := w1_succ (max_lt ha hb)
  rw [ctb_iff] at h ⊢
  refine ((h.prod h).image fun p => pr p.1 p.2).mono fun v hv => ?_
  have h1 : gkey (l v, r v) < gkey (a, b) := by rw [← gpair_lt_iff]; simpa [l, r, pr] using hv
  have h2 := gkey_comp h1
  refine ⟨(l v, r v), ⟨?_, ?_⟩, by simp⟩
  · exact Order.lt_add_one_iff.2 ((le_max_left _ _).trans h2)
  · exact Order.lt_add_one_iff.2 ((le_max_right _ _).trans h2)

theorem reg_ex : ∃ κ : Od, Ordinal.omega 1 < κ ∧ RecReg κ := by
  have hr := Cardinal.isRegular_aleph_add_one (1 : Od)
  set c := Cardinal.aleph ((1 : Od) + 1) with hc
  have h1 : Ordinal.omega 1 < c.ord := by
    rw [← Cardinal.ord_aleph]; exact Cardinal.ord_lt_ord.2 (Cardinal.aleph_lt_aleph.2 (by simp))
  refine ⟨c.ord, h1, Ordinal.omega0_lt_omega_one.le.trans h1.le, fun P f ps ρ g hρ _ hg => ?_⟩
  have h2 : Cardinal.mk (g '' Set.Iio ρ) < (Ordinal.lift.{1, 0} c.ord).cof := by
    refine lt_of_le_of_lt Cardinal.mk_image_le ?_
    rw [Cardinal.mk_Iio_ordinal, ← Ordinal.lift_cof, hr.cof_ord, Cardinal.lift_lt]
    exact Cardinal.lt_ord.1 hρ
  refine ⟨_, Ordinal.sSup_add_one_lt_of_lt_cof h2 (by rintro _ ⟨π, hπ, rfl⟩; exact (hg π hπ).1), fun π hπ => ?_⟩
  refine lt_of_lt_of_le (b := g π + 1) (by simp) (le_csSup ⟨c.ord, ?_⟩ ⟨g π, ⟨π, hπ, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨π', hπ', rfl⟩, rfl⟩
  exact Order.add_one_le_of_lt (hg π' hπ').1

/-! Skolem closure -/
def gd (L : List Od) : State := fun n => L.getD n 0
open Classical in
noncomputable def W1 (u : Od → Od) (B : Od) : Od := if h : ∃ δ < B, ∀ γ, δ ≤ γ → γ < B → u γ ≤ olimsup u B then Classical.choose h else 0
open Classical in
noncomputable def W2 (u : Od → Od) (B δ o : Od) : Od := if h : ∃ γ, δ ≤ γ ∧ γ < B ∧ o < u γ then Classical.choose h else 0
open Classical in
noncomputable def en (ξ : Od) (k : ℕ) : Od := if h : ∃ f : ℕ → Od, Set.Iio ξ = Set.range f then Classical.choose h k else 0

structure MM (M : Set Od) : Prop where
  ct : M.Countable
  ev : ∀ e L, (∀ x ∈ L, x ∈ M) → ev O e (gd L) ∈ M
  w1 : ∀ n e L B, (∀ x ∈ L, x ∈ M) → B ∈ M → W1 (fun i => OMA.P.ev O e (update (gd L) n i)) B ∈ M
  w2 : ∀ n e L B δ o, (∀ x ∈ L, x ∈ M) → B ∈ M → δ ∈ M → o ∈ M → W2 (fun i => OMA.P.ev O e (update (gd L) n i)) B δ o ∈ M
  sub : ∀ a b, a ∈ M → b ∈ M → a - b ∈ M
  div : ∀ a b, a ∈ M → b ∈ M → a / b ∈ M
  mod : ∀ a b, a ∈ M → b ∈ M → a % b ∈ M
  en : ∀ ξ k, ξ ∈ M → en ξ k ∈ M

noncomputable def FF : Ex ⊕ ((ℕ × Ex) ⊕ ((ℕ × Ex) ⊕ (Fin 3 ⊕ ℕ))) → List Od → Od
  | .inl e, L => ev O e (gd L)
  | .inr (.inl (n, e)), B :: L => W1 (fun i => ev O e (update (gd L) n i)) B
  | .inr (.inr (.inl (n, e))), B :: δ :: o :: L => W2 (fun i => ev O e (update (gd L) n i)) B δ o
  | .inr (.inr (.inr (.inl 0))), a :: b :: _ => a - b
  | .inr (.inr (.inr (.inl 1))), a :: b :: _ => a / b
  | .inr (.inr (.inr (.inl 2))), a :: b :: _ => a % b
  | .inr (.inr (.inr (.inr k))), ξ :: _ => en ξ k
  | _, _ => 0
theorem MM_ex (S0 : Set Od) (h : S0.Countable) : ∃ M, S0 ⊆ M ∧ MM M := by
  obtain ⟨M, h1, h2, h3⟩ := ex_closure FF S0 h
  refine ⟨M, h2, h1, fun e L hL => h3 (.inl e) L hL, fun n e L B hL hB => h3 (.inr (.inl (n, e))) (B :: L) ?_,
    fun n e L B δ o hL hB hδ ho => h3 (.inr (.inr (.inl (n, e)))) (B :: δ :: o :: L) ?_,
    fun a b ha hb => h3 (.inr (.inr (.inr (.inl 0)))) [a, b] ?_, fun a b ha hb => h3 (.inr (.inr (.inr (.inl 1)))) [a, b] ?_,
    fun a b ha hb => h3 (.inr (.inr (.inr (.inl 2)))) [a, b] ?_, fun ξ k hξ => h3 (.inr (.inr (.inr (.inr k)))) [ξ] ?_⟩
  all_goals intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | h
    exacts [hB, hL x h]
  · rcases hx with rfl | rfl | rfl | h
    exacts [hB, hδ, ho, hL x h]
  · rcases hx with rfl | rfl
    exacts [ha, hb]
  · rcases hx with rfl | rfl
    exacts [ha, hb]
  · rcases hx with rfl | rfl
    exacts [ha, hb]
  · rw [hx]; exact hξ

section
variable {M : Set Od} (hM : MM M)
include hM
theorem mnat (n : ℕ) : (n : Od) ∈ M := hM.ev (.num n) [] (by simp)
theorem mzero : (0 : Od) ∈ M := by simpa using mnat hM 0
theorem mone : (1 : Od) ∈ M := by simpa using mnat hM 1
theorem mop (o : Op) {a b : Od} (ha : a ∈ M) (hb : b ∈ M) : o.val a b ∈ M :=
  hM.ev (.op o (.var 0) (.var 1)) [a, b] (by simp [ha, hb])
theorem mO (f : ℕ) {a : Od} (ha : a ∈ M) : O f a ∈ M := hM.ev (.call f (.var 0)) [a] (by simp [ha])
theorem mpr' {a b : Od} (ha : a ∈ M) (hb : b ∈ M) : pr a b ∈ M := mop hM .pair ha hb
theorem ml {a : Od} (ha : a ∈ M) : l a ∈ M := mop hM .fst ha ha
theorem mr {a : Od} (ha : a ∈ M) : r a ∈ M := mop hM .snd ha ha
theorem ms {a : Od} (ha : a ∈ M) : a + 1 ∈ M := mop hM .succ ha ha
theorem col0 : col M 0 = 0 := by simpa using col_le (M := M) 0
theorem col_ne {a : Od} : col M a = 0 ↔ a = 0 := by
  constructor
  · intro h; by_contra hc
    have := col_lt (mzero hM) (pos_iff_ne_zero.2 hc)
    rw [h] at this; simp at this
  · rintro rfl; exact col0 hM
theorem below {ξ : Od} (hξ : ξ ∈ M) (h : ξ < Ordinal.omega 1) : ∀ a < ξ, a ∈ M := by
  intro a ha
  obtain ⟨f, hf⟩ := ((ctb_iff ξ).1 h).exists_eq_range ⟨a, ha⟩
  have h1 : ∃ f : ℕ → Od, Set.Iio ξ = Set.range f := ⟨f, hf⟩
  have h2 : a ∈ Set.range (Classical.choose h1) := by rw [← Classical.choose_spec h1]; exact ha
  obtain ⟨k, hk⟩ := h2
  have := hM.en ξ k hξ
  unfold en at this; rw [dif_pos h1, hk] at this; exact this
theorem col_self {ξ : Od} (hξ : ξ ∈ M) (h : ξ < Ordinal.omega 1) : col M ξ = ξ := col_id (below hM hξ h)
theorem lt_col_w1 {j : Od} (h : j < col M (Ordinal.omega 1)) : j ∈ M ∧ j < Ordinal.omega 1 := by
  obtain ⟨a, h1, h2, h3⟩ := col_surj h
  rw [col_self hM h1 h2] at h3; subst h3; exact ⟨h1, h2⟩
theorem lt_col_w1' {j : Od} (h : j ∈ M) (h' : j < Ordinal.omega 1) : j < col M (Ordinal.omega 1) := by
  have := col_lt h h'; rwa [col_self hM h h'] at this

theorem col_succ {a : Od} (ha : a ∈ M) : col M (a + 1) = col M a + 1 := by
  refine col_eq_of (fun b _ h => Order.lt_add_one_iff.2 (col_mono (Order.lt_add_one_iff.1 h))) fun w hw => ?_
  rcases (Order.lt_add_one_iff.1 hw).lt_or_eq with h | h
  · obtain ⟨b, h1, h2, h3⟩ := col_surj h
    exact ⟨b, h1, h2.trans (by simp), h3.symm⟩
  · exact ⟨a, ha, by simp, h⟩
theorem col_pred {a : Od} (ha : a ∈ M) : col M (opred a) = opred (col M a) := by
  rcases zsl a with rfl | ⟨b, rfl⟩ | h
  · rw [opred_zero, col0 hM, opred_zero]
  · have hb : b ∈ M := by have := mop hM .pred ha ha; simpa [Op.val] using this
    rw [opred_succ, col_succ hM hb, opred_succ]
  · rw [opred_lim h, opred_lim]
    refine ⟨fun h' => h.1 ((col_ne hM).1 h'), fun w hw => ?_⟩
    obtain ⟨b, h1, h2, rfl⟩ := col_surj hw
    rw [← col_succ hM h1]; exact col_lt (ms hM h1) (h.2 b h2)
theorem col_add {a : Od} (ha : a ∈ M) : ∀ b ∈ M, col M (a + b) = col M a + col M b := by
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
  intro hb
  by_cases h0 : b = 0
  · rw [h0, add_zero, col0 hM, add_zero]
  refine col_eq_of (fun c hc h => ?_) fun w hw => ?_
  · rcases lt_or_ge c a with h1 | h1
    · exact (col_lt hc h1).trans_le le_self_add
    · have h2 := Ordinal.add_sub_cancel_of_le h1
      have h3 : c - a < b := by rw [← h2] at h; simpa using h
      rw [← h2, ih _ h3 (hM.sub _ _ hc ha)]
      have := col_lt (M := M) (hM.sub _ _ hc ha) h3
      simpa using this
  · rcases lt_or_ge w (col M a) with h1 | h1
    · obtain ⟨c, h2, h3, h4⟩ := col_surj h1
      exact ⟨c, h2, h3.trans_le le_self_add, h4.symm⟩
    · have h2 := Ordinal.add_sub_cancel_of_le h1
      have h3 : w - col M a < col M b := by rw [← h2] at hw; simpa using hw
      obtain ⟨d, h4, h5, h6⟩ := col_surj h3
      refine ⟨a + d, mop hM .add ha h4, by simpa using h5, ?_⟩
      rw [ih d h5 h4, h6, h2]
theorem col_mul {a : Od} (ha : a ∈ M) : ∀ b ∈ M, col M (a * b) = col M a * col M b := by
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
  intro hb
  by_cases h0 : a = 0
  · rw [h0, zero_mul, col0 hM, zero_mul]
  have h0' : col M a ≠ 0 := fun h => h0 ((col_ne hM).1 h)
  refine col_eq_of (fun c hc h => ?_) fun w hw => ?_
  · have h1 : c / a < b := (Ordinal.lt_mul_iff_div_lt h0).1 h
    have h2 := hM.div _ _ hc ha
    have h3 := hM.mod _ _ hc ha
    have h4 := Ordinal.mod_lt c h0
    rw [← Ordinal.div_add_mod c a, col_add hM (show a * (c / a) ∈ M from mop hM .mul ha h2) _ h3, ih _ h1 h2]
    calc col M a * col M (c / a) + col M (c % a) < col M a * col M (c / a) + col M a := by
          have := col_lt (M := M) h3 h4; simpa using this
      _ = col M a * (col M (c / a) + 1) := by rw [mul_add, mul_one]
      _ ≤ col M a * col M b := by gcongr; exact Order.add_one_le_of_lt (col_lt h2 h1)
  · have h1 : w / col M a < col M b := (Ordinal.lt_mul_iff_div_lt h0').1 hw
    obtain ⟨d, h2, h3, h4⟩ := col_surj h1
    obtain ⟨e, h5, h6, h7⟩ := col_surj (Ordinal.mod_lt w h0')
    refine ⟨a * d + e, mop hM .add (mop hM .mul ha h2) h5, ?_, ?_⟩
    · calc a * d + e < a * d + a := by simpa using h6
        _ = a * (d + 1) := by rw [mul_add, mul_one]
        _ ≤ a * b := by gcongr; exact Order.add_one_le_of_lt h3
    · rw [col_add hM (show a * d ∈ M from mop hM .mul ha h2) _ h5, ih d h3 h2, h4, h7, Ordinal.div_add_mod]
theorem col_max (a b : Od) : col M (max a b) = max (col M a) (col M b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (col_mono h)]
  · rw [max_eq_left h, max_eq_left (col_mono h)]
theorem col_gkey {a b c d : Od} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) :
    gkey (col M a, col M b) < gkey (col M c, col M d) ↔ gkey (a, b) < gkey (c, d) := by
  have h1 : max a b ∈ M := by rcases max_choice a b with h | h <;> rw [h] <;> assumption
  have h2 : max c d ∈ M := by rcases max_choice c d with h | h <;> rw [h] <;> assumption
  have e1 : col M a = col M c ↔ a = c := ⟨col_inj ha hc, fun h => by rw [h]⟩
  have e2 : col M (max a b) = col M (max c d) ↔ max a b = max c d := ⟨col_inj h1 h2, fun h => by rw [h]⟩
  rw [gkey_lt, gkey_lt]
  simp only
  rw [← col_max hM, ← col_max hM, col_lt_iff h1, e2, col_lt_iff ha, e1, col_lt_iff hb]
theorem col_pr : ∀ p : Od × Od, p.1 ∈ M → p.2 ∈ M → col M (gpair p) = gpair (col M p.1, col M p.2) := by
  intro p
  induction p using (InvImage.wf gkey wellFounded_lt).induction with
  | _ p ih =>
  obtain ⟨a, b⟩ := p
  intro ha hb
  refine col_eq_of (fun c hc h => ?_) fun w hw => ?_
  · have h1 : gkey (l c, r c) < gkey (a, b) := by rw [← gpair_lt_iff]; simpa [l, r] using h
    have h2 := ih (l c, r c) h1 (ml hM hc) (mr hM hc)
    have h3 : gpair (l c, r c) = c := pr_lr c
    rw [h3] at h2
    rw [h2, gpair_lt_iff, col_gkey hM (ml hM hc) (mr hM hc) ha hb]; exact h1
  · have h1 : gkey (l w, r w) < gkey (col M a, col M b) := by rw [← gpair_lt_iff]; simpa [l, r] using hw
    have h2 := gkey_comp h1
    have h3 : ∀ v, v ≤ max (col M a) (col M b) → ∃ c ∈ M, col M c = v := by
      intro v hv
      rw [← col_max hM] at hv
      rcases hv.lt_or_eq with h | h
      · obtain ⟨c, g1, _, g3⟩ := col_surj h; exact ⟨c, g1, g3⟩
      · refine ⟨max a b, ?_, h.symm⟩
        rcases max_choice a b with h | h <;> rw [h] <;> assumption
    obtain ⟨c, hc, hc'⟩ := h3 (l w) ((le_max_left _ _).trans h2)
    obtain ⟨d, hd, hd'⟩ := h3 (r w) ((le_max_right _ _).trans h2)
    rw [← hc', ← hd', col_gkey hM hc hd ha hb] at h1
    refine ⟨gpair (c, d), mpr' hM hc hd, gpair_lt h1, ?_⟩
    rw [ih (c, d) h1 hc hd]
    simp only
    rw [hc', hd']; exact (pr_lr w).symm
theorem col_pr' {a b : Od} (ha : a ∈ M) (hb : b ∈ M) : col M (pr a b) = pr (col M a) (col M b) := col_pr hM (a, b) ha hb
theorem col_op (o : Op) {a b : Od} (ha : a ∈ M) (hb : b ∈ M) : col M (o.val a b) = o.val (col M a) (col M b) := by
  cases o
  · rfl
  · exact col_succ hM ha
  · exact col_pred hM ha
  · exact col_add hM ha b hb
  · exact col_mul hM ha b hb
  · exact col_pr' hM ha hb
  · have := col_pr' hM (ml hM ha) (mr hM ha)
    rw [pr_lr] at this
    change col M (l a) = l (col M a); rw [this, l_pr]
  · have := col_pr' hM (ml hM ha) (mr hM ha)
    rw [pr_lr] at this
    change col M (r a) = r (col M a); rw [this, r_pr]

def gdd (M : Set Od) (σ : State) : Prop := ∃ L : List Od, (∀ x ∈ L, x ∈ M) ∧ σ = gd L
theorem gdd_mem {σ : State} (h : gdd M σ) (n : ℕ) : σ n ∈ M := by
  obtain ⟨L, h1, rfl⟩ := h
  exact hM.ev (.var n) L h1
theorem gdd_ev {σ : State} (h : gdd M σ) (e : Ex) : ev O e σ ∈ M := by
  obtain ⟨L, h1, rfl⟩ := h
  exact hM.ev e L h1
theorem gdd_up {σ : State} (h : gdd M σ) (n : ℕ) {i : Od} (hi : i ∈ M) : gdd M (update σ n i) := by
  have hm := gdd_mem hM h
  obtain ⟨L, h1, rfl⟩ := h
  refine ⟨List.ofFn (n := max L.length (n + 1)) fun j => update (gd L) n i j, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    by_cases hj : (j : ℕ) = n
    · simp [hj, hi]
    · simp only [update_of_ne hj]; exact hm j
  · funext j
    unfold gd
    by_cases hj : j < max L.length (n + 1)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dif_pos, Option.getD_some]
    · have h2 : ¬ j < L.length := fun h => hj (lt_of_lt_of_le h (le_max_left _ _))
      have h3 : j ≠ n := by rintro rfl; exact hj (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dif_neg, not_false_iff, Option.getD_none]
      rw [update_of_ne h3]
      simp [List.getElem?_eq_none (not_lt.1 h2)]

theorem col_up (σ : State) (n : ℕ) (i : Od) : (fun k => col M (update σ n i k)) = update (fun k => col M (σ k)) n (col M i) := by
  funext k; by_cases h : k = n
  · subst h; simp
  · simp [h]

theorem col_ev : ∀ (e : Ex) (σ : State), gdd M σ → Ok O (fun f a => a ∈ M → O f (col M a) = col M (O f a)) e σ →
    ev O e (fun n => col M (σ n)) = col M (ev O e σ)
  | .var n, σ, _, _ => rfl
  | .num n, σ, _, _ => (col_self hM (mnat hM n) ((Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one)).symm
  | .op o a b, σ, h, hok => by
      have h1 := col_ev a σ h hok.1
      have h2 := col_ev b σ h hok.2
      simp only [ev] at *
      rw [h1, h2, col_op hM o (gdd_ev hM h a) (gdd_ev hM h b)]
  | .ite a b c d, σ, h, hok => by
      have h1 := col_ev a σ h hok.1
      have h2 := col_ev b σ h hok.2.1
      simp only [ev_ite] at *
      rw [h1, h2]
      by_cases hc : ev O a σ < ev O b σ
      · rw [if_pos hc, if_pos ((col_lt_iff (gdd_ev hM h a)).2 hc)]; exact col_ev c σ h (hok.2.2.1 hc)
      · rw [if_neg hc, if_neg (fun h' => hc ((col_lt_iff (gdd_ev hM h a)).1 h'))]; exact col_ev d σ h (hok.2.2.2 hc)
  | .call f a, σ, h, hok => by
      have h1 := col_ev a σ h hok.1
      simp only [ev_call] at *
      rw [h1]; exact hok.2 (gdd_ev hM h a)
  | .find n b e, σ, h, hok => by
      have h1 := col_ev b σ h hok.1
      have h2 : ∀ i ∈ M, i < ev O b σ → ev O e (update (fun k => col M (σ k)) n (col M i)) = col M (ev O e (update σ n i)) := by
        intro i hi hi'
        rw [← col_up hM]; exact col_ev e _ (gdd_up hM h n hi) (hok.2 i hi')
      have h3 := gdd_ev hM h (.find n b e)
      simp only [ev_find] at *
      rw [h1]
      rcases (fnd_le (ev O b σ) fun i => ev O e (update σ n i)).lt_or_eq with h4 | h4
      · refine fnd_eq_of (col_lt h3 h4) ?_ fun j hj => ?_
        · rw [h2 _ h3 h4]; exact fun h' => fnd_spec h4 ((col_ne hM).1 h')
        · obtain ⟨j', g1, g2, rfl⟩ := col_surj hj
          rw [h2 _ g1 (g2.trans h4)]
          have := fnd_min g2
          rw [this, col0 hM]
      · rw [h4]
        refine fnd_eq_bd fun j hj => ?_
        obtain ⟨j', g1, g2, rfl⟩ := col_surj hj
        rw [h2 _ g1 g2]
        have := fnd_min (b := ev O b σ) (u := fun i => ev O e (update σ n i)) (i := j') (by rw [h4]; exact g2)
        rw [this, col0 hM]
  | .lims n b e, σ, h, hok => by
      have h1 := col_ev b σ h hok.1
      have h2 : ∀ i ∈ M, i < ev O b σ → ev O e (update (fun k => col M (σ k)) n (col M i)) = col M (ev O e (update σ n i)) := by
        intro i hi hi'
        rw [← col_up hM]; exact col_ev e _ (gdd_up hM h n hi) (hok.2 i hi')
      have h3 := gdd_ev hM h (.lims n b e)
      have hbM := gdd_ev hM h b
      obtain ⟨L, hL, hσ⟩ := h
      simp only [ev_lims] at *
      rw [h1]
      set BB := ev O b σ with hBB
      set u : Od → Od := fun i => ev O e (update σ n i) with hu
      by_cases h0 : BB = 0
      · rw [h0, col0 hM, olim_zero, olim_zero, col0 hM]
      have h0' : col M BB ≠ 0 := fun h => h0 ((col_ne hM).1 h)
      have hδ := olim_spec (u := u) h0
      have hδM : W1 u BB ∈ M := by rw [hu, hσ]; exact hM.w1 n e L BB hL hbM
      unfold W1 at hδM
      rw [dif_pos hδ] at hδM
      obtain ⟨g1, g2⟩ := Classical.choose_spec hδ
      apply le_antisymm
      · refine olim_le (col_lt hδM g1) fun γ k1 k2 => ?_
        obtain ⟨γ', k3, k4, rfl⟩ := col_surj k2
        rw [h2 _ k3 k4]
        refine col_mono (g2 γ' ?_ k4)
        by_contra hc
        exact absurd k1 (not_le.2 (col_lt k3 (not_le.1 hc)))
      · by_contra hc
        rw [not_le] at hc
        obtain ⟨o, k1, k2, k3⟩ := col_surj hc
        obtain ⟨δ, k4, k5⟩ := olim_spec (u := fun i => ev O e (update (fun k => col M (σ k)) n i)) h0'
        obtain ⟨δ', k6, k7, rfl⟩ := col_surj k4
        have h5 : ∃ γ, δ' ≤ γ ∧ γ < BB ∧ o < u γ := by
          by_contra hcc
          push Not at hcc
          exact absurd (olim_le k7 hcc) (not_le.2 k2)
        have hγM : W2 u BB δ' o ∈ M := by rw [hu, hσ]; exact hM.w2 n e L BB δ' o hL hbM k6 k1
        unfold W2 at hγM
        rw [dif_pos h5] at hγM
        obtain ⟨j1, j2, j3⟩ := Classical.choose_spec h5
        have j4 := k5 _ (col_mono j1) (col_lt hγM j2)
        rw [h2 _ hγM j2, ← k3] at j4
        exact absurd j4 (not_le.2 (col_lt k1 j3))

theorem colO {f : ℕ} (hf : f < nP) {a : Od} (ha : a ∈ M) : O f (col M a) = col M (O f a) := by
  refine (TT f hf a).h (fun f a => a ∈ M → O f (col M a) = col M (O f a)) ?_ ha
  intro f a hf hok ha
  have h1 := col_ev hM (B f) (initState [a]) ⟨[a], by simpa using ha, rfl⟩ hok
  rw [Oe f hf, Oe f hf, ← h1]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [initState, col0 hM]
end
end OMA.P
end

section
open OMA.S_mo_108949_c2 Function
namespace OMA.P

/-! finite codes -/
theorem prω {a b : Od} (ha : a < Ordinal.omega0) (hb : b < Ordinal.omega0) : pr a b < Ordinal.omega0 := by
  refine pr_lt_of_closed ?_ ?_ ?_ ha hb
  · intro x hx; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx; exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1)
  · intro x hx y hy; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx; obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hy
    exact_mod_cast Ordinal.natCast_lt_omega0 (n + m)
  · intro x hx y hy; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx; obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hy
    exact_mod_cast Ordinal.natCast_lt_omega0 (n * m)
theorem sω {a : Od} (ha : a < Ordinal.omega0) : a + 1 < Ordinal.omega0 := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha; exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1)
theorem encω (c : Cmd) : enc c < Ordinal.omega0 := by
  have h := Ordinal.natCast_lt_omega0
  induction c with
  | const x n => exact prω (h _) (prω (h _) (h _))
  | op o x y z => exact prω (h _) (prω (h _) (prω (h _) (prω (h _) (h _))))
  | seq c d ih1 ih2 => exact prω (h _) (prω ih1 ih2)
  | ifLt x y c d ih1 ih2 => exact prω (h _) (prω (h _) (prω (h _) (prω ih1 ih2)))
  | forLoop i y c ih => exact prω (h _) (prω (h _) (prω (h _) ih))
  | lamLoop i w c ih => exact prω (h _) (prω (h _) (prω (h _) ih))
  | call x f y => exact prω (h _) (prω (h _) (prω (h _) (h _)))
theorem encPω (q : List Cmd) : encP q < Ordinal.omega0 := by
  induction q with
  | nil => exact Ordinal.omega0_pos
  | cons c q ih => exact prω (sω (encω c)) ih

theorem VC_eq (c N : Od) : O 21 (pr c N) = if l c = 0 then 0 else if l c < (2:ℕ) then (if l (r c) < N then 1 else 0) else
    if l c < (3:ℕ) then (if l (r c) < (8:ℕ) then (if l (r (r c)) < N then 1 else 0) else 0) else
    if l c < (4:ℕ) then (if O 21 (pr (l (r c)) N) = 0 then 0 else O 21 (pr (r (r c)) N)) else
    if l c < (5:ℕ) then (if O 21 (pr (l (r (r (r c)))) N) = 0 then 0 else O 21 (pr (r (r (r (r c)))) N)) else
    if l c < (7:ℕ) then (if l (r c) < N then O 21 (pr (r (r (r c))) N) else 0) else
    if l c < (8:ℕ) then (if l (r c) < N then 1 else 0) else 0 := by
  conv_lhs => rw [Oe 21 (by decide)]
  simp only [B, vcB, ev_ite, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, ev_P, Nat.cast_zero, Nat.cast_one]
theorem VL_eq' (e N : Od) : O 22 (pr e N) = if e = 0 then 1 else if l e = 0 then 0 else if O 21 (pr (opred (l e)) N) = 0 then 0 else O 22 (pr (r e) N) := by
  conv_lhs => rw [Oe 22 (by decide)]
  simp only [B, vlB, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, ev_P, ev_D, Nat.cast_zero, Nat.cast_one]
theorem VD_eq (x : Od) : O 23 x = if fnd (x + 1) (fun j => if j = 0 then 0 else if opred j < j then 0 else 1) < x + 1 then 0 else
    if O 21 (pr (l x) (r (r x))) = 0 then 0 else O 22 (pr (l (r x)) (r (r x))) := by
  rw [Oe 23 (by decide)]
  simp only [B, vdB, ev_ite, ev_L, ev_R, ev_var, init0, ev_num, ev_ifz, ev_call, ev_P, ev_D, ev_S, ev_find, u10, update_self, Nat.cast_zero, Nat.cast_one]

theorem onum_surj {k : ℕ} (h : k < 8) : ∃ o, onum o = k := by
  interval_cases k
  exacts [⟨.copy, rfl⟩, ⟨.succ, rfl⟩, ⟨.pred, rfl⟩, ⟨.add, rfl⟩, ⟨.mul, rfl⟩, ⟨.pair, rfl⟩, ⟨.fst, rfl⟩, ⟨.snd, rfl⟩]

theorem VC_snd (N : ℕ) : ∀ c < Ordinal.omega0, O 21 (pr c N) ≠ 0 → ∃ C, enc C = c ∧ wr N C := by
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro hc h
  rw [VC_eq] at h
  have hl : l c ≠ 0 := fun h' => by rw [if_pos h'] at h; exact h rfl
  rw [if_neg hl] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lr_lt hl
  obtain ⟨t, ht⟩ := Ordinal.lt_omega0.1 ((l_le c).trans_lt hc)
  obtain ⟨a, ha⟩ := Ordinal.lt_omega0.1 (h2.trans hc)
  obtain ⟨b, hb⟩ := Ordinal.lt_omega0.1 (h4.trans hc)
  have e0 : pr (l c) (r c) = c := pr_lr c
  have e1 : pr (l (r c)) (r (r c)) = r c := pr_lr _
  have e2 : pr (l (r (r c))) (r (r (r c))) = r (r c) := pr_lr _
  have e3 : pr (l (r (r (r c)))) (r (r (r (r c)))) = r (r (r c)) := pr_lr _
  rw [ht] at h hl e0
  simp only [Nat.cast_lt, ne_eq, Nat.cast_eq_zero] at h hl
  have ht8 : t < 8 := by
    by_contra hc'
    simp [show ¬ t < 2 by omega, show ¬ t < 3 by omega, show ¬ t < 4 by omega, show ¬ t < 5 by omega, show ¬ t < 7 by omega, hc'] at h
  interval_cases t
  · exact absurd rfl hl
  · simp at h
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (h3.trans hc)
    refine ⟨.const a m, ?_, ?_⟩
    · rw [enc, ← ha, ← hm, e1, e0]
    · rw [ha] at h; exact_mod_cast h
  · simp at h
    obtain ⟨y, hy⟩ := Ordinal.lt_omega0.1 (h6.trans hc)
    obtain ⟨z, hz⟩ := Ordinal.lt_omega0.1 (h7.trans hc)
    obtain ⟨g1, g2⟩ := h
    rw [ha] at g1; rw [hb] at g2
    obtain ⟨o, ho⟩ := onum_surj (k := a) (by exact_mod_cast g1)
    refine ⟨.op o b y z, ?_, by exact_mod_cast g2⟩
    rw [enc, ho, ← ha, ← hb, ← hy, ← hz, e3, e2, e1, e0]
  · simp at h
    obtain ⟨C, g1, g2⟩ := ih _ h2 (h2.trans hc) h.1
    obtain ⟨D, g3, g4⟩ := ih _ h3 (h3.trans hc) h.2
    exact ⟨.seq C D, by rw [enc, g1, g3, e1, e0], g2, g4⟩
  · simp at h
    obtain ⟨C, g1, g2⟩ := ih _ h6 (h6.trans hc) h.1
    obtain ⟨D, g3, g4⟩ := ih _ h7 (h7.trans hc) h.2
    exact ⟨.ifLt a b C D, by rw [enc, g1, g3, ← ha, ← hb, e3, e2, e1, e0], g2, g4⟩
  · simp at h
    obtain ⟨C, g1, g2⟩ := ih _ h5 (h5.trans hc) h.2
    exact ⟨.forLoop a b C, by rw [enc, g1, ← ha, ← hb, e2, e1, e0], by have := h.1; rw [ha] at this; exact_mod_cast this, g2⟩
  · simp at h
    obtain ⟨C, g1, g2⟩ := ih _ h5 (h5.trans hc) h.2
    exact ⟨.lamLoop a b C, by rw [enc, g1, ← ha, ← hb, e2, e1, e0], by have := h.1; rw [ha] at this; exact_mod_cast this, g2⟩
  · simp at h
    obtain ⟨y, hy⟩ := Ordinal.lt_omega0.1 (h5.trans hc)
    exact ⟨.call a b y, by rw [enc, ← ha, ← hb, ← hy, e2, e1, e0], by rw [ha] at h; exact_mod_cast h⟩

theorem VC_cpl (N : ℕ) : ∀ C, wr N C → O 21 (pr (enc C) N) ≠ 0 := by
  intro C
  induction C with
  | const x n => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simpa [wr] using h
  | op o x y z => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simp; exact ⟨by cases o <;> simp [onum], h⟩
  | seq c d ih1 ih2 => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simpa using ⟨ih1 h.1, ih2 h.2⟩
  | ifLt x y c d ih1 ih2 => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simpa using ⟨ih1 h.1, ih2 h.2⟩
  | forLoop i y c ih => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simpa using ⟨h.1, ih h.2⟩
  | lamLoop i w c ih => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simpa using ⟨h.1, ih h.2⟩
  | call x f y => intro h; rw [VC_eq, enc]; simp only [l_pr, r_pr, Nat.cast_lt]; simpa [wr] using h
theorem VL_snd (N : ℕ) : ∀ e < Ordinal.omega0, O 22 (pr e N) ≠ 0 → ∃ q, encP q = e ∧ ∀ c ∈ q, wr N c := by
  intro e
  induction e using WellFoundedLT.induction with
  | _ e ih =>
  intro he h
  rw [VL_eq'] at h
  by_cases h0 : e = 0
  · exact ⟨[], by rw [h0]; rfl, by simp⟩
  rw [if_neg h0] at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · exact absurd rfl h
  obtain ⟨q, g1, g2⟩ := ih (r e) (r_lt (pos_iff_ne_zero.2 h1)) ((r_le e).trans_lt he) h
  have h3 := (l_le e).trans_lt he
  obtain ⟨C, g3, g4⟩ := VC_snd N _ ((opred_le _).trans_lt h3) h2
  refine ⟨C :: q, ?_, ?_⟩
  · rw [encP, g1, g3]
    have : opred (l e) + 1 = l e := by
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 h3
      rw [hn] at h1 ⊢
      cases n with
      | zero => simp at h1
      | succ n => rw [Nat.cast_succ, opred_succ]
    rw [this, pr_lr]
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | h
    exacts [g4, g2 c h]
theorem VL_cpl (N : ℕ) : ∀ q : List Cmd, (∀ c ∈ q, wr N c) → O 22 (pr (encP q) N) ≠ 0 := by
  intro q
  induction q with
  | nil => intro _; rw [VL_eq']; simp [encP]
  | cons c q ih =>
    intro h
    have h1 : encP (c :: q) ≠ 0 := by
      intro h'; have := le_pr_left (enc c + 1) (encP q)
      change enc c + 1 ≤ encP (c :: q) at this; rw [h'] at this; simp at this
    rw [VL_eq', if_neg h1, encP, l_pr, r_pr, if_neg (by simp), opred_succ, if_neg (VC_cpl N c (h c (by simp)))]
    exact ih fun d hd => h d (by simp [hd])
theorem VD_iff (x : Od) : O 23 x ≠ 0 ↔ ∃ (c : Cmd) (q : List Cmd) (N : ℕ), x = pr (enc c) (pr (encP q) N) ∧ wr N c ∧ ∀ d ∈ q, wr N d := by
  have hfin : ∀ x < Ordinal.omega0, ¬ fnd (x + 1) (fun j => if j = 0 then 0 else if opred j < j then 0 else 1) < x + 1 := by
    intro x hx h
    obtain ⟨j, h1, h2⟩ := fnd_lt.1 h
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (lt_of_le_of_lt (Order.lt_add_one_iff.1 h1) hx)
    cases n with
    | zero => simp at h2
    | succ n => rw [Nat.cast_succ, opred_succ] at h2; simp at h2
  rw [VD_eq]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · exact absurd rfl h
    · exact absurd rfl h
    have hx : x < Ordinal.omega0 := by
      by_contra hc
      apply h1
      have hl : IsLim Ordinal.omega0 := ⟨Ordinal.omega0_pos.ne', fun γ hγ => sω hγ⟩
      exact fnd_lt.2 ⟨Ordinal.omega0, Order.lt_add_one_iff.2 (not_lt.1 hc), by simp [hl.1, opred_lim hl]⟩
    obtain ⟨N, hN⟩ := Ordinal.lt_omega0.1 (((r_le _).trans (r_le x)).trans_lt hx)
    rw [hN] at h h2
    obtain ⟨C, g1, g2⟩ := VC_snd N _ ((l_le x).trans_lt hx) h2
    obtain ⟨q, g3, g4⟩ := VL_snd N _ (((l_le _).trans (r_le x)).trans_lt hx) h
    exact ⟨C, q, N, by rw [g1, g3, ← hN, pr_lr, pr_lr], g2, g4⟩
  · rintro ⟨c, q, N, rfl, h1, h2⟩
    rw [if_neg (hfin _ (prω (encω c) (prω (encPω q) (Ordinal.natCast_lt_omega0 N))))]
    simp only [l_pr, r_pr]
    rw [if_neg (VC_cpl N c h1)]
    exact VL_cpl N q h2

/-! monotonicity of nodes -/
theorem CHm {q : List Cmd} {N : ℕ} (hq : ∀ c ∈ q, wr N c) {σ σ' α : Od} (hh : σ ≤ σ') {c : Cmd} (hw : wr N c) {s ξ : Od}
    (h : CH ξ σ α c s (cx 0 q N) ≠ 0) :
    (∃ c' s', CH ξ σ α c s (cx 0 q N) = pr (enc c') s' + 1 ∧ wr N c') ∧ CH ξ σ' α c s (cx 0 q N) = CH ξ σ α c s (cx 0 q N) := by
  cases c with
  | const x n => exact absurd (CH_const _ _ _ _ _ _ _) h
  | op o x y w => exact absurd (CH_op _ _ _ _ _ _ _ _ _) h
  | seq c d =>
    by_cases h5 : ξ = 0
    · simp only [CH_seq, if_pos h5]
      exact ⟨⟨c, s, rfl, hw.1⟩, trivial⟩
    · simp only [CH_seq, if_neg h5] at h ⊢
      split_ifs at h with h6
      · exact absurd rfl h
      rw [RU_mono hh c s h6, if_neg h6]
      exact ⟨⟨d, _, rfl, hw.2⟩, rfl⟩
  | ifLt a b c d =>
    simp only [CH_if]
    split_ifs
    · exact ⟨⟨c, s, rfl, hw.1⟩, trivial⟩
    · exact ⟨⟨d, s, rfl, hw.2⟩, trivial⟩
  | forLoop i y c =>
    simp only [CH_for] at h ⊢
    split_ifs at h with h5 h6 h7
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [G_mono hh _ _ h5, LP_le hh h7, if_neg h5, if_pos h6, if_neg h7]
      exact ⟨⟨c, _, rfl, hw.2⟩, rfl⟩
    · exact absurd rfl h
  | lamLoop i w c =>
    simp only [CH_lam]
    exact ⟨⟨_, s, rfl, hw⟩, trivial⟩
  | call x f y =>
    unfold cx
    cases hf : q[f]? with
    | none =>
      simp only [CH_none _ _ _ _ _ _ _ _ _ _ hf]
      exact ⟨⟨_, s, rfl, hw⟩, trivial⟩
    | some bd =>
      simp only [CH_some _ _ _ _ _ _ _ _ _ _ bd hf]
      exact ⟨⟨_, _, rfl, hq bd (List.mem_of_getElem? hf)⟩, trivial⟩
theorem NDm {q : List Cmd} {N : ℕ} (hq : ∀ c ∈ q, wr N c) {σ σ' α : Od} (hh : σ ≤ σ') {c0 : Cmd} (hw : wr N c0) {s0 : Od} : ∀ j,
    ND j σ α (enc c0) s0 (cx 0 q N) ≠ 0 →
    (∃ c' s', ND j σ α (enc c0) s0 (cx 0 q N) = pr (enc c') s' + 1 ∧ wr N c') ∧ ND j σ' α (enc c0) s0 (cx 0 q N) = ND j σ α (enc c0) s0 (cx 0 q N) := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  intro h
  by_cases hj : j = 0
  · subst hj; simp only [ND_0]
    exact ⟨⟨c0, s0, rfl, hw⟩, trivial⟩
  · simp only [ND_ne _ _ _ _ _ _ hj] at h ⊢
    split_ifs at h with h1 h2
    · exact absurd rfl h
    · obtain ⟨⟨c1', s1, g1, g2⟩, g5⟩ := ih _ h1 h2
      simp only [if_pos h1]
      rw [g5]
      rw [if_neg h2]
      rw [g1, opred_succ, l_pr, r_pr] at h ⊢
      rw [if_neg (show ¬ pr (enc c1') s1 + 1 = 0 by simp)]
      exact CHm hq hh g2 h
    · exact absurd rfl h

theorem O15 (i j α c s x κ' γ s' : Od) : O 15 (pr i (pr j (pr α (pr c (pr s (pr x (pr κ' (pr γ s')))))))) =
    if KK j κ' γ c s' x = 0 then 1 else ND j i α c s x := by
  rw [Oe 15 (by decide)]
  simp only [B, tkB, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, ev_P, Nat.cast_one]
  rfl

/-- completeness of divergence certificates above `ω₁` -/
theorem cert_ex {κ : Od} (hκ : RecReg κ) (hα : Ordinal.omega 1 < κ) (hn : ∀ ρ, Ordinal.omega 1 < ρ → ρ < κ → ¬ RecReg ρ)
    {q : List Cmd} {N : ℕ} (hq : ∀ c ∈ q, wr N c) {c0 : Cmd} (hw : wr N c0) {s0 : Od} (hs : s0 < κ) (hd : ¬ ∃ τ, Exec 0 q c0 (dec s0) τ) :
    ∃ t < κ, O 11 (pr t (pr (enc c0) (pr s0 (cx 0 q N)))) ≠ 0 := by
  set α := Ordinal.omega 1 with hαdef
  have hωα : Ordinal.omega0 < α := Ordinal.omega0_lt_omega_one
  have h0α : 0 < α := Ordinal.omega0_pos.trans hωα
  have h1α : 1 < α := Ordinal.one_lt_omega0.trans hωα
  have hG := G_surj hκ hωα.le (fun a ha b hb => w1_pr ha hb) hn
  obtain ⟨M, hS, hM⟩ := MM_ex {κ, α, s0} (by simp)
  have mκ : κ ∈ M := hS (by simp)
  have mα : α ∈ M := hS (by simp)
  have ms0 : s0 ∈ M := hS (by simp)
  have mfin : ∀ a < Ordinal.omega0, a ∈ M := fun a ha => by obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha; exact mnat hM n
  have hxω : cx 0 q N < Ordinal.omega0 := prω Ordinal.omega0_pos (prω (encPω q) (Ordinal.natCast_lt_omega0 N))
  have mc := mfin _ (encω c0)
  have mx := mfin _ hxω
  have ec : col M (enc c0) = enc c0 := col_self hM mc ((encω c0).trans hωα)
  have ex' : col M (cx 0 q N) = cx 0 q N := col_self hM mx (hxω.trans hωα)
  set κ' := col M κ with hκ'
  set γ := col M α with hγ
  set s' := col M s0 with hs'
  have bκ' : κ' < κ := (col_ctb hM.ct κ).trans hα
  have bγ : γ < κ := (col_ctb hM.ct α).trans hα
  have bs' : s' < κ := (col_ctb hM.ct s0).trans hα
  have hγ0 : γ ≠ 0 := fun h => h0α.ne' ((col_ne hM).1 h)
  have hKM : ∀ j ∈ M, j < α → (KK j κ' γ (enc c0) s' (cx 0 q N) ≠ 0 ↔ KK j κ α (enc c0) s0 (cx 0 q N) ≠ 0) := by
    intro j hj hj'
    have m5 := mpr' hM ms0 mx
    have m4 := mpr' hM mc m5
    have m3 := mpr' hM mα m4
    have m2 := mpr' hM mκ m3
    have h1 := colO hM (f := 10) (by decide) (mpr' hM hj m2)
    rw [col_pr' hM hj m2, col_pr' hM mκ m3, col_pr' hM mα m4, col_pr' hM mc m5, col_pr' hM ms0 mx, col_self hM hj hj', ec, ex'] at h1
    unfold KK
    rw [h1, not_iff_not]; exact col_ne hM
  have hstep : ∀ j < γ, KK j κ' γ (enc c0) s' (cx 0 q N) ≠ 0 → ND j κ α (enc c0) s0 (cx 0 q N) ≠ 0 ∧
      ∃ ξ < γ, pr j ξ + 1 < γ ∧ KK (pr j ξ + 1) κ' γ (enc c0) s' (cx 0 q N) ≠ 0 := by
    intro j hj h
    obtain ⟨mj, hj'⟩ := lt_col_w1 hM hj
    rw [hKM j mj hj'] at h
    obtain ⟨h1, h2⟩ := KK_step hκ hq h1α hG hw hs h
    refine ⟨h1, ?_⟩
    have h3 : fnd α (fun ξ => KK (pr j ξ + 1) κ α (enc c0) s0 (cx 0 q N)) < α := by
      obtain ⟨ξ, k1, k2⟩ := h2; exact fnd_lt.2 ⟨ξ, k1, k2⟩
    have h4 : fnd α (fun ξ => KK (pr j ξ + 1) κ α (enc c0) s0 (cx 0 q N)) ∈ M := by
      have := hM.ev (.find 3 (.var 1) (.call 10 (E.P (E.S (E.P (.var 2) (.var 3))) (.var 0)))) [pr κ (pr α (pr (enc c0) (pr s0 (cx 0 q N)))), α, j] (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [mpr' hM mκ (mpr' hM mα (mpr' hM mc (mpr' hM ms0 mx))), mα, mj])
      simpa [gd, KK] using this
    have h5 := fnd_spec h3
    set ξ := fnd α (fun ξ => KK (pr j ξ + 1) κ α (enc c0) s0 (cx 0 q N))
    have h6 : pr j ξ + 1 ∈ M := ms hM (mpr' hM mj h4)
    have h7 : pr j ξ + 1 < α := w1_succ (w1_pr hj' h3)
    exact ⟨ξ, lt_col_w1' hM h4 h3, lt_col_w1' hM h6 h7, (hKM _ h6 h7).2 h5⟩
  have bp : pr α (pr (enc c0) (pr s0 (pr (cx 0 q N) (pr κ' (pr γ s'))))) < κ :=
    cp' hκ hα (cp' hκ (cenc hκ c0) (cp' hκ hs (cp' hκ (ccx hκ (kpos hκ) q N) (cp' hκ bκ' (cp' hκ bγ bs')))))
  obtain ⟨δ, h1, h2⟩ := REG hκ (f1 := 15) (f2 := 14) (by decide) (by decide) bγ bp (fun j hj => by
    by_cases hK : KK j κ' γ (enc c0) s' (cx 0 q N) = 0
    · exact ⟨0, kpos hκ, by rw [O15, if_pos hK]; simp⟩
    · obtain ⟨_, σ, g1, g2⟩ := NDc hκ hq hw hs j (hstep j hj hK).1
      exact ⟨σ, g1, by rw [O15, if_neg hK, g2 σ le_rfl]; exact (hstep j hj hK).1⟩) (fun π hπ j hj _ _ => by rw [O14, l_pr]; exact hj)
  refine ⟨pr δ (pr α (pr κ' (pr γ s'))), cp' hκ h1 (cp' hκ hα (cp' hκ bκ' (cp' hκ bγ bs'))), ?_⟩
  rw [cert_ne]
  refine ⟨hγ0, ?_, fun j hj hK => ⟨?_, (hstep j hj hK).2⟩⟩
  · rw [hKM 0 (mzero hM) h0α]; exact KK_zero hκ hq hw hs hd
  · obtain ⟨_, σ, g1, g2⟩ := NDc hκ hq hw hs j (hstep j hj hK).1
    have e : ∀ i, O 15 (pr i (pr j (pr α (pr (enc c0) (pr s0 (pr (cx 0 q N) (pr κ' (pr γ s')))))))) = ND j i α (enc c0) s0 (cx 0 q N) := by
      intro i; rw [O15, if_neg hK]
    have k4 : fnd κ (fun i => ND j i α (enc c0) s0 (cx 0 q N)) < κ := fnd_lt.2 ⟨σ, g1, by rw [g2 σ le_rfl]; exact (hstep j hj hK).1⟩
    have k5 := h2 j hj _ k4 (by rw [e]; exact fnd_spec k4) (fun i hi => by rw [e]; exact fnd_min (b := κ) (u := fun i => ND j i α (enc c0) s0 (cx 0 q N)) hi)
    rw [O14, l_pr] at k5
    have k6 := fnd_spec k4
    rw [(NDm hq k5.le hw j k6).2]; exact k6

/-! the function -/
theorem TEST_eq (i x1 : Od) (c : Cmd) (q : List Cmd) (N : ℕ) (hc : wr N c) (hq : ∀ d ∈ q, wr N d) :
    O 12 (pr i (pr (pr (enc c) (pr (encP q) N)) x1)) = if RU i c (encL [x1, pr (enc c) (pr (encP q) N), x1]) (cx 0 q N) = 0 then
      O 11 (pr i (pr (enc c) (pr (encL [x1, pr (enc c) (pr (encP q) N), x1]) (cx 0 q N)))) else 1 := by
  have h : O 23 (pr (enc c) (pr (encP q) N)) ≠ 0 := (VD_iff _).2 ⟨c, q, N, rfl, hc, hq⟩
  rw [Oe 12 (by decide)]
  simp only [B, testB, mainArg, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, ev_P, Nat.cast_one, Nat.cast_zero, if_neg h]
  rfl
theorem OUT_eq (i x1 : Od) (c : Cmd) (q : List Cmd) (N : ℕ) (hc : wr N c) (hq : ∀ d ∈ q, wr N d) :
    O 13 (pr i (pr (pr (enc c) (pr (encP q) N)) x1)) = if RU i c (encL [x1, pr (enc c) (pr (encP q) N), x1]) (cx 0 q N) = 0 then 0
      else dec (opred (RU i c (encL [x1, pr (enc c) (pr (encP q) N), x1]) (cx 0 q N))) 0 + 1 := by
  have h : O 23 (pr (enc c) (pr (encP q) N)) ≠ 0 := (VD_iff _).2 ⟨c, q, N, rfl, hc, hq⟩
  rw [Oe 13 (by decide)]
  simp only [B, outB, mainArg, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, ev_P, ev_S, ev_D, Nat.cast_zero, if_neg h, dec]
  rfl
theorem TEST_bad (i x0 x1 : Od) (h : O 23 x0 = 0) : O 12 (pr i (pr x0 x1)) = 1 := by
  rw [Oe 12 (by decide)]
  simp only [B, testB, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, if_pos h, Nat.cast_one]
theorem OUT_bad (i x0 x1 : Od) (h : O 23 x0 = 0) : O 13 (pr i (pr x0 x1)) = 0 := by
  rw [Oe 13 (by decide)]
  simp only [B, outB, ev_L, ev_R, ev_var, init0, l_pr, r_pr, ev_num, ev_ifz, ev_call, if_pos h, Nat.cast_zero]

theorem final : type_of% @OMA.S_mo_108949_c2.main := by
  classical
  obtain ⟨κ, ⟨hα, hκ⟩, hmin⟩ := wellFounded_lt.has_min {κ : Od | Ordinal.omega 1 < κ ∧ RecReg κ} reg_ex
  have hn : ∀ ρ, Ordinal.omega 1 < ρ → ρ < κ → ¬ RecReg ρ := fun ρ h1 h2 h3 => hmin ρ ⟨h1, h3⟩ h2
  have htot : ∀ x0 < κ, ∀ x1 < κ, ∃ i < κ, O 12 (pr i (pr x0 x1)) ≠ 0 := by
    intro x0 h0 x1 h1
    by_cases h : O 23 x0 = 0
    · exact ⟨0, kpos hκ, by rw [TEST_bad _ _ _ h]; simp⟩
    obtain ⟨c, q, N, rfl, hc, hq⟩ := (VD_iff _).1 h
    have hs : encL [x1, pr (enc c) (pr (encP q) N), x1] < κ := cp' hκ h1 (cp' hκ h0 (cp' hκ h1 (kpos hκ)))
    by_cases hd : ∃ τ, Exec 0 q c (dec (encL [x1, pr (enc c) (pr (encP q) N), x1])) τ
    · obtain ⟨τ, hτ⟩ := hd
      obtain ⟨σ, g1, s', g2, g3, g4⟩ := cpl hκ (kpos hκ) hq hτ hc _ hs rfl
      exact ⟨σ, g1, by rw [TEST_eq _ _ _ _ _ hc hq, if_neg (by rw [g3]; simp)]; simp⟩
    · obtain ⟨t, g1, g2⟩ := cert_ex hκ hα hn hq hc hs hd
      refine ⟨t, g1, ?_⟩
      rw [TEST_eq _ _ _ _ _ hc hq]
      split_ifs
      · exact g2
      · simp
  let I : Od → Od → Od := fun x0 x1 => fnd κ fun i => O 12 (pr i (pr x0 x1))
  have hI : ∀ x0 < κ, ∀ x1 < κ, I x0 x1 < κ := fun x0 h0 x1 h1 => fnd_lt.2 (by obtain ⟨i, h, h'⟩ := htot x0 h0 x1 h1; exact ⟨i, h, h'⟩)
  refine ⟨κ, ⟨⟨hα, hκ⟩, fun κ' h => not_lt.1 fun h' => hmin κ' h h'⟩, fun x => O 13 (pr (I (x 0) (x 1)) (pr (x 0) (x 1))), ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : O 23 (x 0) = 0
    · simp only [OUT_bad _ _ _ h]; exact kpos hκ
    obtain ⟨c, q, N, h0, hc, hq⟩ := (VD_iff _).1 h
    have h0' := hx 0
    have h1' := hx 1
    simp only
    rw [h0] at h0' ⊢
    rw [OUT_eq _ _ _ _ _ hc hq]
    split_ifs with h2
    · exact kpos hκ
    · have hs : encL [x 1, pr (enc c) (pr (encP q) N), x 1] < κ := cp' hκ h1' (cp' hκ h0' (cp' hκ h1' (kpos hκ)))
      obtain ⟨σ, g1, s', g2, g3, g4⟩ := cpl' hκ (kpos hκ) hq hc hs h2
      rw [g4, opred_succ]; exact c1 hκ _ ((dec_le _ _).trans_lt g2)
  · refine ⟨base ++ [wrap 12 13], nP, fun x hx => ?_⟩
    have e : List.ofFn x = [x 0, x 1] := by simp [List.ofFn_succ]
    rw [e]
    have hlt := hI _ (hx 0) _ (hx 1)
    exact wrap_ok (by decide) (by decide) hlt (fnd_spec hlt) fun j hj => fnd_min (b := κ) (u := fun i => O 12 (pr i (pr (x 0) (x 1)))) hj
  · rintro ⟨Q, g, _, hQ⟩
    obtain ⟨c, _, hg, _, _⟩ := hQ (fun _ => 0) (fun _ => kpos hκ)
    obtain ⟨N, hN⟩ := ex_wrP Q
    have hc := hN c (List.mem_of_getElem? hg)
    set x0 := pr (enc c) (pr (encP Q) N) with hx0
    have h0 : x0 < κ := cp' hκ (cenc hκ c) (cp' hκ (cencP hκ Q) (natlt hκ N))
    have h1 := hQ ![x0, Ordinal.omega 1] (by intro i; fin_cases i; exacts [h0, hα])
    have e : List.ofFn ![x0, Ordinal.omega 1] = [x0, Ordinal.omega 1] := by simp [List.ofFn_succ]
    rw [e] at h1
    obtain ⟨c', τ, k1, k2, k3⟩ := h1
    rw [hg] at k1; cases k1
    rw [← dec_encL] at k2
    have hlt := hI _ h0 _ hα
    have h2 : O 12 (pr (I x0 (Ordinal.omega 1)) (pr x0 (Ordinal.omega 1))) ≠ 0 := fnd_spec hlt
    change τ 0 = O 13 (pr (I x0 (Ordinal.omega 1)) (pr x0 (Ordinal.omega 1))) at k3
    rw [hx0, OUT_eq _ _ _ _ _ hc hN] at k3
    rw [hx0, TEST_eq _ _ _ _ _ hc hN] at h2
    split_ifs at k3 h2 with h3
    · have h4 := h2
      obtain ⟨t, ht⟩ : ∃ t, t = I x0 (Ordinal.omega 1) := ⟨_, rfl⟩
      rw [← hx0, ← ht, ← pr_lr t, ← pr_lr (r t), ← pr_lr (r (r t)), ← pr_lr (r (r (r t)))] at h4
      have h5 := (cert_ne _ _ _ _ _ _ _ _).1 h4
      exact cert_snd hN h4 k2 hc 0 (pos_iff_ne_zero.2 h5.1) _ h5.2.1 (ND_0 _ _ _ _ _) rfl
    · obtain ⟨t, g1, g2⟩ := RU_snd hN _ c hc _ h3
      have := det k2 _ g2
      rw [g1, opred_succ, ← this] at k3
      exact absurd k3 (ne_of_lt (by simp))
end OMA.P
end

theorem OMA.solution : type_of% @OMA.S_mo_108949_c2.main := OMA.P.final
