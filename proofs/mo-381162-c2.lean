import OMAStatements.S_mo_381162_c2

open OMA.S_mo_381162_c2

namespace Tea

variable {M : Type} {E : M → M → Prop} {w : M} {num : ℕ → M}

theorem unique {p : Form} {x y : M} (hx : Defines E p x) (hy : Defines E p y) :
    x = y := (hy x).mp ((hx x).mpr rfl)

/-- Separation builds the real differing from each row at its own index. -/
theorem diagonal (h : Fragment E w num) (q : Form) (ρ : ℕ → M) :
    ∃ d, Sub E d w ∧ ∀ n, E n w →
      (E n d ↔ ¬ ∃ x, Sat E q (push x (push n ρ)) ∧ E n x) := by
  obtain ⟨d, hd⟩ := h.sep w (.neg (.ex (.conj q (.mem 1 0)))) ρ
  refine ⟨d, fun n hn => ((hd n).mp hn).1, ?_⟩
  intro n hn
  exact (hd n).trans (and_iff_right hn)

theorem misses {n d : M} {R : M → Prop}
    (hd : E n d ↔ ¬ ∃ x, R x ∧ E n x)
    (hr : R d) (hu : ∀ x, R x → x = d) : False := by
  have hn : ¬ E n d := fun e => hd.mp e ⟨d, hr, e⟩
  apply hn
  apply hd.mpr
  rintro ⟨x, hx, ex⟩
  exact hn (hu x hx ▸ ex)

def either (p q : Form) : Form := .neg (.conj (.neg p) (.neg q))

def impliesF (p q : Form) : Form := .neg (.conj p (.neg q))

def pairF (i j k : ℕ) : Form :=
  let p := Form.mem 0 (k+1)
  let q := either (.eq 0 (i+1)) (.eq 0 (j+1))
  .neg (.ex (.neg (.conj (impliesF p q) (impliesF q p))))

theorem pairSat (ρ : ℕ → M) (i j k : ℕ) :
    Sat E (pairF i j k) ρ ↔ PairSet E (ρ i) (ρ j) (ρ k) := by
  classical
  simp only [pairF, impliesF, either, Sat, push, PairSet, not_exists, not_not]
  apply forall_congr'
  intro t
  tauto

/-- Inside the three existential quantifiers the environment starts c,b,a,x,n,g. -/
def graphF : Form :=
  .ex (.ex (.ex (.conj (pairF 4 4 2)
    (.conj (pairF 4 3 1) (.conj (pairF 2 1 0) (.mem 0 5))))))

theorem graphSat (g n x : M) :
    Sat E graphF (push x (push n (fun _ => g))) ↔ SetGraph E g n x := by
  simp only [graphF, Sat, pairSat, push, SetGraph]

theorem internal (h : Fragment E w num) (g : M) : ¬ Lists E w (SetGraph E g) := by
  intro hl
  obtain ⟨d, sub, hd⟩ := diagonal h graphF (fun _ => g)
  obtain ⟨n, hn, hr⟩ := hl.2 d sub
  exact misses (hd n hn) ((graphSat g n d).mpr hr)
    (fun x hx => hl.1 n x d hn ((graphSat g n x).mp hx) hr)

theorem noEvaluator (h : Fragment E w num) (point : ∀ x, ∃ p, Defines E p x)
    (code : Form → ℕ) (q : Form) (ρ : ℕ → M) :
    ¬ ∀ p x, Sat E q (push x (push (num (code p)) ρ)) ↔ Defines E p x := by
  intro he
  obtain ⟨d, _, hd⟩ := diagonal h q ρ
  obtain ⟨p, hp⟩ := point d
  have standard : ∀ i, E (num i) w := by
    intro i
    induction i with
    | zero => exact h.zeroMem
    | succ i ih => exact h.closed _ _ ih (h.succ i)
  exact misses (hd _ (standard (code p))) ((he p d).mpr hp)
    (fun x hx => unique ((he p x).mp hx) hp)

theorem missing {A : Type} (f : A → Form) (hf : Function.Injective f)
    (t : A → Set ℕ) : ∃ r : Set ℕ, ∀ x, t x ≠ r := by
  let c := fun x => Encodable.encode (f x)
  have hc : Function.Injective c := Encodable.encode_injective.comp hf
  let r : Set ℕ := {n | ∀ x, c x = n → n ∉ t x}
  refine ⟨r, ?_⟩
  intro x e
  have hn : c x ∉ t x := by
    intro hx
    have hr : c x ∈ r := e ▸ hx
    exact hr x rfl hx
  apply hn
  rw [e]
  intro y hy
  rw [hc hy]
  exact hn

end Tea

theorem OMA.solution : type_of% @OMA.S_mo_381162_c2.main := by
  classical
  intro M E w num h
  refine ⟨Tea.internal h, ?_, ?_⟩
  · intro point
    have noEval := Tea.noEvaluator h point
    choose f hf using point
    have inj : Function.Injective f := by
      intro x y e
      exact Tea.unique (e ▸ hf x : Defines E (f y) x) (hf y)
    obtain ⟨r, hr⟩ := Tea.missing f inj (Trace E num)
    exact ⟨inj.countable, ⟨f, inj, hf⟩, ⟨r, fun x _ => hr x⟩, noEval⟩
  · intro all
    suffices ∃ r : Set ℕ, ∀ x, Sub E x w → Trace E num x = r → ∀ p, ¬ Defines E p x by
      obtain ⟨r, hr⟩ := this
      exact ⟨r, all r, hr⟩
    by_contra! bad
    choose x hx ht p hp using bad
    have inj : Function.Injective p := by
      intro r s e
      have ex := Tea.unique (e ▸ hp r : Defines E (p s) (x r)) (hp s)
      exact (ht r).symm.trans ((congrArg (Trace E num) ex).trans (ht s))
    obtain ⟨r, hr⟩ := Tea.missing p inj id
    exact hr r rfl
