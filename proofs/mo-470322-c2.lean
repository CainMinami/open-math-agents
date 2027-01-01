import OMAStatements.S_mo_470322_c2

namespace OMA.S_mo_470322_c2
variable {K X A : Type} [Field K] [Ring A] [Algebra K A]
variable {n m : ℕ} {f : Free K X}

private lemma incl {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) :
    words K X P ≤ words K X Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  exact Submodule.subset_span ⟨u, h _ hu, rfl⟩

private lemma lowStep : lower K X n ≤ lower K X (n+1) :=
  incl (fun _ h => Nat.lt_succ_of_lt h)

private lemma inStep : H K X n ≤ lower K X (n+1) :=
  incl (fun i (h : i = n) => by omega)

private lemma splitStep : lower K X (n+1) ≤ H K X n ⊔ lower K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  change u.length < n+1 at hu
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h | h
  · exact (le_sup_right : lower K X n ≤ H K X n ⊔ lower K X n)
      (Submodule.subset_span ⟨u, h, rfl⟩)
  · exact (le_sup_left : H K X n ≤ H K X n ⊔ lower K X n)
      (Submodule.subset_span ⟨u, h, rfl⟩)

private lemma vanishes {P : ℕ → Prop} (hf : f ∈ words K X P)
    (u : FreeMonoid X) (hu : ¬ P u.length) : f.coeff u = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have h : w ≠ u := by rintro rfl; exact hu hw
    simp [word, h]
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]

private lemma uniqueTop (hf : f ∈ H K X n) (hl : f ∈ lower K X n) : f = 0 := by
  apply MonoidAlgebra.ext
  ext u
  by_cases h : u.length = n
  · exact vanishes hl u (show ¬ u.length < n by omega)
  · exact vanishes hf u h

private lemma sandwich (u v : FreeMonoid X) (hf : f ∈ H K X m) :
    word K u * f * word K v ∈ H K X (u.length + m + v.length) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    change w.length = m at hw
    apply Submodule.subset_span
    exact ⟨u * w * v, by simp [FreeMonoid.length_mul, hw],
      by simp [word, MonoidAlgebra.single_mul_single]⟩
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
  | smul c _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c a

variable (π : Free K X →ₐ[K] A)
private lemma symbolZero (n : ℕ) (q : Free K X) :
    symbol π n q = 0 ↔ ∃ b ∈ lower K X n, π (q - b) = 0 := by
  change Submodule.Quotient.mk (p := (lower K X n).map π.toLinearMap) (π q) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_map]
  simp only [AlgHom.toLinearMap_apply, map_sub, sub_eq_zero]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private lemma lowZero (hf : f ∈ lower K X n) : symbol π n f = 0 :=
  (symbolZero π n f).2 ⟨f, hf, by simp⟩

private lemma relZero (hf : f ∈ consequences π n) : π f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, q, l, _, _, _, h, rfl⟩ := hx
    rw [map_mul, map_mul, h, mul_zero, zero_mul]
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]

private lemma homogeneous : quadraticIdealPiece π n ≤ H K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, q, l, h, hq, _, _, rfl⟩
  rw [← h]
  exact sandwich u v hq

private lemma below {u v : FreeMonoid X} (h : u.length + 2 + v.length ≤ n)
    (hf : f ∈ H K X 1) : word K u * f * word K v ∈ lower K X n :=
  incl (Q := (· < n)) (P := (· = u.length + 1 + v.length))
    (fun i hi => by omega) (sandwich u v hf)

private lemma leading : consequences π n ≤ quadraticIdealPiece π n ⊔ lower K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, q, l, h, hq, hl, hz, rfl⟩
  rw [mul_add, add_mul]
  have right : lower K X n ≤ quadraticIdealPiece π n ⊔ lower K X n := le_sup_right
  refine add_mem ?_ (right (below h hl))
  rcases h.lt_or_eq with lt | eq
  · apply right
    exact incl (Q := (· < n)) (P := (· = u.length + 2 + v.length))
      (fun i hi => by omega) (sandwich u v hq)
  · exact (le_sup_left : quadraticIdealPiece π n ≤ quadraticIdealPiece π n ⊔ lower K X n)
      (Submodule.subset_span ⟨u,v,q,l,eq,hq,hl,hz,rfl⟩)

private lemma lifting : quadraticIdealPiece π n ≤ consequences π n ⊔ lower K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, q, l, h, hq, hl, hz, rfl⟩
  apply Submodule.mem_sup.mpr
  refine ⟨word K u * (q+l) * word K v,
    Submodule.subset_span ⟨u,v,q,l,h.le,hq,hl,hz,rfl⟩,
    _, neg_mem (below h.le hl), ?_⟩
  rw [mul_add, add_mul, add_neg_cancel_right]

private lemma monoC (h : m ≤ n) : consequences π m ≤ consequences π n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,q,l,hm,hq,hl,hz,rfl⟩
  exact Submodule.subset_span ⟨u,v,q,l,hm.trans h,hq,hl,hz,rfl⟩


private lemma bounded
    (quad : ∀ i, H K X i ⊓ LinearMap.ker (symbol π i) = quadraticIdealPiece π i)
    (hf : f ∈ lower K X (n+1)) (hz : π f = 0) : f ∈ consequences π n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨q, hq, b, hb, rfl⟩ := Submodule.mem_sup.mp (splitStep hf)
    have htop : q ∈ quadraticIdealPiece π n := by
      rw [← quad n]
      refine ⟨hq, LinearMap.mem_ker.mpr ((symbolZero π n q).2 ⟨-b, neg_mem hb, ?_⟩)⟩
      rwa [sub_neg_eq_add]
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (lifting π htop)
    rw [add_assoc, map_add, relZero π hc, zero_add] at hz
    rw [add_assoc]
    refine add_mem hc ?_
    have hr := add_mem hd hb
    cases n with
    | zero =>
      have he : d + b = 0 := by
        apply MonoidAlgebra.ext
        ext w
        exact vanishes hr w (Nat.not_lt_zero _)
      rw [he]
      exact zero_mem _
    | succ m => exact monoC π (Nat.le_succ m) (ih m (Nat.lt_succ_self m) hr hz)

private lemma reduceBound
    (strict : ∀ i, consequences π (i+1) ⊓ lower K X (i+1) ≤ consequences π i)
    (hf : f ∈ lower K X (n+1)) (hc : f ∈ consequences π m) :
    f ∈ consequences π n := by
  induction m with
  | zero => exact monoC π (Nat.zero_le _) hc
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · exact monoC π h hc
    apply ih
    refine strict m ⟨hc, ?_⟩
    exact incl (P := (· < n+1)) (Q := (· < m+1)) (fun i hi => by omega) hf

end OMA.S_mo_470322_c2

open OMA.S_mo_470322_c2

theorem OMA.solution : type_of% @OMA.S_mo_470322_c2.main := by
  intro K X A _ _ _ π _ pre
  constructor
  · intro n
    refine ⟨le_antisymm (Submodule.map_mono inStep) ?_, fun q _ => symbolZero π n q⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, b, hb, rfl⟩ := Submodule.mem_sup.mp (splitStep hx)
    exact ⟨q, hq, by rw [map_add, lowZero π hb, add_zero]⟩
  constructor
  · intro quad n f hf
    exact bounded π quad hf.2 (relZero π hf.1)
  intro strict n
  apply le_antisymm
  · intro q hq
    obtain ⟨b, hb, hz⟩ := (symbolZero π n q).1 (LinearMap.mem_ker.mp hq.2)
    obtain ⟨m, hm⟩ := pre _ hz
    have hf : q - b ∈ lower K X (n+1) := sub_mem (inStep hq.1) (lowStep hb)
    obtain ⟨d, hd, r, hr, he⟩ :=
      Submodule.mem_sup.mp (leading π (reduceBound π strict hf hm))
    have eq : q - d = 0 := by
      apply uniqueTop (sub_mem hq.1 (homogeneous π hd))
      have e : q - d = r + b := by
        rw [eq_add_of_sub_eq he.symm]
        abel
      rw [e]
      exact add_mem hr hb
    rwa [sub_eq_zero.mp eq]
  · intro q hq
    refine ⟨homogeneous π hq, LinearMap.mem_ker.mpr ?_⟩
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (lifting π hq)
    rw [map_add, lowZero π hd, add_zero]
    exact (symbolZero π n c).2 ⟨0, zero_mem _, by rw [sub_zero, relZero π hc]⟩
