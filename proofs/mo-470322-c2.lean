import OMAStatements.S_mo_470322_c2

namespace OMA.S_mo_470322_c2
variable {K X A : Type} [Field K] [Ring A] [Algebra K A]
variable {n m : ℕ} {f : Free K X}

private lemma incl {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) :
    words K X P ≤ words K X Q :=
  Submodule.span_mono fun _ ⟨u, hu, e⟩ => ⟨u, h _ hu, e⟩

private lemma inStep : H K X n ≤ lower K X (n+1) :=
  incl (fun i (h : i = n) => by omega)

private lemma splitStep : lower K X (n+1) ≤ H K X n ⊔ lower K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, h, rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, h, rfl⟩)

private lemma uniqueTop (hf : f ∈ H K X n) (hl : f ∈ lower K X n) : f = 0 := by
  have key : ∀ P, words K X P =
      MonoidAlgebra.supported K K {u : FreeMonoid X | P u.length} := fun P => by
    rw [words, MonoidAlgebra.supported_eq_span_single]
    congr 1; ext; simp [word, eq_comm]
  rw [H, key, MonoidAlgebra.mem_supported'] at hf
  rw [lower, key, MonoidAlgebra.mem_supported'] at hl
  apply MonoidAlgebra.ext
  ext u
  by_cases h : u.length = n
  · exact hl u (by simp [h])
  · exact hf u h

private lemma sandwich (u v : FreeMonoid X) (hf : f ∈ H K X m) :
    word K u * f * word K v ∈ H K X (u.length + m + v.length) := by
  refine (Submodule.map_span_le (LinearMap.mulLeftRight K (word K u, word K v)) _ _).2 ?_
    (Submodule.mem_map_of_mem hf)
  rintro _ ⟨w, hw, rfl⟩
  exact Submodule.subset_span ⟨u * w * v, by simp [show w.length = m from hw], by simp [word]⟩

variable (π : Free K X →ₐ[K] A)
private lemma symbolZero (n : ℕ) (q : Free K X) :
    symbol π n q = 0 ↔ ∃ b ∈ lower K X n, π (q - b) = 0 := by
  simp [symbol, sub_eq_zero, @eq_comm _ (π q)]

private lemma relZero (hf : f ∈ consequences π n) : π f = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker π.toLinearMap)).2 ?_ hf
  rintro _ ⟨_, _, _, _, _, _, _, h, rfl⟩
  simp [h, -map_add]

private lemma homogeneous : quadraticIdealPiece π n ≤ H K X n :=
  Submodule.span_le.2 fun _ ⟨u, v, _, _, h, hq, _, _, e⟩ => e ▸ h ▸ sandwich u v hq

private lemma below (u v : FreeMonoid X) (h : u.length + m + v.length < n)
    (hf : f ∈ H K X m) : word K u * f * word K v ∈ lower K X n :=
  incl (Q := (· < n)) (P := (· = u.length + m + v.length))
    (fun i hi => by omega) (sandwich u v hf)

private lemma leading : consequences π n ≤ quadraticIdealPiece π n ⊔ lower K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, q, l, h, hq, hl, hz, rfl⟩
  rw [mul_add, add_mul]
  refine add_mem ?_ (Submodule.mem_sup_right (below u v (by omega) hl))
  rcases h.lt_or_eq with lt | eq
  · exact Submodule.mem_sup_right (below u v lt hq)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u,v,q,l,eq,hq,hl,hz,rfl⟩)

private lemma lifting : quadraticIdealPiece π n ≤ consequences π n ⊔ lower K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, q, l, h, hq, hl, hz, rfl⟩
  apply Submodule.mem_sup.mpr
  refine ⟨word K u * (q+l) * word K v,
    Submodule.subset_span ⟨u,v,q,l,h.le,hq,hl,hz,rfl⟩,
    _, neg_mem (below u v (by omega) hl), ?_⟩
  rw [mul_add, add_mul, add_neg_cancel_right]

private lemma monoC (h : m ≤ n) : consequences π m ≤ consequences π n :=
  Submodule.span_mono fun _ ⟨u,v,q,l,hm,hr⟩ => ⟨u,v,q,l,hm.trans h,hr⟩

private lemma bounded
    (quad : ∀ i, H K X i ⊓ LinearMap.ker (symbol π i) = quadraticIdealPiece π i)
    (hf : f ∈ lower K X (n+1)) (hz : π f = 0) : f ∈ consequences π n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨q, hq, b, hb, rfl⟩ := Submodule.mem_sup.mp (splitStep hf)
    have htop : q ∈ quadraticIdealPiece π n := by
      rw [← quad n]
      exact ⟨hq, (symbolZero π n q).2 ⟨-b, neg_mem hb, by rwa [sub_neg_eq_add]⟩⟩
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (lifting π htop)
    rw [add_assoc, map_add, relZero π hc, zero_add] at hz
    rw [add_assoc]
    refine add_mem hc ?_
    have hr := add_mem hd hb
    cases n with
    | zero =>
      simp [words] at hr
      simp [hr]
    | succ m => exact monoC π m.le_succ (ih m m.lt_succ_self hr hz)

private lemma reduceBound
    (strict : ∀ i, consequences π (i+1) ⊓ lower K X (i+1) ≤ consequences π i)
    (hf : f ∈ lower K X (n+1)) (hc : f ∈ consequences π m) :
    f ∈ consequences π n := by
  induction m with
  | zero => exact monoC π (Nat.zero_le _) hc
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · exact monoC π h hc
    exact ih (strict m ⟨hc, incl (P := (· < n+1)) (Q := (· < m+1)) (fun i hi => by omega) hf⟩)

end OMA.S_mo_470322_c2

open OMA.S_mo_470322_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_470322_c2.main := by
  intro K X A _ _ _ π _ pre
  refine ⟨fun n => ⟨le_antisymm (Submodule.map_mono inStep) ?_, fun q _ => symbolZero π n q⟩,
    fun quad n f hf => bounded π quad hf.2 (relZero π hf.1),
    fun strict n => le_antisymm (fun q hq => ?_) (fun q hq => ⟨homogeneous π hq, ?_⟩)⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, b, hb, rfl⟩ := Submodule.mem_sup.mp (splitStep hx)
    have hb0 : symbol π n b = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem hb)
    exact ⟨q, hq, by simp [hb0]⟩
  · obtain ⟨b, hb, hz⟩ := (symbolZero π n q).1 hq.2
    obtain ⟨m, hm⟩ := pre _ hz
    obtain ⟨d, hd, r, hr, he⟩ := Submodule.mem_sup.mp (leading π (reduceBound π strict
      (sub_mem (inStep hq.1) (incl (fun _ => Nat.lt_succ_of_lt) hb)) hm))
    have eq : q - d = 0 := by
      apply uniqueTop (sub_mem hq.1 (homogeneous π hd))
      rw [show q - d = r + b by rw [eq_add_of_sub_eq he.symm]; abel]
      exact add_mem hr hb
    exact sub_eq_zero.1 eq ▸ hd
  · obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (lifting π hq)
    exact (symbolZero π n _).2 ⟨d, hd, by rw [add_sub_cancel_right, relZero π hc]⟩
