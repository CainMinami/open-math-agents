import OMAStatements.S_arxiv_2608_21648_c2

/-
Route. The paper's Theorem 7.1 gives the negative answer on catalogue graphs of 20 to 29 vertices. Here the
same phenomenon is exhibited on a graph with 4 vertices and 10 edges, found by a computer search. Its
opposite-diamond partition has the blocks b0, b1, b2; swapping the edges (1,0) and (1,3) between b0 and b1
gives the noncanonical partition c0, c1, b2. For both partitions the certificate uses two record systems,
each with one write-preserve-use certificate (fork at 0, offload word b2, use word the first block), whose
pair orbits are (2,0), (0,2) and (2,0), (1,3); the first block-1 word is a translation with odd gain in one
direction and its square one with even gain back. The behavioural quotient is computed round by round with
tables, and all finite checks are closed by kernel decisions.
-/

namespace OMA.P_arxiv_2608_21648_c2

open OMA.S_arxiv_2608_21648_c2

def E0 : Finset (Edge 4) := {(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0)}
def b0 : Finset (Edge 4) := {(0,1),(1,0),(2,3)}
def b1 : Finset (Edge 4) := {(0,2),(1,3),(2,0)}
def b2 : Finset (Edge 4) := {(0,3),(1,2),(2,1),(3,0)}
def c0 : Finset (Edge 4) := {(0,1),(1,3),(2,3)}
def c1 : Finset (Edge 4) := {(0,2),(1,0),(2,0)}
def Pt : Finset (Finset (Edge 4)) := {b0, b1, b2}
def Pc : Finset (Finset (Edge 4)) := {c0, c1, b2}

instance decWordRel {n : ℕ} : ∀ (w : List (Finset (Edge n))) (v x : Fin n), Decidable (wordRel w v x)
  | [], v, x => inferInstanceAs (Decidable (v = x))
  | C :: w, v, x =>
    have := fun u => decWordRel w u x
    inferInstanceAs (Decidable (∃ u, (v, u) ∈ C ∧ wordRel w u x))

instance decIsSingleton {n : ℕ} (w : List (Finset (Edge n))) (v x : Fin n) :
    Decidable (IsSingleton (wordRel w) v x) :=
  inferInstanceAs (Decidable (wordRel w v x ∧ ∀ y, wordRel w v y → y = x))

instance decPairStep {n : ℕ} (w : List (Finset (Edge n))) (x y : Fin n × Fin n) :
    Decidable (PairStep (wordRel w) x y) :=
  inferInstanceAs (Decidable (IsSingleton (wordRel w) x.1 y.1 ∧ IsSingleton (wordRel w) x.2 y.2))

instance decCertSupp {n : ℕ} (c : Cert n) (x : Fin n) : Decidable (c.InSupport x) :=
  inferInstanceAs (Decidable (∃ pr ∈ c.orbit, pr.1 = x ∨ pr.2 = x))

instance decRecSupp {n : ℕ} (X : RecSys n) (x : Fin n) : Decidable (X.InSupport x) :=
  inferInstanceAs (Decidable (∃ c ∈ X.certs, c.InSupport x))

/-! ### The behavioural quotients -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qRound_succ_iff {n : ℕ} (P : Finset (Finset (Edge n))) (t : ℕ) (Q : Fin n → Fin n → Bool)
    (h : ∀ v w, qRound P t v w ↔ Q v w = true) (v v' : Fin n) :
    qRound P (t + 1) v v' ↔ ∀ C ∈ P,
      (∀ w, (v, w) ∈ C → ∃ w', (v', w') ∈ C ∧ Q w w' = true) ∧
      (∀ w', (v', w') ∈ C → ∃ w, (v, w) ∈ C ∧ Q w w' = true) := by
  simp only [qRound, h]

def T0 : Fin 4 → Fin 4 → Bool := fun _ _ => true
def T1 : Fin 4 → Fin 4 → Bool := fun v w => decide ((![0, 0, 0, 1] : Fin 4 → ℕ) v = ![0, 0, 0, 1] w)
def Tt : Fin 4 → Fin 4 → Bool := fun v w => decide (v = w)
def Tc : Fin 4 → Fin 4 → Bool := fun v w => decide ((![0, 1, 1, 2] : Fin 4 → ℕ) v = ![0, 1, 1, 2] w)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem mem_Pt (C : Finset (Edge 4)) : C ∈ Pt ↔ C = b0 ∨ C = b1 ∨ C = b2 := by
  simp [Pt]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem mem_Pc (C : Finset (Edge 4)) : C ∈ Pc ↔ C = c0 ∨ C = c1 ∨ C = b2 := by
  simp [Pc]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem forall_Pt (p : Finset (Edge 4) → Prop) : (∀ C ∈ Pt, p C) ↔ p b0 ∧ p b1 ∧ p b2 := by
  simp only [mem_Pt]
  constructor
  · intro h; exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  · rintro ⟨h0, h1, h2⟩ C (rfl | rfl | rfl) <;> assumption

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem forall_Pc (p : Finset (Edge 4) → Prop) : (∀ C ∈ Pc, p C) ↔ p c0 ∧ p c1 ∧ p b2 := by
  simp only [mem_Pc]
  constructor
  · intro h; exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  · rintro ⟨h0, h1, h2⟩ C (rfl | rfl | rfl) <;> assumption

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qt0 : ∀ v w, qRound Pt 0 v w ↔ T0 v w = true := by
  intro v w; simp [qRound, T0]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qt1 : ∀ v w, qRound Pt 1 v w ↔ T1 v w = true := by
  intro v w; rw [qRound_succ_iff Pt 0 T0 qt0, forall_Pt]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qt2 : ∀ v w, qRound Pt 2 v w ↔ Tt v w = true := by
  intro v w; rw [qRound_succ_iff Pt 1 T1 qt1, forall_Pt]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qt3 : ∀ v w, qRound Pt 3 v w ↔ Tt v w = true := by
  intro v w; rw [qRound_succ_iff Pt 2 Tt qt2, forall_Pt]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qt4 : ∀ v w, qRound Pt 4 v w ↔ Tt v w = true := by
  intro v w; rw [qRound_succ_iff Pt 3 Tt qt3, forall_Pt]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qc0 : ∀ v w, qRound Pc 0 v w ↔ T0 v w = true := by
  intro v w; simp [qRound, T0]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qc1 : ∀ v w, qRound Pc 1 v w ↔ T1 v w = true := by
  intro v w; rw [qRound_succ_iff Pc 0 T0 qc0, forall_Pc]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qc2 : ∀ v w, qRound Pc 2 v w ↔ Tc v w = true := by
  intro v w; rw [qRound_succ_iff Pc 1 T1 qc1, forall_Pc]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qc3 : ∀ v w, qRound Pc 3 v w ↔ Tc v w = true := by
  intro v w; rw [qRound_succ_iff Pc 2 Tc qc2, forall_Pc]; revert v w; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem qc4 : ∀ v w, qRound Pc 4 v w ↔ Tc v w = true := by
  intro v w; rw [qRound_succ_iff Pc 3 Tc qc3, forall_Pc]; revert v w; decide +kernel

instance instSameClsPt (v w : Fin 4) : Decidable (SameCls Pt v w) :=
  decidable_of_iff (Tt v w = true) (qt4 v w).symm

instance instSameClsPc (v w : Fin 4) : Decidable (SameCls Pc v w) :=
  decidable_of_iff (Tc v w = true) (qc4 v w).symm

/-! ### The certificates for the canonical partition -/

def certXt : Cert 4 :=
  { s := 0, A := b0, B := b2, l := 1, r := 3, o := [b2], p := 2, q := 0, z := [b1],
    orbit := [(2, 0), (0, 2)], pre := 0, u := [b0] }

def certYt : Cert 4 :=
  { s := 0, A := b0, B := b2, l := 1, r := 3, o := [b2], p := 2, q := 0, z := [b2],
    orbit := [(2, 0), (1, 3)], pre := 0, u := [b0] }

def Xt : RecSys 4 := { certs := [certXt], x0 := 0, x1 := 2 }
def Yt : RecSys 4 := { certs := [certYt], x0 := 0, x1 := 2 }

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem word_Pt {w : List (Finset (Edge 4))} (h : ∀ C ∈ w, C = b0 ∨ C = b1 ∨ C = b2) : IsWord Pt w :=
  fun C hC => (mem_Pt C).2 (h C hC)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem certXt_valid : certXt.Valid Pt := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact (mem_Pt _).2 (Or.inl rfl)
  · exact (mem_Pt _).2 (Or.inr (Or.inr rfl))
  · decide +kernel
  · exact word_Pt (by simp [certXt])
  · decide +kernel
  · exact word_Pt (by simp [certXt])
  · simp [certXt]
  · decide +kernel
  · decide +kernel
  · exact word_Pt (by simp [certXt])
  · simp [certXt]
  · decide +kernel
  · decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem certYt_valid : certYt.Valid Pt := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact (mem_Pt _).2 (Or.inl rfl)
  · exact (mem_Pt _).2 (Or.inr (Or.inr rfl))
  · decide +kernel
  · exact word_Pt (by simp [certYt])
  · decide +kernel
  · exact word_Pt (by simp [certYt])
  · simp [certYt]
  · decide +kernel
  · decide +kernel
  · exact word_Pt (by simp [certYt])
  · simp [certYt]
  · decide +kernel
  · decide +kernel


set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Xt_ne_Yt : Xt ≠ Yt := by
  intro h
  have := congrArg (fun X : RecSys 4 => X.certs.map Cert.orbit) h
  revert this; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Xt_valid : Xt.Valid Pt := by
  refine ⟨by simp [Xt], by decide +kernel, ?_⟩
  intro c hc
  simp only [Xt, List.mem_singleton] at hc
  subst hc
  exact ⟨certXt_valid, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Yt_valid : Yt.Valid Pt := by
  refine ⟨by simp [Yt], by decide +kernel, ?_⟩
  intro c hc
  simp only [Yt, List.mem_singleton] at hc
  subst hc
  exact ⟨certYt_valid, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem trXYt : Translation Pt Xt Yt [b1] true :=
  ⟨Xt_ne_Yt, word_Pt (by simp), by simp, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem trYXt : Translation Pt Yt Xt [b1, b1] false :=
  ⟨Xt_ne_Yt.symm, word_Pt (by simp), by simp, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem WPU_Pt : WPUParity Pt := by
  refine ⟨[Xt, Yt], ?_, ⟨?_, by simp⟩, ⟨Xt, by simp, Yt, by simp, ⟨_, _, trXYt⟩, ⟨_, _, trYXt⟩⟩,
    ⟨Xt, by simp, Yt, by simp, Or.inl (by decide +kernel)⟩,
    ⟨Xt, by simp, Yt, by simp, Xt_ne_Yt, certXt, by simp [Xt], by decide, false, [b1],
      word_Pt (by simp), by simp, [0, 2], rfl, by decide +kernel, by decide +kernel⟩,
    ⟨[(Xt, [b1], true), (Yt, [b1, b1], false)], by simp, ?_, ?_, by decide⟩⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact Xt_valid
    · exact Yt_valid
  · simp [Xt_ne_Yt]
  · intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact trXYt
    · exact trYXt

/-! ### The certificates for the noncanonical partition -/

def certXc : Cert 4 :=
  { s := 0, A := c0, B := b2, l := 1, r := 3, o := [b2], p := 2, q := 0, z := [c1],
    orbit := [(2, 0), (0, 2)], pre := 0, u := [c0] }

def certYc : Cert 4 :=
  { s := 0, A := c0, B := b2, l := 1, r := 3, o := [b2], p := 2, q := 0, z := [b2],
    orbit := [(2, 0), (1, 3)], pre := 0, u := [c0] }

def Xc : RecSys 4 := { certs := [certXc], x0 := 0, x1 := 2 }
def Yc : RecSys 4 := { certs := [certYc], x0 := 0, x1 := 2 }

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem word_Pc {w : List (Finset (Edge 4))} (h : ∀ C ∈ w, C = c0 ∨ C = c1 ∨ C = b2) : IsWord Pc w :=
  fun C hC => (mem_Pc C).2 (h C hC)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem certXc_valid : certXc.Valid Pc := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact (mem_Pc _).2 (Or.inl rfl)
  · exact (mem_Pc _).2 (Or.inr (Or.inr rfl))
  · decide +kernel
  · exact word_Pc (by simp [certXc])
  · decide +kernel
  · exact word_Pc (by simp [certXc])
  · simp [certXc]
  · decide +kernel
  · decide +kernel
  · exact word_Pc (by simp [certXc])
  · simp [certXc]
  · decide +kernel
  · decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem certYc_valid : certYc.Valid Pc := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact (mem_Pc _).2 (Or.inl rfl)
  · exact (mem_Pc _).2 (Or.inr (Or.inr rfl))
  · decide +kernel
  · exact word_Pc (by simp [certYc])
  · decide +kernel
  · exact word_Pc (by simp [certYc])
  · simp [certYc]
  · decide +kernel
  · decide +kernel
  · exact word_Pc (by simp [certYc])
  · simp [certYc]
  · decide +kernel
  · decide +kernel


set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Xc_ne_Yt : Xc ≠ Yc := by
  intro h
  have := congrArg (fun X : RecSys 4 => X.certs.map Cert.orbit) h
  revert this; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Xc_valid : Xc.Valid Pc := by
  refine ⟨by simp [Xc], by decide +kernel, ?_⟩
  intro c hc
  simp only [Xc, List.mem_singleton] at hc
  subst hc
  exact ⟨certXc_valid, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Yc_valid : Yc.Valid Pc := by
  refine ⟨by simp [Yc], by decide +kernel, ?_⟩
  intro c hc
  simp only [Yc, List.mem_singleton] at hc
  subst hc
  exact ⟨certYc_valid, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem trXYc : Translation Pc Xc Yc [c1] true :=
  ⟨Xc_ne_Yt, word_Pc (by simp), by simp, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem trYXc : Translation Pc Yc Xc [c1, c1] false :=
  ⟨Xc_ne_Yt.symm, word_Pc (by simp), by simp, by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem WPU_Pc : WPUParity Pc := by
  refine ⟨[Xc, Yc], ?_, ⟨?_, by simp⟩, ⟨Xc, by simp, Yc, by simp, ⟨_, _, trXYc⟩, ⟨_, _, trYXc⟩⟩,
    ⟨Xc, by simp, Yc, by simp, Or.inl (by decide +kernel)⟩,
    ⟨Xc, by simp, Yc, by simp, Xc_ne_Yt, certXc, by simp [Xc], by decide, false, [c1],
      word_Pc (by simp), by simp, [0, 2], rfl, by decide +kernel, by decide +kernel⟩,
    ⟨[(Xc, [c1], true), (Yc, [c1, c1], false)], by simp, ?_, ?_, by decide⟩⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact Xc_valid
    · exact Yc_valid
  · simp [Xc_ne_Yt]
  · intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact trXYc
    · exact trYXc


/-! ### The two partitions and the opposite-diamond components -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem E0_loopless : Loopless E0 := by
  unfold Loopless; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Pt_partition : IsEdgePartition E0 Pt := by
  refine ⟨?_, ?_, ?_⟩
  · rw [forall_Pt]; exact ⟨⟨(0, 1), by decide +kernel⟩, ⟨(0, 2), by decide +kernel⟩, ⟨(0, 3), by decide +kernel⟩⟩
  · rw [forall_Pt]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_Pt]; refine ⟨?_, ?_, ?_⟩) <;>
      first | exact fun h => absurd rfl h | exact fun _ => by decide +kernel
  · intro e
    simp only [mem_Pt, exists_eq_or_imp, exists_eq_left]
    revert e; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Pc_partition : IsEdgePartition E0 Pc := by
  refine ⟨?_, ?_, ?_⟩
  · rw [forall_Pc]; exact ⟨⟨(0, 1), by decide +kernel⟩, ⟨(0, 2), by decide +kernel⟩, ⟨(0, 3), by decide +kernel⟩⟩
  · rw [forall_Pc]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_Pc]; refine ⟨?_, ?_, ?_⟩) <;>
      first | exact fun h => absurd rfl h | exact fun _ => by decide +kernel
  · intro e
    simp only [mem_Pc, exists_eq_or_imp, exists_eq_left]
    revert e; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Every diamond keeps its opposite edges inside one block of `Pt`. -/
theorem diamond_blocks : ∀ x a b y : Fin 4, x ≠ a → x ≠ b → x ≠ y → a ≠ b → a ≠ y → b ≠ y →
    (x, a) ∈ E0 → (x, b) ∈ E0 → (a, y) ∈ E0 → (b, y) ∈ E0 →
    (((x, a) ∈ b0 ↔ (b, y) ∈ b0) ∧ ((x, a) ∈ b1 ↔ (b, y) ∈ b1) ∧ ((x, a) ∈ b2 ↔ (b, y) ∈ b2)) ∧
    (((x, b) ∈ b0 ↔ (a, y) ∈ b0) ∧ ((x, b) ∈ b1 ↔ (a, y) ∈ b1) ∧ ((x, b) ∈ b2 ↔ (a, y) ∈ b2)) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem opp_preserves (B : Finset (Edge 4)) (hB : B ∈ Pt) (e f : Edge 4) (h : OppAdj E0 e f) :
    e ∈ B ↔ f ∈ B := by
  obtain ⟨x, a, b, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h⟩ := h
  have hd := diamond_blocks x a b y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases (mem_Pt B).1 hB with rfl | rfl | rfl
    · exact hd.1.1
    · exact hd.1.2.1
    · exact hd.1.2.2
  · rcases (mem_Pt B).1 hB with rfl | rfl | rfl
    · exact hd.2.1
    · exact hd.2.2.1
    · exact hd.2.2.2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem eqv_preserves (B : Finset (Edge 4)) (hB : B ∈ Pt) (e f : Edge 4)
    (h : Relation.EqvGen (OppAdj E0) e f) : e ∈ B ↔ f ∈ B := by
  have hequiv : Equivalence (fun e f : Edge 4 => (e ∈ B ↔ f ∈ B)) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  exact (Equivalence.eqvGen_iff hequiv).1 (Relation.EqvGen.mono (fun e f h => opp_preserves B hB e f h) e f h)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem oppAdj_of {e f : Edge 4} (h : OppAdj E0 e f) : Relation.EqvGen (OppAdj E0) e f :=
  Relation.EqvGen.rel _ _ h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem root_b0 : ∀ f ∈ b0, Relation.EqvGen (OppAdj E0) (2, 3) f := by
  intro f hf
  have h01 : OppAdj E0 (0, 1) (2, 3) := ⟨0, 1, 2, 3, by decide +kernel⟩
  have h10 : OppAdj E0 (1, 0) (2, 3) := ⟨1, 0, 2, 3, by decide +kernel⟩
  simp only [b0, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact Relation.EqvGen.symm _ _ (oppAdj_of h01)
  · exact Relation.EqvGen.symm _ _ (oppAdj_of h10)
  · exact Relation.EqvGen.refl _

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem root_b1 : ∀ f ∈ b1, Relation.EqvGen (OppAdj E0) (1, 3) f := by
  intro f hf
  have h02 : OppAdj E0 (0, 2) (1, 3) := ⟨0, 2, 1, 3, by decide +kernel⟩
  have h13 : OppAdj E0 (1, 3) (2, 0) := ⟨1, 3, 2, 0, by decide +kernel⟩
  simp only [b1, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact Relation.EqvGen.symm _ _ (oppAdj_of h02)
  · exact Relation.EqvGen.refl _
  · exact oppAdj_of h13

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem root_b2 : ∀ f ∈ b2, Relation.EqvGen (OppAdj E0) (1, 2) f := by
  intro f hf
  have h03 : OppAdj E0 (1, 2) (0, 3) := ⟨1, 2, 0, 3, by decide +kernel⟩
  have h30 : OppAdj E0 (1, 2) (3, 0) := ⟨1, 2, 3, 0, by decide +kernel⟩
  have h21 : OppAdj E0 (2, 1) (0, 3) := ⟨2, 1, 0, 3, by decide +kernel⟩
  simp only [b2, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact oppAdj_of h03
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.trans _ _ _ (oppAdj_of h03) (Relation.EqvGen.symm _ _ (oppAdj_of h21))
  · exact oppAdj_of h30

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem connected_Pt (B : Finset (Edge 4)) (hB : B ∈ Pt) :
    ∃ r, ∀ f ∈ B, Relation.EqvGen (OppAdj E0) r f := by
  rcases (mem_Pt B).1 hB with rfl | rfl | rfl
  · exact ⟨_, root_b0⟩
  · exact ⟨_, root_b1⟩
  · exact ⟨_, root_b2⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem class_eq (B : Finset (Edge 4)) (hB : B ∈ Pt) (e : Edge 4) (he : e ∈ B) (f : Edge 4) :
    f ∈ B ↔ f ∈ E0 ∧ Relation.EqvGen (OppAdj E0) e f := by
  constructor
  · intro hf
    refine ⟨(Pt_partition.2.2 f).2 ⟨B, hB, hf⟩, ?_⟩
    obtain ⟨r, hr⟩ := connected_Pt B hB
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hr e he)) (hr f hf)
  · rintro ⟨-, h⟩
    exact (eqv_preserves B hB e f h).1 he

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Pt_opp : (↑Pt : Set (Finset (Edge 4))) = oppPartition E0 := by
  ext C
  simp only [Finset.mem_coe, oppPartition, Set.mem_ofPred_eq]
  constructor
  · intro hC
    obtain ⟨e, he⟩ := Pt_partition.1 C hC
    exact ⟨e, (Pt_partition.2.2 e).2 ⟨C, hC, he⟩, class_eq C hC e he⟩
  · rintro ⟨e, he, hC⟩
    obtain ⟨B, hB, heB⟩ := (Pt_partition.2.2 e).1 he
    have : C = B := by
      ext f
      rw [hC f, class_eq B hB e heB f]
    exact this ▸ hB

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem Pc_not_opp : (↑Pc : Set (Finset (Edge 4))) ≠ oppPartition E0 := by
  intro h
  have hc1 : c1 ∈ oppPartition E0 := by
    rw [← h]; exact (mem_Pc c1).2 (Or.inr (Or.inl rfl))
  obtain ⟨e, -, hC⟩ := hc1
  have h10 : (1, 0) ∈ c1 := by decide +kernel
  have h01 : (0, 1) ∉ c1 := by decide +kernel
  have he10 := ((hC (1, 0)).1 h10).2
  have hchain : Relation.EqvGen (OppAdj E0) (1, 0) (0, 1) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (root_b0 (1, 0) (by decide +kernel)))
      (root_b0 (0, 1) (by decide +kernel))
  exact h01 ((hC (0, 1)).2 ⟨by decide +kernel, Relation.EqvGen.trans _ _ _ he10 hchain⟩)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem transposition : IsTransposition Pt Pc := by
  refine ⟨b0, (mem_Pt _).2 (Or.inl rfl), b1, (mem_Pt _).2 (Or.inr (Or.inl rfl)), by decide +kernel,
    (1, 0), by decide +kernel, (1, 3), by decide +kernel, ?_⟩
  decide +kernel

end OMA.P_arxiv_2608_21648_c2

open OMA.S_arxiv_2608_21648_c2 OMA.P_arxiv_2608_21648_c2 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21648_c2.main := by
  refine ⟨fun hall => Pc_not_opp (hall 4 E0 Pc E0_loopless Pc_partition WPU_Pc), 4, E0, Pt, Pc,
    E0_loopless, Pt_partition, Pt_opp, WPU_Pt, Pc_partition, transposition, Pc_not_opp, WPU_Pc⟩
