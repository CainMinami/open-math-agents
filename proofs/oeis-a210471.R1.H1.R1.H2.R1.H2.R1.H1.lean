import OMAReductions.R_oeis_a210471_R1_H1_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
/- Extend the repeat-witness method used by @kimihiro64 in R1.H1.R1.
An entry packs two indices a < b at which the orbit agrees. For a
later index k ≥ b, the same state occurs at k-b+a. Thus the finite
prefix bounds all iterates, even without the parity test on the output. -/
namespace OrbitBound

private def step (m u : ℕ) := if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1)

private def value (m : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | i+1 => step m (value m i)

private lemma orbit (m i : ℕ) : value m i = (step m)^[i] (m+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [value, ih, Function.iterate_succ_apply']

private lemma bounded (m a b : ℕ) (lt : a < b) (eq : value m a = value m b) :
    ∃ B, ∀ k, (step m)^[k] (m+1) ≤ B := by
  let f := fun k => (step m)^[k] (m+1)
  rw [orbit, orbit] at eq
  refine ⟨(Finset.range b).sup f, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < b
    · exact Finset.le_sup (f := f) (Finset.mem_range.mpr small)
    · have h := ih (k-b+a) (by omega)
      rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega : b ≤ k)] at h
      exact h

private def Piece (s length : ℕ) := ∀ i : Fin length,
    ∃ B, ∀ k, (step (s+2*i.val))^[k] (s+2*i.val+1) ≤ B

private lemma piece (s length data : ℕ) (ok : ∀ i : Fin length,
    let d := data >>> (22*i.val)
    let m := s+2*i.val
    d % 2048 < d / 2048 % 2048 ∧ value m (d % 2048) = value m (d / 2048 % 2048)) :
    Piece s length := by
  intro i
  exact bounded _ _ _ (ok i).1 (ok i).2

private lemma join {s : ℕ} (a b : ℕ) (l : Piece s a) (r : Piece (s+2*a) b) :
    Piece s (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact l ⟨_,h⟩
  · have t := r ⟨i.val-a,by omega⟩
    simp only [show s+2*a+2*(i.val-a) = s+2*i.val by omega] at t
    exact t

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p551 : Piece 551 17 :=
  piece 551 17 0x14b8e30c80012f00043217c5c0511940006a0340240258081c3642a95f9122340c8ae8891e022970a672e00009e088 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p585 : Piece 585 17 :=
  piece 585 17 0x5c0243ee1b517913118080ca0883f03901501c20c070918ff1d820d0e83c4ea00c6900f23a0157c85d03405037005 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p619 : Piece 619 17 :=
  piece 619 17 0xbe8458ba4243f00943c138568030ee02d648f7410270900421da014860a82383c01a8113d20747102b08601e2e13c (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p653 : Piece 653 17 :=
  piece 653 17 0xac925170171440000bc0002c82f36e52e1a264100001b084f4da4444d8020a8000640380b8088520503d2014e588d (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p687 : Piece 687 17 :=
  piece 687 17 0xf80d3562bec0cff13e0ed6c2743aa0643b8690c602480000228091358da43e16c3101f324210900c00d000856016 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p721 : Piece 721 17 :=
  piece 721 17 0x11d08d21a0141682477ebcc920760e40b89f90b5723cc990d35f46b9230000520154f169880ef0ce953262000b103e (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p755 : Piece 755 17 :=
  piece 755 17 0x178118176034d08e14804f06880070206dae88147421cb00005841786e08c2f633cfa86d16c009fe8aa2901105480b (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p789 : Piece 789 18 :=
  piece 789 18 0x1c02f0340584243787800c4161911893656c5e9430022521607b83303c054ef80f2462aca606a42000d3e0001560bc6c861 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p825 : Piece 825 17 :=
  piece 825 17 0x7e8c658262dde90d6340f9b5877162014b890539a6362588b11c03cfc0001dc0c87b8931981816224c1dc1ece90f1 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p859 : Piece 859 17 :=
  piece 859 17 0x11d8475444f82f81d3d03049a8dd1ea3651f8055c601ca28bd1f0098118074ca55d7f9643e80b85600c360342720a6 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p893 : Piece 893 17 :=
  piece 893 17 0x1a59db48a0409285177a374400064da45c9d83704807269b2f3c61245a80077c0dccf13e2480219a0f4768c3889875 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p927 : Piece 927 18 :=
  piece 927 18 0x634578130006940b0b68472e42d0b301a2fc248848be2100593f1523643b95c1b0718008818074220a9351262a234e5f0bb (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p963 : Piece 963 17 :=
  piece 963 17 0x9690a232215390260480090e8fa906aa4738373c8470df8654c06b92e8006040a84980380e021530961e605c12803 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p997 : Piece 997 17 :=
  piece 997 17 0x1622232342403882201a000c98971361fc0f0000ee02456088b08690e08811382059701377c9187484537c3c9d983f (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p1031 : Piece 1031 17 :=
  piece 1031 17 0x2162000a0090a78957e26ac8288d2f00cd249cd0f818d75000828000a60fc44455a850622703e1ed91fc5f5dc3502e (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem p1065 : Piece 1065 18 :=
  piece 1065 18 0x8b80003502818a0d6200dc10c109948b0178030bf8025261dc3c0002ec2310f83f77a1f4420567e27955086d2a03dd90a4c (by decide +kernel)

private theorem full : Piece 551 275 :=
  (join 137 138 (join 68 69 (join 34 34 (join 17 17 p551 p585) (join 17 17 p619 p653)) (join 34 35 (join 17 17 p687 p721) (join 17 18 p755 p789))) (join 69 69 (join 34 35 (join 17 17 p825 p859) (join 17 18 p893 p927)) (join 34 35 (join 17 17 p963 p997) (join 17 18 p1031 p1065))))

end OrbitBound

theorem OMA.solution : OMA.R_oeis_a210471_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi odd _
  obtain ⟨B,hB⟩ := OrbitBound.full ⟨(m-551)/2,by omega⟩
  simp only [show 551 + 2*((m-551)/2) = m by omega] at hB
  exact ⟨B,fun k _ => hB k⟩

