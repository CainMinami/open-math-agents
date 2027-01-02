import OMAStatements.S_mo_353155_c2

open OMA.S_mo_353155_c2 Nat.Partrec Encodable

private theorem num_inj : Function.Injective num := by
  intro m n h
  exact Nat.cast_injective (R := Ordinal.{0}) (Ordinal.toZFSet_injective h)

private theorem bit_inj : Function.Injective bit := by
  intro b c h
  have e := num_inj h
  cases b <;> cases c <;> simp_all

private theorem graph_inj : Function.Injective graph := by
  intro a b e
  funext x
  have hx : ZFSet.pair (bit x) (bit (a x)) ∈ graph b :=
    e ▸ ZFSet.mem_range_self (f := fun y => ZFSet.pair (bit y) (bit (a y))) x
  obtain ⟨y, hy⟩ := ZFSet.mem_range.mp hx
  obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.mp hy
  have := bit_inj h₁
  subst y
  exact (bit_inj h₂).symm

private theorem at_eval (a : Free) (b : Bool) :
    ZFSet.pair (graph a) (bit true) ∈
      ZFSet.range (fun t : Free => ZFSet.pair (graph t) (bit (t b))) ↔ a b = true := by
  simp only [ZFSet.mem_range, ZFSet.pair_inj, graph_inj.eq_iff, bit_inj.eq_iff,
    exists_eq_left]

private theorem forcing_iff (v : V) :
    forces ⊤ v ↔ ¬ ∃ n : V, n ∈ v ∧ sentence n := by
  have e : forces ⊤ v ↔ assertion v :=
    ⟨fun h => h (show () ∈ (⊤ : TopologicalSpace.Opens Unit) from trivial),
     fun h _ _ => h⟩
  rw [e]
  constructor
  · rintro ⟨h, hh, hg, hn⟩
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hh
    rw [at_eval] at hg hn
    cases b
    · exact fun hp => Bool.false_ne_true (hg.mpr hp)
    · exact absurd hn (by decide)
  · intro hp
    refine ⟨_, ZFSet.mem_range_self
      (f := fun b : Bool => ZFSet.range fun a : Free => ZFSet.pair (graph a) (bit (a b)))
      false, ?_, ?_⟩
    · rw [at_eval]
      exact iff_of_false Bool.false_ne_true hp
    · rw [at_eval]
      decide

private theorem decode_sentence (c : Code) :
    sentence (num (encode c)) ↔ (c.eval 0).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨⟨d,k,x⟩, hw⟩, he⟩ := ZFSet.mem_range.mp hz
    have hd : d = c := encode_injective (num_inj (ZFSet.pair_inj.mp he).1)
    subst d
    exact ⟨x, Code.evaln_sound (k := k) hw⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    exact ⟨ZFSet.pair (num k) (num x), ZFSet.mem_range.mpr ⟨⟨(c,k,x), hk⟩, rfl⟩⟩

private theorem singleton_query (c : Code) :
    forces ⊤ (codes [c]) ↔ ¬ (c.eval 0).Dom := by
  rw [forcing_iff, ← decode_sentence]
  apply not_congr
  constructor
  · rintro ⟨n, hn, hs⟩
    obtain ⟨⟨d, hd⟩, rfl⟩ := ZFSet.mem_range.mp hn
    obtain rfl := List.mem_singleton.mp hd
    exact hs
  · exact fun h => ⟨_, ZFSet.mem_range.mpr ⟨⟨c, by simp⟩, rfl⟩, h⟩

private theorem serialize : Computable fun c : Code => word [c] := by
  have s : Primrec fun c : Code => [c] := Primrec.list_cons.comp Primrec.id (Primrec.const [])
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.encode.comp s))
    (Primrec.const true).to₂).to_comp

theorem OMA.solution : type_of% @OMA.S_mo_353155_c2.main := by
  rintro ⟨r,d,hr,hd,h⟩
  apply ComputablePred.halting_problem 0
  have hc : ComputablePred fun c : Code => ¬ (c.eval 0).Dom := by
    refine ComputablePred.computable_iff.mpr ⟨_, hd.comp (hr.comp serialize), ?_⟩
    exact funext fun c => propext ((h [c]).trans (singleton_query c)).symm
  exact hc.not.of_eq fun c => not_not
