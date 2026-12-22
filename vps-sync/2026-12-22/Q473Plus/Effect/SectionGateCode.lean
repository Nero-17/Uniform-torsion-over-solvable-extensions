import Q473Plus.Effect.SectionGate
namespace Q473Plus.Effect

def enumIndex {X : Type} [DecidableEq X] (f : ℕ → X)
    (onto : Function.Surjective f) (x : X) : {n // f n = x} :=
  let hit := certificate (fun n : ℕ => n) Function.surjective_id
    (fun n => decide (f n = x)) (by simpa using onto x)
  ⟨hit.val, of_decide_eq_true hit.property⟩

abbrev SectionDigits (J : Type) :=
  ℕ × ℕ × ℕ × (ℕ × (J → ℕ)) × (J → ℕ × (J → ℕ)) × (J → ℕ) × ℕ

variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] [Encodable K] {l : ℕ}
    (A : J → Subalgebra K S)

abbrev SectionWitness (l : ℕ) :=
  Σ e b c : ℕ, (S × (∀ j, A j)) × (J → S × (∀ j, A j)) ×
    (∀ j, A j) × (Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)

variable (f : ℕ → S) (g : ∀ j, ℕ → A j)

def sectionDecode (l : ℕ) (n : ℕ) : Option (SectionWitness A l) := do
  let (e,b,c,s,W,v,u) ← Encodable.decode (α := SectionDigits J) n
  let U ← Encodable.decode (α := Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K) u
  return ⟨e,b,c,(f s.1,fun j => g j (s.2 j)),
    (fun i => (f (W i).1, fun j => g j ((W i).2 j))), (fun j => g j (v j)), U⟩

variable [DecidableEq S] (hf : Function.Surjective f) (hg : ∀ j, Function.Surjective (g j))

def sectionEncode (x : SectionWitness A l) : ℕ :=
  let idx := fun y : S × (∀ j, A j) =>
    ((enumIndex f hf y.1).val, fun j => (enumIndex (g j) (hg j) (y.2 j)).val)
  let ⟨e,b,c,s,W,v,U⟩ := x
  Encodable.encode (α := SectionDigits J) (e,b,c,idx s,fun i => idx (W i),
    (fun j => (enumIndex (g j) (hg j) (v j)).val),Encodable.encode U)

set_option maxHeartbeats 1000000 in
theorem sectionDecode_encode (x : SectionWitness A l) :
    sectionDecode A f g l (sectionEncode A f g hf hg x) = some x := by
  rcases x with ⟨e,b,c,s,W,v,U⟩
  simp [sectionEncode, sectionDecode, Encodable.encodek,
    (enumIndex f hf _).property, (enumIndex (g _) (hg _) _).property]

variable (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))

def witnessGate (x : SectionWitness A l) : Bool :=
  let ⟨e,b,c,s,W,v,U⟩ := x
  sectionGate A h t H e b c s W U v

def sectionCodeGate (n : ℕ) : Bool :=
  ((sectionDecode A f g l n).map (witnessGate A h t H)).getD false

theorem sectionCodeGate_iff (n : ℕ) :
    sectionCodeGate A f g h t H n = true ↔
      ∃ x, sectionDecode A f g l n = some x ∧ witnessGate A h t H x = true := by
  unfold sectionCodeGate
  cases sectionDecode A f g l n with
  | none =>
    constructor
    · intro hfalse
      contradiction
    · rintro ⟨x,hx,_⟩
      contradiction
  | some y =>
    constructor
    · exact fun hy => ⟨y,rfl,hy⟩
    · rintro ⟨x,hx,ok⟩
      cases hx
      exact ok

theorem sectionCodeGate_encode (x : SectionWitness A l) :
    sectionCodeGate A f g h t H (sectionEncode A f g hf hg x) = witnessGate A h t H x := by
  unfold sectionCodeGate
  rw [sectionDecode_encode]
  rfl
include hf hg in
theorem sectionCodeGate_exact (e b c : ℕ)
    (s : S × (∀ j, A j)) (W : J → S × (∀ j, A j))
    (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)
    (v : ∀ j, A j) :
    (∃ n, sectionDecode A f g l n = some ⟨e,b,c,s,W,v,U⟩ ∧
      sectionCodeGate A f g h t H n = true) ↔ sectionGate A h t H e b c s W U v = true := by
  constructor
  · rintro ⟨n,hn,ok⟩
    unfold sectionCodeGate at ok
    rw [hn] at ok
    exact ok
  · intro ok
    refine ⟨sectionEncode A f g hf hg ⟨e,b,c,s,W,v,U⟩, sectionDecode_encode A f g hf hg _, ?_⟩
    rw [sectionCodeGate_encode]
    exact ok

end Q473Plus.Effect
