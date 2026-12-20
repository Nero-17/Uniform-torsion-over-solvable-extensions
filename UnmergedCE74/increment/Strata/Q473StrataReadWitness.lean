import SearchLift21Read
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option synthInstance.maxSize 5000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (z t))
theorem read21_witness [∀ i, DecidableEq (J i)] (a : wideNode J D) (k d : ℕ) (b : wideNode J D)
    (h : read21 J F cs f N e z P rep a k = some (d,b)) :
    Branches19Tables (wideOccurs J F cs f N) a d b ∧
    ∃ u : Code21 (bSize a.1) (pSize J e a.1),
      Encodable.decode k = some u ∧ out21 J e a.1 a.2 u = (d,b) ∧
      d = u.2.1 ∧ b.2.1 = a.2.1 := by
  refine ⟨read21_sound J F cs f N e z P rep a k d b h, ?_⟩
  unfold read21 at h
  obtain ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp h
  split at hr
  · have he := Option.some.inj hr
    refine ⟨u,hu,he,?_,?_⟩
    · exact (congrArg Prod.fst he).symm
    · exact (congrArg (fun p : ℕ × wideNode J D => p.2.2.1) he).symm
  · contradiction
#print axioms read21_witness
end Q473Plus.Effect.FiniteProof.Lift19
