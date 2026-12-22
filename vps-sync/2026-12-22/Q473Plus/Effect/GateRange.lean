import Q473Plus.Effect.GateRequest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {L S J R : Type} [Field L] [Field S] [Algebra L S] [DecidableEq S] [Encodable L]
    [Fintype J] [Encodable J] [CommRing R] [Algebra L R] [DecidableEq R] {l d p : ℕ}
    (A : J → Subalgebra L S) (f : ℕ → S) (g : ∀ j, ℕ → A j)
    (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
    (r : Fin p → R) (F : List (Formula L (Fin p)))
    (emit : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)

theorem gate_range (hf : Function.Surjective f) (hg : ∀ j, Function.Surjective (g j))
    (req : RawRequest) :
    (∃ code, gateRequest A f g h t H solve eqs r F emit code = some req) ↔
      ∃ w G q, witnessGate A h t H w = true ∧ mapGate solve eqs r F G q = true ∧ emit w G = req := by
  constructor
  · rintro ⟨code,hc⟩
    cases he : Encodable.decode (α := PlanDigits L d p) code with
    | none => simp [gateRequest,he] at hc
    | some a =>
      obtain ⟨v,G,q⟩ := a
      cases hw : sectionDecode A f g l v with
      | none => simp [gateRequest,he,hw] at hc
      | some w =>
        refine ⟨w,G,q,?_⟩
        cases ha : witnessGate A h t H w <;> cases hb : mapGate solve eqs r F G q <;>
          simp [gateRequest,he,hw,ha,hb] at hc ⊢
        exact hc
  · rintro ⟨w,G,q,ha,hb,rfl⟩
    refine ⟨Encodable.encode (α := PlanDigits L d p) (sectionEncode A f g hf hg w,G,q),?_⟩
    simp [gateRequest,sectionDecode_encode,ha,hb]

theorem gate_range_transfer (hf : Function.Surjective f) (hg : ∀ j, Function.Surjective (g j))
    (h' : J → Sˣ) (H' : Fin l → S × (∀ j, A j))
    (emit' : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)
    (w : SectionWitness A l → SectionWitness A l) (onto : Function.Surjective w)
    (same : ∀ v, witnessGate A h' t H' (w v) = witnessGate A h t H v)
    (out : ∀ v, emit' (w v) = emit v) (req : RawRequest) :
    (∃ code, gateRequest A f g h' t H' solve eqs r F emit' code = some req) ↔
      ∃ code, gateRequest A f g h t H solve eqs r F emit code = some req := by
  rw [gate_range A f g h' t H' solve eqs r F emit' hf hg,
    gate_range A f g h t H solve eqs r F emit hf hg]
  constructor
  · rintro ⟨u,G,q,hw,ok,eq⟩
    obtain ⟨v,rfl⟩ := onto u
    exact ⟨v,G,q,(same v).symm.trans hw,ok,by rw [← out]; exact eq⟩
  · rintro ⟨v,G,q,hw,ok,eq⟩
    exact ⟨w v,G,q,(same v).trans hw,ok,by rw [out]; exact eq⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
