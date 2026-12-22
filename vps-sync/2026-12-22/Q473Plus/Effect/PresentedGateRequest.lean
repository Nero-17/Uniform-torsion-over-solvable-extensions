import Q473Plus.Effect.GateRequest
import Q473Plus.Effect.PresentedAssignment
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
variable {L Ω S R J : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Countable L] [Encodable L] [DecidableEq L] [Field S] [Algebra L S] [DecidableEq S]
    [Fintype J] [Encodable J] [CommRing R] [Algebra L R] [IsReduced R] {d p l : ℕ}
    (A : J → Subalgebra L S) (f : ℕ → S) (g : ∀ j, ℕ → A j)
    (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (solve : Query L Empty → Bool)
    (E : List (Formula L (Fin d))) (r : Fin p → R) (F : List (Formula L (Fin p)))
    (rel : relations r F)
    (emit : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)

def presentedMapGate (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d)) : Bool :=
  presentedAssignment E r F rel G && genericTest solve E (projectedChart F G) (true,q)

omit [Countable L] in
theorem presentedMapGate_eq [DecidableEq R] :
    presentedMapGate solve E r F rel = mapGate solve E r F := by
  funext G q
  simp only [presentedMapGate,mapGate,presentedAssignment_eq]

def presentedGateRequest (code : ℕ) : Option RawRequest := do
  let (v,G,q) ← Encodable.decode (α := PlanDigits L d p) code
  let w ← sectionDecode A f g l v
  if witnessGate A h t H w && presentedMapGate solve E r F rel G q then some (emit w G) else none

omit [Countable L] in
theorem presentedGateRequest_eq [DecidableEq R] :
    presentedGateRequest A f g h t H solve E r F rel emit =
      gateRequest A f g h t H solve E r F emit := by
  funext code
  unfold presentedGateRequest gateRequest
  rw [presentedMapGate_eq]

theorem presentedGateRequest_iff (hf : Function.Surjective f) (hg : ∀ j, Function.Surjective (g j))
    (large : ℵ₀ < #Ω) (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T : Scheme.{0}} [IsIntegral T] (i : J)
    (k : Spec (CommRingCat.of (A i)) ⟶ T) [IsOpenImmersion k]
    (x : Fin d → A i) (full : Algebra.adjoin L (Set.range x) = ⊤) (source : relations x E)
    (span : Algebra.adjoin L (Set.range r) = ⊤) (b : RawRequest) :
    (∃ code, presentedGateRequest A f g h t H solve E r F rel emit code = some b) ↔
    ∃ w G, witnessGate A h t H w = true ∧
      (∃ σ : A i →ₐ[L] R, (∀ j, σ (x j) = chartExpression r (G j)) ∧
        IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k)) ∧ emit w G = b := by
  classical
  rw [presentedGateRequest_eq]
  exact gateRequest_iff A f g h t H solve E r F emit hf hg large correct i k x full source span rel b

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
