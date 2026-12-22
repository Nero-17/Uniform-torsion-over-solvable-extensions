import Q473Plus.Effect.SectionGateCode
import Q473Plus.Effect.MapGate
import Q473Plus.Effect.AffinePlan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
variable {L Ω S R J : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Countable L] [Encodable L] [Field S] [Algebra L S] [DecidableEq S]
    [Fintype J] [Encodable J] [CommRing R] [Algebra L R] [DecidableEq R] {d p l : ℕ}
    (A : J → Subalgebra L S) (f : ℕ → S) (g : ∀ j, ℕ → A j)
    (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (solve : Query L Empty → Bool)
    (E : List (Formula L (Fin d))) (r : Fin p → R) (F : List (Formula L (Fin p)))
    (emit : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)

abbrev PlanDigits (L : Type) (d p : ℕ) :=
  ℕ × (Fin d → Formula L (Fin p)) × Formula L (Fin d)

def gateRequest (code : ℕ) : Option RawRequest := do
  let (v,G,q) ← Encodable.decode (α := PlanDigits L d p) code
  let w ← sectionDecode A f g l v
  if witnessGate A h t H w && mapGate solve E r F G q then some (emit w G) else none

set_option maxHeartbeats 1800000 in
theorem gateRequest_iff (hf : Function.Surjective f) (hg : ∀ j, Function.Surjective (g j))
    (large : ℵ₀ < #Ω) (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T : Scheme.{0}} [IsIntegral T] (i : J)
    (k : Spec (CommRingCat.of (A i)) ⟶ T) [IsOpenImmersion k]
    (x : Fin d → A i) (full : Algebra.adjoin L (Set.range x) = ⊤) (source : relations x E)
    (span : Algebra.adjoin L (Set.range r) = ⊤) (rel : relations r F) (b : RawRequest) :
    (∃ code, gateRequest A f g h t H solve E r F emit code = some b) ↔
    ∃ w G, witnessGate A h t H w = true ∧
      (∃ σ : A i →ₐ[L] R, (∀ j, σ (x j) = chartExpression r (G j)) ∧
        IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k)) ∧ emit w G = b := by
  have maps := mapGate_iff large solve correct k x full E source r span F rel
  constructor
  · rintro ⟨code,hc⟩
    cases he : Encodable.decode (α := PlanDigits L d p) code with
    | none => simp [gateRequest,he] at hc
    | some v =>
      rcases v with ⟨v,G,q⟩
      cases hw : sectionDecode A f g l v with
      | none => simp [gateRequest,he,hw] at hc
      | some w =>
        by_cases ok : (witnessGate A h t H w && mapGate solve E r F G q) = true
        · obtain ⟨hw',hq⟩ := Bool.and_eq_true_iff.mp ok
          exact ⟨w,G,hw',(maps G).mp ⟨q,hq⟩,by simpa [gateRequest,he,hw,hw',hq] using hc⟩
        · cases ea : witnessGate A h t H w <;> cases eb : mapGate solve E r F G q <;> simp [gateRequest,he,hw,ea,eb] at hc ok
  · rintro ⟨w,G,hw,dom,rfl⟩
    obtain ⟨q,hq⟩ := (maps G).mpr dom
    refine ⟨Encodable.encode (α := PlanDigits L d p) (sectionEncode A f g hf hg w,G,q),?_⟩
    simp [gateRequest,sectionDecode_encode,hw,hq]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
