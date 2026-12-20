import Q473StrataLiftC
import Q473StrataInterfacesD
set_option synthInstance.maxSize 5000
namespace Q473Plus.Effect.FiniteProof.Lift19
open IntermediateField Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)
local notation "𝓘" => equationIdeal21 J F cs f N e x a
local notation "𝓢" => (MvPolynomial (Fin (bSize x + pSize J e x)) (F (Prod.fst a)) ⧸ 𝓘)
/-- The chosen generic point detects every polynomial vanishing on the source.
The equations must generate the reduced ideal, not just define its zero set. -/
theorem sourceIdealPrime21 {Ω : Type} [Field Ω] [Algebra (F a.1) Ω]
    (w : Fin (bSize x + pSize J e x) → Ω)
    (onSource : Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
      (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (w ∘ fullEquiv J e x))
    (detect : ∀ p : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1),
      MvPolynomial.aeval w p = 0 → p ∈ 𝓘) : Ideal.IsPrime 𝓘 := by
  have h : 𝓘 = RingHom.ker (MvPolynomial.aeval w).toRingHom := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change MvPolynomial.aeval w (MvPolynomial.rename (fullEquiv J e x) p.val) = 0
      have he : (MvPolynomial.aeval w).comp
          (MvPolynomial.rename (fullEquiv J e x) :
            MvPolynomial (baseIndex x ⊕ pointIndex J x) (F a.1) →ₐ[F a.1] _) =
          MvPolynomial.aeval (w ∘ fullEquiv J e x) := by
        ext t
        simp
      exact (DFunLike.congr_fun he p.val).trans (onSource.1 p.val p.property)
    · intro p hp
      exact detect p hp
  rw [h]
  constructor
  · intro ht
    have hone : (1 : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1)) ∈
        RingHom.ker (MvPolynomial.aeval w).toRingHom := by rw [ht]; trivial
    change MvPolynomial.aeval w 1 = 0 at hone
    simpa using hone
  · intro p q hpq
    change MvPolynomial.aeval w (p * q) = 0 at hpq
    rw [map_mul] at hpq
    exact mul_eq_zero.mp hpq

#print axioms sourceIdealPrime21
end Q473Plus.Effect.FiniteProof.Lift19

