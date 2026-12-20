import AtlasSectionSpanRealize19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def frameTest19 (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (W : Fin b → Fin m → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  .both (differentialTest19 E f V) (spanTest19 E f B W)

theorem frameTest19_realize [IsDomain R] (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (W : Fin b → Fin m → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (pass : Query.holds id (frameTest19 E f V B W) (algebraMap L Ω ∘ y)) :
    ∃ base : Module.Basis (Fin m) R (KaehlerDifferential L R),
      ∀ j, base j = D L R (x (f j)) := by
  rw [frameTest19,Query.holds] at pass
  obtain ⟨δ,hδ⟩ := differentialTest19_realize y E f V x full rel pass.1
  exact coordinate_basis19 (x ∘ f) δ hδ _ full (spanTest19_realize y E f B W x full rel pass.2)
#print axioms frameTest19_realize
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
