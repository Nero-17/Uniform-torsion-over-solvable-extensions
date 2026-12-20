import Mathlib.RingTheory.Etale.Finite

open scoped TensorProduct

namespace Q473Plus.Volume

/-- The sheets are the geometric points of the original finite étale
algebra, even when its field of definition is not separably closed. -/
noncomputable def split_geometric_fiber (K Ω B : Type)
    [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [CommRing B] [Algebra K B] [Module.Finite K B] [Algebra.Etale K B] :
    (Ω ⊗[K] B) ≃ₐ[Ω] ((B →ₐ[K] Ω) → Ω) := by
  let lift : (B →ₐ[K] Ω) ≃ ((Ω ⊗[K] B) →ₐ[Ω] Ω) :=
    Algebra.TensorProduct.liftEquivRight _ _ _ _
  let points : (B →ₐ[K] Ω) ≃ PrimeSpectrum (Ω ⊗[K] B) :=
    lift.trans (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω (Ω ⊗[K] B))
  exact (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (Ω ⊗[K] B)).trans
    (AlgEquiv.piCongrLeft Ω (fun _ ↦ Ω) points).symm

theorem geometric_fiber_rank (K Ω B : Type)
    [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [CommRing B] [Algebra K B] [Module.Finite K B] [Algebra.Etale K B]
    [Fintype (B →ₐ[K] Ω)] :
    Module.finrank Ω (Ω ⊗[K] B) = Fintype.card (B →ₐ[K] Ω) := by
  classical
  rw [(split_geometric_fiber K Ω B).toLinearEquiv.finrank_eq, Module.finrank_pi]

end Q473Plus.Volume

