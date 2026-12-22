import Q473Plus.Effect.ChartGermRange
import Q473Plus.Effect.ChartTensorSection
import Q473Plus.Effect.AffineTensorImage
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {I k : Type} [Fintype I] [Field k] [Algebra k X.functionField]
    {n m : I → ℕ}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem regular_chart_lift (M : X.Modules) (U : X.Opens) (h : genericPoint X ∈ U)
    (e : differentialBlocks k X.functionField n m ≃ₗ[X.functionField] stalkSpace M (genericPoint X))
    (A : Subring X.functionField) [IsFractionRing A X.functionField]
    [IsIntegrallyClosed A] [IsNoetherianRing A]
    (base : ∀ t : k, algebraMap k X.functionField t ∈ A)
    (lift : ∀ a : A, ∃ r : Γ(X,U), X.presheaf.germ U _ h r = (a : X.functionField))
    {r : ℕ} (b : Module.Basis (Fin r) X.functionField (KaehlerDifferential k X.functionField))
    (reg : ∀ j t, t ∈ A → b.coord j (KaehlerDifferential.D k X.functionField t) ∈ A)
    (localBasis : ∀ p, ∃ s : Γ(M,U), M.presheaf.germ U _ h s = e (blockBasis n m b p))
    (w : differentialBlocks k X.functionField n m)
    (hw : ∀ O : ValuationSubring X.functionField, IsDiscreteValuationRing O →
      (∀ t : k, algebraMap k X.functionField t ∈ O) → A ≤ O.toSubring →
        w ∈ wordLattice k n m O.toSubring) :
    ∃ s : Γ(M,U), M.presheaf.germ U _ h s = e w := by
  let V := Submodule.span A (Set.range (blockBasis n m b))
  obtain ⟨s,hs⟩ := chart_tensor_section A n m b w (tensor_descent A base b reg w hw)
    V.subtype (fun p => ⟨⟨_,Submodule.subset_span (Set.mem_range_self p)⟩,rfl⟩)
  apply chart_germ_range M U h A lift (fun p => e (blockBasis n m b p)) localBasis
  rw [← hs]
  have hm : V ≤ Submodule.comap (e.toLinearMap.restrictScalars A)
      (Submodule.span A (Set.range fun p => e (blockBasis n m b p))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self p)
  exact hm s.property
end Q473Plus.Effect.Degree
