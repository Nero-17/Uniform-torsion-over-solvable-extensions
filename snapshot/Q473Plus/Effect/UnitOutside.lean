import Q473Plus.Effect.ChartEval
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (α : K) (x : Fin n → R)

theorem exception_eq_unitOpen (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (p : Poly) :
    exceptionSet j α x p = ((j ''ᵁ ⊤ : Set X) ∩ interior {y : X |
      IsUnit (MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i))
        (chartPoly α n p) y)})ᶜ := by
  let S := {y : X | IsUnit (MvPolynomial.eval₂Hom (rawBase π)
    (fun i => affineRawValue j (x i)) (chartPoly α n p) y)}
  let U : Set X := j ''ᵁ ⊤
  have h : exceptionSet j α x p = (U ∩ S)ᶜ := exception_eq_chartEval π j α x base p
  have ho : IsOpen (U ∩ S) := by
    apply isClosed_compl_iff.mp
    rw [← h]
    exact (patch_open j _).isClosed_compl
  have e : U ∩ S = U ∩ interior S :=
    Set.Subset.antisymm (Set.subset_inter Set.inter_subset_left
      (interior_maximal Set.inter_subset_right ho))
      (Set.inter_subset_inter_right _ interior_subset)
  exact h.trans (congrArg (fun u : Set X => uᶜ) e)
end Q473Plus.Effect.Payload
