import Q473Plus.Effect.ProjectivePresentation
import Q473Plus.Effect.ChartEnumeration
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {I L : Type} [Fintype I] [Field L] [Encodable L] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem table_chartEnum_onto {l : ℕ} (d : Fin l ≃ live g)
    (r : live g → ℕ) (s : ∀ i, Fin (r i) → Γ(X,projectiveOpen g i))
    (hs : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2))) :
    letI := baseField π
    let J := Σ i, Fin (r i)
    let U := fun j : J => X.basicOpen (s j.1 j.2)
    letI : ∀ j, Nonempty (U j) := hs
    letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
    let A := fun j => imageRing π (U j)
    ∀ y : ∀ j, Fin (l+1) → A j,
      (∀ j, (y j 0 : X.functionField) = (X.germToFunctionField _ (s j.1 j.2))⁻¹) →
      (∀ j q, (y j (Fin.succ q) : X.functionField) =
        (pivots g j.1 : X.functionField) / (pivots g (d q) : X.functionField)) →
      ∀ j, Function.Surjective (chartEnum (K := L) (y j)) := by
  let := baseField π
  intro J U
  let : ∀ j, Nonempty (U j) := hs
  let : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  intro A y hy0 hys j
  obtain ⟨z,hz,hsz,gen,_⟩ := projective_presentation π g d j.1 (s j.1 j.2)
  have eq : y j = z := by
    funext k
    apply Subtype.ext
    exact Fin.cases ((hy0 j).trans hz.symm) (fun q => (hys j q).trans (hsz q).symm) k
  rw [eq]
  exact chartEnum_onto z gen
end Q473Plus.Effect.Payload
