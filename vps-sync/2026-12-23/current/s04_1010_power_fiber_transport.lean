import Q473Plus.Effect.BuildTower
import s04_1010_1
import Mathlib.AlgebraicGeometry.Geometrically.Integral

namespace Q473.CE74.Open1010
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open Q473Plus.Effect.Payload Q473Plus.Effect.Payload.GeometricFamily
noncomputable section

variable {K : Type} [Field K] (F : GeometricFamily K)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def residuePoint (i : ℕ) (y : F.powers.W i) :
    Spec ((F.powers.W i).residueField y) ⟶ F.B :=
  (F.powers.W i).fromSpecResidueField y ≫ F.powers.q i

def fiberComparison (i : ℕ) (y : F.powers.W i) :
    (F.powers.p i).fiber y ≅ pullback F.π (residuePoint F i y) := by
  let s := IsPullback.of_hasPullback (F.powers.p i)
    ((F.powers.W i).fromSpecResidueField y)
  exact (s.flip.paste_vert (F.powers.cart i)).flip.isoPullback

theorem power_irreducible [GeometricallyIntegral F.π] (i : ℕ) (y : F.powers.W i) :
    IrreducibleSpace ((F.powers.p i).fiber y) := by
  letI : IsIntegral (pullback F.π (residuePoint F i y)) :=
    GeometricallyIntegral.geometrically_isIntegral (f := F.π) _ _ _
      (IsPullback.of_hasPullback _ _)
  letI : IsIntegral ((F.powers.p i).fiber y) :=
    IsIntegral.of_isIso (fiberComparison F i y).inv
  infer_instance

variable (r : ℕ)
  (constantDim : ∀ {L : Type} [Field L] (b : Spec (CommRingCat.of L) ⟶ F.B),
    topologicalKrullDim ↥(pullback F.π b) = r)

include constantDim in
theorem power_dimension (i : ℕ) (y : F.powers.W i) :
    topologicalKrullDim ((F.powers.p i).fiber y) = r := by
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (fiberComparison F i y).hom.homeomorph.isHomeomorph).trans
      (constantDim (L := ↥((F.powers.W i).residueField y)) (residuePoint F i y))

include constantDim in
theorem descend_powers [GeometricallyIntegral F.π] [Smooth F.π] (n : ℕ) (Zn : Set (F.powers.W n))
    (hc : IsClosed Zn) (hp : Zn ≠ Set.univ) :
    ∃ Z : ∀ i, Set (F.powers.W i), Z n = Zn ∧
      (∀ i ≤ n, IsClosed (Z i) ∧ (Z i)ᶜ.Nonempty) ∧
      ∀ i < n, (Z i)ᶜ = F.powers.p i '' (Z (i+1))ᶜ ∧ IsOpen (Z i)ᶜ ∧
        ∀ y ∈ (Z i)ᶜ,
          let B := (F.powers.p i).fiberι y ⁻¹' Z (i+1)
          IsClosed B ∧ B ≠ Set.univ ∧ topologicalKrullDim B < r :=
  descend F.powers.W F.powers.p n r Zn hc hp
    (fun i _ => smooth_powers F i)
    (fun i _ y => power_irreducible F i y)
    (fun i _ y => power_dimension F r constantDim i y)

#print axioms power_irreducible
#print axioms power_dimension
#print axioms descend_powers
end
end Q473.CE74.Open1010