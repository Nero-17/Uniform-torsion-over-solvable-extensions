import Q473Plus.Surface.StandardFour
import Q473Plus.Surface.Transfer
import Q473Plus.TateAction
import Q473Plus.TateNatural

namespace Q473Plus.Surface
open Q473.PrimeBridge Q473.DepthBridge Matrix
variable {p : ℕ} [Fact p.Prime] {X G : Type*} [AddCommGroup X]
  [Group G] [DistribMulAction G X]

theorem polarFour_range (C : LayerCoordinates p (Fin 4) X)
    (pair : fullTate X p → fullTate X p → ℤ_[p])
    (basis : ∀ a b, pair a b = standardPair (tateCoord C a) (tateCoord C b))
    (equivariance : ∀ g : G, ∃ μ : ℤ_[p], ∀ a b,
      pair (actTate g a) (actTate g b) = μ * pair a b) :
    (LayerCoordinates.representation G C).range ≤ standardFour ℤ_[p] := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨μ,hμ⟩ := equivariance g
  apply (standardFour_mem _).mpr
  refine ⟨μ,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := tateCoord_surjective C x
  obtain ⟨b,rfl⟩ := tateCoord_surjective C y
  rw [tateCoord_action C g a (actTate g a) (fun _ => rfl),
    tateCoord_action C g b (actTate g b) (fun _ => rfl), ← basis, ← basis]
  exact hμ a b

theorem polarFour_coordinates {Y : Type*} [AddCommGroup Y]
    (e : X ≃+ Y) (B : LayerCoordinates p (Fin 4) Y)
    (pair : fullTate X p → fullTate X p → ℤ_[p])
    (basis : ∀ a b, pair a b = standardPair (tateCoord (transferred e B) a)
      (tateCoord (transferred e B) b))
    (equivariance : ∀ g : G, ∃ μ : ℤ_[p], ∀ a b,
      pair (actTate g a) (actTate g b) = μ * pair a b) :
    ∃ C : LayerCoordinates p (Fin 4) X,
      (LayerCoordinates.representation G C).range ≤ standardFour ℤ_[p] :=
  ⟨transferred e B, polarFour_range (transferred e B) pair basis equivariance⟩

end Q473Plus.Surface
