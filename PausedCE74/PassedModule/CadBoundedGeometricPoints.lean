import CadGeometricPrincipal
import Q473Plus.Cad.FiberCoordinates
open UniformBombieriLang.UniformBounds.GeneralPosition Set
namespace Q473Plus.Cad

theorem bounded_geometric_principal {F k R : Type} [Field F] [Field k] [Algebra F k]
    [CommRing R] {n : ℕ} [TopologicalSpace (Fin n → k)]
    (Y U : Set (Fin n → k)) (op : IsOpen U)
    (ev : ↥(Y ∩ U) → R →+* k)
    (sep : ∀ r : R, (∀ z, ev z r = 0) → r = 0)
    (closed : ∀ r : R, IsClosed {z | ev z r = 0}) (d : ℕ) :
    ∀ r : R, r ≠ 0 → ∃ V : Set (Fin n → k), IsOpen V ∧ (Y ∩ V).Nonempty ∧
      ∀ L : IntermediateField F k, ∀ [FiniteDimensional F L], Module.finrank F L ≤ d →
        ∀ z ∈ points (L : Set k) Y, z ∈ V →
          ∃ h : z ∈ Y ∩ U, ev ⟨z,h⟩ r ≠ 0 := by
  intro r hr
  obtain ⟨V,ho,hn,good⟩ := principal_of_geometric_separation
    (id : (Fin n → k) → (Fin n → k)) Y U op ev
    (fun x => ev ⟨x.val,x.property⟩) (fun _ _ => rfl) sep closed r hr
  refine ⟨V,ho,hn,?_⟩
  intro L finite degree z hz hv
  exact good z ⟨hz.1,hv⟩

end Q473Plus.Cad
