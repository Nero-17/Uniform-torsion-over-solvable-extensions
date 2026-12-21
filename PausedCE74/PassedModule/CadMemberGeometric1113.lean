import CadBoundedGeometricPoints
import CadEvaluationResidue1113

open UniformBombieriLang.UniformBounds.GeneralPosition Set
namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

set_option maxHeartbeats 1200000 in
theorem member_geometric_principal1113 {g d n : ℕ} (i : Member g d)
    [TopologicalSpace (Fin n → i.K)] {A : Type} [CommRing A] [Algebra ℚ A]
    (v : A →ₐ[ℚ] i.K) (c : Fin n → A)
    (Y U : Set (Fin n → i.K)) (op : IsOpen U)
    (hy : (fun j => v (c j)) ∈ Y)
    (ev : ↥(Y ∩ U) → A →+* i.K)
    (sep : ∀ r : A, (∀ z, ev z r = 0) → r = 0)
    (closed : ∀ r : A, IsClosed {z | ev z r = 0})
    (same : ∀ h : (fun j => v (c j)) ∈ Y ∩ U,
      ev ⟨(fun j => v (c j)),h⟩ = v.toRingHom) :
    (fun j => v (c j)) ∈ points (evaluationResidue1113 v : Set i.K) Y ∧
    Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
    Module.finrank (evaluationResidue1113 v) i.K ≤ d ∧
    ∀ r : A, r ≠ 0 → ∃ V : Set (Fin n → i.K), IsOpen V ∧ (Y ∩ V).Nonempty ∧
      (∀ L : IntermediateField ℚ i.K, ∀ [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ d →
        ∀ z ∈ points (L : Set i.K) Y, z ∈ V →
          ∃ h : z ∈ Y ∩ U, ev ⟨z,h⟩ r ≠ 0) ∧
      ((fun j => v (c j)) ∈ V → v r ≠ 0 ∧ evaluationToResidue1113 v r ≠ 0) := by
  obtain ⟨_,_,_,absdeg,rel⟩ := evaluation_member_degree1113 i v
  have hp : (fun j => v (c j)) ∈ points (evaluationResidue1113 v : Set i.K) Y :=
    ⟨hy,fun j => ⟨c j,rfl⟩⟩
  refine ⟨hp,absdeg,rel,?_⟩
  intro r hr
  obtain ⟨V,ho,hn,good⟩ := bounded_geometric_principal (F := ℚ) Y U op ev sep closed d r hr
  refine ⟨V,ho,hn,good,?_⟩
  intro hv
  obtain ⟨h,nonzero⟩ := good (evaluationResidue1113 v) absdeg _ hp hv
  rw [same h] at nonzero
  have nz : v r ≠ 0 := nonzero
  exact ⟨nz,fun e => nz (congrArg (fun a : evaluationResidue1113 v => (a : i.K)) e)⟩

end Q473Plus.Cad
