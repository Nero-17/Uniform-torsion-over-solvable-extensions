import Q473Plus.Effect.OverlapWedge
namespace Q473Plus.Effect.Payload
open Module exteriorPower KaehlerDifferential
noncomputable section
variable {K R ι σ : Type} [Field K] [CommRing R] [Algebra K R]
  [Finite σ] {n : ℕ} (P : Algebra.SubmersivePresentation K R ι σ)
  (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin n)
  (F : Type) [Field F] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]

def genericChartBasis : Basis (Fin n) F (KaehlerDifferential K F) :=
  overlapBasis F (nonZeroDivisors R) (chartDifferentials P e)

theorem genericChartBasis_apply (i : Fin n) :
    genericChartBasis P e F i =
      D K F (algebraMap R F (P.val (e.symm i))) :=
  overlapBasis_D F (nonZeroDivisors R) (chartDifferentials P e)
    (fun j => P.val (e.symm j)) (chartDifferentials_apply P e) i

theorem genericChart_jacobian (b : Basis (Fin n) F (KaehlerDifferential K F)) :
    let t := fun j => algebraMap R F (P.val (e.symm j))
    let J := (Matrix.of fun i j => b.repr (D K F (t j)) i).det
    IsUnit J ∧ ∀ r : R, wedgeFrame (genericChartBasis P e F) (algebraMap R F r) =
      wedgeFrame b (algebraMap R F r * J) := by
  intro t J
  have eq : J = b.det (genericChartBasis P e F) := by
    rw [Basis.det_apply]
    unfold J
    congr 1
    ext i j
    simp [Basis.toMatrix_apply,genericChartBasis_apply,t]
  rw [eq]
  refine ⟨b.isUnit_det _,?_⟩
  intro r
  rw [wedgeFrame_transport b (genericChartBasis P e F),mul_comm]
  rfl
end
end Q473Plus.Effect.Payload

