import Q473Plus.Effect.EquationAtlasCheck
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K I Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    (e : Fin n ≃ I) (E : Fin n → List (Formula K (Fin n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
theorem normal_chart_eval (r : allPatchRelations π g e E)
    (y : Spec (CommRingCat.of Ω) ⟶ X) (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (w : I → Ω) (hw : hasCoordinates (y ≫ g) w) (j : Fin n) (hj : w (e j) ≠ 0)
    (u : Fin (E j).length) :
    MvPolynomial.eval (fun k => w (e k) / w (e j)) (((E j).get u).poly (algebraMap K Ω)) = 0 := by
  let U := g ⁻¹ᵁ coordOpen (e j)
  let _ := (baseRing π U).toAlgebra
  let z : Fin n → Γ(X,U) := fun k => g.app _ (coordRatio (e k) (e j))
  have hv : ⊤ ≤ y ⁻¹ᵁ U := (coordinate_open_iff _ _ hw _).mpr hj
  have val (k : Fin n) : chartScalar y hv (z k) = w (e k) / w (e j) :=
    (scalar_app_pull y g _ hv _).trans (coordinate_scalar _ _ hw _ _ hv)
  let p := (E j).get u
  have hz : p.poly id ∈ RingHom.ker (MvPolynomial.aeval (R := K) z).toRingHom := by
    rw [show RingHom.ker (MvPolynomial.aeval (R := K) z).toRingHom = equationIdeal (E j) from r j]
    exact Ideal.subset_span ⟨p,List.get_mem _ _,rfl⟩
  have zero : chartExpression z p = 0 := (expression_aeval _ _).symm.trans (RingHom.mem_ker.mp hz)
  have eq := scalar_equation π y hy hv z p
  simp only [val,zero] at eq
  simp only [chartScalar,map_zero] at eq
  exact eq.symm
end Q473Plus.Effect.Payload
