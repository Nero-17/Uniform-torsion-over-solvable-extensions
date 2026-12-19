import Q473.Division.QuotientDescent

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {K : Type} [Field K] {A B D : AbelianVariety K}

/-- Over any field the points in the algebraic closure detect a morphism
of abelian varieties. -/
theorem groundMap_ext_geometric (u v : GroundMap A B) (he : ∀ x, u.pts x = v.pts x) : u = v := by
  have : Smooth A.obj.hom := A.smooth
  have e : u.app A.obj (𝟙 _) = v.app A.obj (𝟙 _) := by
    apply geometric_test
    intro z
    exact (u.natural z (𝟙 _)).symm.trans
      ((he (A.restrict z (𝟙 _))).trans (v.natural z (𝟙 _)))
  have eq : isogenyMap u = isogenyMap v := e
  have hs : u.app = v.app := by
    funext T
    apply AddMonoidHom.ext
    intro x
    exact (isogenyMap_app u T x).trans
      ((congrArg (fun w => (show T ⟶ A.obj from x) ≫ w) eq).trans (isogenyMap_app v T x).symm)
  cases u with
  | mk a ha =>
    cases v with
    | mk b hb =>
      change a = b at hs
      subst b
      rfl

/-- The quotient universal property is an equality of natural homomorphisms
over the ground field. -/
theorem factor_quotient_unique (f : GroundMap A B) (g : GroundMap A D)
    [Smooth (isogenyMap f).left] [Surjective (isogenyMap f).left] (h : f.pts.ker ≤ g.pts.ker) :
    ∃! u : GroundMap B D, u.comp f = g := by
  obtain ⟨u,hu⟩ := factor_quotient f g h
  refine ⟨u,groundMap_ext_geometric _ _ hu,?_⟩
  intro v hv
  apply groundMap_ext_geometric
  intro y
  obtain ⟨x,rfl⟩ := surjective_geometric f y
  exact (congrArg (fun r : GroundMap A D => r.pts x) hv).trans (hu x).symm

end Q473.Division
