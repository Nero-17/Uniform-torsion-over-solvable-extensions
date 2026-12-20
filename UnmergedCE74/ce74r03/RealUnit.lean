import FamilyGerms
import FamilyUnit

open AlgebraicGeometry CategoryTheory

namespace Cartier473

/-- One chart and its actual hyperplane germ work for every regular
generator of the divisor stalk, independently of the output chart. -/
theorem realUnit {X : Scheme.{0}} {ι : Type*}
    (I : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ)
    (s : ∀ j, Γ(X, (U j).1))
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * N) = Ideal.span {s j})
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) :
    ∃ j, ∃ hj : x ∈ (U j).1, ∀ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) = Ideal.span {a} →
      Function.Injective (fun t : X.presheaf.stalk x => a * t) →
      ∃! u : (X.presheaf.stalk x)ˣ,
        (X.presheaf.germ (U j).1 x hj).hom (s j) =
          a ^ (2 * N) * (u : X.presheaf.stalk x) := by
  obtain ⟨j, hj, power⟩ := family_germs_hyperplane I U cover N s eqs x V hx
  refine ⟨j, hj, ?_⟩
  intro a gen ha
  exact familyUnit _ a _ N gen ha power

end Cartier473
