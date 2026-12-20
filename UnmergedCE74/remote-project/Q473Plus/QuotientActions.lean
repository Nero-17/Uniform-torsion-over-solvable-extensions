import Q473Plus.QuotientFamily
import Q473Plus.UpperGal
import Q473Plus.UpperAction
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus.QuotientFamily
variable {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]
variable {G : Type} [Group G] [Finite G] {A : AbelianVariety E} (D : QuotientFamily G K A)
noncomputable def upper : MulAction G D.Upper := by
  let _ := D.action
  exact (spec_cover_of_charts D.π D.charts).upperAction D.t _
noncomputable def galois : MulAction (Field.absoluteGaloisGroup K) D.Upper :=
  upperGalAction (D.π ≫ D.t) D.x
theorem actual :
    letI := D.upper
    letI := D.galois
    PullbackOrbit G K A D.quotient := by
  letI := D.upper
  letI := D.galois
  exact D.orbit (fun _ _ => rfl) (fun _ _ => rfl)
end Q473Plus.QuotientFamily
