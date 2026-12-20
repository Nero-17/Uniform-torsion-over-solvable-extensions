import Legendre473LawOps
import Legendre473LawExt
import Legendre473LawSmooth

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.Variety.Law
variable {K : Type} [Field K] {X : Over (Spec (.of K))} [IsSeparated X.hom]
  (o : Operations X) (h : FieldCheck o)
include h

theorem reduced_identities {T : Over (Spec (.of K))} [IsReduced T.left] (x y z : T ⟶ X) :
    Identities o x y z := by
  unfold Identities
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Q473.Variety.Law.ext_reduced T X <;> intro L inst s u <;>
    simp only [o.add_nat, o.zero_nat, o.neg_nat] <;>
    have hi := field_identities o h L s (u ≫ x) (u ≫ y) (u ≫ z)
  · exact hi.1
  · exact hi.2.1
  · exact hi.2.2.1
  · exact hi.2.2.2.1
  · exact hi.2.2.2.2

variable [IsReduced (X ⨯ (X ⨯ X)).left]

theorem all_identities {T : Over (Spec (.of K))} (x y z : T ⟶ X) :
    Identities o x y z := by
  have hi := reduced_identities o h (prod.fst : X ⨯ (X ⨯ X) ⟶ X)
    (prod.snd ≫ prod.fst) (prod.snd ≫ prod.snd)
  let u := prod.lift x (prod.lift y z)
  obtain ⟨ha, hl, hr, hn, hc⟩ := hi
  unfold Identities
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [o.add_nat, o.neg_nat, o.zero_nat, u, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc] using congrArg (fun f => u ≫ f) ha
  · simpa only [o.add_nat, o.neg_nat, o.zero_nat, u, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc] using congrArg (fun f => u ≫ f) hl
  · simpa only [o.add_nat, o.neg_nat, o.zero_nat, u, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc] using congrArg (fun f => u ≫ f) hr
  · simpa only [o.add_nat, o.neg_nat, o.zero_nat, u, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc] using congrArg (fun f => u ≫ f) hn
  · simpa only [o.add_nat, o.neg_nat, o.zero_nat, u, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc] using congrArg (fun f => u ≫ f) hc

omit h in
def naturalGroup (check : FieldCheck o) (T : Over (Spec (.of K))) :
    AddCommGroup (T ⟶ X) := groupLaw o (all_identities o check) T

theorem natural {S T : Over (Spec (.of K))} (u : S ⟶ T) (x y : T ⟶ X) :
    letI := naturalGroup o h T
    letI := naturalGroup o h S
    u ≫ (x + y) = (u ≫ x) + (u ≫ y) :=
  o.add_nat u x y

end Q473.Variety.Law
