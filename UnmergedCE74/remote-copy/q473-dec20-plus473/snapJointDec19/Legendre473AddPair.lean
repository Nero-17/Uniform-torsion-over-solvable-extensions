import Legendre473LawOps

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.Legendre473

variable {X : Over (Spec (.of ℚ))} (plus : X ⨯ X ⟶ X) (inv : X ⟶ X)
  (origin : ⊤_ (Over (Spec (.of ℚ))) ⟶ X)

def pairOperations : Q473.Variety.Law.Operations X where
  add x y := prod.lift x y ≫ plus
  neg x := x ≫ inv
  zero T := terminal.from T ≫ origin
  add_nat u x y := by
    rw [← Category.assoc]
    congr 1
    apply prod.hom_ext <;> simp
  neg_nat u x := (Category.assoc u x inv).symm
  zero_nat u := by
    rw [← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _

theorem pairOperations_add :
    (pairOperations plus inv origin).add (prod.fst : X ⨯ X ⟶ X) prod.snd = plus := by
  have h : prod.lift (prod.fst : X ⨯ X ⟶ X) prod.snd = 𝟙 (X ⨯ X) := by
    apply prod.hom_ext <;> simp
  change prod.lift (prod.fst : X ⨯ X ⟶ X) prod.snd ≫ plus = plus
  rw [h, Category.id_comp]

theorem pairOperations_neg :
    (pairOperations plus inv origin).neg (𝟙 X) = inv :=
  Category.id_comp inv

theorem pairOperations_zero :
    (pairOperations plus inv origin).zero (⊤_ (Over (Spec (.of ℚ)))) = origin := by
  have h : terminal.from (⊤_ (Over (Spec (.of ℚ)))) = 𝟙 _ := Subsingleton.elim _ _
  change terminal.from (⊤_ (Over (Spec (.of ℚ)))) ≫ origin = origin
  rw [h, Category.id_comp]

end Q473.Legendre473
