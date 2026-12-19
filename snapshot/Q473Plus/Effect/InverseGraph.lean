import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
open CategoryTheory CategoryTheory.Limits
namespace Q473Plus.InverseGraph
variable {C : Type*} [Category C] [HasBinaryProducts C] [HasTerminal C]
variable {A G : C} (add : A ⨯ A ⟶ A) (zero : ⊤_ C ⟶ A)
  (graph : G ⟶ A ⨯ A) [IsIso (graph ≫ prod.fst)]

noncomputable def inverse : A ⟶ A :=
  inv (graph ≫ prod.fst) ≫ graph ≫ prod.snd

theorem inverse_spec (h : graph ≫ add = terminal.from G ≫ zero) :
    prod.lift (𝟙 A) (inverse graph) ≫ add = terminal.from A ≫ zero := by
  have he : prod.lift (𝟙 A) (inverse graph) = inv (graph ≫ prod.fst) ≫ graph := by
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, IsIso.inv_hom_id]
    · rw [prod.lift_snd, Category.assoc, inverse]
  rw [he, Category.assoc, h, ← Category.assoc]
  congr 1
  apply Subsingleton.elim

end Q473Plus.InverseGraph
