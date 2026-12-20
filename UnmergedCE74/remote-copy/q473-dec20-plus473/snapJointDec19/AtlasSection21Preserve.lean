import AtlasParamPull
import AtlasSectionFrameRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L : Type} [Field K] [Field L] [Algebra K L] {b c d : ℕ}

theorem section_specialize_append21 (z : Fin c → L) (u : Fin d → L)
    (P : Formula K (Fin b ⊕ Fin c)) :
    specializeGraphParameter (Fin.append z u) (P.relabel (Sum.map id (Fin.castAdd d))) =
      specializeGraphParameter z P := by
  have left : Fin.append z u ∘ Fin.castAdd d = z := by funext j; simp
  rw [specializeGraphParameter_relabel,left]

theorem section_specialize_list_append21 (z : Fin c → L) (u : Fin d → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) :
    (E.map fun p => p.relabel (Sum.map id (Fin.castAdd d))).map
      (specializeGraphParameter (Fin.append z u)) = E.map (specializeGraphParameter z) := by
  have left : Fin.append z u ∘ Fin.castAdd d = z := by funext j; simp
  rw [specializeGraphParameter_relabel_list,left]

theorem section_relations_append21 {R : Type} [CommRing R] [Algebra L R]
    (z : Fin c → L) (u : Fin d → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (x : Fin b → R) :
    relations x ((E.map fun p => p.relabel (Sum.map id (Fin.castAdd d))).map
      (specializeGraphParameter (Fin.append z u))) ↔
      relations x (E.map (specializeGraphParameter z)) := by
  rw [section_specialize_list_append21]

theorem section_coeff_append21 {F : Type} [Field F] [Algebra L F]
    (z : Fin c → L) (u : Fin d → L) (P Q : Formula K (Fin b ⊕ Fin c))
    (A : Subalgebra L F) (x : Fin b → A) (a : F) :
    (a * ((chartExpression x (specializeGraphParameter (Fin.append z u)
        (Q.relabel (Sum.map id (Fin.castAdd d)))) : A) : F) =
      ((chartExpression x (specializeGraphParameter (Fin.append z u)
        (P.relabel (Sum.map id (Fin.castAdd d)))) : A) : F)) ↔
    (a * ((chartExpression x (specializeGraphParameter z Q) : A) : F) =
      ((chartExpression x (specializeGraphParameter z P) : A) : F)) := by
  rw [section_specialize_append21,section_specialize_append21]
#print axioms section_specialize_append21
#print axioms section_specialize_list_append21
#print axioms section_relations_append21
#print axioms section_coeff_append21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

