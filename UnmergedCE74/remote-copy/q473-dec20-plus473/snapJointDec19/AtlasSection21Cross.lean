import AtlasSectionDataByQuery19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4200
theorem chartRelations_of_basis21 {K L F : Type} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra L F] {r p c m : ℕ}
    (E : Fin r → List (Formula K (Fin p ⊕ Fin c)))
    (P Q : Fin r → Formula K (Fin p ⊕ Fin c)) (z : Fin c → L)
    (A : Fin r → Subalgebra L F) (h : Fin r → Fˣ) (e : ℕ) (i : Fin r)
    (x : ∀ j, Fin p → A j)
    (gen : ∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤)
    (rel : ∀ j, relations (x j) ((E j).map (specializeGraphParameter z)))
    (b : Fin r → Module.Basis (Fin m) F (KaehlerDifferential L F))
    (a : Fin r → F)
    (coeff : ∀ j, a j * ((chartExpression (x j) (specializeGraphParameter z (Q j)) : A j) : F) =
      ((chartExpression (x j) (specializeGraphParameter z (P j)) : A j) : F))
    (glue : ∀ j, a j * (h j : F) * ((b i).det (b j)) ^ e = a i * (h i : F)) :
    chartRelations19 E P Q z A h e i (fun j l => b j l) := by
  let T : Fin r → Matrix (Fin m) (Fin m) F := fun j l k => (b i).repr (b j k) l
  have mat : ∀ j k, b j k = ∑ l, T j l k • b i l :=
    fun j k => ((b i).sum_repr (b j k)).symm
  refine ⟨x, T, gen, rel, mat, ?_⟩
  intro j
  let den := fun q => ((chartExpression (x q) (specializeGraphParameter z (Q q)) : A q) : F)
  change ((chartExpression (x j) (specializeGraphParameter z (P j)) : A j) : F) *
      (h j : F) * (T j).det ^ e * den i =
    ((chartExpression (x i) (specializeGraphParameter z (P i)) : A i) : F) * (h i : F) * den j
  rw [← coeff j, ← coeff i, ← basis_det_of_expansion19 (b i) (b j) (T j) (mat j)]
  calc
    _ = (a j * (h j : F) * ((b i).det (b j)) ^ e) * den j * den i := by
      unfold den
      ac_rfl
    _ = _ := by
      rw [glue j]
      unfold den
      ac_rfl
#print axioms chartRelations_of_basis21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

