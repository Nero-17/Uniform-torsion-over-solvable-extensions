import Q473Plus.Effect.GluedTensorImage
import Q473Plus.Effect.ImageRatios
import Q473Plus.Effect.ImageStalkMono
import Q473Plus.Effect.ImageStalkLinear
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {ι I k : Type} [Finite I] [Field k] [Algebra k X.functionField]
    {n : I → ℕ}

theorem global_image_ratios (M : X.Modules) (U : ι → X.Opens) (cover : iSup U = ⊤)
    (hp : ∀ i, genericPoint X ∈ U i)
    (x : ∀ i, Fin (n i) → X.functionField)
    (t : M.presheaf.stalk (genericPoint X)) (ht : t ≠ 0)
    (w : ∀ a : Option (Σ i, Fin (n i)), ∀ i, Γ(M,U i))
    (hw : ∀ a i, M.presheaf.germ (U i) (genericPoint X) (hp i) (w a i) =
      ratioGenerators x a • t)
    (hz : ∀ V : X.Opens, ∀ hv : genericPoint X ∈ V,
      Function.Injective (M.presheaf.germ V (genericPoint X) hv))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) X.functionField) :
    ∃ (N : X.Modules) (j : N ⟶ M) (s : Option (Σ i, Fin (n i)) → N.sections),
      Mono j ∧ Epi (N.freeHomEquiv.symm s) ∧
      let z := fun a => N.presheaf.germ ⊤ (genericPoint X) trivial ((s a).val (.op ⊤))
      z none ≠ 0 ∧ (∀ a, z a = ratioGenerators x a • z none) ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k
        (sectionRatios N ((s none).val (.op ⊤)))) X.functionField := by
  obtain ⟨N,j,s,hj,epi,eq⟩ := glued_tensor_image M U cover hp
    (fun a => ratioGenerators x a • t) w hw hz
  let z := fun a => N.presheaf.germ ⊤ (genericPoint X) trivial ((s a).val (.op ⊤))
  have he (a) : imageStalk j (z a) = ratioGenerators x a • t :=
    (imageStalk_top j _).trans (eq a)
  have inj : Function.Injective (imageStalk j) := image_stalk_mono j
  obtain ⟨ne,alg⟩ := image_ratios N M (imageStalk j) inj (imageStalk_smul j)
    x (fun a => (s a).val (.op ⊤)) t ht he ha
  refine ⟨N,j,s,hj,epi,ne,?_,alg⟩
  intro a
  apply inj
  change imageStalk j (z a) = imageStalk j (ratioGenerators x a • z none)
  rw [imageStalk_smul, he, he]
  simp [ratioGenerators]
end Q473Plus.Effect.Degree
