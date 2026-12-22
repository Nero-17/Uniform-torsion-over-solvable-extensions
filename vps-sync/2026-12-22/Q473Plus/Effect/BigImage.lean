import Q473Plus.Effect.GlobalImageRatios
import Q473Plus.Effect.GeneratedStalkRank
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {ι I k : Type} [Finite I] [Field k] [Algebra k X.functionField]
    {n : I → ℕ}

def bigImage (k : Type) [Field k] [Algebra k X.functionField] (M : X.Modules) : Prop :=
  ∃ (N : X.Modules) (j : N ⟶ M) (J : Type) (_ : Finite J) (s : J → N.sections)
    (u : Γ(N,⊤)), Mono j ∧ Epi (N.freeHomEquiv.symm s) ∧
    Module.finrank X.functionField (stalkSpace N (genericPoint X)) = 1 ∧
    N.presheaf.germ ⊤ (genericPoint X) trivial u ≠ 0 ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k (sectionRatios N u)) X.functionField

theorem big_image_of_cover (M : X.Modules) (U : ι → X.Opens) (cover : iSup U = ⊤)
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
    bigImage k M := by
  obtain ⟨N,j,s,mono,epi,ne,col,alg⟩ := global_image_ratios M U cover hp x t ht w hw hz ha
  refine ⟨N,j,_,inferInstance,s,(s none).val (.op ⊤),mono,epi,?_,ne,alg⟩
  exact generated_stalk_rank N s epi _ ne (fun a => ⟨ratioGenerators x a,(col a).symm⟩)
end Q473Plus.Effect.Degree
