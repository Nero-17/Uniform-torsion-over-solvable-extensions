import Q473Plus.Effect.TensorRelations
import Q473Plus.Effect.QueryRecode
namespace Q473Plus.Effect.Payload
open Atlas
open scoped TensorProduct
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L] {n : ℕ}
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem tensor_base_generates (L : Type) [Field L] [Algebra K L] (x : Fin n → R)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    Algebra.adjoin L (Set.range fun i => x i ⊗ₜ[K] (1:L)) = ⊤ := by
  let A := Algebra.adjoin L (Set.range fun i => x i ⊗ₜ[K] (1:L))
  have left : ⊤ ≤ (A.restrictScalars K).comap
      (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] L) := by
    rw [← hx]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => exact A.add_mem h k
  | tmul r l =>
    have hr : r ⊗ₜ[K] (1:L) ∈ A := @left r trivial
    have hl : (1:R) ⊗ₜ[K] l ∈ A := A.algebraMap_mem l
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using A.mul_mem hr hl

def baseEquations (L : Type) [Field L] [Algebra K L] (E : List (Formula K (Fin n))) :
    List (Formula L (Fin n)) :=
  E.map (Formula.recode (Formula.coeff ∘ algebraMap K L) Formula.var)

theorem base_expression {B : Type} [CommRing B] [Algebra K B] [Algebra L B]
    [IsScalarTower K L B] (z : Fin n → B) (p : Formula K (Fin n)) :
    chartExpression z (p.recode (Formula.coeff ∘ algebraMap K L) Formula.var) =
      chartExpression z p := by
  induction p <;> simp_all [Formula.recode,chartExpression,← IsScalarTower.algebraMap_apply K L B]

theorem tensor_base_relations (L : Type) [Field L] [Algebra K L] (x : Fin n → R)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) (E : List (Formula K (Fin n)))
    (he : relations x E) :
    relations (fun i => x i ⊗ₜ[K] (1:L)) (baseEquations L E) := by
  apply relations_of_assignments
  intro B _ _ z
  let : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  simp only [baseEquations,List.forall_mem_map,base_expression (L:=L)]
  rw [algebra_assignment x hx E he]
  constructor
  · rintro ⟨v,hv⟩
    let g : L →ₐ[K] B := IsScalarTower.toAlgHom K L B
    let w : R ⊗[K] L →ₐ[K] B := Algebra.TensorProduct.lift v g (fun _ _ => Commute.all _ _)
    refine ⟨⟨w.toRingHom,?_⟩,fun i => ?_⟩
    · intro l
      change w ((1:R) ⊗ₜ[K] l) = algebraMap L B l
      simp [w,Algebra.TensorProduct.lift_tmul,g]
    · change w (x i ⊗ₜ[K] (1:L)) = z i
      simp [w,Algebra.TensorProduct.lift_tmul,hv]
  · rintro ⟨w,hw⟩
    exact ⟨(w.restrictScalars K).comp Algebra.TensorProduct.includeLeft,hw⟩
end Q473Plus.Effect.Payload
