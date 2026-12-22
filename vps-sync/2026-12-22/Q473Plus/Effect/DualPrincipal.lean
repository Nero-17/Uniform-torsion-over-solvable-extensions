import Q473Plus.Effect.TensorFormula
import Q473Plus.Effect.TensorBaseRelations
import Q473Plus.Effect.PrincipalRelations
import Q473Plus.Effect.FixedSeedMap
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L] {n m : ℕ}
noncomputable section
def principalTuple {B : Type} [CommRing B] (h : B) (x : Fin n → B) :
    Fin (n+1) → Localization.Away h :=
  Fin.cons (α := fun _ => Localization.Away h) (IsLocalization.Away.invSelf h)
    (fun i => algebraMap B (Localization.Away h) (x i))

def leftSlot (m : ℕ) : Fin (n+1) → Fin (n+m+1) :=
  Fin.cons (α := fun _ => Fin (n+m+1)) 0 (fun i => (Fin.castAdd m i).succ)

def rightSlot (n : ℕ) (i : Fin m) : Fin (n+m+1) := (Fin.natAdd n i).succ

set_option maxHeartbeats 1200000 in
theorem dual_principal [Encodable K] [DecidableEq L]
    (x : Fin n → R) (y : Fin m → L)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (E : List (Formula K (Fin n))) (F : List (Formula K (Fin m)))
    (he : relations x E) (hf : relations y F) (f : Formula K (Fin (n+m)))
    (h : R ⊗[K] L) (hh : chartExpression (tensorGenerators (K:=K) x y) f = h) :
    letI := awayRightAlgebra h
    let r := principalTuple h (tensorGenerators (K:=K) x y)
    let s := principalTuple h (fun i => x i ⊗ₜ[K] (1:L))
    Algebra.adjoin K (Set.range r) = ⊤ ∧
      relations r (refineEquations (tensorEquations E F) f) ∧
      Algebra.adjoin L (Set.range s) = ⊤ ∧
      relations s (refineEquations (baseEquations L E) (tensorFormula y f)) ∧
      (∀ i, s i = r (leftSlot m i)) ∧
      (∀ i, chartExpression r (Formula.var (leftSlot m i.succ) : Formula K _) =
        awayLeftMap h (x i)) ∧
      ∀ l : L, chartExpression r ((localFormula y hy l).val.relabel (rightSlot n)) =
        algebraMap L (Localization.Away h) l := by
  let := awayRightAlgebra h
  let := awayRight_tower h
  intro r s
  have hk := away_relations _ (tensor_generates x y hx hy) _ (tensor_relations x y hx hy E F he hf) f h hh
  let : SMul L (Localization.Away h) := (awayRightAlgebra h).toSMul
  let : IsScalarTower L (R ⊗[K] L) (Localization.Away h) := IsScalarTower.of_algebraMap_eq (R := L) (S := R ⊗[K] L) (A := Localization.Away h) fun _ => rfl
  have hl := principal_relations _ (tensor_base_generates L x hx) _ (tensor_base_relations L x hx E he)
    (tensorFormula y f) h ((tensorFormula_eval x y f).trans hh) s (fun i => by simp [s,principalTuple]) (by simp [s,principalTuple])
  refine ⟨hk.1,hk.2,hl.1,hl.2,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [s,r,principalTuple,leftSlot]
    · simp [s,r,principalTuple,leftSlot,tensorGenerators,Fin.append_left]
  · intro i
    simp [r,chartExpression,principalTuple,leftSlot,tensorGenerators,Fin.append_left,awayLeftMap]
  · intro l
    let v := IsScalarTower.toAlgHom K L (Localization.Away h)
    have hv : r ∘ rightSlot n = fun i => v (y i) := by
      funext i
      simp only [Function.comp_apply,rightSlot,r,principalTuple,Fin.cons_succ,tensorGenerators,Fin.append_right]
      rfl
    rw [tensor_relabel,hv,← ring_expression_map v y,(localFormula y hy l).property]
    rfl
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
