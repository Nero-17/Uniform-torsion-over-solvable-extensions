import Q473Plus.Effect.LiveRelations
import Q473Plus.Effect.RefineEquations
import Q473Plus.Effect.TableLiveCode
namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory
variable {K I : Type} [Field K] {q l : ℕ}

def projectiveEquations (indices : Fin l → Fin q)
    (P : List (Formula K (Fin q))) (cut : Formula K (Fin q)) :=
  let drop := dropVars (K := K) (liveLookup (Equiv.refl (Fin q)) indices)
  refineEquations (P.map drop) (drop cut)

variable [Fintype I] [DecidableEq I] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  (e : Fin q ≃ I) (d : Fin l ≃ live g)

theorem projective_equations_correct
    (P : Fin q → List (Formula K (Fin q))) (all : allPatchRelations π g e P)
    (i : live g) (cut : Formula K (Fin q)) (s : Γ(X,projectiveOpen g i))
    [Nonempty (X.basicOpen s)]
    (hs : letI := (baseRing π (projectiveOpen g i)).toAlgebra
          s = chartExpression (fun k => allRatio g (e k) i) cut) :
    let := baseField π
    letI : Nonempty (projectiveOpen g i) := i.property
    ∀ (A : Subalgebra K X.functionField) (y : Fin (l+1) → A),
    (y 0 : X.functionField) = (X.germToFunctionField _ s)⁻¹ →
    (∀ k, (y k.succ : X.functionField) =
      (pivots g i : X.functionField) / (pivots g (d k) : X.functionField)) →
    relations y (projectiveEquations (fun k => e.symm (d k).val) (P (e.symm i.val)) cut) := by
  let := baseField π
  let := (baseRing π (projectiveOpen g i)).toAlgebra
  let : Nonempty (projectiveOpen g i) := i.property
  dsimp only
  intro A y h0 ht
  let u := liveLookup e (fun k => (d k).val)
  have lookup : liveLookup (Equiv.refl (Fin q)) (fun k => e.symm (d k).val) = u := by
    funext j
    unfold u liveLookup
    congr 1
    funext k
    simp [Equiv.symm_apply_eq]
  let x := fun k => (pivots g i : X.functionField) / (pivots g (d k) : X.functionField)
  have rel : relations x ((P (e.symm i.val)).map (dropVars u)) := by
    have law (j : Fin l) := live_relations g e d j _ ((affine_relations π g e (d j) _).mpr
      (allPatchRelations.liveOnly π g e P all (d j)))
    simpa only [x,u,d.apply_symm_apply,inv_div_inv] using law (d.symm i)
  have val (p : Formula K (Fin q)) :
      chartExpression x (dropVars u p) = chartExpression (fun k => genericRatios g i (e k)) p := by
    induction p with
    | var k =>
      cases h : u k with
      | none =>
        have missing := lookup_missing g e d k h
        simp [dropVars,h,chartExpression,genericRatios,allRatio,omitted_zero g _ missing]
      | some j =>
        simp only [dropVars,h,Option.elim_some,chartExpression]
        rw [← lookup_found e (fun k => (d k).val) k j h]
        exact (projective_ratios g (d j) i).symm
    | _ => simp_all only [dropVars,chartExpression]
  have germ : X.germToFunctionField _ s =
      chartExpression (fun k => genericRatios g i (e k)) cut := by
    rw [hs]
    exact expression_map (chartEmbedding π (projectiveOpen g i)) (fun k => allRatio g (e k) i) cut
  unfold projectiveEquations
  rw [lookup,relations_field,relations,refined_polys]
  refine inverse_kernel x _ ht _ ?_ _ rel
  rw [expression_aeval,val,← germ,h0]
  exact mul_inv_cancel₀ (image_nonzero π _ s)
end Q473Plus.Effect.Payload
