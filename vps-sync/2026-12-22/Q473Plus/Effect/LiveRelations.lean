import Q473Plus.Effect.DropVars
import Q473Plus.Effect.LiveLift
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : Scheme.{0}} [IsIntegral X]
    {n l : ℕ} (g : X ⟶ projective I) (e : Fin n ≃ I) (d : Fin l ≃ live g)

theorem live_relations [Algebra K X.functionField] (j : Fin l)
    (E : List (Atlas.Formula K (Fin n)))
    (rel : relations (fun i => genericRatios g (d j) (e i)) E) :
    relations (fun q => (pivots g (d q) : X.functionField)⁻¹ /
      (pivots g (d j) : X.functionField)⁻¹)
      (E.map (dropVars (liveLookup e (fun q => (d q).val)))) := by
  let u := liveLookup e (fun q => (d q).val)
  let s := fun q => e.symm (d q).val
  have inv (i) : u (s i) = some i := by
    cases h : u (s i) with
    | none =>
      have bad := lookup_missing g e d (s i) h
      simp only [s,e.apply_symm_apply] at bad
      exact (bad (d i).property).elim
    | some k =>
      have found := lookup_found e (fun q => (d q).val) (s i) k h
      have eq : k = i := d.injective (Subtype.ext (found.trans (e.apply_symm_apply _)))
      rw [eq]
  apply drop_relations u s inv
  convert rel using 1
  funext i
  cases h : u i with
  | none =>
    have missing := lookup_missing g e d i h
    unfold genericRatios allRatio
    rw [omitted_zero g _ missing,map_zero]
    rfl
  | some k =>
    rw [← lookup_found e (fun q => (d q).val) i k h]
    change (pivots g (d k) : X.functionField)⁻¹ / (pivots g (d j) : X.functionField)⁻¹ =
      ratioGeneric g (d k) (d j)
    rw [inv_div_inv,projective_ratios]
end Q473Plus.Effect.Payload
