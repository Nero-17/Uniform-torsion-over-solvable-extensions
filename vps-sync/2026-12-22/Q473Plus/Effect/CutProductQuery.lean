import Q473Plus.Effect.RawCutQuery
import Q473Plus.Effect.OpenChart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
variable {K L Ω I R : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω]
    [CommRing R] [Algebra L R] {n : ℕ}

def cutProductQuery (a s : Formula K I) (X : Fin n → Formula K I) (out : Cut) : Query K I :=
  .atom (.zero (.mul s (cutExpr a (List.ofFn X) out.2)))

theorem cutProductQuery_spec {Y : Scheme.{0}} (j : Spec (CommRingCat.of R) ⟶ Y)
    [IsOpenImmersion j] (a s : Formula K I) (X : Fin n → Formula K I) (out : Cut)
    (α : L) (u : R) (x : Fin n → R) (y : I → Ω) (v : R →+* Ω)
    (ha : aeval y (a.poly id) = v (algebraMap L R α))
    (hs : aeval y (s.poly id) = v u)
    (hx : ∀ i, aeval y ((X i).poly id) = v (x i)) :
    Atlas.Query.holds id (cutProductQuery a s X out) y ↔
      (Spec.map (CommRingCat.ofHom v) ≫ j) (IsLocalRing.closedPoint Ω) ∉
        patchOpen j (u * evaluateRing α (List.ofFn x) out.2) := by
  let : Algebra L Ω := (v.comp (algebraMap L R)).toAlgebra
  let v' : R →ₐ[L] Ω := ⟨v,fun _ => rfl⟩
  change aeval y ((Formula.mul s (cutExpr a (List.ofFn X) out.2)).poly id) = 0 ↔
    (Spec.map (CommRingCat.ofHom v'.toRingHom) ≫ j) (IsLocalRing.closedPoint Ω) ∉ _
  rw [Formula.poly,map_mul,cutExpr_eval,ha,hs,List.map_ofFn,
    show ((fun t : Formula K I => aeval y (t.poly id)) ∘ X) = fun i => v (x i) from funext hx,
    patch_value_iff,not_not,map_mul,evaluateRing_map,List.map_ofFn]
  rfl
end Q473Plus.Effect.Payload
