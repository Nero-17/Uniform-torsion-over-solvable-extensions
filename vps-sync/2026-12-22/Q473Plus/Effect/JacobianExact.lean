import Mathlib
namespace Q473Plus.Effect.Payload
open Algebra Module MvPolynomial
noncomputable section
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {n k : ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem jacobian_exact (P : Algebra.Presentation K R (Fin n) (Fin k)) :
    ∃ q : (Fin n → R) →ₗ[R] KaehlerDifferential K R, Function.Surjective q ∧
      LinearMap.range (Matrix.of fun i j => MvPolynomial.aeval P.val
        (MvPolynomial.pderiv i (P.relation j))).mulVecLin = LinearMap.ker q ∧
      ∀ i, q (Pi.single i 1) = KaehlerDifferential.D K R (P.val i) := by
  let b := P.cotangentSpaceBasis.equivFun
  let q := P.toExtension.toKaehler.comp b.symm.toLinearMap
  refine ⟨q, P.toExtension.toKaehler_surjective.comp b.symm.surjective, ?_, ?_⟩
  · let v : Fin k → P.toExtension.Cotangent := fun j =>
      Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩
    have gen : Submodule.span R (Set.range v) = ⊤ :=
      Extension.Cotangent.span_eq_top_of_span_eq_ker (P := P.toExtension)
        P.relation P.span_range_relation_eq_ker
    have ker : LinearMap.ker q = (LinearMap.ker P.toExtension.toKaehler).map b.toLinearMap := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_map]
      constructor
      · intro h
        exact ⟨b.symm x, h, b.apply_symm_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change P.toExtension.toKaehler (b.symm (b y)) = 0
        rw [b.symm_apply_apply]
        exact hy
    rw [Matrix.range_mulVecLin, ker, LinearMap.exact_iff.mp P.toExtension.exact_cotangentComplex_toKaehler,
      ← Submodule.map_top, ← gen, Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext j i
    change aeval P.val (pderiv i (P.relation j)) =
      P.cotangentSpaceBasis.repr (P.toExtension.cotangentComplex (v j)) i
    rw [show v j = Extension.Cotangent.mk (P := P.toExtension)
      ⟨P.relation j, P.relation_mem_ker j⟩ from rfl, Extension.cotangentComplex_mk]
    exact (P.cotangentSpaceBasis_repr_one_tmul (P.relation j) i).symm
  · intro i
    have eq : b.symm (Pi.single i 1) = P.cotangentSpaceBasis i := by
      apply b.injective
      rw [b.apply_symm_apply]
      ext j
      simp [b, Pi.single_apply, eq_comm]
    change P.toExtension.toKaehler (b.symm _) = _
    rw [eq, P.toKaehler_cotangentSpaceBasis]
end
end Q473Plus.Effect.Payload
