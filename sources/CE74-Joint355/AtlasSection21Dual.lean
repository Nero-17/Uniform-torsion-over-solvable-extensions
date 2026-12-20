import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open KaehlerDifferential
set_option maxHeartbeats 900000
theorem basis_dual21 {L R : Type} [Field L] [CommRing R] [Algebra L R]
    {b m : ℕ} (x : Fin b → R) (f : Fin m → Fin b)
    (B : Module.Basis (Fin m) R (KaehlerDifferential L R))
    (hb : ∀ j, B j = D L R (x (f j))) :
    ∃ δ : Fin m → Derivation L R R,
      (∀ i j, δ i (x (f j)) = if j = i then 1 else 0) ∧
      ∀ i j, δ i (x j) = B.repr (D L R (x j)) i := by
  let δ : Fin m → Derivation L R R := fun i => {
    toFun := fun a => B.coord i (D L R a)
    map_add' := by intro a d; rw [map_add, map_add]
    map_smul' := by
      intro a d
      change B.coord i ((D L R).toLinearMap (a • d)) = a • B.coord i ((D L R).toLinearMap d)
      rw [(D L R).toLinearMap.map_smul, ← IsScalarTower.algebraMap_smul R a ((D L R).toLinearMap d),
        map_smul, IsScalarTower.algebraMap_smul]
    map_one_eq_zero' := by simp
    leibniz' := by
      intro a d
      change B.coord i (D L R (a * d)) = a • B.coord i (D L R d) + d • B.coord i (D L R a)
      rw [(D L R).leibniz, map_add, map_smul, map_smul] }
  refine ⟨δ, ?_, fun _ _ => rfl⟩
  intro i j
  change B.repr (D L R (x (f j))) i = _
  rw [← hb j, Module.Basis.repr_self, Finsupp.single_apply]
#print axioms basis_dual21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

