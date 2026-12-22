import Q473Plus.Effect.FixedCanonical
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K : Type} [Field K]

def AlternatingSections.postcomp {M D E : X.Modules} {n : ℕ}
    (a : AlternatingSections M D n) (f : D ⟶ E) : AlternatingSections M E n where
  value U := (show Γ(D,U) →ₗ[Γ(X,U)] Γ(E,U) from (f.val.app (Opposite.op U)).hom).compAlternatingMap (a.value U)
  restrict {U V} i v := by
    change E.presheaf.map i.op (f.app U (a.value U v)) =
      f.app V (a.value V (fun j => M.presheaf.map i.op (v j)))
    rw [← a.restrict i v]
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.val.naturality i.op)) (a.value U v)).symm

theorem fixedCanonical_transport (π : X ⟶ Spec (CommRingCat.of K)) {D E : X.Modules}
    (e : D ≅ E) (h : fixedCanonical π D) : fixedCanonical π E := by
  obtain ⟨line, n, M, dim, der, basis, a, univ⟩ := h
  refine ⟨?_, n, M, dim, der, basis, a.postcomp e.hom, ?_⟩
  · intro x
    obtain ⟨U, hx, ⟨t⟩⟩ := line x
    exact ⟨U, hx, ⟨(SheafOfModules.overFunctor _ U).mapIso e.symm ≪≫ t⟩⟩
  · intro N b
    obtain ⟨f, hf, uniq⟩ := univ N b
    refine ⟨e.inv ≫ f, ?_, ?_⟩
    · intro U v
      change (e.hom ≫ e.inv ≫ f).app U (a.value U v) = _
      rw [e.hom_inv_id_assoc]
      exact hf U v
    · intro g hg
      have eq : e.hom ≫ g = f := uniq _ hg
      rw [← eq, e.inv_hom_id_assoc]
end
end Q473Plus.Effect.Payload
