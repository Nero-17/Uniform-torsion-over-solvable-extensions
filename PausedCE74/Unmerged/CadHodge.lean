import Q473Plus.Cad.ResidueSpecialization

namespace Q473Plus.Cad

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- All residue embeddings use one extension of the chosen complex place. -/
theorem cad06_complex_labels (j : K →+* ℂ) (J : L →+* ℂ)
    (extends_j : ∀ x, J (algebraMap K L x) = j x)
    (E : IntermediateField K L) :
    (∀ a : E →ₐ[K] L, ∀ x : K, J (a (algebraMap K E x)) = j x) ∧
    Function.Injective (fun a : E →ₐ[K] L => J.comp a.toRingHom) := by
  constructor
  · intro a x
    rw [a.commutes, extends_j]
  · intro a b hab
    ext x
    exact J.injective (DFunLike.congr_fun hab x)

namespace StalkAction

variable {G Γ ι : Type} [Group G] [Group Γ] [MulAction G ι]

/-- Check permutation transport after applying the same embedding to every block. -/
theorem cad06_specialization_complex (A : StalkAction G Γ ι)
    (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (J : L →+* ℂ)
    (transport : ∀ g : L ≃ₐ[K] L, ∀ x : E,
      J (g (E.val x)) = J (e.symm (σ g • e E.val) x))
    (comparison : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g) :
    blockImage (MulAction.stabilizer G (e E.val)) (A.onBlock (e E.val)) σ.range =
      τ.range := by
  refine A.specialization_image E σ τ e ?_ comparison
  intro g
  apply e.symm.injective
  rw [e.symm_apply_apply]
  ext x
  exact J.injective (transport g x)

end StalkAction
end Q473Plus.Cad
