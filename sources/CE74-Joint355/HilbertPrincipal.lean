import HilbertPolarDescent
import HilbertGraphIso
import HilbertMapProperties

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- The fibrewise principal maps need not descend as supplied data.  Only their
composites with multiplication must be the given hyperplane map. -/
theorem hilbert_principal_descent {A S D : Scheme.{0}}
    {K : Type} [Field K] [CharZero K] (s : S ⟶ Spec (.of K))
    (h : A ⟶ S) (d : D ⟶ S) [IsSeparated d]
    [IsSeparated h] [QuasiCompact h] [LocallyOfFiniteType h]
    [IsIntegral A] [IsIntegral D] [Smooth (d ≫ s)] (refs : SchemeCitations)
    (m : A ⟶ A) [EffectiveEpi m] (hm : m ≫ h = h)
    [IsReduced (pullback m m)] (φ : A ⟶ D) (hφ : φ ≫ d = h)
    (divide : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Surjective (fun x : Spec (.of L) ⟶ A => x ≫ m))
    (principal : ∀ (L : Type) [Field L] [IsAlgClosed L],
      (Spec (.of L) ⟶ A) ≃ (Spec (.of L) ⟶ D))
    (hyperplane : ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A),
      principal L (x ≫ m) = x ≫ φ) :
    ∃! ψ : A ⟶ D, m ≫ ψ = φ ∧ ψ ≫ d = h ∧ IsIso ψ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A),
        x ≫ ψ = principal L x := by
  obtain ⟨ψ,⟨fac,base⟩,unique⟩ := hilbert_polar_descent h d m hm φ hφ
    (fun L _ _ x y eq => by rw [← hyperplane L x,← hyperplane L y,eq])
  have act (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A) :
      x ≫ ψ = principal L x := by
    obtain ⟨z,rfl⟩ := divide L x
    change (z ≫ m) ≫ ψ = principal L (z ≫ m)
    rw [Category.assoc, fac, hyperplane]
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties h d ψ base
  have iso : IsIso ψ := by
    apply hilbert_graph_iso ψ (d ≫ s) refs
    intro L _ _ _ y _
    refine ⟨(principal L).symm y, ?_, ?_⟩
    · exact (act L _).trans ((principal L).apply_symm_apply y)
    · intro z hz
      apply (principal L).injective
      rw [← act, hz, Equiv.apply_symm_apply]
  exact ⟨ψ,⟨fac,base,iso,act⟩,fun g hg => unique g ⟨hg.1,hg.2.1⟩⟩

end Q473Plus.Effect.Payload
