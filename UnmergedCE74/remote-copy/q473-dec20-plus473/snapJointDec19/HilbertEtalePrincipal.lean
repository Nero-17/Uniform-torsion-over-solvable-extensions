import HilbertReduced
import HilbertPrincipalFibres
import Mathlib.AlgebraicGeometry.Sites.Fpqc

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem hilbert_etale_principal {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    {K : Type} [Field K] [CharZero K]
    (s : S ⟶ Spec (.of K)) [IsSeparated d]
    [IsSeparated h] [QuasiCompact h] [LocallyOfFiniteType h]
    [IsIntegral A] [IsIntegral D] [Smooth (h ≫ s)] [Smooth (d ≫ s)] (refs : SchemeCitations)
    (m : A ⟶ A) [Etale m] (hm : m ≫ h = h)
    (φ : A ⟶ D) (hφ : φ ≫ d = h)
    (divide : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Function.Surjective (hilbertFibreMul h m hm b))
    (e : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      HilbertFibre h b ≃ HilbertFibre d b)
    (hyperplane : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : HilbertFibre h b), (e L b (hilbertFibreMul h m hm b x)).val = x.val ≫ φ) :
    ∃! ψ : A ⟶ D, m ≫ ψ = φ ∧ ψ ≫ d = h ∧ IsIso ψ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A),
        x ≫ ψ = (e L (x ≫ h) ⟨x,rfl⟩).val := by
  haveI : Surjective m := by
    apply Atlas.geometric_surjective
    intro L _ _ x
    obtain ⟨y,hy⟩ := divide L (x ≫ h) ⟨x,rfl⟩
    exact ⟨y.val,congrArg (fun z : HilbertFibre h (x ≫ h) => z.val) hy⟩
  haveI : EffectiveEpi m := inferInstance
  haveI : AlgebraicGeometry.IsReduced (pullback m m) := hilbert_pullback_reduced m (h ≫ s)
  exact hilbert_fibre_principal h d s refs m hm φ hφ divide e hyperplane

end Q473Plus.Effect.Payload
