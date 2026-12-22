import HilbertPrincipal

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)

abbrev HilbertFibre {L : Type} [Field L] (b : Spec (.of L) ⟶ S) :=
  {x : Spec (.of L) ⟶ A // x ≫ h = b}

noncomputable def hilbertFibreEquiv {L : Type} [Field L] :
    (Spec (.of L) ⟶ A) ≃ Σ b : Spec (.of L) ⟶ S, HilbertFibre h b where
  toFun x := ⟨x ≫ h,x,rfl⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b,x,rfl⟩
    rfl

noncomputable def hilbertFibreAssembly {L : Type} [Field L]
    (e : ∀ b : Spec (.of L) ⟶ S, HilbertFibre h b ≃ HilbertFibre d b) :
    (Spec (.of L) ⟶ A) ≃ (Spec (.of L) ⟶ D) :=
  (hilbertFibreEquiv h).trans ((Equiv.sigmaCongrRight e).trans (hilbertFibreEquiv d).symm)

noncomputable def hilbertFibreMul (m : A ⟶ A) (hm : m ≫ h = h) {L : Type} [Field L]
    (b : Spec (.of L) ⟶ S) (x : HilbertFibre h b) : HilbertFibre h b :=
  ⟨x.val ≫ m, by rw [Category.assoc,hm,x.property]⟩

theorem hilbert_fibre_principal {K : Type} [Field K] [CharZero K]
    (s : S ⟶ Spec (.of K)) [IsSeparated d]
    [IsSeparated h] [QuasiCompact h] [LocallyOfFiniteType h]
    [IsIntegral A] [IsIntegral D] [Smooth (d ≫ s)] (refs : SchemeCitations)
    (m : A ⟶ A) [EffectiveEpi m] (hm : m ≫ h = h)
    [IsReduced (pullback m m)] (φ : A ⟶ D) (hφ : φ ≫ d = h)
    (divide : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Function.Surjective (hilbertFibreMul h m hm b))
    (e : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      HilbertFibre h b ≃ HilbertFibre d b)
    (hyperplane : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : HilbertFibre h b), (e L b (hilbertFibreMul h m hm b x)).val = x.val ≫ φ) :
    ∃! ψ : A ⟶ D, m ≫ ψ = φ ∧ ψ ≫ d = h ∧ IsIso ψ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A),
        x ≫ ψ = (e L (x ≫ h) ⟨x,rfl⟩).val := by
  refine hilbert_principal_descent s h d refs m hm φ hφ ?_
    (fun L _ _ => hilbertFibreAssembly h d (e L)) ?_
  · intro L _ _ x
    obtain ⟨y,hy⟩ := divide L (x ≫ h) ⟨x,rfl⟩
    exact ⟨y.val,congrArg (fun z : HilbertFibre h (x ≫ h) => z.val) hy⟩
  · intro L _ _ x
    have aux (b : Spec (.of L) ⟶ S) (z : HilbertFibre h b) :
        hilbertFibreAssembly h d (e L) z.val = (e L b z).val := by
      rcases z with ⟨z,rfl⟩
      rfl
    exact (aux _ (hilbertFibreMul h m hm (x ≫ h) ⟨x,rfl⟩)).trans
      (hyperplane L (x ≫ h) ⟨x,rfl⟩)

end Q473Plus.Effect.Payload
