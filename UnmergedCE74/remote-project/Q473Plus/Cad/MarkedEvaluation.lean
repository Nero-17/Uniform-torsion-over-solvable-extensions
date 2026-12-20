import Q473Plus.Cad.DenseSpectrum
import Q473Plus.Cad.GenericMarked
open Set
namespace Q473Plus.Cad
variable {F Ω Γ G S X : Type} [Field F] [Field Ω] [Algebra F Ω] [Group Γ] [Group G]
  [TopologicalSpace S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

def MarkedIncidence (pt : X → S) (E : IntermediateField F Ω)
    (τ : (Ω ≃ₐ[E] Ω) →* Γ) (σ : (Ω ≃ₐ[F] Ω) →* G) : Prop :=
  ∃ (R A ι : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R)
    (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A)
    (_ : MulAction G ι) (B : StalkAction G Γ ι) (e : (E →ₐ[F] Ω) ≃ ι)
    (f : S → R →+* Ω) (g : X → A →+* Ω)
    (ρ : (AlgebraicClosure (FractionRing R) ≃ₐ[FractionRing R]
      AlgebraicClosure (FractionRing R)) →* Γ),
    Function.Surjective ρ ∧
    Continuous (evaluationSpectrum f) ∧ DenseRange (evaluationSpectrum f) ∧
    (∀ x r, g x (algebraMap R A r) = f (pt x) r) ∧
    (∀ s : Ω ≃ₐ[F] Ω, e (s.toAlgHom.comp E.val) = σ s • e E.val) ∧
    (∀ s : Ω ≃ₐ[E] Ω, B.act (σ (s.restrictScalars F)) (e E.val) = τ s) ∧
    let L := AlgebraicClosure (FractionRing R)
    ∀ a : A →+* L,
      (∀ r, a (algebraMap R A r) = algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r)) →
      ∃ γ : (L ≃ₐ[incidenceField (FractionRing R) a] L) →* G,
        ∃ coordinates : ι → (R →+* L),
        Function.Injective coordinates ∧
        (∀ r, coordinates (e E.val) r = a (algebraMap R A r)) ∧
        (∀ s j r, coordinates (γ s • j) r = s (coordinates j r)) ∧
        (∀ s, B.act (γ s) (e E.val) = ρ (s.restrictScalars (FractionRing R)))

theorem MarkedIncidence.toDense {pt : X → S} {E : IntermediateField F Ω}
    {τ : (Ω ≃ₐ[E] Ω) →* Γ} {σ : (Ω ≃ₐ[F] Ω) →* G}
    (model : MarkedIncidence pt E τ σ) (op : IsOpen (σ.range : Set G))
    {Y : Type} (j : Y → X) : Nonempty (DenseEvaluation (fun y => pt (j y)) E τ) := by
  obtain ⟨R,A,ι,rr,dom,char,ra,alg,ft,act,B,e,f,g,ρ,surj,hc,hd,compat,perm,cmp,point⟩ := model
  haveI : Finite (G ⧸ σ.range) := Subgroup.quotient_finite_of_isOpen _ op
  haveI : σ.range.FiniteIndex := σ.range.finiteIndex_of_finite_quotient
  exact ⟨DenseEvaluation.ofSpectrum f (fun y => g (j y)) (fun y => compat (j y))
    hc hd ρ surj B σ e perm cmp (genericMarkedLift ρ B (e E.val) point)⟩
end Q473Plus.Cad
