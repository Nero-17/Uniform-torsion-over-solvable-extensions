import CadIncidenceAction
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

theorem GenericCoordinates.marked_action {pt : X → Y} {E : IntermediateField F Ω}
    {τ : (Ω ≃ₐ[E] Ω) →* H} {ρ₀ : (Ω ≃ₐ[F] Ω) →* G}
    {e : (E →ₐ[F] Ω) ≃ ι} {f : G →* Frames ι H}
    (data : GenericCoordinates (Ω := Ω) pt (e E.val) f)
    (perm : ∀ s : Ω ≃ₐ[F] Ω, e (s.toAlgHom.comp E.val) = f (ρ₀ s) • e E.val)
    (cmp : ∀ s : Ω ≃ₐ[E] Ω, (frameStalk ι H).act (f (ρ₀ (s.restrictScalars F))) (e E.val) = τ s) :
    MarkedIncidence pt E τ ρ₀ ∧
  ∃ (R A : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R)
    (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A)
    (v : Y → R →+* Ω) (g : X → A →+* Ω)
    (ρ : (AlgebraicClosure (FractionRing R) ≃ₐ[FractionRing R]
      AlgebraicClosure (FractionRing R)) →* H),
    Function.Surjective ρ ∧
    Continuous (evaluationSpectrum v) ∧ DenseRange (evaluationSpectrum v) ∧
    (∀ x r, g x (algebraMap R A r) = v (pt x) r) ∧
    let L := AlgebraicClosure (FractionRing R)
    ∀ a : A →+* L,
      (∀ r, a (algebraMap R A r) = algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r)) →
      ∃ γ : (L ≃ₐ[incidenceField (FractionRing R) a] L) →* G,
        ∃ coordinates : ι → (R →+* L),
        Function.Injective coordinates ∧
        (∀ r, coordinates (e E.val) r = a (algebraMap R A r)) ∧
        (∀ s j r, coordinates (f (γ s) • j) r = s (coordinates j r)) ∧
        (∀ s, (frameStalk ι H).act (f (γ s)) (e E.val) = ρ (s.restrictScalars (FractionRing R))) ∧
        ∀ (b : ι → H) s,
          f (γ s) • e E.val = e E.val ∧
          b (f (γ s) • e E.val) * (frameStalk ι H).act (f (γ s)) (e E.val) =
            MulAut.conj (b (e E.val)) (ρ (s.restrictScalars (FractionRing R))) * b (e E.val) := by
  obtain ⟨R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hd,compat,point⟩ := data
  refine ⟨GenericCoordinates.marked (χ := ρ₀) (e := e) (f := f)
    ⟨R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hd,compat,point⟩ perm cmp,
    R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hd,compat,?_⟩
  intro L a ha
  obtain ⟨γ,c,inj,mark,equiv,compare⟩ := point a ha
  exact ⟨γ,c,inj,mark,equiv,compare,
    incidence_action_commutes a ha f (e E.val) γ c inj mark equiv ρ compare⟩

end Q473Plus.Cad
