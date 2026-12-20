import Q473Plus.Cad.AffineQuotientCharts
import Q473Plus.Volume.CongruencePeriod
open NormedSpace Set Filter LieAlgebra Topology Module TopologicalSpace
namespace Q473Plus.Cad
open Q473Plus.Volume

inductive PeriodComparison {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {Γ : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} (G : Subgroup Γ)
    {k P : Type} [Field k] [Field P] [Algebra k P] (σ : G →* (P ≃ₐ[k] P)) : Prop where
  | betti
    [SecondCountableTopology G] [ZeroDimensionalSpace G]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [SecondCountableTopology ℚ_[p]]
    {A L V : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

(ρ : ↥G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)


    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)})
    
    (models : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∀ᶠ b in atTop, PeriodCoverModel (p := p) (periodLevel H) b ρ
        (rationalCore p ρ H f hbr span) f (fun j vol =>
          ∃ W : IntermediateField k P, W.FG ∧ W ≠ ⊥ ∧
            PluricanonicalGrowth k W vol ∧
            (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
            (∀ g ∈ (periodReduction G j).ker, ∀ x ∈ W, σ g x = x))) :
    PeriodComparison G σ

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def PeriodQuotientCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Countable R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (D : Subgroup G) (f : G →* A)
        (L : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → Subgroup G)
        (base : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → R →+* k),
        IsClosed (D : Set G) ∧ (∀ x, IsClosed (L x : Set G)) ∧
        (∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D) ∧
        (∀ x, ∃ a : A, M x.val = ((L x).map f).map (MulAut.conj a).toMonoidHom) ∧
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, pt x ∈ (Z : Set C) ∩ V →
            ∃ h : pt x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
    (∃ (P : Type) (_ : Field P) (_ : Algebra k P) (σ : D →* (P ≃ₐ[k] P)),
       PeriodComparison D σ ∧
       ∃ (B : Subalgebra k P) (_ : IsFractionRing B P),
       (∀ g : D, ∀ b ∈ B, σ g b ∈ B) ∧
       (∀ b ∈ B, IsOpen {g : D | σ g b = b}) ∧
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ D) →
         ∃ (n : ℕ) (S : Subalgebra k P)
           (_ : Algebra R S) (_ : Module.Finite R S)
           (a : Fin n → S),
           Algebra.adjoin k (Set.range a) = ⊤ ∧
           (∀ b ∈ B, (∀ g ∈ J.comap D.subtype, σ g b = b) → b ∈ S) ∧
           (∀ x, ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
             (y : A →ₐ[K] k) (τ : (k ≃ₐ[K] k) →* G)
             (v : S →ₐ[k] k) (esc : (A →ₐ[K] k) ≃ (G ⧸ J)),
             τ.range ≤ L x ∧ esc y = ((1 : G) : G ⧸ J) ∧
             (∀ ω : k ≃ₐ[K] k, esc ((ω.toAlgHom).comp y) = (τ ω : G) • ((1 : G) : G ⧸ J)) ∧
             (∀ r, v (algebraMap R S r) = base x r) ∧
             (∀ i, v (a i) ∈ y.range)))

theorem PeriodQuotientCharts.toAffine {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : PeriodQuotientCharts p I pt M t K) :
    AffineQuotientCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,h,cover⟩ :=
    charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,?_,cover⟩
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  cases h with
  | betti ρ he hr u br ran l hb span dense models =>
    intro H closed hi
    exact ResolutionTower.ofCongruencePeriod _ ρ he hr H closed u br ran l hb span dense
      (models H closed hi)
end Q473Plus.Cad

