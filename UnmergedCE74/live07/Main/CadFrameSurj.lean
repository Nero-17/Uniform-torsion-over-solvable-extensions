import Q473Plus.Cad.FramedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

def FramedViaSurjection (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (cfg : X → C) (pt : X → Y)
    (E : X → IntermediateField F Ω) (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H) (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.FiniteType k R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : T2Space Γ) (π : G →* Γ) (f : G →* Frames ι H)
        (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
        (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k)
        (chart : ↥((Z : Set C) ∩ U) → PrimeSpectrum R),
        Continuous π ∧ (∀ x, Continuous (ρ x)) ∧
        (∀ x, Function.Surjective (π.comp (ρ x))) ∧
        (∀ x, ∃ u : (Ω ≃ₐ[F] Ω) →* (k ≃ₐ[K] k), Function.Surjective u ∧
          (∀ s : Ω ≃ₐ[F] Ω, e x.val (s.toAlgHom.comp (E x.val).val) = f (ρ x (u s)) • e x.val (E x.val).val) ∧
          (∀ s : Ω ≃ₐ[E x.val] Ω, (frameStalk ι H).act (f (ρ x (u (s.restrictScalars F)))) (e x.val (E x.val).val) = τ x.val s) ∧
          ((∀ V : Set C, IsOpen V → ((Z : Set C) ∩ V).Nonempty →
            Dense (pt '' {z | ¬ IsOpen ((τ z).range : Set H) ∧ cfg z ∈ (Z : Set C) ∩ V})) →
            GenericCoordinates (Ω := Ω) (fun y : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) => pt y.val)
              (e x.val (E x.val).val) f)) ∧
        IsOpen U ∧ Continuous chart ∧ DenseRange chart ∧
        (∀ x, (chart ⟨cfg x.val,x.property⟩).asIdeal = RingHom.ker (base x).toRingHom) ∧
    (∃ (P : Type) (_ : Field P) (_ : Algebra k P) (σ : π.ker →* (P ≃ₐ[k] P)),
       PeriodComparison π.ker σ ∧
       ∃ (B : Subalgebra k P) (_ : IsFractionRing B P),
       finiteLevelRing σ B ∧
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ π.ker) →
         ∃ (S : Subalgebra k P) (_ : Algebra R S) (_ : Module.Finite R S)
           (R₀ T : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : Algebra.FiniteType K R₀)
           (_ : CommRing T) (_ : Algebra R₀ T) (_ : Module.Finite R₀ T)
           (_ : Algebra K T) (_ : IsScalarTower K R₀ T)
           (ks : Algebra K S) (_ : @IsScalarTower (↥K) k (↥S)
             (inferInstance : Algebra K k).toSMul S.algebra.toSMul ks.toSMul) (ι : T →ₐ[K] S) (q : k ⊗[K] T ≃ₐ[k] S)
           (_ : IsScalarTower k R S) (q₀ : k ⊗[K] R₀ ≃ₐ[k] R),
           (∀ a, algebraMap R S (q₀ (1 ⊗ₜ[K] a)) = ι (algebraMap R₀ T a)) ∧ (∀ z, q (1 ⊗ₜ[K] z) = ι z) ∧
           NormalInvariantData σ (J.comap π.ker.subtype) B S ∧
           (∀ x, ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
             (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k)
             (ψ : T →ₐ[K] A),
             (∀ z, ∃ g : G, g • y = z) ∧
             (∀ g : G, g ∈ J ↔ g • y = y) ∧
             (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = ρ x ω • y) ∧
             (∀ a, y (ψ (algebraMap R₀ T a)) = base x (q₀ (1 ⊗ₜ[K] a)))))

theorem FramedViaSurjection.marked [IsGalois F Ω] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (ch : FramedViaSurjection p I cfg pt E τ e t K) :
    MarkedSpectrum p I cfg pt E τ (fun x => (configurationRep (E x) (e x) (τ x)).range) t K := by
  apply FramedSpectrum.marked
  intro Z hz
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,data,rest⟩ := ch Z hz
  refine ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,?_,rest⟩
  intro x
  obtain ⟨u,onto,perm,cmp,gen⟩ := data x
  refine ⟨(ρ x).comp u,?_,perm,cmp,gen⟩
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨u s,rfl⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨z,rfl⟩ := onto s
    exact ⟨z,rfl⟩

end Q473Plus.Cad
