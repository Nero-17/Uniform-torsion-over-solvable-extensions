import Q473Plus.Cad.MarkedSpectrum
import Q473Plus.Cad.FramePaths
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

def GenericCoordinates (pt : X → Y) (i : ι) (f : G →* Frames ι H) : Prop :=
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
        (∀ r, coordinates i r = a (algebraMap R A r)) ∧
        (∀ s j r, coordinates (f (γ s) • j) r = s (coordinates j r)) ∧
        (∀ s, (frameStalk ι H).act (f (γ s)) i = ρ (s.restrictScalars (FractionRing R)))

theorem GenericCoordinates.marked {pt : X → Y} {E : IntermediateField F Ω}
    {τ : (Ω ≃ₐ[E] Ω) →* H} {χ : (Ω ≃ₐ[F] Ω) →* G}
    {e : (E →ₐ[F] Ω) ≃ ι} {f : G →* Frames ι H}
    (data : GenericCoordinates (Ω := Ω) pt (e E.val) f)
    (perm : ∀ s : Ω ≃ₐ[F] Ω, e (s.toAlgHom.comp E.val) = f (χ s) • e E.val)
    (cmp : ∀ s : Ω ≃ₐ[E] Ω, (frameStalk ι H).act (f (χ (s.restrictScalars F))) (e E.val) = τ s) :
    MarkedIncidence pt E τ χ := by
  obtain ⟨R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hd,compat,point⟩ := data
  let act : MulAction G ι := MulAction.compHom _ f
  let B : StalkAction G H ι :=
    { act := fun a => (frameStalk ι H).act (f a)
      one := by intro j; rw [map_one]; exact (frameStalk ι H).one j
      mul := by intro a b j; rw [map_mul]; exact (frameStalk ι H).mul (f a) (f b) j }
  exact ⟨R,A,ι,rr,dom,char,ra,alg,ft,act,B,e,v,g,ρ,surj,hc,hd,compat,perm,cmp,point⟩

def FramedSpectrum (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (cfg : X → C) (pt : X → Y)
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
        (∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
          (∀ s : Ω ≃ₐ[F] Ω, e x.val (s.toAlgHom.comp (E x.val).val) = f (χ s) • e x.val (E x.val).val) ∧
          (∀ s : Ω ≃ₐ[E x.val] Ω, (frameStalk ι H).act (f (χ (s.restrictScalars F))) (e x.val (E x.val).val) = τ x.val s) ∧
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

theorem FramedSpectrum.marked [IsGalois F Ω] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (ch : FramedSpectrum p I cfg pt E τ e t K) :
    MarkedSpectrum p I cfg pt E τ (fun x => (configurationRep (E x) (e x) (τ x)).range) t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,data,rest⟩ := ch Z hz
  refine ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,?_,?_,rest⟩
  · intro x
    obtain ⟨χ,eq,perm,cmp,_⟩ := data x
    obtain ⟨a,ha⟩ := geometric_frame_range (E x.val) (e x.val) (τ x.val) (f.comp χ) perm cmp
    rw [MonoidHom.range_comp,eq,← MonoidHom.range_comp] at ha
    exact ⟨a,ha⟩
  · intro dense x
    obtain ⟨χ,eq,perm,cmp,gen⟩ := data x
    exact ⟨χ,eq,(gen dense).marked (e := e x.val) perm cmp⟩
end Q473Plus.Cad
