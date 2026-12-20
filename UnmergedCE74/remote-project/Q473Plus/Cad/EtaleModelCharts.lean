import Q473Plus.Cad.PeriodQuotientCharts
import Q473Plus.Cad.EtaleOrbit
import Q473Plus.Cad.FiniteLevelRing
import Q473Plus.Cad.NormalInvariant
import Q473Plus.Cad.DescentGenerators

import Q473Plus.Cad.TensorGenerators
import Q473Plus.Cad.FibreEvaluation
import Q473Plus.Cad.FibreBase
open Set TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def EtaleModelCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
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
       finiteLevelRing σ B ∧
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ D) →
         ∃ (S : Subalgebra k P) (_ : Algebra R S) (_ : Module.Finite R S)
           (R₀ T : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : Algebra.FiniteType K R₀)
           (_ : CommRing T) (_ : Algebra R₀ T) (_ : Module.Finite R₀ T)
           (_ : Algebra K T) (_ : IsScalarTower K R₀ T)
           (ks : Algebra K S) (_ : @IsScalarTower (↥K) k (↥S)
             (inferInstance : Algebra K k).toSMul S.algebra.toSMul ks.toSMul) (ι : T →ₐ[K] S) (q : k ⊗[K] T ≃ₐ[k] S)
           (_ : Algebra k R) (_ : IsScalarTower k R S) (j : R₀ → R),
           Algebra.adjoin k (Set.range j) = ⊤ ∧
           (∀ a, algebraMap R S (j a) = ι (algebraMap R₀ T a)) ∧ (∀ z, q (1 ⊗ₜ[K] z) = ι z) ∧
           NormalInvariantData σ (J.comap D.subtype) B S ∧
           (∀ x, ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
             (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k) (τ : (k ≃ₐ[K] k) →* G)
             (ψ : T →ₐ[K] A),
             τ.range ≤ L x ∧ (∀ z, ∃ g : G, g • y = z) ∧
             (∀ g : G, g ∈ J ↔ g • y = y) ∧
             (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = τ ω • y) ∧
             (∀ a, base x (algebraMap k R a) = a) ∧
             (∀ a, y (ψ (algebraMap R₀ T a)) = base x (j a))))

theorem EtaleModelCharts.toPeriod {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : EtaleModelCharts p I pt M t K) :
    PeriodQuotientCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,h,B,frac,
    levels,cover⟩ := charts Z hz
  obtain ⟨stable,opens⟩ := levels.stable_open
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,h,B,frac,
    stable,opens,?_⟩
  intro J hj surj
  obtain ⟨S,alg,fin,R₀,T,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,kr,krs,j,spanR,comm,compat,normal,fib⟩ :=
    cover J hj surj
  letI : Algebra K S := ks
  obtain ⟨n,a,gen⟩ := @descended_generators K k R₀ T S _ _ _ rr ar ft rt at' mt kt tow _ ks _ tow' ι
    ( @tensor_span K k T S _ _ _ rt kt _ ks _ tow' ι q.toAlgHom q.surjective compat)
  refine ⟨n,S,alg,fin,ι ∘ a,gen,fun b hb fixed => normal.mem b hb fixed,?_⟩
  intro x
  obtain ⟨A,cr,ka,act,y,τ,ψ,spec,trans,stab,action,scal,fibre⟩ := fib x
  obtain ⟨esc,one,conj⟩ := etale_orbit_label J y τ trans stab action
  obtain ⟨v,hv⟩ := fibre_evaluation q ι compat ψ y
  have ev := fibre_base j spanR (base x) scal v ι ψ y hv (algebraMap R₀ T) comm fibre
  exact ⟨A,cr,ka,y,τ,v,esc,spec,one,conj,ev,fun i => ⟨ψ (a i),(hv (a i)).symm⟩⟩

end Q473Plus.Cad




