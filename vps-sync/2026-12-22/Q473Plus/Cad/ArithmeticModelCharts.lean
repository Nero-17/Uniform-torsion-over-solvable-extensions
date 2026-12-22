import Q473Plus.Cad.EtaleModelCharts
open Set TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def ArithmeticModelCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Countable R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : T2Space Γ) (π : G →* Γ) (f : G →* A)
        (ρ : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
        (base : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → R →+* k),
        Continuous π ∧ (∀ x, Continuous (ρ x)) ∧
        (∀ x, Function.Surjective (π.comp (ρ x))) ∧
        (∀ x, ∃ a : A, M x.val = (f.comp (ρ x)).range.map (MulAut.conj a).toMonoidHom) ∧
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, pt x ∈ (Z : Set C) ∩ V →
            ∃ h : pt x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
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
           (_ : Algebra k R) (_ : IsScalarTower k R S) (j : R₀ → R),
           Algebra.adjoin k (Set.range j) = ⊤ ∧
           (∀ a, algebraMap R S (j a) = ι (algebraMap R₀ T a)) ∧ (∀ z, q (1 ⊗ₜ[K] z) = ι z) ∧
           NormalInvariantData σ (J.comap π.ker.subtype) B S ∧
           (∀ x, ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
             (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k)
             (ψ : T →ₐ[K] A),
             (∀ z, ∃ g : G, g • y = z) ∧
             (∀ g : G, g ∈ J ↔ g • y = y) ∧
             (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = ρ x ω • y) ∧
             (∀ a, base x (algebraMap k R a) = a) ∧
             (∀ a, y (ψ (algebraMap R₀ T a)) = base x (j a))))

theorem ArithmeticModelCharts.toEtale {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k]
    (charts : ArithmeticModelCharts p I pt M t K) :
    EtaleModelCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,Γ,grp,top,sep,π,f,ρ,base,hd,hc,hs,tr,op,P,fp,kp,σ,h,B,frac,
    levels,cover⟩ := charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,π.ker,f,fun x => (ρ x).range,base,?_,?_,?_,?_,
    op,P,fp,kp,σ,h,B,frac,levels,?_⟩
  · exact isClosed_eq hd (continuous_const (y := (1 : Γ)))
  · intro x
    rw [MonoidHom.coe_range]
    exact (isCompact_range (hc x)).isClosed
  · intro x g
    obtain ⟨ω,hω⟩ := hs x (π g)
    refine ⟨ρ x ω,⟨ω,rfl⟩,?_⟩
    change π (ρ x ω) = π g at hω
    rw [MonoidHom.mem_ker,map_mul,map_inv,hω,inv_mul_cancel]
  · intro x
    obtain ⟨a,ha⟩ := tr x
    rw [MonoidHom.range_comp] at ha
    exact ⟨a,ha⟩
  · intro J hj surj
    obtain ⟨S,alg,fin,R₀,T,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,kr,krs,j,spanR,comm,compat,normal,fib⟩ :=
      cover J hj surj
    refine ⟨S,alg,fin,R₀,T,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,kr,krs,j,spanR,comm,compat,normal,?_⟩
    intro x
    obtain ⟨A,cr,ka,act,y,ψ,trans,stab,action,scal,fibre⟩ := fib x
    exact ⟨A,cr,ka,act,y,ρ x,ψ,le_rfl,trans,stab,action,scal,fibre⟩

end Q473Plus.Cad
