import Q473Plus.Cad.ArithmeticModelCharts
open Set TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] {R : Type} [CommRing R] [IsDomain R]
    {C X : Type} [TopologicalSpace C]

theorem chart_nonvanishing (pt : X → C) (Z U : Set C) (hu : IsOpen U)
    (base : ↥(pt ⁻¹' (Z ∩ U)) → R →+* k)
    (q : ↥(Z ∩ U) → PrimeSpectrum R) (hq : Continuous q) (hd : DenseRange q)
    (he : ∀ x, (q ⟨pt x.val,x.property⟩).asIdeal = RingHom.ker (base x))
    (r : R) (hr : r ≠ 0) :
    ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ h : pt x ∈ Z ∩ U, base ⟨x,h⟩ r ≠ 0 := by
  let W := PrimeSpectrum.basicOpen r
  have hn : (W : Set (PrimeSpectrum R)).Nonempty :=
    ⟨⟨⊥,inferInstance⟩,(PrimeSpectrum.mem_basicOpen r _).mpr hr⟩
  obtain ⟨z,hz⟩ := hd.exists_mem_open W.isOpen hn
  obtain ⟨V,hv,eq⟩ := isOpen_induced_iff.mp (W.isOpen.preimage hq)
  refine ⟨U ∩ V, hu.inter hv,⟨z.val,z.property.1,z.property.2,?_⟩,?_⟩
  · change z ∈ Subtype.val ⁻¹' V
    rw [eq]
    exact hz
  · rintro x ⟨hx,hu',hv'⟩
    let w : ↥(Z ∩ U) := ⟨pt x,hx,hu'⟩
    have hw : w ∈ Subtype.val ⁻¹' V := hv'
    rw [eq] at hw
    have hn' := (PrimeSpectrum.mem_basicOpen r (q w)).mp hw
    rw [show (q w).asIdeal = RingHom.ker (base ⟨x,hx,hu'⟩) from he ⟨x,hx,hu'⟩] at hn'
    exact ⟨⟨hx,hu'⟩,hn'⟩

omit [IsDomain R] in
theorem chart_countable [Countable k] [Algebra k R] [Algebra.FiniteType k R] :
    Countable R := by
  obtain ⟨n,f,h⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k R))
  exact h.countable
end Q473Plus.Cad
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def SpectrumModelCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.FiniteType k R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : T2Space Γ) (π : G →* Γ) (f : G →* A)
        (ρ : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
        (base : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k)
        (chart : ↥((Z : Set C) ∩ U) → PrimeSpectrum R),
        Continuous π ∧ (∀ x, Continuous (ρ x)) ∧
        (∀ x, Function.Surjective (π.comp (ρ x))) ∧
        (∀ x, ∃ a : A, M x.val = (f.comp (ρ x)).range.map (MulAut.conj a).toMonoidHom) ∧
        IsOpen U ∧ Continuous chart ∧ DenseRange chart ∧
        (∀ x, (chart ⟨pt x.val,x.property⟩).asIdeal = RingHom.ker (base x).toRingHom) ∧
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

theorem SpectrumModelCharts.toArithmetic {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [Countable k] (charts : SpectrumModelCharts p I pt M t K) :
    ArithmeticModelCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,tr,
    hu,hcont,dense,hker,P,fp,kp,σ,h,B,frac,levels,cover⟩ := charts Z hz
  refine ⟨U,R,ring,dom,chart_countable (k := k),G,compact,Γ,grp,top,sep,π,f,ρ,
    fun x => (base x).toRingHom,hd,hc,hs,tr,
    chart_nonvanishing pt Z U hu _ chart hcont dense hker,P,fp,kp,σ,h,B,frac,levels,?_⟩
  intro J hj surj
  obtain ⟨S,alg,fin,R₀,T,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,krs,q₀,comm,compat,normal,fib⟩ :=
    cover J hj surj
  refine ⟨S,alg,fin,R₀,T,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,kr,krs,
    fun a => q₀ (1 ⊗ₜ[K] a),?_,comm,compat,normal,?_⟩
  · apply top_unique
    intro z hz
    clear hz
    let D := Algebra.adjoin k (Set.range fun a : R₀ => q₀ (1 ⊗ₜ[K] a))
    change z ∈ D
    obtain ⟨y,rfl⟩ := q₀.surjective z
    induction y using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | tmul a b =>
      have e : a ⊗ₜ[K] b = a • (1 ⊗ₜ[K] b) := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [e,map_smul]
      exact D.smul_mem (Algebra.subset_adjoin (Set.mem_range_self b)) a
  · intro x
    obtain ⟨A,cr,ka,act,y,ψ,trans,stab,action,fibre⟩ := fib x
    exact ⟨A,cr,ka,act,y,ψ,trans,stab,action,(base x).commutes,fibre⟩
end Q473Plus.Cad
