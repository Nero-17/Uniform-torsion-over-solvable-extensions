import Q473Plus.Cad.IncidenceCharts
import Q473Plus.Cad.PeriodTargets
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
def MarkedSpectrum {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (cfg : X → C) (pt : X → Y)
    (E : X → IntermediateField F Ω) (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.FiniteType k R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : T2Space Γ) (π : G →* Γ) (f : G →* A)
        (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
        (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k)
        (chart : ↥((Z : Set C) ∩ U) → PrimeSpectrum R),
        Continuous π ∧ (∀ x, Continuous (ρ x)) ∧
        (∀ x, Function.Surjective (π.comp (ρ x))) ∧
        (∀ x, ∃ a : A, M x.val = (f.comp (ρ x)).range.map (MulAut.conj a).toMonoidHom) ∧
        ((∀ V : Set C, IsOpen V → ((Z : Set C) ∩ V).Nonempty →
          Dense (pt '' {x | ¬ IsOpen ((τ x).range : Set H) ∧ cfg x ∈ (Z : Set C) ∩ V})) →
          ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
          MarkedIncidence (fun y : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) => pt y.val) (E x.val) (τ x.val) χ) ∧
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

variable {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {M : X → Subgroup A} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}

theorem MarkedSpectrum.spectrum (ch : MarkedSpectrum p I cfg pt E τ M t K) :
    SpectrumModelCharts p I cfg M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,tr,
    _,rest⟩ := ch Z hz
  exact ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,tr,rest⟩

set_option maxHeartbeats 2000000 in
theorem MarkedSpectrum.incidence [Countable k] [IsGalois K k]
    (ch : MarkedSpectrum p I cfg pt E τ M t K)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    IncidenceCharts p I cfg pt E τ t K := by
  intro Z hz dense
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,tr,
    mark,hu,hcont,dn,hker,P,fp,kp,σ,h,B,frac,levels,cover⟩ := ch Z hz
  have closed : IsClosed (π.ker : Set G) := isClosed_eq hd (continuous_const (y := (1 : Γ)))
  haveI : CompactSpace π.ker := isCompact_iff_compactSpace.mp closed.isCompact
  refine ⟨U,R,ring,dom,chart_countable (k := k),G,compact,π.ker,fun x => (ρ x).range,
    fun x => (base x).toRingHom,closed,?_,?_,mark dense,
    chart_nonvanishing cfg Z U hu _ chart hcont dn hker,?_⟩
  · intro x
    rw [MonoidHom.coe_range]
    exact (isCompact_range (hc x)).isClosed
  · intro x g
    obtain ⟨ω,hω⟩ := hs x (π g)
    refine ⟨ρ x ω,⟨ω,rfl⟩,?_⟩
    change π (ρ x ω) = π g at hω
    rw [MonoidHom.mem_ker,map_mul,map_inv,hω,inv_mul_cancel]
  obtain ⟨c,targets,_,good,bound⟩ := h.targets
  obtain ⟨stable,opens⟩ := levels.stable_open
  intro T _ cl fin surj grow
  obtain ⟨j,hj⟩ := (grow.eventually (eventually_gt_atTop c)).exists
  letI := fin j
  have ho := (T j).isOpen_of_isClosed_of_finiteIndex (cl j)
  obtain ⟨W,hw,fix⟩ := bound ((T j).comap π.ker.subtype)
    (ho.preimage continuous_subtype_val) hj
  obtain ⟨ne,gt⟩ := good W hw
  obtain ⟨S,alg,finite,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,krs,q₀,comm,compat,normal,fib⟩ :=
    cover (T j) ho (surj j)
  letI : Algebra K S := ks
  obtain ⟨n,a,gen⟩ := @descended_generators K k R₀ D S _ _ _ rr ar ft rt at' mt kt tow _ ks _ tow' ι
    (@tensor_span K k D S _ _ _ rt kt _ ks _ tow' ι q.toAlgHom q.surjective compat)
  let ξ := fun i => (ι (a i)).val
  have ev : S.val.comp (aeval (ι ∘ a)) = aeval ξ := by ext i; simp [ξ]
  have onto : Function.Surjective (aeval (R := k) (ι ∘ a)) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at gen
    intro s
    change s ∈ (aeval (R := k) (ι ∘ a)).range
    rw [gen]; trivial
  have desc : W ≤ IntermediateField.adjoin k (Set.range ξ) := by
    intro z hz
    refine fixed_descent σ ((T j).comap π.ker.subtype) B ξ (fun g _ => stable g)
      ?_ ?_ z (fun g hg => fix g hg z hz)
    · intro b hb
      exact (finite_orbit_open σ b (opens b hb)).subset (by
        rintro _ ⟨g,rfl⟩
        exact ⟨g.val,rfl⟩)
    · intro b hb fixed
      obtain ⟨u,hu'⟩ := onto ⟨b,normal.mem b hb fixed⟩
      rw [Algebra.adjoin_range_eq_range_aeval, ← ev]
      exact ⟨u,congrArg Subtype.val hu'⟩
  obtain ⟨m,w,hw,eq⟩ := fixed_target_coordinates ξ W gt desc
  have ker : RingHom.ker (aeval (R := k) (ι ∘ a)).toRingHom = RingHom.ker (aeval (R := k) ξ) := by
    ext u
    change aeval (ι ∘ a) u = 0 ↔ aeval ξ u = 0
    rw [← ev]
    exact ⟨fun h => by rw [AlgHom.comp_apply,h,map_zero],fun h => Subtype.ext h⟩
  have spanR : Algebra.adjoin k (Set.range fun z => q₀ (1 ⊗ₜ[K] z)) = ⊤ := by
    apply top_unique
    intro z hz'
    clear hz'
    let D' := Algebra.adjoin k (Set.range fun a : R₀ => q₀ (1 ⊗ₜ[K] a))
    change z ∈ D'
    obtain ⟨y,rfl⟩ := q₀.surjective z
    induction y using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | tmul a b =>
      have e : a ⊗ₜ[K] b = a • (1 ⊗ₜ[K] b) := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [e,map_smul]
      exact D'.smul_mem (Algebra.subset_adjoin (Set.mem_range_self b)) a
  have lifts := chart_lift t K d hk ξ w hw W eq ne gt (aeval (R := k) (ι ∘ a)).toRingHom
    onto ker (fun x => (base x).toRingHom) (fun x => (ρ x).range) (T j)
  suffices result : ∃ (a' : ℕ) (Y' : Set (Fin n → k)) (ev' : (Fin n → k) → S →+* k),
      n ≤ a' ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ a' ∧
      CutOutInWeight a' Y' ∧
      (∃ e, Dominates e Y') ∧
      (∀ y ∈ Y', ∀ u, ev' y ((aeval (R := k) (ι ∘ a)).toRingHom u) = eval y u) ∧
      ∀ x, (ρ x).range ≤ T j → ∃ y ∈ points (K : Set k) Y',
        ∀ r, ev' y (algebraMap R S r) = base x r by
    obtain ⟨a',Y',ev',hh⟩ := result
    exact ⟨j,n,a',Y',S,inferInstance,inferInstance,alg,finite,(aeval (R := k) (ι ∘ a)).toRingHom,ev',hh⟩
  apply lifts
  intro x
  obtain ⟨A,cr,ka,act,y,ψ,_,stab,action,fibre⟩ := fib x
  obtain ⟨v,hv⟩ := fibre_evaluation q ι compat ψ y
  have ev' := fibre_base _ spanR (base x).toRingHom (base x).commutes v ι ψ y hv
    (algebraMap R₀ D) comm fibre
  refine ⟨A,cr,ka,act,y,ρ x,v.toRingHom,ψ ∘ a,le_rfl,stab,?_,ev',?_,?_⟩
  · exact fun ω b => DFunLike.congr_fun (action ω) b
  · intro i
    change v (aeval (ι ∘ a) (MvPolynomial.X i : MvPolynomial (Fin n) k)) = _
    rw [aeval_X]
    exact hv (a i)
  · intro r
    change v (aeval (ι ∘ a) (MvPolynomial.C r)) = _
    rw [aeval_C,v.commutes]; rfl
end Q473Plus.Cad
