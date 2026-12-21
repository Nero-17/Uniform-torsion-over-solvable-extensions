import CadFramedOpenJoin27
import Q473Plus.Cad.FramedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

set_option maxHeartbeats 6500000 in
theorem FramedSpectrum.selected_growth_tower35 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] (ch : FramedSpectrum p I cfg pt E τ e t K)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : Algebra k R) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (Δ : Subgroup G) (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
      (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
        ∀ T : ℕ → Subgroup G, Antitone T → (∀ j, IsClosed (T j : Set G)) →
        (∀ j, (T j).FiniteIndex) → (∀ j, (ρ x).range ≤ T j) →
        Tendsto (fun j => ((T j).comap Δ.subtype).index) atTop atTop →
        ∀ l : ℕ, ∃ j : ℕ, l ≤ j ∧
        ∃ (R₀ D : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : Algebra.FiniteType K R₀)
          (_ : CommRing D) (_ : Algebra R₀ D) (_ : Module.Finite R₀ D)
          (_ : Algebra K D) (_ : IsScalarTower K R₀ D)
          (q₀ : k ⊗[K] R₀ ≃ₐ[k] R) (A : Type) (_ : CommRing A) (_ : Algebra K A)
          (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k) (ψ : D →ₐ[K] A)
          (u : A →ₐ[K] K) (z : D →ₐ[K] K)
          (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
          (n b : ℕ) (a : Fin n → D) (Q : MvPolynomial (Fin n) k →+* S) (v : S →+* k)
          (lookup : (Fin n → k) → S →+* k),
          (∀ w ∈ zeroLocus k (RingHom.ker Q), ∀ P, lookup w (Q P) = eval w P) ∧
          (∀ x', (ρ x').range ≤ T j →
            ∃ w ∈ points (K : Set k) (zeroLocus k (RingHom.ker Q)),
              ∀ r, lookup w (algebraMap R S r) = base x' r) ∧
          Function.Surjective Q ∧ n ≤ b ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ b ∧
          CutOutInWeight b (zeroLocus k (RingHom.ker Q)) ∧
          (∃ e, Dominates e (zeroLocus k (RingHom.ker Q))) ∧
          (fun i => (z (a i) : k)) ∈ points (K : Set k) (zeroLocus k (RingHom.ker Q)) ∧
          (∀ P, v (Q P) = eval (fun i => (z (a i) : k)) P) ∧
          (∀ r, v (algebraMap R S r) = base x r) ∧
          (∀ g : G, g ∈ T j ↔ g • y = y) ∧
          (∀ g, g ∈ χ.range → g • y = y) ∧
          (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y) ∧
          (∀ b, (u b : k) = y b) ∧ z = u.comp ψ ∧
          (∀ b, (z b : k) = y (ψ b)) ∧
          (∀ a, (z (algebraMap R₀ D a) : k) = base x (q₀ (1 ⊗ₜ[K] a))) := by
  classical
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,
    data,hu,hcont,dn,hker,P,fp,kp,σ,h,B,frac,levels,cover⟩ := ch Z hz
  have ne : ((Z : Set C) ∩ U).Nonempty := by
    obtain ⟨_,z⟩ := (show Dense (Set.range chart) from dn).nonempty
    obtain ⟨x,rfl⟩ := z
    exact ⟨x.val,x.property⟩
  have closed : IsClosed (π.ker : Set G) := isClosed_eq hd (continuous_const (y := (1 : Γ)))
  haveI : CompactSpace π.ker := isCompact_iff_compactSpace.mp closed.isCompact
  refine ⟨U,R,ring,kr,G,π.ker,ρ,base,hu,ne,hc,?_⟩
  intro x
  obtain ⟨χ,eq,_⟩ := data x
  refine ⟨χ,eq,?_⟩
  intro T _ cl fin inc grow l
  obtain ⟨c,targets,_,good,bound⟩ := h.targets
  obtain ⟨stable,opens⟩ := levels.stable_open
  obtain ⟨j,hj,hl⟩ := ((grow.eventually (eventually_gt_atTop c)).and (eventually_ge_atTop l)).exists
  letI := fin j
  have ho : IsOpen (T j : Set G) := (T j).isOpen_of_isClosed_of_finiteIndex (cl j)
  have incl : χ.range ≤ T j := eq.le.trans (inc j)
  have proj : ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ π.ker := by
    intro g
    obtain ⟨ω,hω⟩ := hs x (π g)
    change π (ρ x ω) = π g at hω
    refine ⟨ρ x ω,inc j ⟨ω,rfl⟩,?_⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,hω,inv_mul_cancel]
  obtain ⟨S,alg,finite,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,krs,q₀,comm,compat,normal,fib⟩ :=
    cover (T j) ho proj
  obtain ⟨W,hw,fix⟩ := bound ((T j).comap π.ker.subtype)
    (ho.preimage continuous_subtype_val) hj
  obtain ⟨ne,gt⟩ := good W hw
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
  obtain ⟨m,w,hw,genW⟩ := fixed_target_coordinates ξ W gt desc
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
  obtain ⟨A,cr,ka,act,y,ψ,trans,stab,action,fibre⟩ := fib x
  obtain ⟨v,hv⟩ := fibre_evaluation q ι compat ψ y
  have pull := fibre_base _ spanR (base x).toRingHom (base x).commutes v ι ψ y hv
    (algebraMap R₀ D) comm fibre
  have fixed : ∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y := by
    intro ω
    rw [action ω]
    exact (stab _).mp (incl (eq.ge ⟨ω,rfl⟩))
  obtain ⟨u,hu'⟩ := descend_fiber y (fun ω b => DFunLike.congr_fun (fixed ω) b)
  let Q := (aeval (R := k) (ι ∘ a)).toRingHom
  have evals : v.toRingHom.comp Q = eval (fun i => (u (ψ (a i)) : k)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, eval_C]
      change v (aeval (ι ∘ a) (MvPolynomial.C r)) = _
      rw [aeval_C,v.commutes]; rfl
    · intro i
      rw [RingHom.comp_apply, eval_X]
      change v (aeval (ι ∘ a) (MvPolynomial.X i : MvPolynomial (Fin n) k)) = _
      rw [aeval_X]
      exact (hv (a i)).trans (hu' (ψ (a i))).symm
  obtain ⟨b,hn,hb,cut⟩ := affine_weight (RingHom.ker Q) d
  have surjQ : Function.Surjective Q := onto
  let lookup := fun w' : Fin n → k =>
    if hw' : w' ∈ zeroLocus k (RingHom.ker Q) then
      Q.liftOfSurjective surjQ ⟨eval w', fun P hP => hw' P hP⟩
    else v.toRingHom
  have he : ∀ w' ∈ zeroLocus k (RingHom.ker Q), ∀ P, lookup w' (Q P) = eval w' P := by
    intro w' hw' P
    unfold lookup
    rw [dif_pos hw']
    exact RingHom.liftOfSurjective_comp_apply Q surjQ ⟨eval w', fun T hT => hw' T hT⟩ P
  refine ⟨j,hl,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,q₀,A,cr,ka,act,y,ψ,u,u.comp ψ,
    S,inferInstance,inferInstance,alg,finite,n,b,a,Q,v.toRingHom,lookup,he,?_,onto,hn,
    hk.trans (Nat.cast_le.mpr hb),cut,?_,?_,fun P => DFunLike.congr_fun evals P,pull,
    stab,fun g hg => (stab g).mp (incl hg),fixed,hu',rfl,fun b => hu' (ψ b),?_⟩
  · intro x' inc
    obtain ⟨A',cr',ka',act',y',ψ',_,stab',action',fibre'⟩ := fib x'
    obtain ⟨v',hv'⟩ := fibre_evaluation q ι compat ψ' y'
    have pull' := fibre_base _ spanR (base x').toRingHom (base x').commutes v' ι ψ' y' hv'
      (algebraMap R₀ D) comm fibre'
    refine fiber_coordinates _ K (ρ x') y' (T j) stab'
      (fun ω b' => DFunLike.congr_fun (action' ω) b') inc Q surjQ v'.toRingHom
      (base x').toRingHom pull' (ψ' ∘ a) ?_ ?_ _ (fun _ h' => h') lookup he
    · intro i
      change v' (aeval (ι ∘ a) (MvPolynomial.X i : MvPolynomial (Fin n) k)) = _
      rw [aeval_X]
      exact hv' (a i)
    · intro r
      change v' (aeval (ι ∘ a) (MvPolynomial.C r)) = _
      rw [aeval_C,v'.commutes]; rfl
  · change ∃ e, Dominates e (zeroLocus k (RingHom.ker (aeval (R := k) (ι ∘ a)).toRingHom))
    rw [ker]
    exact affine_dominance ξ w hw W genW ne gt
  · refine ⟨?_, fun i => (u (ψ (a i))).property⟩
    intro P hP
    change Q P = 0 at hP
    change eval (fun i => (u (ψ (a i)) : k)) P = 0
    rw [← evals,RingHom.comp_apply,hP,map_zero]
  · intro r
    exact (hu' (ψ (algebraMap R₀ D r))).trans (fibre r)

end Q473Plus.Cad
