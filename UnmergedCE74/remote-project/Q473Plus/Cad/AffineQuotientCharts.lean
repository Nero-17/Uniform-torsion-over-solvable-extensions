import Q473Plus.Cad.ResolvedCoverCharts
import Q473Plus.CoverCoordinates
import Q473Plus.Cad.FixedDescent
import Q473Plus.Cad.MatrixCoverCharts

open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
open Q473Plus.Exact.Words Matrix

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def AffineQuotientCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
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
       (∀ H : Subgroup D, IsClosed (H : Set D) → H.index = 0 →
         Volume.ResolutionTower p (fun j => (H.map ((reduceAt G j).comp D.subtype)).comap ((reduceAt G j).comp D.subtype)) (fun j vol =>
           ∃ W : IntermediateField k P, W.FG ∧ W ≠ ⊥ ∧
             Volume.PluricanonicalGrowth k W vol ∧
             (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
             (∀ g ∈ ((reduceAt G j).comp D.subtype).ker, ∀ x ∈ W, σ g x = x))) ∧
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

theorem finite_orbit_open {D P : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [Field P] [Algebra k P]
    (σ : D →* (P ≃ₐ[k] P)) (b : P) (op : IsOpen {g : D | σ g b = b}) :
    (Set.range fun g : D => σ g b).Finite := by
  letI : TopologicalSpace P := ⊥
  letI : DiscreteTopology P := ⟨rfl⟩
  have h : Continuous (fun g : D => σ g b) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    have n : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ {a : D | σ a b = b} :=
      (op.preimage (continuous_const.mul continuous_id)).mem_nhds
        (by change σ (g⁻¹ * g) b = b; simp)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [n] with x hx
    change σ (g⁻¹ * x) b = b at hx
    have he := congrArg (σ g) hx
    change σ g (σ (g⁻¹ * x) b) = σ g b at he
    change σ x b = σ g b
    change (σ g * σ (g⁻¹ * x)) b = σ g b at he
    rwa [← map_mul, mul_inv_cancel_left] at he
  exact (isCompact_range h).finite_of_discrete

theorem AffineQuotientCharts.toResolved {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : AffineQuotientCharts p I pt M t K) :
    ResolvedCoverCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,models,
    B,frac,stable,opens,cover⟩ := charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,models,?_⟩
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  intro J hj surj
  obtain ⟨n,S,alg,fin,a,gen,inv,fib⟩ := cover J hj surj
  let ξ := fun i => (a i).val
  have ev : S.val.comp (aeval a) = aeval ξ := by
    ext i
    simp [ξ]
  have sur : Function.Surjective (aeval (R := k) a) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at gen
    intro s
    change s ∈ (aeval (R := k) a).range
    rw [gen]; trivial
  refine ⟨n,S,inferInstance,inferInstance,alg,fin,ξ,(aeval (R := k) a).toRingHom,
    ⟨B,frac,fun g _ => stable g,?_,?_⟩,sur,?_,?_⟩
  · intro b hb
    exact (finite_orbit_open σ b (opens b hb)).subset (by
      rintro _ ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩)
  · intro b hb fixed
    obtain ⟨q,hq⟩ := sur ⟨b,inv b hb fixed⟩
    rw [Algebra.adjoin_range_eq_range_aeval, ← ev]
    exact ⟨q,congrArg Subtype.val hq⟩
  · ext q
    change aeval a q = 0 ↔ aeval ξ q = 0
    rw [← ev]
    exact ⟨fun h => by rw [AlgHom.comp_apply,h,map_zero],
      fun h => Subtype.ext h⟩
  intro x
  obtain ⟨B,br,ba,y,σ,v,esc,hs,hy,hw,hp,hc⟩ := fib x
  let act : MulAction G (B →ₐ[K] k) :=
    { smul := fun g z => esc.symm (g • esc z)
      one_smul := by
        intro z
        change esc.symm ((1 : G) • esc z) = z
        rw [one_smul,esc.symm_apply_apply]
      mul_smul := by
        intro g h z
        change esc.symm ((g*h) • esc z) = esc.symm (g • esc (esc.symm (h • esc z)))
        rw [esc.apply_symm_apply,mul_smul] }
  have ha (g : G) (z : B →ₐ[K] k) : esc (g • z) = g • esc z := esc.apply_symm_apply _
  have ht (g : G) : g ∈ J ↔ g • y = y := by
    rw [← esc.injective.eq_iff,ha,hy]
    change g ∈ J ↔ ((g * 1 : G) : G ⧸ J) = ((1 : G) : G ⧸ J)
    rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
  have he (ω : k ≃ₐ[K] k) (b : B) : ω (y b) = (σ ω • y) b := by
    have h : ω.toAlgHom.comp y = σ ω • y := esc.injective (by rw [hw,ha,hy])
    exact DFunLike.congr_fun h b
  have lifts (i : Fin n) : ∃ b : B, y b = v (a i) := hc i
  choose c eq using lifts
  refine ⟨B,br,ba,act,y,σ,v.toRingHom,c,hs,ht,he,hp,?_,?_⟩
  · intro i
    change v (aeval a (MvPolynomial.X i : MvPolynomial (Fin n) k)) = _
    rw [aeval_X,eq]
  · intro r
    change v (aeval a (MvPolynomial.C r)) = _
    rw [aeval_C,v.commutes]; rfl
end Q473Plus.Cad

