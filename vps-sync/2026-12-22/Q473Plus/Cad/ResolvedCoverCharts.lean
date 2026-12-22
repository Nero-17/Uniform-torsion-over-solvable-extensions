import Q473Plus.Volume.ResolutionTower
import Q473Plus.Cad.FixedDescent
import Q473Plus.Cad.MatrixCoverCharts

open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
open Q473Plus.Exact.Words Matrix

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def ResolvedCoverCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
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
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ D) →
         ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : IsDomain S)
           (_ : Algebra R S) (_ : Module.Finite R S)
           (ξ : Fin n → P) (q : MvPolynomial (Fin n) k →+* S),
           (∃ (B : Subalgebra k P) (_ : IsFractionRing B P),
             (∀ g ∈ J.comap D.subtype, ∀ b ∈ B, σ g b ∈ B) ∧
             (∀ b ∈ B, (Set.range fun g : J.comap D.subtype => σ g.val b).Finite) ∧
             (∀ b ∈ B, (∀ g ∈ J.comap D.subtype, σ g b = b) →
               b ∈ Algebra.adjoin k (Set.range ξ))) ∧
           Function.Surjective q ∧ RingHom.ker q = RingHom.ker (aeval (R := k) ξ) ∧
    (∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →+* k) (c : Fin n → B),
      σ.range ≤ L x ∧ (∀ g : G, g ∈ J ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ a, v (q (MvPolynomial.C a)) = a)))

theorem ResolvedCoverCharts.toMatrix {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : ResolvedCoverCharts p I pt M t K) :
    MatrixCoverCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,models,cover⟩ :=
    charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,
    fun H closed hi => (models H closed hi).toGeometric, ?_⟩
  intro J hj surj
  obtain ⟨n,S,cr,ds,alg,fin,ξ,q,⟨B,frac,stable,orbits,inv⟩,onto,ker,fib⟩ :=
    cover J hj surj
  letI : IsFractionRing B P := frac
  exact ⟨n,S,cr,ds,alg,fin,ξ,q,fixed_descent σ (J.comap D.subtype) B ξ stable orbits inv,
    onto,ker,fib⟩

end Q473Plus.Cad

