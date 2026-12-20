import Q473Plus.Cad.SpectrumModelCharts
import Q473Plus.Cad.RationalSpectrum
import Q473Plus.Cad.AffineFiber
open Set TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def RationalModelCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R₀ : Subalgebra K (↥((Z : Set C) ∩ U) → K)) (_ : Algebra.FiniteType K R₀)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : T2Space Γ) (π : G →* Γ) (f : G →* A)
        (ρ : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
,
        Continuous π ∧ (∀ x, Continuous (ρ x)) ∧
        (∀ x, Function.Surjective (π.comp (ρ x))) ∧
        (∀ x, ∃ a : A, M x.val = (f.comp (ρ x)).range.map (MulAut.conj a).toMonoidHom) ∧
        IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧
        (∀ r : R₀, IsOpen {x | r.val x ≠ 0}) ∧
    let R := k ⊗[K] R₀

    (∃ (P : Type) (_ : Field P) (_ : Algebra k P) (σ : π.ker →* (P ≃ₐ[k] P)),
       PeriodComparison π.ker σ ∧
       ∃ (B : Subalgebra k P) (_ : IsFractionRing B P),
       finiteLevelRing σ B ∧
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ π.ker) →
         ∃ (S : Subalgebra k P) (_ : Algebra R S) (_ : Module.Finite R S)
           (T : Type)
           (_ : CommRing T) (_ : Algebra R₀ T) (_ : Module.Finite R₀ T)
           (_ : Algebra K T) (_ : IsScalarTower K R₀ T)
           (ks : Algebra K S) (_ : @IsScalarTower (↥K) k (↥S)
             (inferInstance : Algebra K k).toSMul S.algebra.toSMul ks.toSMul) (ι : T →ₐ[K] S) (q : k ⊗[K] T ≃ₐ[k] S)
           (_ : IsScalarTower k R S),
           (∀ a, algebraMap R S (1 ⊗ₜ[K] a) = ι (algebraMap R₀ T a)) ∧ (∀ z, q (1 ⊗ₜ[K] z) = ι z) ∧
           NormalInvariantData σ (J.comap π.ker.subtype) B S ∧

           (∀ x : ↥(pt ⁻¹' ((Z : Set C) ∩ U)),
             ∃ e : ↥(residueFiber (k := k) (T := T) (coordinateValue R₀ ⟨pt x.val,x.property⟩)) ≃ G ⧸ J,
             ∀ (s : k ≃ₐ[K] k) z, (e.symm (ρ x s • e z)).val = s.toAlgHom.comp z.val))

set_option maxHeartbeats 1500000 in
theorem RationalModelCharts.toSpectrum {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : RationalModelCharts p I pt M t K) :
    SpectrumModelCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ft,G,compact,Γ,grp,top,sep,π,f,ρ,hd,hc,hs,tr,
    hu,hn,op,P,fp,kp,σ,h,B,frac,levels,cover⟩ := charts Z hz
  have hi : IsIrreducible ((Z : Set C) ∩ U) := by
    refine ⟨hn,?_⟩
    intro V W hv hw hV hW
    rw [Set.inter_assoc] at hV hW
    obtain ⟨z,hz,h₁,h₂⟩ := hz.2 (U ∩ V) (U ∩ W) (hu.inter hv) (hu.inter hw) hV hW
    exact ⟨z,⟨hz,h₁.1⟩,h₁.2,h₂.2⟩
  let : IrreducibleSpace ↥((Z : Set C) ∩ U) := isIrreducible_iff_irreducibleSpace.mp hi
  have dom := (rational_chart (k := k) R op).1
  obtain ⟨cont,dense⟩ := rational_spectrum (k := k) R op
  refine ⟨U,k ⊗[K] R,inferInstance,dom,inferInstance,inferInstance,G,compact,Γ,grp,top,sep,π,f,ρ,
    fun x => scalarEvaluation (coordinateValue R ⟨pt x.val,x.property⟩),_,hd,hc,hs,tr,
    hu,cont,dense,fun _ => rfl,P,fp,kp,σ,h,B,frac,levels,?_⟩
  intro J hj surj
  obtain ⟨S,alg,fin,T,rt,at',mt,kt,tow,ks,tow',ι,q,krs,comm,compat,normal,fib⟩ := cover J hj surj
  refine ⟨S,alg,fin,R,T,inferInstance,inferInstance,ft,rt,at',mt,kt,tow,ks,tow',ι,q,krs,
    AlgEquiv.refl,comm,compat,normal,?_⟩
  intro x
  obtain ⟨e,he⟩ := fib x
  obtain ⟨D,rd,kd,act,y,ψ,trans,stab,galois,base⟩ := affine_fiber
    (coordinateValue R ⟨pt x.val,x.property⟩) J (ρ x) e he
  refine ⟨D,rd,kd,act,y,ψ,trans,stab,galois,?_⟩
  intro a
  rw [base]
  change _ = (1 : k) * algebraMap K k (coordinateValue R ⟨pt x.val,x.property⟩ a)
  rw [one_mul]
end Q473Plus.Cad
