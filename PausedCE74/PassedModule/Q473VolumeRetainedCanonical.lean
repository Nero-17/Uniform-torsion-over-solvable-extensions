import Q473VolumeCanonicalKernelPeak
import Q473Plus.Effect.FixedCanonical

open CategoryTheory AlgebraicGeometry Module Filter Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload

theorem volume_retained_canonical {ι : Type} {r : ℕ} (m : ℕ → ℕ)
    (Y : ∀ k, Resolution ι (m k))
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (canonical : fixedCanonical π D)
    (tr : letI := baseField π
          Algebra.trdeg ℂ X.functionField = (r+1 : ℕ))
    (e : ∀ k, stalkSpace (linePower D (m k)) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (sectionOf : ∀ k, (Y k).regular → Γ(linePower D (m k), ⊤))
    {F : Type} [Field F] [Algebra ℂ F] (P : ℕ → Submodule ℂ F)
    {A₀ : ℕ → Type} [∀ k, AddCommGroup (A₀ k)] [∀ k, Module ℂ (A₀ k)]
    (generic : ∀ k, A₀ k →ₗ[ℂ] F) (faithful : ∀ k, Function.Injective (generic k))
    (pull : ∀ k, P k →ₗ[ℂ] (Y k).M) (regular : ∀ k t, pull k t ∈ (Y k).regular)
    (incl : F →+* X.functionField) (read : ∀ k, (Y k).M → X.functionField)
    (unit : ℕ → X.functionFieldˣ)
    (compat : ∀ k t, read k (pull k t) = (unit k : X.functionField) * incl t.val)
    {A B : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    (H : ∀ k, MemberRestriction (A k) (B k))
    (p : Polynomial ℝ) (hd : p.natDegree ≤ r)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (H k).Ample : ℝ) = p.eval (m k : ℝ))
    (hm : Tendsto m atTop atTop) (degree : ℕ) (hdg : 0 < degree)
    (c : ℝ) (hc : 0 < c)
    (peak : ∀ᶠ k in atTop, c < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (LinearMap.ker ((P k).mkQ.comp (generic k))) / degree) :
    letI := baseField π
    ∀ germ : ∀ k, (Y k).regular →ₗ[ℂ] X.functionField,
      (∀ k s, germ k s = e k (genericValue (linePower D (m k)) (sectionOf k s))) →
      (∀ k t, germ k ⟨pull k t, regular k t⟩ = read k (pull k t)) →
      ∀ embed : ∀ k, LinearMap.range (germ k) →ₗ[ℂ] B k,
      (∀ k (h : LinearMap.range (germ k)), h.val ≠ 0 → (H k).restrict (embed k h) = 0 →
        IntermediateField.adjoin ℂ
          (Set.range fun t : LinearMap.range (germ k) => t.val / h.val) = ⊤) →
      ∃ K, fixedCanonical π K ∧ ratioDimension π K = (r+1 : ℕ) := by
  letI := baseField π
  intro germ eval agree embed generate
  let L := fun k => LinearMap.ker ((P k).mkQ.comp (generic k))
  let g : ∀ k, L k →ₗ[ℂ] P k := fun k =>
    ((generic k).comp (L k).subtype).codRestrict (P k) (by
      intro a
      have ha := a.property
      change a.val ∈ LinearMap.ker ((P k).mkQ.comp (generic k)) at ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at ha
      exact ha)
  have hg : ∀ k, Function.Injective (g k) := by
    intro k a b hab
    exact Subtype.ext (faithful k (congrArg Subtype.val hab))
  exact volume_canonical_kernel_peak m Y π D canonical tr e sectionOf P g hg pull
    regular incl read unit compat H p hd hilbert hm degree hdg c hc peak
    germ eval agree embed generate

#print axioms volume_retained_canonical
end Q473Plus.Effect.Payload
