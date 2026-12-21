import Q473VolumeRetainedCanonical
import Q473VolumeChartProduct
import Q473Plus.Effect.FixedCanonical

open CategoryTheory AlgebraicGeometry Module Filter Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload

theorem volume_canonical_local_chart {ι : Type} {r : ℕ} (m : ℕ → ℕ)
    (Y : ∀ k, Resolution ι (m k))
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (canonical : fixedCanonical π D)
    {R I T : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Algebra R X.functionField] [IsFractionRing R X.functionField]
    (coord : I → R) (span : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (U : T → Subring X.functionField) (δ : T → X.functionField)
    (reg : ∀ i t, algebraMap R X.functionField (coord i) * δ t ∈ U t)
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
      ∀ localSections : ℕ → T → Submodule ℂ X.functionField,
      IsScalarTower ℂ R X.functionField →
      (∀ k z, (∀ t, z ∈ localSections k t) →
        ∃ s : (Y k).regular, e k (genericValue (linePower D (m k)) (sectionOf k s)) = z) →
      (∀ k t a, a ∈ U t → ∀ q ∈ localSections k t, a * q ∈ localSections k t) →
      (∀ k (h : LinearMap.range (germ k)) (a : A k), (H k).multiply a = embed k h →
        ∀ t, ∃ q ∈ localSections k t, h.val = δ t * q) →
      ∃ K, fixedCanonical π K ∧ ratioDimension π K = (r+1 : ℕ) := by
  letI := baseField π
  intro germ eval agree embed localSections tower glue stable factor
  letI : IsScalarTower ℂ R X.functionField := tower
  refine volume_retained_canonical m Y π D canonical tr e sectionOf P generic faithful
    pull regular incl read unit compat H p hd hilbert hm degree hdg c hc peak
    germ eval agree embed ?_
  intro k h hn hz
  obtain ⟨a, ha⟩ := (H k).exactness (show embed k h ∈ LinearMap.ker (H k).restrict
    from LinearMap.mem_ker.mpr hz)
  refine Q473Plus.Cad.volume_chart_product_generate coord span (LinearMap.range (germ k))
    U δ (localSections k) ?_ (stable k) reg h hn (factor k h a ha)
  intro z hz'
  obtain ⟨s, hs⟩ := glue k z hz'
  exact ⟨s, (eval k s).trans hs⟩

#print axioms volume_canonical_local_chart
end Q473Plus.Effect.Payload
