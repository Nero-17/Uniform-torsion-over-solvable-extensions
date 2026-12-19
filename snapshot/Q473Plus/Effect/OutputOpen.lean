import Q473Plus.Effect.AtlasLaws
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

theorem polynomial_eval (α : K) (x : Fin n → R) (p : Poly) :
    aeval x (polynomialValue α n p) = evaluateRing α (List.ofFn x) p := by
  simp only [polynomialValue,evaluateRing,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,map_mul,aeval_C,map_list_prod,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases hi : i < n
  · simp [hi]
  · simp [hi]

variable {X : Scheme.{0}} (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

theorem patch_basic (r : R) :
    patchOpen j r = (X.basicOpen (chartLift j r) : Set X) := by
  have h : j ⁻¹ᵁ X.basicOpen (chartLift j r) = PrimeSpectrum.basicOpen r := by
    rw [Scheme.preimage_basicOpen]
    have eq := chartLift_value j r
    unfold chartScalar at eq
    conv_rhs => rw [← eq,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  rw [patchOpen,← h]
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro hx
    obtain ⟨a,_,rfl⟩ := X.basicOpen_le (chartLift j r) hx
    exact ⟨a,hx,rfl⟩
end
end Q473Plus.Effect.Payload
