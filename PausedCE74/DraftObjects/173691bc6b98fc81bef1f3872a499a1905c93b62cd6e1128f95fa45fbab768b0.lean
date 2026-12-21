import Q473Plus.Volume.MarkedAtlasCost
open AlgebraicGeometry Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
noncomputable section

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
  [Algebra ℂ Z.functionField] {I J : Type} [Finite I] [Fintype J]
  (U : I → Z.Opens) [∀ j, Nonempty (U j)] [∀ j, Algebra ℂ Γ(Z, U j)]
  (hZ : ∀ j (z : ℂ), Z.germToFunctionField (U j)
    (algebraMap ℂ Γ(Z, U j) z) = algebraMap ℂ Z.functionField z)
  (w : I → Z.functionFieldˣ) (m : ℕ) (x : J → ∀ j, Γ(Z, U j))
  {A : Type} [AddCommGroup A] [Module ℂ A]
  (generic : A →ₗ[ℂ] Z.functionField)

theorem volume_restriction_same_kernel
    (chart : ∀ j, A →ₗ[ℂ] Γ(Z, U j))
    (matching : ∀ t j, genericSection Z U w j (hZ j) (chart j t) = generic t) :
    LinearMap.ker ((markedCoefficientSpace Z U hZ w m x).mkQ.comp generic) =
    LinearMap.ker (LinearMap.pi fun i : J =>
      LinearMap.pi fun j : I =>
        ((Ideal.span ({x i j ^ m} : Set Γ(Z, U j))).restrictScalars ℂ).mkQ.comp
          (chart j)) := by
  ext t
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, marked_membership_iff Z U hZ w m x chart generic matching,
    LinearMap.mem_ker]
  constructor
  · intro ht
    funext i j
    have hi := (Submodule.mem_iInf _).mp ht i
    have hj := (Submodule.mem_iInf (fun k => vanishing (chart k) (x i k) m)).mp hi j
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr hj)
  · intro ht
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply (Submodule.mem_iInf (fun k => vanishing (chart k) (x i k) m)).mpr
    intro j
    have he := congrFun (congrFun ht i) j
    have hm : chart j t ∈ ((Ideal.span ({x i j ^ m} : Set Γ(Z, U j))).restrictScalars ℂ) :=
      (Submodule.Quotient.mk_eq_zero _).mp he
    exact Ideal.mem_span_singleton.mp hm

end
end Q473Plus.Cad
