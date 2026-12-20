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

theorem volume_marked_kernel :
    LinearMap.ker ((markedCoefficientSpace Z U hZ w m x).mkQ.comp generic) =
      (markedCoefficientSpace Z U hZ w m x).comap generic := by
  ext a
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]

theorem volume_marked_kernel_pull
    (hg : Function.Injective generic)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (pull : ↥(markedCoefficientSpace Z U hZ w m x) →ₗ[ℂ] M)
    (hp : Function.Injective pull) :
    ∃ f : ↥(LinearMap.ker ((markedCoefficientSpace Z U hZ w m x).mkQ.comp generic))
        →ₗ[ℂ] M, Function.Injective f ∧
      ∀ t, ∃ u : ↥(markedCoefficientSpace Z U hZ w m x),
        u.val = generic t.val ∧ f t = pull u := by
  let K := LinearMap.ker ((markedCoefficientSpace Z U hZ w m x).mkQ.comp generic)
  have mem (t : K) : generic t.val ∈ markedCoefficientSpace Z U hZ w m x := by
    have ht := t.property
    change t.val ∈ LinearMap.ker ((markedCoefficientSpace Z U hZ w m x).mkQ.comp generic) at ht
    rw [volume_marked_kernel] at ht
    exact ht
  let g := (generic.comp K.subtype).codRestrict (markedCoefficientSpace Z U hZ w m x) mem
  refine ⟨pull.comp g, hp.comp ?_, fun t => ⟨g t, rfl, rfl⟩⟩
  intro a b hab
  exact Subtype.ext (hg (congrArg Subtype.val hab))

end
end Q473Plus.Cad
