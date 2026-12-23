import Mathlib

namespace Q473.PowerSpan907
open NumberField Module

theorem power_span {K : Type*} [Field K] [NumberField K]
    (p : PowerBasis ℚ K) (hp : IsIntegral ℤ p.gen) :
    let a : 𝓞 K := ⟨p.gen, hp⟩
    let N := Submodule.span ℤ (Set.range (fun i : Fin p.dim => a ^ (i : ℕ)))
    ∃ c : Basis (Fin p.dim) ℤ N, ∃ _b : Basis (Fin p.dim) ℤ (𝓞 K),
      (∀ i, (c i : 𝓞 K) = a ^ (i : ℕ)) ∧ Finite ((𝓞 K) ⧸ N) := by
  intro a N
  let v : Fin p.dim → 𝓞 K := fun i => a ^ (i : ℕ)
  let f : 𝓞 K →ₗ[ℤ] K := (algebraMap (𝓞 K) K).toAddMonoidHom.toIntLinearMap
  have e : f ∘ v = ⇑p.basis := by
    funext i
    change algebraMap (𝓞 K) K (a ^ (i : ℕ)) = p.basis i
    exact (map_pow (algebraMap (𝓞 K) K) a (i : ℕ)).trans (p.basis_eq_pow i).symm
  have hv : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp f
    rw [e]
    exact p.basis.linearIndependent.restrict_scalars' ℤ
  let c : Basis (Fin p.dim) ℤ N := Basis.span hv
  have hr : finrank ℤ (𝓞 K) = p.dim :=
    (RingOfIntegers.rank K).trans p.finrank
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) hr
  refine ⟨c, b, ?_, Submodule.finiteQuotientOfFreeOfRankEq N ?_⟩
  · intro i
    change ((Basis.span hv i).val : 𝓞 K) = v i
    rw [Basis.span_apply]
  · rw [finrank_eq_card_basis c, Fintype.card_fin, hr]

end Q473.PowerSpan907
