import Q473Plus.Effect.AuxiliaryExists
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K S : Type} [Field K] [Field S] [Algebra K S] {d : ℕ}

theorem box_independent (z : Fin d → S) (hz : AlgebraicIndependent K z) (r : ℕ) :
    LinearIndependent K (fun a : Fin d → Fin (r+1) => ∏ i, z i ^ (a i).val) := by
  let b := fun a : Fin d → Fin (r+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  have inj : Function.Injective b := by
    intro a c h
    exact funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have li : LinearIndependent K (fun a => monomial (b a) (1 : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g h a
    have e := congrArg (fun p : MvPolynomial (Fin d) K => p.coeff (b a)) h
    simpa [coeff_sum,coeff_smul,coeff_monomial,inj.eq_iff] using e
  have mapped := li.map' (aeval (R := K) z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hz))
  have law (a : Fin d → Fin (r+1)) :
      aeval z (monomial (b a) (1 : K)) = ∏ i, z i ^ (a i).val := by
    rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
    rfl
  exact (show (aeval (R := K) z).toLinearMap ∘ (fun a => monomial (b a) (1 : K)) =
    (fun a : Fin d → Fin (r+1) => ∏ i, z i ^ (a i).val) from funext law) ▸ mapped
end Q473Plus.Effect.Payload
