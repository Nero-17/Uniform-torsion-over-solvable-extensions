import s04_923_initial_enum
import s04_923_initial_dim
import s04_923_standard_indep

namespace Q473.GenericBox923
open MvPolynomial

theorem generic_box {σ F : Type*} [Finite σ] [DecidableEq σ] [Field F]
    (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ J)] :
    ∃ G : Finset (MvPolynomial σ F),
      (∀ p ∈ G, p ∈ J ∧ p ≠ 0) ∧
      (J = ⊥ → G = ∅) ∧
      StandardBox923.pure (G.image m.degree) ∧
      (↑(StandardBox923.enumerate (G.image m.degree)) : Set (σ →₀ ℕ)) =
        Standard923.standard m J ∧
      (StandardBox923.enumerate (G.image m.degree)).card =
        Module.finrank F (MvPolynomial σ F ⧸ J) := by
  obtain ⟨G,hG,hzero,_,_,hp,hen⟩ := CE74.InitialEnum923.initial_enum m J
  have hfin := (Standard923.finite_bound m J).1
  rw [InitialDim923.standard_eq m J] at hfin
  have hset : (↑(StandardBox923.enumerate (G.image m.degree)) : Set (σ →₀ ℕ)) =
      Standard923.standard m J := by
    rw [InitialDim923.standard_eq m J]
    exact Set.ext (hen hfin)
  refine ⟨G,hG,hzero,hp.mp hfin,hset,?_⟩
  rw [InitialDim923.finrank_eq m J, ← hset, Set.ncard_coe_finset]

end Q473.GenericBox923
#print axioms Q473.GenericBox923.generic_box
