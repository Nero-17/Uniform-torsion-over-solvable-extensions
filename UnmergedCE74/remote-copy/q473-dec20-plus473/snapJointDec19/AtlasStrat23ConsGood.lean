import AtlasStrat23Inherit

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Strat22 MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K B T : Type} [Field K]

theorem closedConsFibre (E : List (MvPolynomial (B ⊕ T) K))
    (q g : MvPolynomial (B ⊕ T) K) (p : Good (chartFamily E g)) :
    (chartFamily (q :: E) g).FibreAt ℂ := by
  obtain ⟨a,eq,ha⟩ := p
  have h := ha.good
  rw [eq] at h
  refine chart_fibre_of_le ?_ h
  apply Ideal.span_mono
  apply Set.insert_subset_insert
  exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))

theorem closedConsGood (E : List (MvPolynomial (B ⊕ T) K))
    (q g : MvPolynomial (B ⊕ T) K) (p : Good (chartFamily E g))
    (build : (chartFamily (q :: E) g).FibreAt ℂ → Good (chartFamily (q :: E) g)) :
    Good (chartFamily (q :: E) g) :=
  build (closedConsFibre E q g p)

#print axioms closedConsFibre
#print axioms closedConsGood
end Q473Plus.Effect.FiniteProof.Strat23Support
