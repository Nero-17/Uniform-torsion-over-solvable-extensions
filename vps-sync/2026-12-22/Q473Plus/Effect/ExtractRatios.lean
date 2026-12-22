import Q473Plus.Effect.RatioInputs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K S : Type} [Field K] [Field S] [Algebra K S] {d : ℕ}

theorem extract_ratios (s : Set S) (hd : Algebra.trdeg K S = d)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K s) S) :
    ∃ z : Fin d → S, IsTranscendenceBasis K z ∧ ∀ i, z i ∈ s := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K s) S :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp alg
  obtain ⟨B,sub,hB⟩ := exists_isTranscendenceBasis_subset (R := K) s
  have card : Cardinal.mk (Fin d) = Cardinal.mk B := by
    rw [hB.cardinalMk_eq_trdeg,hd]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp card
  exact ⟨_,hB.comp_equiv e,fun i => sub (e i).property⟩

variable {X : Scheme.{0}} [IsIntegral X]
def sectionRatios (M : X.Modules) (s : Γ(M,⊤)) : Set X.functionField :=
  {z | ∃ w : Γ(M,⊤), M.presheaf.germ ⊤ (genericPoint X) trivial w =
    z • M.presheaf.germ ⊤ (genericPoint X) trivial s}

theorem extract_sections (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules) (s : Γ(M,⊤)) :
    letI := baseField π
    Algebra.trdeg K X.functionField = d →
    Algebra.IsAlgebraic (IntermediateField.adjoin K (sectionRatios M s)) X.functionField →
    ∃ (z : Fin d → X.functionField) (w : Fin d → Γ(M,⊤)), IsTranscendenceBasis K z ∧
      ∀ q, M.presheaf.germ ⊤ (genericPoint X) trivial (w q) =
        z q • M.presheaf.germ ⊤ (genericPoint X) trivial s := by
  letI := baseField π
  intro hd alg
  obtain ⟨z,hz,mem⟩ := extract_ratios (sectionRatios M s) hd alg
  unfold sectionRatios at mem
  simp only [Set.mem_ofPred_eq] at mem
  choose w hw using mem
  exact ⟨z,w,hz,hw⟩
end
end Q473Plus.Effect.Payload
