import AtlasJacobianChart
import AtlasJacobianShared
import AtlasJacobianWitness
import AtlasCertifiedParam

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload

theorem encodeSmoothAtlas (K : Type) [Field K] [Algebra K ℂ] {b : ℕ}
    (E : Fin b → List (Formula ℂ (Fin b)))
    (sm : ∀ j, Algebra.Smooth ℂ (MvPolynomial (Fin b) ℂ ⧸ equationIdeal (E j))) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ H : Fin b → List (Formula K (Fin b ⊕ Fin c)),
    ∃ (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
      (B : ∀ j, Fin (H j).length → Fin (H j).length → Fin (H j).length →
        Formula K (Fin b ⊕ Fin c))
      (C : ∀ j, Fin b → Fin (H j).length → Formula K (Fin b ⊕ Fin c)),
      (∀ j, (H j).map (specializeGraphParameter z) = E j) ∧
      holds id (liveJacobianParam H G B C) z := by
  choose G B C hq hx using fun j => jacWitness (E j) (sm j)
  obtain ⟨c,z,e,he,hg,hb,hc⟩ := encodeJacShared K E G B C
  choose B' C' h using fun j => encodeJacChart (E j) (G j) (B j) (C j) z e
    (he j) (hg j) (hb j) (hc j) (hq j) (hx j)
  refine ⟨c,z,fun j => (E j).map e,fun j => e ∘ G j,B',C',?_,?_⟩
  · intro j
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, Function.comp_apply]
      exact he j ⟨i, hi'⟩
  · rw [liveJacobianParam, overlapConj_base]
    intro j
    rw [holds]
    exact fun _ => h j

#print axioms encodeSmoothAtlas
end Q473Plus.Effect.Atlas.Query
