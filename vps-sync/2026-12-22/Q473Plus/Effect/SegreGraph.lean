import Q473Plus.Effect.SegreHilbert
import Q473Plus.Effect.TripleTransform
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {k : Type} [Field k] [IsAlgClosed k] {r n : ℕ}

def segreGraph (idx : Fin n ≃ TripleIndex r) (P : (Fin 3 × Fin r → k) → Prop) :
    Set (Fin 1 × Fin n → k) :=
  {z | ∃ u v w, P (triple u v w) ∧ z = fun j => segrePoint u v w (idx j.2)}

theorem segreGraph_transport (idx : Fin n ≃ TripleIndex r)
    (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) (P Q : (Fin 3 × Fin r → k) → Prop)
    (eq : ∀ u v w, Q (triple (f u) (f v) (f w)) ↔ P (triple u v w)) :
    vanishingIdeal k (segreGraph idx Q) =
    Ideal.map (framePull 1 (segreChange idx f)).toRingHom (vanishingIdeal k (segreGraph idx P)) := by
  let g := segreChange idx f
  have pull (u v w : Fin r → k) :
      Function.uncurry (inFrame (t := 1) g
        (fun j => segrePoint (f u) (f v) (f w) (idx j.2))) =
        fun j => segrePoint u v w (idx j.2) := by
    funext j
    change g.symm (segrePoint (f u) (f v) (f w) ∘ idx) j.2 = _
    rw [← segreChange_point idx f u v w]
    exact congrFun (g.symm_apply_apply _) j.2
  have onto : Function.Surjective (framePull 1 g).toRingHom :=
    fun p => ⟨framePull 1 g.symm p,framePull_inverse g.symm p⟩
  ext p
  obtain ⟨a,rfl⟩ := onto p
  have h : (framePull 1 g).toRingHom a ∈
      Ideal.map (framePull 1 g).toRingHom (vanishingIdeal k (segreGraph idx P)) ↔
      a ∈ vanishingIdeal k (segreGraph idx P) := by
    rw [Ideal.mem_map_iff_of_surjective _ onto]
    constructor
    · rintro ⟨b,hb,he⟩
      have eq' : b = a := Function.LeftInverse.injective
        (show Function.LeftInverse (framePull 1 g.symm) (framePull 1 g) from
          framePull_inverse g) he
      exact eq' ▸ hb
    · exact fun ha => ⟨a,ha,rfl⟩
  refine Iff.trans ?_ h.symm
  rw [mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
  constructor
  · rintro H _ ⟨u,v,w,hu,rfl⟩
    have hz := H _ ⟨f u,f v,f w,(eq u v w).mpr hu,rfl⟩
    change aeval _ (framePull 1 g a) = 0 at hz
    rwa [framePull_eval,pull] at hz
  · rintro H _ ⟨u,v,w,hu,rfl⟩
    obtain ⟨u,rfl⟩ := f.surjective u
    obtain ⟨v,rfl⟩ := f.surjective v
    obtain ⟨w,rfl⟩ := f.surjective w
    change aeval _ (framePull 1 g a) = 0
    rw [framePull_eval,pull]
    exact H _ ⟨u,v,w,(eq u v w).mp hu,rfl⟩
end Q473Plus.Effect.Atlas.Query
