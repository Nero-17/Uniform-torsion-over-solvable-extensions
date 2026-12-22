import Q473Plus.Effect.ChartMovePair
import Q473Plus.Effect.ChartSegrePull
import Q473Plus.Effect.ChartSeparate
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {a b p r n d e q t : ℕ}

set_option maxHeartbeats 4000000 in
theorem chart_complete_pair (c : R → k) (one : R)
    (slots : (Fin a × Fin a) ⊕ (Fin b × Fin b) ≃ Fin p)
    (ma : Fin a → Formula R (Fin r)) (mb : Fin b → Formula R (Fin n))
    (A : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (B : (Fin b → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin n) Ω e))
    (ba : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((ma i).poly (algebraMap k Ω ∘ c)) = (A (Pi.single i 1)).val)
    (bb : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mb i).poly (algebraMap k Ω ∘ c)) = (B (Pi.single i 1)).val)
    (ca : (Fin q → Fin a) → ℕ) (ia : Function.Injective ca)
    (cb : (Fin t → Fin b) → ℕ) (ib : Function.Injective cb)
    (idx : Fin n ≃ TripleIndex r) (chart : Query R (Fin p))
    (good : Ideal (MvPolynomial (Fin 1 × Fin r) Ω) →
      Ideal (MvPolynomial (Fin 1 × Fin n) Ω) → Prop)
    (stable : ∀ P Q, good P Q → ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω),
      good (Ideal.map (framePull 1 f).toRingHom P)
        (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q))
    (size : ∀ P Q, good P Q →
      finrank Ω ↥(P.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d) + q = a ∧
      finrank Ω ↥(Q.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin n) Ω e) + t = b ∧
      (degreeSpan P d).radical = P ∧ (degreeSpan Q e).radical = Q) :
    let X := fun i j => slots (.inl (i,j))
    let Y := fun i j => slots (.inr (i,j))
    let aX := chartFormula one ma X
    let aY := chartFormula one mb Y
    let G := fun i => segreFormula idx (aY i)
    let P := coneIdeal (Ω := Ω) c aX
    let Q := coneIdeal (Ω := Ω) c aY
    ∀ (spec : ∀ x : Fin p → Ω, holds c chart x ↔ good (P x) (Q x) ∧
        chartNormal ca (degreeRelations A (P x)) (fun i j => x (X i j)) ∧
        chartNormal cb (degreeRelations B (Q x)) (fun i j => x (Y i j)))
      (recover : ∀ x : Fin p → Ω, good (P x) (Q x) → Q x = graphIdeal c one G idx x),
      (∀ u v, holds c chart u → holds c chart v → P u = P v →
        coneIdeal c G u = coneIdeal c G v → u = v) ∧
      (∀ u, holds c chart u → ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω),
        ∃ v, holds c chart v ∧ P v = Ideal.map (framePull 1 f).toRingHom (P u) ∧
          coneIdeal c G v = Ideal.map (framePull 3 f).toRingHom (coneIdeal c G u)) := by
  intro X Y aX aY G P Q spec recover
  constructor
  · apply chart_separate c one aX G idx slots (degreeRelations A) (degreeRelations B)
      ca ia cb ib chart
    intro u hu
    obtain ⟨ok,ha,hb⟩ := (spec u).mp hu
    rw [← recover u ok]
    exact ⟨ha,hb⟩
  · intro u hu f
    have ok := ((spec u).mp hu).1
    obtain ⟨da,db,ga,gb⟩ := size _ _ ok
    obtain ⟨x,hx,hy,ex,ey⟩ := chart_move_pair c one slots ma mb A B ba bb ca ia cb ib
      (P u) (Q u) da db ga gb f (segreChange idx f)
    change P x = _ at ex
    change Q x = _ at ey
    refine ⟨x,(spec x).mpr ?_,ex,chartSegrePull c one aY aY idx u x f ey⟩
    rw [ex,ey]
    exact ⟨stable _ _ ok f,hx,hy⟩
end Q473Plus.Effect.Atlas.Query

