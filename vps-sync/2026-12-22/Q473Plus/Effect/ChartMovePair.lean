import Q473Plus.Effect.ChartCoordinateMove
import Q473Plus.Effect.ChartGeneratedMove
import Q473Plus.Effect.ChartDecode
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {a b p r n d e q t : ℕ}

set_option maxHeartbeats 4000000 in
theorem chart_move_pair (c : R → k) (one : R)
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
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (da : finrank Ω ↥(P.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d) + q = a)
    (db : finrank Ω ↥(Q.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin n) Ω e) + t = b)
    (ga : (degreeSpan P d).radical = P) (gb : (degreeSpan Q e).radical = Q)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (g : (Fin n → Ω) ≃ₗ[Ω] (Fin n → Ω)) :
    let X := fun i j => slots (.inl (i,j))
    let Y := fun i j => slots (.inr (i,j))
    let P' := Ideal.map (framePull 1 f).toRingHom P
    let Q' := Ideal.map (framePull 1 g).toRingHom Q
    ∃ x : Fin p → Ω, chartNormal ca (degreeRelations A P') (fun i j => x (X i j)) ∧
      chartNormal cb (degreeRelations B Q') (fun i j => x (Y i j)) ∧
      coneIdeal c (chartFormula one ma X) x = P' ∧
      coneIdeal c (chartFormula one mb Y) x = Q' := by
  intro X Y P' Q'
  obtain ⟨u,hu⟩ := chart_coordinate_move A ca ia P da f
  obtain ⟨v,hv⟩ := chart_coordinate_move B cb ib Q db g
  let x := Sum.elim (Function.uncurry u) (Function.uncurry v) ∘ slots.symm
  have hx : (fun i j => x (X i j)) = u := by funext i j; simp [x,X]
  have hy : (fun i j => x (Y i j)) = v := by funext i j; simp [x,Y]
  have nu : chartNormal ca (degreeRelations A P') (fun i j => x (X i j)) := hx.symm ▸ hu
  have nv : chartNormal cb (degreeRelations B Q') (fun i j => x (Y i j)) := hy.symm ▸ hv
  exact ⟨x,nu,nv,chart_decode c one ma X x A ba P' ca nu (degreeSpan_radical_move P d f ga),
    chart_decode c one mb Y x B bb Q' cb nv (degreeSpan_radical_move Q e g gb)⟩
end Q473Plus.Effect.Atlas.Query

