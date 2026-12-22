import Q473Plus.Effect.ChartSegreMinors
import Q473Plus.Effect.ChartSegrePull

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem std_segre_move {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n r : ℕ}
    (idx : Fin n ≃ TripleIndex r) (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (h : ∀ z ∈ zeroLocus Ω Q,
      let Z := fun i j k => z (0,idx.symm (i,j,k))
      ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k) :
    ∀ z ∈ zeroLocus Ω (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q),
      let Z := fun i j k => z (0,idx.symm (i,j,k))
      ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k := by
  intro z hz
  have old : Function.uncurry (inFrame (segreChange idx f) z) ∈ zeroLocus Ω Q := by
    apply mem_zeroLocus_iff.mpr
    intro P hp
    rw [← framePull_eval]
    exact (mem_zeroLocus_iff.mp hz) _ (Ideal.mem_map_of_mem _ hp)
  obtain ⟨u,v,w,he⟩ := chart_segre_minors _ idx (h _ old)
  have e : (segreChange idx f).symm (fun j => z (0,j)) = segrePoint u v w ∘ idx := by
    funext j
    exact congrFun he (0,j)
  have moved : (fun j => z (0,j)) = segrePoint (f u) (f v) (f w) ∘ idx := by
    have hm := congrArg (segreChange idx f) e
    rw [LinearEquiv.apply_symm_apply, segreChange_point] at hm
    exact hm
  have coord (i j k : Fin r) : z (0,idx.symm (i,j,k)) = f u i * f v j * f w k := by
    have hcoord := congrFun moved (idx.symm (i,j,k))
    rw [Function.comp_apply, idx.apply_symm_apply] at hcoord
    exact hcoord
  intro Z i j k a b l
  simp only [Z, coord]
  ring

end Q473Plus.Effect.Atlas.Query

