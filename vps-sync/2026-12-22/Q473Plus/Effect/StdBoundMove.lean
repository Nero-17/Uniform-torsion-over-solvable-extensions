import Q473Plus.Effect.StdGradientMove
import Q473Plus.Effect.StdJacobianRank
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {r m : ℕ}

theorem gradientBound_move (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : gradientBound P m) :
    gradientBound (Ideal.map (framePull 1 f).toRingHom P) m := by
  intro z hz ne
  let w := Function.uncurry (inFrame f z)
  have hw : w ∈ zeroLocus Ω P := by
    apply mem_zeroLocus_iff.mpr
    intro p hp
    unfold w
    rw [← framePull_eval]
    exact (mem_zeroLocus_iff.mp hz) _ (Ideal.mem_map_of_mem _ hp)
  have hn : w ≠ 0 := by
    intro e
    apply ne
    funext i
    have a : f.symm (fun j => z (i.1,j)) = 0 := funext fun j => congrFun e (i.1,j)
    have b : (fun j => z (i.1,j)) = 0 := f.symm.injective (a.trans (map_zero _).symm)
    exact congrFun b i.2
  let W := Submodule.span Ω (gradient w '' (P : Set _))
  have eq := (gradientChange f).finrank_map_eq W
  apply le_trans (h w hw hn)
  change finrank Ω W ≤ _
  rw [← eq]
  apply Submodule.finrank_mono
  unfold W
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨_,Ideal.mem_map_of_mem _ hp,gradient_framePull f z p⟩
end Q473Plus.Effect.Atlas.Query

