import AwayGenerate94
import PushoutChart58

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem away_adjoin99 {I : Type} [Fintype I] (j : I) :
    Algebra.adjoin ℤ (Set.range (fun k : I => coordRatio k j)) = ⊤ := by
  apply top_unique
  intro x htop
  clear htop
  obtain ⟨p, rfl⟩ := away_eval_onto94 j x
  induction p using MvPolynomial.induction_on with
  | C n =>
    simpa using (Algebra.adjoin ℤ (Set.range (fun k : I => coordRatio k j))).intCast_mem n
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p k hp =>
    rw [map_mul]
    apply mul_mem hp
    simpa using (show coordRatio k j ∈
      Algebra.adjoin ℤ (Set.range (fun t : I => coordRatio t j)) from
        Algebra.subset_adjoin (Set.mem_range_self k))

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem away_ambient99 (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (push : IsPushout f g (CommRingCat.ofHom (ambientCoeff26 (S := S) j))
      ((π₂).app (coordOpen j))) :
    Function.Surjective (ambientEval26 (S := S) j) :=
  ambient_pushout58 j f g push (away_adjoin99 j)

end Cartier473
