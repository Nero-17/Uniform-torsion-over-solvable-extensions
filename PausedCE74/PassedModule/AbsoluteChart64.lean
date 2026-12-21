import Cover53
import PushoutChart58

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
attribute [local instance] MvPolynomial.gradedAlgebra

theorem absolute_chart64 {I : Type} [Fintype I] (j : I)
    (onto : Function.Surjective (Proj.awayToSection (grading I) (MvPolynomial.X j))) :
    Algebra.adjoin ℤ (Set.range (fun k : I => coordRatio k j)) = ⊤ := by
  apply top_unique
  intro x htop
  clear htop
  obtain ⟨b, rfl⟩ := onto x
  have hb : b ∈ Algebra.adjoin (grading I 0) (Set.range (fun k : I => awayRatio k j)) := by
    rw [coordinate_adjoin]
    trivial
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact Algebra.subset_adjoin (Set.mem_range_self k)
  | algebraMap a =>
    obtain ⟨n, rfl⟩ := degree_zero_int53 a
    rw [map_intCast, map_intCast]
    exact Subalgebra.intCast_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem chart_from_away64 (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (push : IsPushout f g (CommRingCat.ofHom (ambientCoeff26 (S := S) j))
      ((π₂).app (coordOpen j)))
    (onto : Function.Surjective (Proj.awayToSection (grading (Fin m)) (MvPolynomial.X j))) :
    Function.Surjective (ambientEval26 (S := S) j) :=
  ambient_pushout58 j f g push (absolute_chart64 j onto)

end Cartier473
