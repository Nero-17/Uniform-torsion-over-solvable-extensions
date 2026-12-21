import MainRefineUnique95
import MainDoubleAffine95
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473Plus.Cad
variable {X Y B P Q S R T : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}
theorem further_refinement_unique95 (c : R ⟶ S)
    (a : S ⟶ P) (b : S ⟶ Q) (u : P ⟶ pullback p q) (v : Q ⟶ pullback p q)
    (hl : a ≫ u ≫ pullback.fst p q = b ≫ v ≫ pullback.fst p q)
    (hr : a ≫ u ≫ pullback.snd p q = b ≫ v ≫ pullback.snd p q)
    : (c ≫ a) ≫ u = (c ≫ b) ≫ v := by
  simpa only [Category.assoc] using congrArg (fun w => c ≫ w)
    (common_refinement_unique95 a b u v hl hr)

theorem refinement_global_unique95 (h k : T ⟶ pullback p q)
    (localData : ∀ i j, ∃ (S P Q : Scheme.{0})
      (c : (T.affineCover.X i).affineCover.X j ⟶ S)
      (a : S ⟶ P) (b : S ⟶ Q) (u : P ⟶ pullback p q) (v : Q ⟶ pullback p q),
      (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ h = (c ≫ a) ≫ u ∧
      (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ k = (c ≫ b) ≫ v ∧
      a ≫ u ≫ pullback.fst p q = b ≫ v ≫ pullback.fst p q ∧
      a ≫ u ≫ pullback.snd p q = b ≫ v ≫ pullback.snd p q) : h = k := by
  have he : ∀ i j, (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ h =
      (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ k := by
    intro i j
    obtain ⟨S,P,Q,c,a,b,u,v,hh,hk,hl,hr⟩ := localData i j
    exact hh.trans ((further_refinement_unique95 c a b u v hl hr).trans hk.symm)
  apply double_affine_unique95 h k
  · intro i j
    simpa only [Category.assoc] using congrArg (fun w => w ≫ pullback.fst p q) (he i j)
  · intro i j
    simpa only [Category.assoc] using congrArg (fun w => w ≫ pullback.snd p q) (he i j)
#print axioms refinement_global_unique95
end Q473Plus.Cad
