import PushoutChart58
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem spec_reflect67 {Z A B R : CommRingCat.{0}}
    {f : Z ⟶ A} {g : Z ⟶ B} {u : A ⟶ R} {v : B ⟶ R}
    (h : IsPullback (Spec.map u) (Spec.map v) (Spec.map f) (Spec.map g)) :
    IsPushout f g u v := by
  apply IsPullback.op_iff.mp
  apply IsPullback.of_map_of_faithful Scheme.Spec
  exact h.flip

theorem spec_transport67 {Z A B R : CommRingCat.{0}}
    {f : Z ⟶ A} {g : Z ⟶ B} {u : A ⟶ R} {v : B ⟶ R}
    {W X Y P : Scheme.{0}} {a : W ⟶ X} {b : W ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P}
    (h : IsPullback a b i j)
    (eW : W ≅ Spec R) (eX : X ≅ Spec A) (eY : Y ≅ Spec B) (eP : P ≅ Spec Z)
    (ha : a ≫ eX.hom = eW.hom ≫ Spec.map u)
    (hb : b ≫ eY.hom = eW.hom ≫ Spec.map v)
    (hi : i ≫ eP.hom = eX.hom ≫ Spec.map f)
    (hj : j ≫ eP.hom = eY.hom ≫ Spec.map g) :
    IsPushout f g u v :=
  spec_reflect67 (h.of_iso eW eX eY eP ha hb hi hj)

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem ambient_spec67 (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (h : IsPullback (Spec.map (CommRingCat.ofHom (ambientCoeff26 (S := S) j)))
      (Spec.map ((π₂).app (coordOpen j))) (Spec.map f) (Spec.map g))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤) :
    Function.Surjective (ambientEval26 (S := S) j) :=
  ambient_pushout58 j f g (spec_reflect67 h) generate

end Cartier473
