import TateNative131Join
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables

variable {B S P : Scheme} (b : B ⟶ S) (q : P ⟶ S)

noncomputable abbrev frameFiber132 : Over B := Over.mk (pullback.fst b q)

noncomputable def frameLift132 {T : Over B} (a : T ⟶ frameFiber132 b q) :
    T.left ⟶ P := a.left ≫ pullback.snd b q

theorem frameLiftEq132 {T : Over B} (a : T ⟶ frameFiber132 b q) :
    frameLift132 b q a ≫ q = T.hom ≫ b := by
  have ha : a.left ≫ pullback.fst b q = T.hom := Over.w a
  unfold frameLift132
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha]

theorem frameLiftNat132 {R T : Over B} (u : R ⟶ T) (a : T ⟶ frameFiber132 b q) :
    frameLift132 b q (u ≫ a) = u.left ≫ frameLift132 b q a := by
  exact Category.assoc u.left a.left (pullback.snd b q)

noncomputable def frameOfLift132 {T : Over B} (v : T.left ⟶ P)
    (hv : v ≫ q = T.hom ≫ b) : T ⟶ frameFiber132 b q :=
  Over.homMk (pullback.lift T.hom v hv.symm) (pullback.lift_fst _ _ _)

theorem frameLiftOfLift132 {T : Over B} (v : T.left ⟶ P)
    (hv : v ≫ q = T.hom ≫ b) :
    frameLift132 b q (frameOfLift132 b q (T := T) v hv) = v := by
  exact pullback.lift_snd T.hom v hv.symm

theorem frameOfLiftLift132 {T : Over B} (a : T ⟶ frameFiber132 b q) :
    frameOfLift132 b q (T := T) (frameLift132 b q a) (frameLiftEq132 b q a) = a := by
  apply Over.OverMorphism.ext
  change pullback.lift T.hom (frameLift132 b q a) (frameLiftEq132 b q a).symm = a.left
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact (Over.w a).symm
  · rw [pullback.lift_snd]
    rfl

noncomputable def frameEquiv132 (T : Over B) :
    (T ⟶ frameFiber132 b q) ≃ {v : T.left ⟶ P // v ≫ q = T.hom ≫ b} where
  toFun a := ⟨frameLift132 b q a, frameLiftEq132 b q a⟩
  invFun v := frameOfLift132 b q (T := T) v.val v.property
  left_inv := frameOfLiftLift132 b q
  right_inv v := Subtype.ext (frameLiftOfLift132 b q (T := T) v.val v.property)

end Q473Plus.Effect.RankTables
