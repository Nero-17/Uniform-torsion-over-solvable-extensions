import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
namespace Q473.CE74.TensorLine
noncomputable section
universe u

variable {B : Scheme.{u}} (M N : B.Modules)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def raw : B.PresheafOfModules :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := B.presheaf) M.val N.val

def line : B.Modules :=
  (PresheafOfModules.sheafification (R := B.ringCatSheaf)
    (𝟙 B.ringCatSheaf.obj)).obj (raw M N)

def compare : (raw M N).presheaf ⟶ (line M N).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology B) (raw M N).presheaf

def pure (U : B.Opens) (x : Γ(M,U)) (y : Γ(N,U)) : Γ(line M N,U) :=
  (compare M N).app (op U) (x ⊗ₜ[Γ(B,U)] y)

theorem pure_res {U V : B.Opens} (h : V ≤ U) (x : Γ(M,U)) (y : Γ(N,U)) :
    (line M N).presheaf.map (homOfLE h).op (pure M N U x y) =
      pure M N V (M.presheaf.map (homOfLE h).op x) (N.presheaf.map (homOfLE h).op y) :=
  (ConcreteCategory.congr_hom ((compare M N).naturality (homOfLE h).op)
    (x ⊗ₜ[Γ(B,U)] y)).symm

variable {M N} {U : B.Opens}

def chartEquiv (e : Γ(B,U) ≃ₗ[Γ(B,U)] Γ(M,U)) :
    Γ(N,U) ≃ₗ[Γ(B,U)] (Γ(M,U) ⊗[Γ(B,U)] Γ(N,U)) :=
  (TensorProduct.lid _ _).symm.trans
    (TensorProduct.congr e (LinearEquiv.refl _ _))

def chartIso (s : ∀ V : B.Opens, V ≤ U → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V))
    (hs : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V),
      M.presheaf.map (homOfLE k).op (s V h 1) = s W (k.trans h) 1) :
    (Over.forget U).op ⋙ N.presheaf ≅
      (Over.forget U).op ⋙ (raw M N).presheaf := by
  refine NatIso.ofComponents (fun V => AddEquiv.toAddCommGrpIso
    (chartEquiv (N := N) (s V.unop.left V.unop.hom.le)).toAddEquiv) ?_
  intro V W f
  apply ConcreteCategory.hom_ext
  intro y
  change (s W.unop.left W.unop.hom.le 1 ⊗ₜ[Γ(B,W.unop.left)]
    N.presheaf.map f.unop.left.op y) =
      (M.presheaf.map f.unop.left.op (s V.unop.left V.unop.hom.le 1) ⊗ₜ[Γ(B,W.unop.left)]
        N.presheaf.map f.unop.left.op y)
  rw [show M.presheaf.map f.unop.left.op (s V.unop.left V.unop.hom.le 1) =
    s W.unop.left W.unop.hom.le 1 from hs V.unop.hom.le f.unop.left.le]

theorem chartCompare (N : B.Modules)
    (s : ∀ V : B.Opens, V ≤ U → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V))
    (hs : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V),
      M.presheaf.map (homOfLE k).op (s V h 1) = s W (k.trans h) 1) :
    IsIso ((compare M N).app (op U)) := by
  let J := Opens.grothendieckTopology B
  let f := Functor.whiskerLeft (Over.forget U).op (compare M N)
  have hN : Presheaf.IsSheaf (J.over U) ((Over.forget U).op ⋙ N.presheaf) :=
    ((J.overPullback Ab U).obj ⟨N.presheaf, N.isSheaf⟩).property
  have hP : Presheaf.IsSheaf (J.over U) ((Over.forget U).op ⋙ (raw M N).presheaf) :=
    (Presheaf.isSheaf_of_iso_iff (J := J.over U) (chartIso (N := N) s hs)).mp hN
  have hQ : Presheaf.IsSheaf (J.over U) ((Over.forget U).op ⋙ (line M N).presheaf) :=
    ((J.overPullback Ab U).obj ⟨(line M N).presheaf, (line M N).isSheaf⟩).property
  have hw : J.W (compare M N) := J.W_toSheafify (raw M N).presheaf
  obtain ⟨hi, he⟩ := (J.W_iff_isLocallyBijective (compare M N)).mp hw
  have hf : (J.over U).W f := by
    apply ((J.over U).W_iff_isLocallyBijective f).mpr
    exact ⟨Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U) (compare M N),
      Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U) (compare M N)⟩
  haveI : IsIso f := (ObjectProperty.isLocal_iff_isIso
    (Presheaf.IsSheaf (J.over U)) f hP hQ).mp hf
  exact inferInstanceAs (IsIso (f.app (op (Over.mk (𝟙 U)))))

theorem sectionTensorBijective (N : B.Modules)
    (s : ∀ V : B.Opens, V ≤ U → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V))
    (hs : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V),
      M.presheaf.map (homOfLE k).op (s V h 1) = s W (k.trans h) 1) :
    Function.Bijective (fun z : Γ(M,U) ⊗[Γ(B,U)] Γ(N,U) =>
      (compare M N).app (op U) z) := by
  haveI := chartCompare N s hs
  exact ConcreteCategory.bijective_of_isIso ((compare M N).app (op U))


def sectionMap (M N : B.Modules) (U : B.Opens) :
    (Γ(M,U) ⊗[Γ(B,U)] Γ(N,U)) →ₗ[Γ(B,U)] Γ(line M N,U) :=
  (((PresheafOfModules.sheafificationAdjunction (R := B.ringCatSheaf)
    (𝟙 B.ringCatSheaf.obj)).unit.app (raw M N)).app (op U)).hom

def chartFrame
    (s : ∀ V : B.Opens, V ≤ U → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V))
    (hs : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V),
      M.presheaf.map (homOfLE k).op (s V h 1) = s W (k.trans h) 1)
    (t : Γ(B,U) ≃ₗ[Γ(B,U)] Γ(N,U)) :
    Γ(B,U) ≃ₗ[Γ(B,U)] Γ(line M N,U) :=
  (t.trans (chartEquiv (N := N) (s U le_rfl))).trans
    (LinearEquiv.ofBijective (sectionMap M N U) (sectionTensorBijective N s hs))

theorem chartFrame_apply
    (s : ∀ V : B.Opens, V ≤ U → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V))
    (hs : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V),
      M.presheaf.map (homOfLE k).op (s V h 1) = s W (k.trans h) 1)
    (t : Γ(B,U) ≃ₗ[Γ(B,U)] Γ(N,U)) (r : Γ(B,U)) :
    chartFrame s hs t r = pure M N U (s U le_rfl 1) (t r) := rfl

end
end Q473.CE74.TensorLine
#print axioms Q473.CE74.TensorLine.sectionTensorBijective
#print axioms Q473.CE74.TensorLine.chartFrame_apply
