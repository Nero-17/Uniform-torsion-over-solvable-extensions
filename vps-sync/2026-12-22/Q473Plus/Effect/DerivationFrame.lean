import Q473Plus.Effect.DualFrame
import Q473Plus.Effect.LocalDerivation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
theorem derivation_frame {X : Scheme.{0}} {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) {M L : X.Modules} {n : ℕ}
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val))
    (w : AlternatingSections M L n)
    (hw : ∀ (N : X.Modules) (b : AlternatingSections M N n),
      ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v)
    (V : X.Opens) (x : Fin n → Γ(X,V))
    (D : Fin n → ∀ W : X.Opens, W ≤ V → (Γ(X,W) →+ Γ(X,W)))
    (mul : ∀ k W g a b, D k W g (a*b) = a * D k W g b + b * D k W g a)
    (nat : ∀ k {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (a : Γ(X,U)),
      X.presheaf.map i.op (D k U g a) = D k W (i.le.trans g) (X.presheaf.map i.op a))
    (zero : ∀ k W g r, D k W g (baseRing π W r) = 0)
    (dual : ∀ i j, D i V le_rfl (x j) = if i = j then 1 else 0)
    (line : isLineModule L) :
    ∃ e : SheafOfModules.over L V ≅ SheafOfModules.unit _,
      frameOfIso L V e = w.value V (fun k => d.d (X := op V) (x k)) := by
  choose p hp using fun k => local_derivation π d hd V (D k) (mul k) (nat k) (zero k)
  refine dual_frame w hw V p (fun k => (hp k).1) line _ ?_
  intro i j
  exact ((hp i).2 V le_rfl (x j)).trans (dual i j)
end
end Q473Plus.Effect.Payload

