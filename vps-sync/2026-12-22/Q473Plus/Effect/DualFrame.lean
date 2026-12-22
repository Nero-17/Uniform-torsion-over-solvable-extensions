import Q473Plus.Effect.LocalFrameInverse
import Q473Plus.Effect.LocalAlternating
import Q473Plus.Effect.ChartWedge
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite Module
noncomputable section
variable {X : Scheme.{0}} {M L : X.Modules} {n : ℕ}
  (w : AlternatingSections M L n)
  (hw : ∀ (N : X.Modules) (b : AlternatingSections M N n),
    ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v)
  (V : X.Opens) (p : Fin n → ∀ W : X.Opens, W ≤ V → (Γ(M,W) →ₗ[Γ(X,W)] Γ(X,W)))
  (nat : ∀ k {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (s : Γ(M,U)),
    X.presheaf.map i.op (p k U g s) = p k W (i.le.trans g) (M.presheaf.map i.op s))

def dualAlt (W : X.Opens) (g : W ≤ V) :
    AlternatingMap Γ(X,W) Γ(M,W) Γ(X,W) (Fin n) :=
  (Pi.basisFun Γ(X,W) (Fin n)).det.compLinearMap (LinearMap.pi (fun k => p k W g))

theorem dualAlt_eq (W : X.Opens) (g : W ≤ V) (v : Fin n → Γ(M,W)) :
    dualAlt V p W g v = (Matrix.of fun i j => p i W g (v j)).det := by
  unfold dualAlt
  rw [AlternatingMap.compLinearMap_apply, Basis.det_apply]
  congr 1

include hw nat in
theorem dual_frame (line : isLineModule L) (s : Fin n → Γ(M,V))
    (dual : ∀ i j, p i V le_rfl (s j) = if i = j then 1 else 0) :
    ∃ e : SheafOfModules.over L V ≅ SheafOfModules.unit _, frameOfIso L V e = w.value V s := by
  have hn {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (v : Fin n → Γ(M,U)) :
      X.presheaf.map i.op (dualAlt V p U g v) =
        dualAlt V p W (i.le.trans g) (fun a => M.presheaf.map i.op (v a)) := by
    rw [dualAlt_eq,dualAlt_eq]
    change (X.presheaf.map i.op).hom _ = _
    rw [RingHom.map_det]
    congr 1
    ext k j
    exact nat k g i (v j)
  obtain ⟨f,hf,ev⟩ := local_alternating w hw V (dualAlt V p) hn
  apply local_frame_of_unit L V f hf _ _ line
  rw [ev,dualAlt_eq]
  have h : (Matrix.of fun i j => p i V le_rfl (s j)) = 1 := by
    ext i j
    exact (dual i j).trans Matrix.one_apply.symm
  rw [h,Matrix.det_one]
end
end Q473Plus.Effect.Payload
