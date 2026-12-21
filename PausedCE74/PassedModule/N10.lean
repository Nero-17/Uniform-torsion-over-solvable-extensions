import M10
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q473Plus.Audit
open Matrix

theorem n10_lattice_matrices {R ι κ V : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup V] [Module R V]
    (D G : Matrix κ κ R) (T : Submodule R V)
    (act : (κ → R) →ₗ[R] Module.End R V)
    (unit : ∃ e, act e = LinearMap.id)
    (stable : ∀ y : κ → R, ∀ t ∈ T, act (D *ᵥ y) t ∈ T)
    (W : Submodule R V)
    (hw : W = Submodule.span R {v : V | ∃ m : κ → R, ∃ t ∈ T, act m t = v})
    (bt : Module.Basis ι R T) (bw : Module.Basis ι R W)
    (x : Module.End R V) (ht : ∀ ⦃t⦄, t ∈ T → x t ∈ T) (hx : ∀ ⦃w⦄, w ∈ W → x w ∈ W) :
    ∃ B C : Matrix ι ι R, C * B = D.det • (1 : Matrix ι ι R) ∧
      LinearMap.toMatrix bw bw (x.restrict hx) * B =
        B * LinearMap.toMatrix bt bt (x.restrict ht) := by
  obtain ⟨_, hin, hout⟩ := l10_trace_action D G T act unit stable
  rw [← hw] at hin hout
  let inc : T →ₗ[R] W := Submodule.inclusion hin
  let back : W →ₗ[R] T :=
    { toFun := fun w => ⟨D.det • w.val, hout w.val w.property⟩
      map_add' := by intro u v; apply Subtype.ext; exact smul_add D.det u.val v.val
      map_smul' := by intro a w; apply Subtype.ext; exact smul_comm D.det a w.val }
  have comp : back.comp inc = D.det • (LinearMap.id : T →ₗ[R] T) := by
    apply LinearMap.ext
    intro t
    rfl
  have intertwine : (x.restrict hx).comp inc = inc.comp (x.restrict ht) := by
    apply LinearMap.ext
    intro t
    rfl
  refine ⟨LinearMap.toMatrix bt bw inc, LinearMap.toMatrix bw bt back, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, comp, map_smul, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, intertwine]

end Q473Plus.Audit


