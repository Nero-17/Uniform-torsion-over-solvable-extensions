import Mathlib

namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_center_cycle_glue {S C : Type} (P : C → Type) (e : C → ℕ)
    [∀ c, NeZero (e c)] (σ : Equiv.Perm S) (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, σ (chart c p j).val = (chart c p (j + 1)).val) :
    ∃ E : (Σ c, P c × Fin (e c)) ≃ S,
      (∀ c p j, center (E ⟨c,p,j⟩) = ⟨c,p⟩) ∧
      ∀ c p j, σ (E ⟨c,p,j⟩) = E ⟨c,p,j + 1⟩ := by
  let unpack : (Σ c, P c × Fin (e c)) ≃ (Σ q : Σ c, P c, Fin (e q.1)) :=
    { toFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
      invFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  let localCharts : (Σ q : Σ c, P c, Fin (e q.1)) ≃ (Σ q, {s // center s = q}) :=
    Equiv.sigmaCongrRight (fun q => chart q.1 q.2)
  refine ⟨unpack.trans (localCharts.trans (Equiv.sigmaFiberEquiv center)), ?_, ?_⟩
  · exact fun c p j => (chart c p j).property
  · exact fun c p j => turn c p j

#print axioms volume_center_cycle_glue
end Q473Plus.Cad