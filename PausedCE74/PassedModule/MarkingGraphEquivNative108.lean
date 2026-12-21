import MarkingGraphActionNative108
import MarkingRationalFiberNative108
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

def marking_graph_equiv108
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) :
    (V ≃ₗ[ZMod 3] W) ≃ ↥(Set.range (fun p => (p,a p))) where
  toFun p := ⟨(p,a p),p,rfl⟩
  invFun y := y.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y,p,rfl⟩
    rfl

theorem marking_graph_equivariant108
    (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (desc : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      a (p.trans (σ g)) = postFree91 g g.injective (a p))
    (shift : ∀ p u, a (markingRight90 p u) = shiftFree91 (a p) u) :
    (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      diagonalGal104 σ g (marking_graph_equiv108 a p).val =
        (marking_graph_equiv108 a (p.trans (σ g))).val) ∧
    (∀ p u, diagonal104 (marking_graph_equiv108 a p).val u =
      (marking_graph_equiv108 a (markingRight90 p u)).val) :=
  marking_graph_action108 σ a desc shift

theorem marking_fiber_equiv108 [Fintype (V ≃ₗ[ZMod 3] W)]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      ∃ e : (V ≃ₗ[ZMod 3] W) ≃
        ↥{y : MarkingPair104 V W Ω |
          (fun i => algebraMap K Ω (z i)) = finiteMoments94 a y.1 y.2},
      (∀ p, (e p).val = (p,a p)) ∧
      (∀ g p, diagonalGal104 σ g (e p).val = (e (p.trans (σ g))).val) ∧
      (∀ p u, diagonal104 (e p).val u = (e (markingRight90 p u)).val) := by
  obtain ⟨a,z,hfiber,desc,shift,_⟩ := marking_rational_fiber108 b σ cont
  refine ⟨a,z,?_⟩
  rw [hfiber]
  exact ⟨marking_graph_equiv108 a,fun _ => rfl,
    marking_graph_equivariant108 σ a desc shift⟩

#print axioms marking_fiber_equiv108
end Q473Plus.Lie.Grid.Model
