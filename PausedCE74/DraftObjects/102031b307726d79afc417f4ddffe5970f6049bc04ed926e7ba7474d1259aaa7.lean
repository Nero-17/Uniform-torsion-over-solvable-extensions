import Q473TateFiber4
import Q473TateFiber6

namespace Q473Plus.Cad.TateFrame

open Q473Plus.Cad.Fiber6

variable {M G L : Type*} [Group G] [MulAction G M]

/-- The inverse evaluates a coordinate function along the chosen marking. -/
def diagonalCoordinatesEquiv
    (free : ∀ (x : M) (g : G), g • x = x → g = 1)
    (move : M → M → G) (hm : ∀ x y, move x y • x = y)
    (m : M) : Quotient (diagonal M G L) ≃ Coordinates M L := by
  let eval : M × (G → L) → Coordinates M L :=
    fun p => ⟨fun x => p.2 (move p.1 x)⟩
  have compat (p q : M × (G → L)) (r : (diagonal M G L).r p q) :
      eval p = eval q := by
    obtain ⟨g, hg, hv⟩ := r
    apply (coordinates_eq_iff_diagonal free move hm p.1 q.1 p.2 q.2).mpr
    refine ⟨g, ⟨hg, hv⟩, ?_⟩
    intro h hh
    apply inv_mul_eq_one.mp
    apply free p.1
    rw [mul_smul, hg, ← hh.1, inv_smul_smul]
  let forward : Quotient (diagonal M G L) → Coordinates M L :=
    Quotient.lift eval compat
  let back : Coordinates M L → Quotient (diagonal M G L) :=
    fun f => orbit m (fun i : G => f.val (i • m))
  have right (f : Coordinates M L) : forward (back f) = f := by
    change Coordinates.mk (fun x => f.val (move m x • m)) = f
    simp only [hm]
  refine ⟨forward, back, ?_, right⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro p
  apply Quotient.sound
  exact ((coordinates_eq_iff_diagonal free move hm m p.1
    (fun i : G => (eval p).val (i • m)) p.2).mp (right (eval p))).exists

end Q473Plus.Cad.TateFrame
