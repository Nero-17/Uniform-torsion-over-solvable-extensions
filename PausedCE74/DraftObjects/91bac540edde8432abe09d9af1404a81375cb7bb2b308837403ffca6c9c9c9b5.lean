import Q473TateFrameCoordinates

namespace Q473Plus.Cad.TateFrame

variable {M G L : Type*} [Group G] [MulAction G M]

theorem coordinates_eq_iff_diagonal
    (free : ∀ (x : M) (g : G), g • x = x → g = 1)
    (move : M → M → G) (hm : ∀ x y, move x y • x = y)
    (m n : M) (v w : G → L) :
    Coordinates.mk (fun x => v (move m x)) =
      Coordinates.mk (fun x => w (move n x)) ↔
    ∃! g : G, g • m = n ∧ ∀ i : G, v (i * g) = w i := by
  have uniq (a b : M) (g : G) (h : g • a = b) : move a b = g := by
    apply inv_mul_eq_one.mp
    apply free a
    rw [mul_smul, h]
    exact (congrArg (fun z => (move a b)⁻¹ • z) (hm a b).symm).trans (inv_smul_smul (move a b) a)
  constructor
  · intro eq
    refine ⟨move m n, ⟨hm m n, ?_⟩, ?_⟩
    · intro i
      have h := congrArg (fun f : Coordinates M L => f.val (i • n)) eq
      change v (move m (i • n)) = w (move n (i • n)) at h
      rw [uniq m (i • n) (i * move m n) (by rw [mul_smul, hm]),
        uniq n (i • n) i rfl] at h
      exact h
    · intro g hg
      exact (uniq m n g hg.1).symm
  · rintro ⟨g, ⟨hg, hv⟩, _⟩
    apply congrArg (Coordinates.mk (M := M) (L := L))
    funext x
    rw [uniq m x (move n x * g) (by rw [mul_smul, hg, hm])]
    exact hv (move n x)

end Q473Plus.Cad.TateFrame
