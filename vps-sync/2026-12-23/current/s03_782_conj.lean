import Mathlib

namespace Q473.CE74.Conj782

abbrev V (k : Type*) := k × k × k × k
variable {K : Type*} [Field K]

def B (v x : V K) : K :=
  v.1 * x.2.2.1 + v.2.1 * x.2.2.2 - v.2.2.1 * x.1 - v.2.2.2 * x.2.1

def T (v : V K) (a : K) (x : V K) : V K := x + (a * B v x) • v

def root (a : K) (x : V K) : V K :=
  (x.1 + a * x.2.2.1, x.2.1, x.2.2.1, x.2.2.2)

theorem separate {u v : V K} (h : ∀ z, B u z = B v z) : u = v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa [B] using h (0, 0, 1, 0)
  · simpa [B] using h (0, 0, 0, 1)
  · simpa [B] using h (1, 0, 0, 0)
  · simpa [B] using h (0, 1, 0, 0)

theorem B_add (u v z : V K) : B (u + v) z = B u z + B v z := by
  simp [B] <;> ring

theorem B_smul (a : K) (u z : V K) : B (a • u) z = a * B u z := by
  simp [B] <;> ring

theorem linear_and_conjugate (g : Equiv.Perm (V K))
    (hg : ∀ u v, B (g u) (g v) = B u v) :
    (∀ u v, g (u + v) = g u + g v) ∧
    (∀ (a : K) u, g (a • u) = a • g u) ∧
    ∀ a x, g (root a (g.symm x)) = T (g (1, 0, 0, 0)) a x := by
  have add (u v : V K) : g (u + v) = g u + g v := by
    apply separate
    intro z
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [hg, B_add, B_add, hg, hg]
  have scale (a : K) (u : V K) : g (a • u) = a • g u := by
    apply separate
    intro z
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [hg, B_smul, B_smul, hg]
  refine ⟨add, scale, ?_⟩
  intro a x
  obtain ⟨w, rfl⟩ := g.surjective x
  have hr : root a w = T (1, 0, 0, 0) a w := by
    ext <;> simp [root, T, B]
  rw [g.symm_apply_apply, hr]
  unfold T
  rw [add, scale, hg]

end Q473.CE74.Conj782
#print axioms Q473.CE74.Conj782.linear_and_conjugate
