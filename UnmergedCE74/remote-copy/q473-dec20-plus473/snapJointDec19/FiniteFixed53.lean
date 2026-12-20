import Mathlib

namespace Q473Plus.Cad

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

def fixed53 (H : Subgroup G) : AddSubgroup M where
  carrier := {x | ∀ g ∈ H, g • x = x}
  zero_mem' := fun g _ => smul_zero g
  add_mem' := by
    intro x y hx hy g hg
    rw [smul_add, hx g hg, hy g hg]
  neg_mem' := by
    intro x hx g hg
    rw [smul_neg, hx g hg]

variable (H K : ℕ → Subgroup G) (e : G ≃* G) (u : M ≃+ M)
    (he : ∀ n, (H n).map e.toMonoidHom = K n)
    (hu : ∀ g x, u (g • x) = e g • u x)

include he hu in
theorem fixed53_mem (n : ℕ) (x : M) :
    x ∈ fixed53 (H n) ↔ u x ∈ fixed53 (K n) := by
  constructor
  · intro hx k hk
    rw [← he n] at hk
    obtain ⟨g, hg, rfl⟩ := hk
    change e g • u x = u x
    rw [← hu, hx g hg]
  · intro hx g hg
    apply u.injective
    rw [hu]
    apply hx
    rw [← he n]
    exact ⟨g, hg, rfl⟩

include he hu in
theorem fixed53_map (n : ℕ) :
    (fixed53 (H n)).map u.toAddMonoidHom = fixed53 (K n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (fixed53_mem H K e u he hu n x).mp hx
  · intro hy
    refine ⟨u.symm y, (fixed53_mem H K e u he hu n _).mpr ?_, u.apply_symm_apply y⟩
    rwa [u.apply_symm_apply]

def fixed53Equiv (he' : ∀ n, (H n).map e.toMonoidHom = K n)
    (hu' : ∀ g x, u (g • x) = e g • u x) (n : ℕ) :
    ↥(fixed53 (M := M) (H n)) ≃+ ↥(fixed53 (M := M) (K n)) where
  toFun x := ⟨u x, (fixed53_mem H K e u he' hu' n x).mp x.property⟩
  invFun y := ⟨u.symm y, (fixed53_mem H K e u he' hu' n _).mpr (by
    rw [u.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext (u.symm_apply_apply x)
  right_inv y := Subtype.ext (u.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add u x.val y.val)

def fixed53Inclusion (hH : Antitone H) {i j : ℕ} (hij : i ≤ j) :
    ↥(fixed53 (M := M) (H i)) →+ ↥(fixed53 (M := M) (H j)) where
  toFun x := ⟨x.val, fun g hg => x.property g (hH hij hg)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fixed53_natural (hH : Antitone H) (hK : Antitone K)
    {i j : ℕ} (hij : i ≤ j) (x : fixed53 (M := M) (H i)) :
    fixed53Equiv H K e u he hu j (fixed53Inclusion H hH hij x) =
      fixed53Inclusion K hK hij (fixed53Equiv H K e u he hu i x) := rfl

end Q473Plus.Cad
