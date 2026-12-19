import Mathlib

namespace Q473.Division

/-- Restrict a group action to a stable predicate using the inverse group element. -/
private def stableLayerAction {G A : Type*} [Group G] [MulAction G A]
    (P : A → Prop) (hP : ∀ g : G, ∀ x, P x → P (g • x)) :
    G →* Equiv.Perm {x : A // P x} where
  toFun g :=
    { toFun := fun x => ⟨g • x.val, hP g x.val x.property⟩
      invFun := fun x => ⟨g⁻¹ • x.val, hP g⁻¹ x.val x.property⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul g x.val)
      right_inv := fun x => Subtype.ext (smul_inv_smul g x.val) }
  map_one' := Equiv.ext fun x => Subtype.ext (one_smul G x.val)
  map_mul' g h := Equiv.ext fun x => Subtype.ext (mul_smul g h x.val)

/-- The geometric torsion at level zero is the kernel of multiplication by p. -/
abbrev geomLayer (A : Type*) [AddCommGroup A] (p n : ℕ) :=
  {x : A // p ^ (n + 1) • x = 0}

def geomLayerAction (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A]
    (p n : ℕ) : G →* Equiv.Perm (geomLayer A p n) :=
  stableLayerAction (fun x : A => p ^ (n + 1) • x = 0) (by
    intro g x hx
    rw [smul_comm (p ^ (n + 1)) g, hx, smul_zero])

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Torsion of the full image, with no choice of torsion preimages. -/
abbrev imageLayer (f : A →+ A) (p n : ℕ) :=
  {x : A // x ∈ f.range ∧ p ^ (n + 1) • x = 0}

def imageLayerAction (H : Subgroup G) (f : A →+ A)
    (hf : ∀ g ∈ H, ∀ x : A, f (g • x) = g • f x)
    (p n : ℕ) : H →* Equiv.Perm (imageLayer f p n) :=
  stableLayerAction (fun x : A => x ∈ f.range ∧ p ^ (n + 1) • x = 0) (by
    intro s x hx
    change (s : G) • x ∈ f.range ∧ p ^ (n + 1) • ((s : G) • x) = 0
    constructor
    · obtain ⟨y, hy⟩ := hx.1
      exact ⟨(s : G) • y, (hf s s.property y).trans (congrArg (fun z => (s : G) • z) hy)⟩
    · rw [smul_comm (p ^ (n + 1)) (s : G), hx.2, smul_zero])

def imageInclusion (f : A →+ A) (p n : ℕ) : imageLayer f p n ↪ geomLayer A p n where
  toFun x := ⟨x.val, x.property.2⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : geomLayer A p n => z.val) h)

/-- The image at each level embeds equivariantly into the original torsion. -/
theorem imageInclusion_equivariant (H : Subgroup G) (f : A →+ A)
    (hf : ∀ g ∈ H, ∀ x : A, f (g • x) = g • f x)
    (p n : ℕ) (s : H) (x : imageLayer f p n) :
    imageInclusion f p n (imageLayerAction H f hf p n s x) =
      geomLayerAction G A p n s (imageInclusion f p n x) := by
  exact Subtype.ext rfl

end Q473.Division
