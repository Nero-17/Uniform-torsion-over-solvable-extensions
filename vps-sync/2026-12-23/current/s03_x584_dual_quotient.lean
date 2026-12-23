import Mathlib

noncomputable section

namespace Q473.CE74.Dual584

section Maps
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  {A B : Submodule R W}

/-- Multiply in the ambient space and restrict the target. -/
def back (r : R) (h : ∀ x ∈ B, r • x ∈ A) : B →ₗ[R] A :=
  (r • B.subtype).codRestrict A (fun x => h x x.property)

theorem composites (r : R) (i : A ≤ B) (h : ∀ x ∈ B, r • x ∈ A) :
    (∀ x : A, back r h (Submodule.inclusion i x) = r • x) ∧
    (∀ y : B, Submodule.inclusion i (back r h y) = r • y) := by
  constructor <;> intro x <;> exact Subtype.ext rfl

abbrev rel (D A : Submodule R W) := D.comap A.subtype

def incQ (D : Submodule R W) (i : A ≤ B) :
    (A ⧸ rel D A) →ₗ[R] (B ⧸ rel D B) :=
  (rel D A).mapQ (rel D B) (Submodule.inclusion i) (fun _ hx => hx)

theorem incQ_injective (D : Submodule R W) (i : A ≤ B) :
    Function.Injective (incQ D i) := by
  intro x y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (rel D A) x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (rel D A) y
  intro h
  change (Submodule.Quotient.mk (Submodule.inclusion i x) : B ⧸ rel D B) =
    Submodule.Quotient.mk (Submodule.inclusion i y) at h
  apply (Submodule.Quotient.eq (rel D A)).mpr
  exact (Submodule.Quotient.eq (rel D B)).mp h

def backQ (D : Submodule R W) (r : R) (h : ∀ x ∈ B, r • x ∈ A) :
    (B ⧸ rel D B) →ₗ[R] (A ⧸ rel D A) :=
  (rel D B).mapQ (rel D A) (back r h) (by
    intro x hx
    change r • (x : W) ∈ D
    exact D.smul_mem r hx)

theorem quotient_composites (D : Submodule R W) (r : R) (i : A ≤ B)
    (h : ∀ x ∈ B, r • x ∈ A) :
    (∀ x : A ⧸ rel D A, backQ D r h (incQ D i x) = r • x) ∧
    (∀ y : B ⧸ rel D B, incQ D i (backQ D r h y) = r • y) := by
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (rel D A) x
    exact congrArg (rel D A).mkQ ((composites r i h).1 x)
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (rel D B) y
    exact congrArg (rel D B).mkQ ((composites r i h).2 y)
end Maps

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- Rational linear forms taking lattice values in the integral span of 1. -/
def dual (T : Submodule ℤ_[p] V) : Submodule ℤ_[p] (V →ₗ[ℚ_[p]] ℚ_[p]) where
  carrier := {f | ∀ x ∈ T, f x ∈ Submodule.span ℤ_[p] ({1} : Set ℚ_[p])}
  zero_mem' := fun _ _ => (Submodule.span ℤ_[p] ({1} : Set ℚ_[p])).zero_mem
  add_mem' := by
    intro f g hf hg x hx
    exact (Submodule.span ℤ_[p] ({1} : Set ℚ_[p])).add_mem (hf x hx) (hg x hx)
  smul_mem' := by
    intro r f hf x hx
    exact (Submodule.span ℤ_[p] ({1} : Set ℚ_[p])).smul_mem r (hf x hx)

def enlarged (T : Submodule ℤ_[p] V) :=
  (dual T).comap ((p : ℤ_[p]) • LinearMap.id :
    Module.End ℤ_[p] (V →ₗ[ℚ_[p]] ℚ_[p]))

theorem enlarged_iff (T : Submodule ℤ_[p] V) (f : V →ₗ[ℚ_[p]] ℚ_[p]) :
    f ∈ enlarged T ↔ ∃ g ∈ dual T, f = (p : ℚ_[p])⁻¹ • g := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  change (p : ℤ_[p]) • f ∈ dual T ↔ _
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
  constructor
  · exact fun hf => ⟨_, hf, (inv_smul_smul₀ hp f).symm⟩
  · rintro ⟨g, hg, rfl⟩
    rwa [smul_inv_smul₀ hp]

theorem dual_quotient (T L : Submodule ℤ_[p] V)
    (lo : ∀ x ∈ T, (p : ℤ_[p]) • x ∈ L) (hi : L ≤ T) :
    ∃ (i : dual T ≤ dual L) (h : ∀ f ∈ dual L, (p : ℤ_[p]) • f ∈ dual T)
      (j : dual L ≤ enlarged T) (k : ∀ f ∈ enlarged T, (p : ℤ_[p]) • f ∈ dual L),
      Function.Injective (incQ (dual T) j) ∧
      (∀ x : dual T, back (p : ℤ_[p]) h (Submodule.inclusion i x) = (p : ℤ_[p]) • x) ∧
      (∀ y : dual L, Submodule.inclusion i (back (p : ℤ_[p]) h y) = (p : ℤ_[p]) • y) ∧
      (∀ x, backQ (dual T) (p : ℤ_[p]) k (incQ (dual T) j x) = (p : ℤ_[p]) • x) ∧
      (∀ y, incQ (dual T) j (backQ (dual T) (p : ℤ_[p]) k y) = (p : ℤ_[p]) • y) := by
  have i : dual T ≤ dual L := fun _ hf x hx => hf x (hi hx)
  have h : ∀ f ∈ dual L, (p : ℤ_[p]) • f ∈ dual T := by
    intro f hf x hx
    have he := hf _ (lo x hx)
    rw [f.map_smul_of_tower] at he
    exact he
  have j : dual L ≤ enlarged T := fun f hf => h f hf
  have k : ∀ f ∈ enlarged T, (p : ℤ_[p]) • f ∈ dual L := fun _ hf => i hf
  exact ⟨i, h, j, k, incQ_injective _ j, (composites _ i h).1, (composites _ i h).2,
    quotient_composites _ _ j k⟩

end Q473.CE74.Dual584
