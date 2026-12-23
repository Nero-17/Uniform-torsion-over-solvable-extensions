import Mathlib

namespace Q473.CE74.MarkPairA

/-- A,B are the integral numerators pT,pT⁻¹ on level torsion.
D is division by N from the lattice quotient, and G indexes Galois operators. -/
theorem levelActions {p N : ℕ} (hp : Nat.Coprime p N)
    {M X G : Type*} [AddCommGroup M] [Module (ZMod N) M]
    [AddCommGroup X] [Module (ZMod N) X]
    (D : M ≃ₗ[ZMod N] X)
    (a b : M →ₗ[ZMod N] M) (A B : X →ₗ[ZMod N] X)
    (σ : G → X →ₗ[ZMod N] X)
    (hA : ∀ g x, A (σ g x) = σ g (A x))
    (hB : ∀ g x, B (σ g x) = σ g (B x))
    (da : ∀ m, D (a m) = A (D m)) (db : ∀ m, D (b m) = B (D m))
    (ab : ∀ x, A (B x) = (p : ZMod N) • ((p : ZMod N) • x))
    (ba : ∀ x, B (A x) = (p : ZMod N) • ((p : ZMod N) • x)) :
    ∃ (u : ZMod N) (T : X ≃ₗ[ZMod N] X),
      u * (p : ZMod N) = 1 ∧
      (∀ x, T x = u • A x) ∧ (∀ x, T.symm x = u • B x) ∧
      (∀ g x, T (σ g x) = σ g (T x)) ∧
      (∀ g x, T.symm (σ g x) = σ g (T.symm x)) ∧
      (∀ m, D (u • a m) = T (D m)) ∧
      (∀ m, D (u • b m) = T.symm (D m)) := by
  let v := ZMod.unitOfCoprime p hp
  let u : ZMod N := ↑(v⁻¹)
  have hu : u * (p : ZMod N) = 1 := by
    change (↑(v⁻¹) : ZMod N) * ↑v = 1
    simp
  have cancel (x : X) : u • ((p : ZMod N) • x) = x := by
    rw [← mul_smul, hu, one_smul]
  let T : X ≃ₗ[ZMod N] X :=
    { (u • A) with
      invFun := fun x => u • B x
      left_inv := by
        intro x
        change u • B (u • A x) = x
        rw [map_smul, ba, cancel, cancel]
      right_inv := by
        intro x
        change u • A (u • B x) = x
        rw [map_smul, ab, cancel, cancel] }
  refine ⟨u, T, hu, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro g x
    change u • A (σ g x) = σ g (u • A x)
    rw [map_smul, hA]
  · intro g x
    change u • B (σ g x) = σ g (u • B x)
    rw [map_smul, hB]
  · intro m
    change D (u • a m) = u • A (D m)
    rw [map_smul, da]
  · intro m
    change D (u • b m) = u • B (D m)
    rw [map_smul, db]

end Q473.CE74.MarkPairA
