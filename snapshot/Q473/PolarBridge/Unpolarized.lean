import Q473.Polar.DePolarize

/-! Q473 §3.4. Recover the endomorphism rings of the original factors
from those of the principally polarized Zarhin products. -/

namespace Q473.PolarBridge

open Q473.Polar

/-- With inclusion j and projection p, the two operations are x ↦ jxp
and y ↦ pyj. Extension carries 1 to the projector onto the factor. -/
structure ZarhinFactor (R S : Type*) [Ring R] [Ring S] where
  extend : R →+ S
  compress : S → R
  extend_mul : ∀ x y, extend (x * y) = extend x * extend y
  compress_extend : ∀ x, compress (extend x) = x
  extend_compress : ∀ y, extend (compress y) = extend 1 * y * extend 1

variable {R S : Type*} [Ring R] [Ring S]

/-- A faithful integral realization of the direct summand. The closure
conditions say that the two composites are endomorphisms in the given
rings, as follows by composition of morphisms over the ground field. -/
theorem ZarhinFactor.of_split_actions {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (ρ : R →+* Module.End ℤ X) (σ : S →+* Module.End ℤ Y)
    (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (j : X →ₗ[ℤ] Y) (p : Y →ₗ[ℤ] X) (hj : ∀ x, p (j x) = x)
    (extend_closed : ∀ a : R, ∃ b : S, ∀ y, σ b y = j (ρ a (p y)))
    (compress_closed : ∀ b : S, ∃ a : R, ∀ x, ρ a x = p (σ b (j x))) :
    Nonempty (ZarhinFactor R S) := by
  classical
  choose lift hlift using extend_closed
  choose cut hcut using compress_closed
  let E : R →+ S :=
    { toFun := lift
      map_zero' := by
        apply hσ
        ext y
        rw [hlift, map_zero ρ, map_zero σ]
        change j 0 = 0
        exact map_zero j
      map_add' := by
        intro a b
        apply hσ
        ext y
        rw [hlift, map_add ρ, map_add σ]
        change j (ρ a (p y) + ρ b (p y)) = σ (lift a) y + σ (lift b) y
        rw [map_add j, hlift, hlift] }
  refine ⟨⟨E, cut, ?_, ?_, ?_⟩⟩
  · intro a b
    change lift (a * b) = lift a * lift b
    apply hσ
    ext y
    rw [hlift, map_mul ρ, map_mul σ]
    change j (ρ a (ρ b (p y))) = σ (lift a) (σ (lift b) y)
    rw [hlift, hlift, hj]
  · intro a
    change cut (lift a) = a
    apply hρ
    ext x
    rw [hcut, hlift, hj, hj]
  · intro b
    change lift (cut b) = lift 1 * b * lift 1
    apply hσ
    ext y
    rw [hlift, hcut, map_mul σ, map_mul σ]
    change j (p (σ b (j (p y)))) = σ (lift 1) (σ b (σ (lift 1) y))
    rw [hlift, hlift, map_one ρ] <;> rfl

theorem ZarhinFactor.idempotent (F : ZarhinFactor R S) :
    F.extend 1 * F.extend 1 = F.extend 1 := by
  rw [← F.extend_mul, one_mul]

/-- A direct factor has exactly the endomorphisms of the corresponding
corner. The two inverse identities are proved on their respective domains. -/
def ZarhinFactor.cornerEquiv (F : ZarhinFactor R S) :
    R ≃+* ↥(cornerRing (F.extend 1)) where
  toFun x := ⟨F.extend x, by
    change F.extend 1 * F.extend x = F.extend x ∧ F.extend x * F.extend 1 = F.extend x
    rw [← F.extend_mul, ← F.extend_mul, one_mul, mul_one]
    exact ⟨rfl, rfl⟩⟩
  invFun y := F.compress y.val
  left_inv x := F.compress_extend x
  right_inv y := by
    apply Subtype.ext
    have hy : F.extend 1 * y.val = y.val ∧ y.val * F.extend 1 = y.val := y.property
    change F.extend (F.compress y.val) = y.val
    rw [F.extend_compress, hy.1, hy.2]
  map_add' x y := Subtype.ext (map_add F.extend x y)
  map_mul' x y := Subtype.ext (F.extend_mul x y)

/-- Only the finitely many selected ambient rings require a
Jordan–Zassenhaus input on their right ideals. -/
theorem finite_unpolarized_of_representatives {ι : Type*}
    (R S : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (S i)]
    (split : ∀ i, ZarhinFactor (R i) (S i))
    (s : Set ι) (hs : s.Finite)
    (ambient : ∀ i, ∃ j ∈ s, Nonempty (S i ≃+* S j))
    (rightIdeals : ∀ j ∈ s, ∃ t : Set (S j), t.Finite ∧
      ∀ a : S j, a * a = a → ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)) :
    ∃ u : Set ι, u.Finite ∧ ∀ i, ∃ j ∈ u, Nonempty (R i ≃+* R j) := by
  obtain ⟨u, hu, cover⟩ := finite_corner_representatives S
    (fun i => (split i).extend 1) (fun i => (split i).idempotent) s hs ambient rightIdeals
  refine ⟨u, hu, fun i => ?_⟩
  obtain ⟨j, hj, ⟨g⟩⟩ := cover i
  exact ⟨j, hj, ⟨((split i).cornerEquiv.trans g).trans (split j).cornerEquiv.symm⟩⟩

/-- Apply to Rᵢ = End(Aᵢ) and Sᵢ = End((Aᵢ × Aᵢ∨)⁴).
The conclusion selects representatives from the original family. -/
theorem finite_unpolarized_rings {ι : Type*}
    (R S : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (S i)]
    (split : ∀ i, ZarhinFactor (R i) (S i))
    (ambient : ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (S i ≃+* S j))
    (rightIdeals : ∀ j, ∃ t : Set (S j), t.Finite ∧
      ∀ a : S j, a * a = a → ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)) :
    ∃ u : Set ι, u.Finite ∧ ∀ i, ∃ j ∈ u, Nonempty (R i ≃+* R j) := by
  obtain ⟨s, hs, cover⟩ := ambient
  exact finite_unpolarized_of_representatives R S split s hs cover (fun j _ => rightIdeals j)

end Q473.PolarBridge
