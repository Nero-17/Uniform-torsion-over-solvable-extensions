import Q473Plus.TateTransition

namespace Q473Plus.Tate3011
open Q473.Main Q473.PrimeBridge Q473.DepthBridge Q473.Variety

variable {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}
    (f : GroundMap A B) (p : ℕ)

/-- The comparison on fractions must respect the actual transition, including
the zero layer. -/
theorem transition_iterate (a : quotientTate f.pts p) (n k : ℕ) :
    (tateProjection f p (n+k) ((p^k : ℕ) • a)).val =
      (tateProjection f p n a).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, Nat.add_succ, projection_inclusion]
    exact ih

/-- The primary group with its original points as carriers. -/
def primary : AddSubgroup B.Points where
  carrier := {x | ∃ n : ℕ, (p^n : ℕ) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n+m, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hm, smul_zero, add_zero,
      ← mul_smul, Nat.mul_comm, mul_smul, hn, smul_zero]
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- For the given additive identification, checking equivariance on the
finite fractions suffices for every subgroup at once. -/
theorem fixed_naturality {D : Type*} [AddCommGroup D]
    [SMul (Field.absoluteGaloisGroup K) D]
    (e : D ≃+ primary (B := B) p)
    (frac : ℕ → quotientTate f.pts p → D)
    (rep : ∀ x, ∃ n a, frac n a = x)
    (cmp : ∀ n a, (e (frac n a)).val = (tateProjection f p n a).val)
    (act : ∀ g n a, g • frac n a = frac n (conjugateTate f p g a)) :
    ∀ H : Subgroup (Field.absoluteGaloisGroup K), ∀ x : D,
      (∀ g ∈ H, g • x = x) ↔
      (∀ g ∈ H, g • (e x).val = (e x).val) := by
  intro H x
  obtain ⟨n,a,rfl⟩ := rep x
  have equiv : ∀ g : Field.absoluteGaloisGroup K,
      (e (g • frac n a)).val = g • (e (frac n a)).val := by
    intro g
    rw [act, cmp, cmp, projection_equivariant]
  constructor
  · intro h g hg
    rw [← equiv, h g hg]
  · intro h g hg
    apply e.injective
    exact Subtype.ext ((equiv g).trans (h g hg))

theorem fixed_primary_layers (sur : Function.Surjective f.pts)
    (kill : ∀ x ∈ f.pts.ker, p • x = 0)
    (div : ∀ x : A.Points, ∃ z : A.Points, p • z = x)
    (H : Subgroup (Field.absoluteGaloisGroup K)) (y : primary (B := B) p) :
    (∀ g ∈ H, g • y.val = y.val) ↔
      ∃ n : ℕ, ∃ a : quotientTate f.pts p, (tateProjection f p n a).val = y.val ∧
        ∀ g ∈ H, (tateProjection f p n (conjugateTate f p g a)).val =
          (tateProjection f p n a).val := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := y.property
    obtain ⟨a, ha⟩ := tate_lift f.pts sur kill div n y.val hn
    have eq : (tateProjection f p n a).val = y.val := ha
    refine ⟨n, a, eq, ?_⟩
    intro g hg
    rw [projection_equivariant, eq, h g hg]
  · rintro ⟨n, a, eq, h⟩ g hg
    rw [← eq, ← projection_equivariant]
    exact h g hg

end Q473Plus.Tate3011
