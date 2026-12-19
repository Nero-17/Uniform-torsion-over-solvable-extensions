import Q473.ModelBridge.SimpleOrder

/-! Transport of a representation of the integral endomorphism ring along an isogeny. -/

noncomputable section
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

/-- Dividing by the common multiplier restores both the unit and the product. -/
private theorem normalizeConjugation {S U R : Type*} [Ring S] [Ring U] [Ring R]
    [Algebra ℚ R] {n : ℕ} (hn : 0 < n) (ι : U →+* R) (t : S →+ U)
    (hone : t 1 = n • (1 : U)) (hmul : ∀ x y, t x * t y = n • t (x * y)) :
    Nonempty (S →+* R) := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact ⟨{
    toFun := fun x => (n : ℚ)⁻¹ • ι (t x)
    map_zero' := by rw [map_zero, map_zero, smul_zero]
    map_add' x y := by rw [map_add, map_add, smul_add]
    map_one' := by
      rw [hone, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hq]
    map_mul' x y := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← map_mul ι, hmul,
        map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hq] }⟩

variable {L : Type} [Field L] {B C : AbelianVariety L}

/-- Composition with the two maps preserves representability on ground points. -/
private def conjugationNumerator (f : GroundMap B C) (g : GroundMap C B) :
    ↥(simpleOrder B) →+ ↥(simpleOrder C) :=
  let T := CMBasePoint L
  AddMonoidHom.mk' (fun x => ⟨(f.app T).comp (x.val.comp (g.app T)), by
    obtain ⟨u, hu⟩ := x.property
    exact ⟨f.comp (u.comp g), congrArg (fun z : AddMonoid.End (B.sections T) =>
      (f.app T).comp (z.comp (g.app T))) hu⟩⟩) (by
      intro x y
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro a
      exact map_add (f.app T) (x.val (g.app T a)) (y.val (g.app T a)))

/-- The two quasi-inverse identities give a unital ring homomorphism
by sending an endomorphism x to the image of f x g divided by n. -/
theorem simpleOrder_conjugation (f : GroundMap B C) (g : GroundMap C B)
    {n : ℕ} (hn : 0 < n) (hgf : g.comp f = GroundMap.times B n)
    (hfg : f.comp g = GroundMap.times C n) {R : Type} [Ring R] [Algebra ℚ R]
    (ι : ↥(simpleOrder C) →+* R) : Nonempty (↥(simpleOrder B) →+* R) := by
  let T := CMBasePoint L
  have eval (u : simpleOrder C) (a : C.sections T) :
      (n • u).val a = n • u.val a :=
    map_nsmul (AddMonoidHom.mk' (fun v : simpleOrder C => v.val a) (fun _ _ => rfl)) n u
  refine normalizeConjugation hn ι (conjugationNumerator f g) ?_ ?_
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    exact (congrArg (fun u : GroundMap C C => u.app T a) hfg).trans (eval 1 a).symm
  · intro x y
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    let b := y.val (g.app T a)
    have hg : g.app T (f.app T b) = n • b :=
      congrArg (fun u : GroundMap B B => u.app T b) hgf
    exact ((congrArg ((f.app T).comp x.val) hg).trans
      (map_nsmul ((f.app T).comp x.val) n b)).trans
      (eval (conjugationNumerator f g (x * y)) a).symm

end Q473.ModelBridge
