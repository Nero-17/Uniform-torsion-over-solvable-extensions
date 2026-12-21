import Mathlib

namespace Q473Plus.Cad.Fiber6

variable {M G L Γ : Type*} [Group G] [MulAction G M]

def diagonal (M G L : Type*) [Group G] [MulAction G M] :
    Setoid (M × (G → L)) where
  r x y := ∃ g : G, g • x.1 = y.1 ∧ ∀ i : G, x.2 (i * g) = y.2 i
  iseqv := by
    constructor
    · intro x
      exact ⟨1, one_smul G _, fun i => by rw [mul_one]⟩
    · rintro x y ⟨g, hg, hw⟩
      refine ⟨g⁻¹, ?_, ?_⟩
      · rw [← hg, inv_smul_smul]
      · intro i
        rw [← hw, mul_assoc, inv_mul_cancel, mul_one]
    · rintro x y z ⟨g, hg, hv⟩ ⟨h, hh, hw⟩
      refine ⟨h * g, ?_, ?_⟩
      · rw [mul_smul, hg, hh]
      · intro i
        rw [← mul_assoc, hv, hw]

def orbit (m : M) (w : G → L) : Quotient (diagonal M G L) :=
  Quotient.mk _ (m, w)

/-- Every marking admits exactly one representative of this orbit.
The inverse of the projection is the graph of the given frame. -/
theorem reconstruct [Group Γ] [MulAction Γ M] [MulAction Γ L]
    (free : ∀ (n : M) (g : G), g • n = n → g = 1)
    (trans : ∀ m n : M, ∃ g : G, g • m = n)
    (v : M → G → L)
    (shift : ∀ (g : G) (n : M) (i : G), v (g • n) i = v n (i * g))
    (gal : ∀ (σ : Γ) (n : M) (i : G), v (σ • n) i = σ • v n i)
    (m : M) :
    ∃! s : ∀ n : M, {w : G → L // orbit n w = orbit m (v m)},
      (∀ (σ : Γ) (n : M) (i : G), (s (σ • n)).val i = σ • (s n).val i) ∧
      (∀ (g : G) (n : M) (i : G), (s (g • n)).val i = (s n).val (i * g)) := by
  have same (n : M) : orbit n (v n) = orbit m (v m) := by
    obtain ⟨g, hg⟩ := trans n m
    apply Quotient.sound
    exact ⟨g, hg, fun i => (shift g n i).symm.trans
      (congrArg (fun a => v a i) hg)⟩
  refine ⟨fun n => ⟨v n, same n⟩, ⟨gal, shift⟩, ?_⟩
  intro t _
  funext n
  apply Subtype.ext
  have eqn : orbit n (t n).val = orbit n (v n) :=
    (t n).property.trans (same n).symm
  have rel : ∃ g : G, g • n = n ∧ ∀ i : G, (t n).val (i * g) = v n i :=
    Quotient.exact eqn
  obtain ⟨g, hg, hw⟩ := rel
  have gone := free n g hg
  subst g
  funext i
  simpa only [mul_one] using hw i

end Q473Plus.Cad.Fiber6

