import FiniteFrame53

namespace Q473Plus.Cad

variable {G M L : Type*} [Group G] [MulAction G M]

/-- Diagonal orbit in the right-translation coordinates of finiteFrame53. -/
def tate4Orbit (m : M) (v : G → L) : Set (M × (G → L)) :=
  {p | ∃ g : G, g • m = p.1 ∧ ∀ i, v (i * g) = p.2 i}

theorem tate4Diag (g : G) (m : M) (v : G → L) :
    tate4Orbit (g • m) (fun i => v (i * g)) = tate4Orbit m v := by
  ext p
  constructor
  · rintro ⟨h, hm, hv⟩
    exact ⟨h * g, by rw [mul_smul, hm], fun i => by
      rw [← mul_assoc]
      exact hv i⟩
  · rintro ⟨h, hm, hv⟩
    refine ⟨h * g⁻¹, ?_, ?_⟩
    · rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      exact hm
    · intro i
      change v ((i * (h * g⁻¹)) * g) = p.2 i
      rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
      exact hv i

theorem tate4OrbitFiber (m n : M) (v w : G → L)
    (regular : ∀ g : G, (∀ i, v (i * g) = v i) → g = 1) :
    tate4Orbit m v = tate4Orbit n w ↔
      ∃! g : G, g • m = n ∧ ∀ i, v (i * g) = w i := by
  constructor
  · intro eq
    have mem : (n, w) ∈ tate4Orbit m v := by
      rw [eq]
      exact ⟨1, one_smul G n, fun i => by simp⟩
    change ∃ g : G, g • m = n ∧ ∀ i, v (i * g) = w i at mem
    obtain ⟨g, hm, hv⟩ := mem
    refine ⟨g, ⟨hm, hv⟩, ?_⟩
    rintro h ⟨_, hw⟩
    have key : g⁻¹ * h = 1 := by
      apply regular
      intro i
      have e := (hw (i * g⁻¹)).trans (hv (i * g⁻¹)).symm
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using e
    exact (inv_mul_eq_one.mp key).symm
  · rintro ⟨g, ⟨hm, hv⟩, _⟩
    subst n
    have he : (fun i => v (i * g)) = w := funext hv
    rw [← he]
    exact (tate4Diag g m v).symm

end Q473Plus.Cad
