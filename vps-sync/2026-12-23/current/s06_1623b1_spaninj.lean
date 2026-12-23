import Mathlib

namespace Q473.SpanInj1623

variable {n ι : Type*} {S : Submodule ℤ (Matrix n n ℤ)}

def embed (S : Submodule ℤ (Matrix n n ℤ)) : S →ₗ[ℤ] Matrix n n ℚ where
  toFun x := Matrix.of fun i j => ((x.val i j : ℤ) : ℚ)
  map_add' x y := by
    ext i j
    simp
  map_smul' z x := by
    ext i j
    simp [Matrix.smul_apply, zsmul_eq_mul]

theorem injective_embed : Function.Injective (embed S) := by
  intro x y h
  apply Subtype.ext
  ext i j
  have he : ((x.val i j : ℤ) : ℚ) = ((y.val i j : ℤ) : ℚ) :=
    congrArg (fun M : Matrix n n ℚ => M i j) h
  exact_mod_cast he

theorem independent (b : Module.Basis ι ℤ S) :
    LinearIndependent ℚ (fun i => embed S (b i)) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [linearIndependent_iff']
  intro s c hc i hi
  apply (linearIndependent_iff'.mp b.linearIndependent) s c _ i hi
  apply injective_embed
  rw [map_sum, map_zero]
  simpa only [map_smul] using hc

theorem coordinates_unique (b : Module.Basis ι ℤ S) (s : Finset ι)
    (a c : ι → ℚ)
    (h : ∑ i ∈ s, a i • embed S (b i) = ∑ i ∈ s, c i • embed S (b i)) :
    ∀ i ∈ s, a i = c i := by
  exact (linearIndependent_iff'ₛ.mp (independent b)) s a c h

end Q473.SpanInj1623
