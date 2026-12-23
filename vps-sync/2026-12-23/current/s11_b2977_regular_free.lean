import Mathlib

noncomputable section
namespace Q473.RegularFree2977
open MvPolynomial

variable {F : Type*} [Group F]

def differences (g : F) : Set (MvPolynomial F ℚ) :=
  Set.range fun i : F => X (g⁻¹ * i) - X i

/-- The zero locus of the generators equals that of their ideal. -/
def freeOpen (F : Type*) [Group F] : Set (PrimeSpectrum (MvPolynomial F ℚ)) :=
  (⋃ g : {g : F // g ≠ 1}, PrimeSpectrum.zeroLocus (differences g.val))ᶜ

theorem open_free [Finite F] : IsOpen (freeOpen F) := by
  unfold freeOpen
  rw [isOpen_compl_iff]
  apply isClosed_iUnion_of_finite
  intro g
  exact PrimeSpectrum.isClosed_zeroLocus _

variable {K : Type*} [Field K] [Algebra ℚ K]

def point (v : F → K) : PrimeSpectrum (MvPolynomial F ℚ) :=
  let e : MvPolynomial F ℚ →+* K := (aeval v).toRingHom
  ⟨RingHom.ker e, RingHom.ker_isPrime e⟩

def translate (g : F) (v : F → K) : F → K := fun i => v (g⁻¹ * i)

theorem fixed_iff (v : F → K) (g : F) :
    point v ∈ PrimeSpectrum.zeroLocus (differences g) ↔ translate g v = v := by
  have eval_diff (i : F) :
      (X (g⁻¹ * i) - X i : MvPolynomial F ℚ) ∈ (point v).asIdeal ↔
        translate g v i = v i := by
    change (aeval v : MvPolynomial F ℚ →ₐ[ℚ] K) (X (g⁻¹ * i) - X i) = 0 ↔ _
    simp [translate, sub_eq_zero]
  constructor
  · intro h
    funext i
    exact (eval_diff i).mp (h (Set.mem_range_self i))
  · intro h
    intro f hf
    obtain ⟨i, rfl⟩ := hf
    exact (eval_diff i).mpr (congrFun h i)

theorem mem_free_iff (v : F → K) :
    point v ∈ freeOpen F ↔ ∀ g : F, translate g v = v → g = 1 := by
  constructor
  · intro h g hg
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨⟨g, hn⟩, (fixed_iff v g).mpr hg⟩)
  · intro h hm
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hm
    exact g.property (h g.val ((fixed_iff v g.val).mp hg))

theorem free_nonempty : (freeOpen F).Nonempty := by
  classical
  let v : F → ℚ := fun i => if i = 1 then 1 else 0
  refine ⟨point v, (mem_free_iff v).mpr ?_⟩
  intro g hg
  by_contra hn
  have h := congrFun hg g
  simp [translate, v, hn] at h

end Q473.RegularFree2977
