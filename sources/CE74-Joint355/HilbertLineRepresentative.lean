import HilbertConcreteParam
import HilbertGlobalImage

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X P : Scheme.{0}} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)} {m : ℕ}

def FirstUnit (x : Fin m → L) : Prop :=
  ∃ i, x i = 1 ∧ ∀ j, j < i → x j = 0

theorem firstCoordinate (v : Fin m → L) (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ∀ j, j < i → v j = 0 := by
  classical
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hv
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro j hj
  by_contra hne
  exact (not_le_of_gt hj) (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

noncomputable def firstLines (U : X.OpenCover.{0}) (g : X ⟶ P)
    (hg : Mono (prod.lift p g)) (v : markedPoints p L → Fin m → L)
    (hv : ∀ x, v x ≠ 0)
    (realize : Submodule L (Fin m → L) → Option (Spec (.of L) ⟶ P))
    (geom : ∀ x, realize (Submodule.span L {v x}) = some (x.val ≫ g)) :
    HilbertParameterCode U p L m :=
  ofLines U g hg v (fun x => (firstCoordinate _ (hv x)).choose)
    (fun x => (firstCoordinate _ (hv x)).choose_spec.1) realize geom

variable (w : HilbertParameterCode U p L m)

theorem image_firstUnit {test : (Fin m → L) → Prop}
    (first : ∀ y i, i < w.pivot y → w.homogeneous y i = 0)
    (unit : ∀ x, test x → FirstUnit x)
    (inverse : ∀ x, test x → ∃ a : hilbertChartPoints U p L,
      w.decode x = some (a.2.val ≫ U.f a.1 ≫ w.g))
    (minor : ∀ x, test x → ∀ y : markedPoints p L,
      w.decode x = some (y.val ≫ w.g) →
      ∀ i j, w.homogeneous y i * x j = x i * w.homogeneous y j) :
    ∀ x, test x → ∃ y, w.encode y = x := by
  apply w.image_of_chart_inverse inverse minor
  intro x hx y hy
  obtain ⟨i, hi, hz⟩ := unit x hx
  have he := minor x hx y hy (w.pivot y) i
  rw [hi, mul_one] at he
  rcases lt_trichotomy i (w.pivot y) with h | h | h
  · rw [first y i h, mul_zero] at he
    exact (w.nonzero y he).elim
  · exact h ▸ hi
  · rw [hz _ h, zero_mul] at he
    exact (w.nonzero y he).elim

theorem firstLines_normalized (U : X.OpenCover.{0}) (g : X ⟶ P)
    (hg : Mono (prod.lift p g)) (v : markedPoints p L → Fin m → L)
    (hv : ∀ x, v x ≠ 0)
    (realize : Submodule L (Fin m → L) → Option (Spec (.of L) ⟶ P))
    (geom : ∀ x, realize (Submodule.span L {v x}) = some (x.val ≫ g))
    (y : markedPoints p L) :
    FirstUnit ((firstLines U g hg v hv realize geom).encode y) := by
  let c := firstLines U g hg v hv realize geom
  refine ⟨c.pivot y, c.normalized y, ?_⟩
  intro j hj
  change v y j * (v y (c.pivot y))⁻¹ = 0
  rw [(firstCoordinate _ (hv y)).choose_spec.2 j hj, zero_mul]

end Q473Plus.Effect.Payload.HilbertParameterCode

