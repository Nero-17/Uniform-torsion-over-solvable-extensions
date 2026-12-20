import HilbertAtlasCode
import HilbertPointEquality

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A single embedding and homogeneous representatives of its geometric points.
The partial decoder need only evaluate nonzero multiples of these representatives. -/
structure HilbertParameterCode (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (L : Type) [Field L] [Algebra K L] (m : ℕ) where
  P : Scheme.{0}
  g : X ⟶ P
  mono : Mono (prod.lift p g)
  homogeneous : markedPoints p L → Fin m → L
  pivot : markedPoints p L → Fin m
  nonzero : ∀ x, homogeneous x (pivot x) ≠ 0
  decode : (Fin m → L) → Option (Spec (.of L) ⟶ P)
  evaluate : ∀ x (t : L), t ≠ 0 →
    decode (fun i => homogeneous x i * t) = some (x.val ≫ g)

namespace HilbertParameterCode
variable {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {L : Type} [Field L] [Algebra K L] {m : ℕ}
    (w : HilbertParameterCode U p L m)

noncomputable def encode (x : markedPoints p L) : Fin m → L :=
  fun i => w.homogeneous x i * (w.homogeneous x (w.pivot x))⁻¹

theorem normalized (x : markedPoints p L) : w.encode x (w.pivot x) = 1 :=
  mul_inv_cancel₀ (w.nonzero x)

theorem readback (x : markedPoints p L) :
    w.decode (w.encode x) = some (x.val ≫ w.g) :=
  w.evaluate x _ (inv_ne_zero (w.nonzero x))

theorem injective : Function.Injective w.encode := by
  intro x y h
  haveI : Mono (prod.lift p w.g) := w.mono
  apply Subtype.ext
  apply (cancel_mono (prod.lift p w.g)).mp
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst] using
      (show x.val ≫ p = y.val ≫ p from x.property.trans y.property.symm)
  · have he := Option.some.inj ((w.readback x).symm.trans
      ((congrArg w.decode h).trans (w.readback y)))
    simpa only [Category.assoc, prod.lift_snd] using he

noncomputable def localCode (a : hilbertChartPoints U p L) : Fin m → L :=
  w.encode (chartImage U p a)

theorem overlap (a b : hilbertChartPoints U p L) :
    w.localCode a = w.localCode b ↔ a.2.val ≫ U.f a.1 = b.2.val ≫ U.f b.1 := by
  constructor
  · intro h
    exact congrArg (fun x : markedPoints p L => x.val)
      (w.injective (a₁ := chartImage U p a) (a₂ := chartImage U p b) h)
  · intro h
    exact congrArg w.encode (show chartImage U p a = chartImage U p b from Subtype.ext h)

theorem cover {test : (Fin m → L) → Prop}
    (image : ∀ x, test x → ∃ y, w.encode y = x) :
    ∀ x, test x → ∃ a, w.localCode a = x := by
  intro x hx
  obtain ⟨y, rfl⟩ := image x hx
  obtain ⟨a, ha⟩ := hilbert_chart_surjective U p L y
  exact ⟨a, congrArg w.encode ha⟩

end HilbertParameterCode
end Q473Plus.Effect.Payload
