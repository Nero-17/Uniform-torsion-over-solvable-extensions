import Q473Plus.Effect.OrbitCoordinateModel
namespace Q473Plus.Effect.Atlas
variable {k Y P X U : Type} [Field k] [AddCommGroup U] [Module k U]
theorem frame_encode (embed : Y → (U ≃ₗ[k] U) → P)
    {valid : P → Prop} {image : X → Prop} {orbit : P → P → Prop} {rel : P → X → Prop}
    (ok : OrbitChecks valid image orbit rel)
    (change : ∀ y f (g : U ≃ₗ[k] U), orbit (embed y f) (embed y (f.trans g)))
    (recover : ∀ y f q, orbit (embed y f) q → ∃ g : U ≃ₗ[k] U, embed y (f.trans g) = q)
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (hv : ∀ x, valid x ↔ ∃ y f, embed y f = x) :
    ∃ encode : Y → X, Function.Injective encode ∧
      (∀ x, image x ↔ x ∈ Set.range encode) ∧
      ∀ q x, rel q x ↔ framed (V := fun _ => U) embed encode q x := by
  let e := LinearEquiv.refl k U
  choose encode h using fun y => ok.full _ ((hv _).mpr ⟨y,e,rfl⟩)
  have all (y : Y) (f : U ≃ₗ[k] U) : rel (embed y f) (encode y) := by
    simpa [e] using ok.transport _ _ _ (h y) (change y e f)
  refine ⟨encode,?_,?_,?_⟩
  · intro y z he
    obtain ⟨g,hg⟩ := recover y e _ ((ok.separates _ _ _ _ (h y) (h z)).mp he)
    exact forget y z _ _ hg
  · intro x
    constructor
    · intro hx
      obtain ⟨q,hq⟩ := ok.covered x hx
      obtain ⟨y,f,rfl⟩ := (hv q).mp (ok.source _ _ hq)
      exact ⟨y,ok.single _ _ _ (all y f) hq⟩
    · rintro ⟨y,rfl⟩
      exact ok.target _ _ (h y)
  · intro q x
    constructor
    · intro hx
      obtain ⟨y,f,rfl⟩ := (hv q).mp (ok.source _ _ hx)
      exact ⟨y,f,rfl,ok.single _ _ _ (all y f) hx⟩
    · rintro ⟨y,f,rfl,rfl⟩
      exact all y f
end Q473Plus.Effect.Atlas
