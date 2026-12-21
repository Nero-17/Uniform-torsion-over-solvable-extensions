import TateGeo139

namespace Q473Plus.Effect.RankTables

variable {G X Y B : Type*} [Group G]

theorem rightTorsorBijective80F5 (r : X → G → X) (t : Y → G → Y)
    (x : X) (f : X → Y) (hx : Function.Bijective (r x))
    (hy : Function.Bijective (t (f x))) (hf : ∀ a g, f (r a g) = t (f a) g) :
    Function.Bijective f := by
  constructor
  · intro a b hab
    obtain ⟨g, rfl⟩ := hx.2 a
    obtain ⟨h, rfl⟩ := hx.2 b
    rw [hf, hf] at hab
    exact congrArg (r x) (hy.1 hab)
  · intro y
    obtain ⟨g, hg⟩ := hy.2 y
    exact ⟨r x g, (hf x g).trans hg⟩

noncomputable def quotientFiber80F5 (q : Y → B) (b : B)
    (r : X → G → X) (t : Y → G → Y) (stable : ∀ y g, q (t y g) = q y)
    (x : X) (f : X → Y) (liesOver : ∀ a, q (f a) = b)
    (hx : Function.Bijective (r x))
    (hy : Function.Bijective (fun g : G =>
      (⟨t (f x) g, (stable (f x) g).trans (liesOver x)⟩ : {y : Y // q y = b})))
    (hf : ∀ a g, f (r a g) = t (f a) g) :
    X ≃ {y : Y // q y = b} :=
  Equiv.ofBijective (fun a => ⟨f a, liesOver a⟩)
    (rightTorsorBijective80F5 r
      (fun (y : {y : Y // q y = b}) g => ⟨t y.val g, (stable y.val g).trans y.property⟩)
      x (fun a => ⟨f a, liesOver a⟩) hx hy (fun a g => Subtype.ext (hf a g)))

end Q473Plus.Effect.RankTables

