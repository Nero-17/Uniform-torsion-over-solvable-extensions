import HilbertConeFamily
import HilbertTriplePush
import HilbertLineMatch
import HilbertPointMatch
import HilbertPointBijective

namespace Q473Plus.HilbertConeGraph
open Q473Plus.Effect.Payload

variable {K V W A B M : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup A] [AddCommGroup B]

theorem reconstruct (p : A → V) (q : B → W) (T : V ≃ₗ[K] W)
    (m : M → A) (n : M → B)
    (nz : ∀ x, p x ≠ 0)
    (sp : ∀ x y : A, ∀ a b : K, a ≠ 0 → a • p x = b • p y → x = y)
    (sq : ∀ x y : B, ∀ a b : K, a ≠ 0 → a • q x = b • q y → x = y)
    (h : hilbertPush (fun v => T v) (family K p m) = family K q n) :
    ∃ f : A ≃+ B, (∀ x, ∃ a : K, a ≠ 0 ∧ T (p x) = a • q (f x)) ∧
      ∀ i, f (m i) = n i := by
  have hc := congrFun h (.carrier)
  obtain ⟨f,pts⟩ := point_match p q T nz hc
  have bij := point_bijective p q T f pts sp sq hc
  have hg := triple_push p q T (congrFun h (.add))
  let e : A ≃+ B := {
    toEquiv := Equiv.ofBijective f bij
    map_add' := preserves_add p q T f pts sq hg }
  exact ⟨e, pts, fun i => line_match p q T f pts sq (m i) (n i) (congrFun h (.mark i))⟩

#print axioms reconstruct
end Q473Plus.HilbertConeGraph
