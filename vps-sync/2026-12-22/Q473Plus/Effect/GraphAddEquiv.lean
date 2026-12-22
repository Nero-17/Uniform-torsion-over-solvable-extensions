import Mathlib
namespace Q473Plus.Effect.Atlas.Query

variable {A B P Q : Type*} [AddGroup A] [AddGroup B]

/-- Transport a group law through the equivalence of its point graphs. -/
def graphAddEquiv (src : A ≃ P) (dst : B ≃ Q) (points : P ≃ Q)
    (G : P → P → P → Prop) (H : Q → Q → Q → Prop)
    (source : ∀ a b c, G (src a) (src b) (src c) ↔ a + b = c)
    (target : ∀ a b c, H (dst a) (dst b) (dst c) ↔ a + b = c)
    (intertwine : ∀ x y z, G x y z ↔ H (points x) (points y) (points z)) :
    A ≃+ B where
  toEquiv := (src.trans points).trans dst.symm
  map_add' := by
    intro a b
    change dst.symm (points (src (a + b))) =
      dst.symm (points (src a)) + dst.symm (points (src b))
    symm
    apply (target _ _ _).mp
    simp only [Equiv.apply_symm_apply]
    exact (intertwine _ _ _).mp ((source a b (a + b)).mpr rfl)

theorem graphAddEquiv_points (src : A ≃ P) (dst : B ≃ Q) (points : P ≃ Q)
    (G : P → P → P → Prop) (H : Q → Q → Q → Prop)
    (source : ∀ a b c, G (src a) (src b) (src c) ↔ a + b = c)
    (target : ∀ a b c, H (dst a) (dst b) (dst c) ↔ a + b = c)
    (intertwine : ∀ x y z, G x y z ↔ H (points x) (points y) (points z))
    (a : A) :
    dst (graphAddEquiv src dst points G H source target intertwine a) = points (src a) :=
  dst.apply_symm_apply _

theorem graphAddEquiv_inverse (src : A ≃ P) (dst : B ≃ Q) (points : P ≃ Q)
    (G : P → P → P → Prop) (H : Q → Q → Q → Prop)
    (source : ∀ a b c, G (src a) (src b) (src c) ↔ a + b = c)
    (target : ∀ a b c, H (dst a) (dst b) (dst c) ↔ a + b = c)
    (intertwine : ∀ x y z, G x y z ↔ H (points x) (points y) (points z))
    (a b : B) :
    let e := graphAddEquiv src dst points G H source target intertwine
    e.symm (a + b) = e.symm a + e.symm b :=
  map_add (graphAddEquiv src dst points G H source target intertwine).symm a b

end Q473Plus.Effect.Atlas.Query

