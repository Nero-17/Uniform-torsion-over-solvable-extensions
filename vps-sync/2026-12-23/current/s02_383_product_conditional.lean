import Mathlib

namespace Q473Plus.ProductDepth383

variable {G : Type*} [AddCommGroup G]

/-- The two leaves evaluate at the two logarithms. -/
inductive Word (br : G → G → G) (x y : G) : ℤ → G → Prop
  | leftLeaf : Word br x y 1 x
  | rightLeaf : Word br x y 1 y
  | node {i j : ℤ} {u v : G} :
      Word br x y i u → Word br x y j v → Word br x y (i+j) (br u v)

theorem word_depth {br : G → G → G} {x y : G}
    (F : ℤ → AddSubgroup G) (d b : ℤ)
    (hx : x ∈ F (2*d-b)) (hy : y ∈ F (2*d-b))
    (loss : ∀ (i j : ℤ) (u v : G), u ∈ F i → v ∈ F j → br u v ∈ F (i+j-b))
    {q : ℤ} {z : G} (w : Word br x y q z) :
    z ∈ F (q*(2*d-b)-(q-1)*b) := by
  induction w with
  | leftLeaf => simpa using hx
  | rightLeaf => simpa using hy
  | @node i j u v _ _ hu hv =>
    convert loss _ _ u v hu hv using 1 <;> ring_nf

theorem floor_bound (q d b : ℤ) (hq : 2 ≤ q) (hd : 2*b+3 ≤ 2*d) :
    4*d-6-3*b ≤ q*(2*d-b)-3*q-(q-1)*b := by
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)]

/-- The index may distinguish several monomials of the same degree.
The convergence and coefficient loss are supplied by the logarithm estimate. -/
theorem product_error [TopologicalSpace G] {ι : Type*}
    (F : ℤ → AddSubgroup G) (anti : Antitone F) (d b : ℤ)
    (hd : 2*b+3 ≤ 2*d) (closed : IsClosed (F (4*d-6-3*b) : Set G))
    (br : G → G → G) (x y : G)
    (hx : x ∈ F (2*d-b)) (hy : y ∈ F (2*d-b))
    (loss : ∀ (i j : ℤ) (u v : G), u ∈ F i → v ∈ F j → br u v ∈ F (i+j-b))
    (q : ι → ℤ) (hq : ∀ i, 2 ≤ q i) (z : ι → G)
    (word : ∀ i, Word br x y (q i) (z i))
    (coeff : ι → G → G)
    (cost : ∀ (i : ι) (m : ℤ) (u : G), u ∈ F m → coeff i u ∈ F (m-3*q i))
    {err : G} (sum : HasSum (fun i => coeff i (z i)) err) :
    err ∈ F (4*d-6-3*b) := by
  have term (i : ι) : coeff i (z i) ∈ F (4*d-6-3*b) := by
    have bound := floor_bound (q i) d b (hq i) hd
    have le : 4*d-6-3*b ≤ q i*(2*d-b)-(q i-1)*b-3*q i := by
      linarith only [bound]
    exact anti le (cost i _ _ (word_depth F d b hx hy loss (word i)))
  apply closed.mem_of_tendsto sum
  exact Filter.Eventually.of_forall fun s =>
    (F (4*d-6-3*b)).sum_mem fun i _ => term i

#print axioms product_error
end Q473Plus.ProductDepth383
