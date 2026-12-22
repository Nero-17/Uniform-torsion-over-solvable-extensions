import HilbertMarkLegal

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r m N : ℕ} [NeZero N]

structure HilbertConeMark (P : Query K (Fin r)) (G : Query K (Fin 3 × Fin r))
    (origin : Fin r → Fin n) (mark : Fin (m+m) → Fin r → Fin n)
    (z : Fin (m+m) → Fin (m+m) → K) (A : Fin (m+m) → Fin r → Fin r → Fin n)
    (level : ℕ) [NeZero level] (x : Fin n → L) where
  S : Set (Fin r → L)
  [ag : AddCommGroup S]
  points : ∀ v, v ∈ S ↔ normalized v ∧ Query.holds (id : K → K) P v
  graph : ∀ a b d : S, Query.holds (id : K → K) G (triple a.val b.val d.val) ↔ a + b = d
  ζ : L
  w : torsionPoints level S →+ torsionPoints level S →+ ZMod level
  b : Fin (m+m) → torsionPoints level S
  zero : x ∘ origin = (0 : S).val
  coords : ∀ i, x ∘ mark i = (b i).val.val
  pair : ∀ i j, w (b i) (b j) = symplecticEntry level i j
  std : ∀ i j, algebraMap K L (z i j) = standardPowers ζ level i j
  U : Fin (m+m) → Matrix (Fin r) (Fin r) L
  entries : ∀ i, (Matrix.of fun a d => x (A i a d)) = U i
  comm : ∀ i j, U i * U j = (ζ ^ (w (b i) (b j)).val)^2 • (U j * U i)

theorem hilbertConeLegal {I : Type} {arity : I → Type}
    {admissible : (∀ i, Set (arity i → Fin r → L)) → Prop}
    (code : {s // admissible s} ↪ (Fin n → L))
    (rest : Query K (Fin n)) (P : Query K (Fin r)) (G : Query K (Fin 3 × Fin r))
    (origin : Fin r → Fin n) (mark : Fin (m+m) → Fin r → Fin n)
    (z : Fin (m+m) → Fin (m+m) → K) (A : Fin (m+m) → Fin r → Fin r → Fin n)
    (geometry : ∀ s, HilbertConeMark P G origin mark z A N (code s))
    (other : ∀ s, Query.holds (id : K → K) rest (code s)) :
    ∀ s, Query.holds (id : K → K) (hilbertMarkValid 1 rest P G N origin mark z A) (code s) := by
  intro s
  let d := geometry s
  letI := d.ag
  exact (hilbertMarkLegal 1 rest P G origin mark id d.S d.points d.graph
    (code s) d.ζ d.w d.b d.zero d.coords d.pair z d.std A d.U d.entries d.comm).mpr (other s)

#print axioms hilbertConeLegal
end Q473Plus.Effect.Payload
