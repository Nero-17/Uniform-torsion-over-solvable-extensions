import HilbertScopedFamily
import HilbertFullMark

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r m N : ℕ} [NeZero N]

structure HilbertMarkInput (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    {n : ℕ} (x : Fin n → L) (r m N : ℕ) [NeZero N] where
  P : Query K (Fin r)
  G : Query K (Fin 3 × Fin r)
  origin : Fin r → Fin n
  mark : Fin (m+m) → Fin r → Fin n
  S : Set (Fin r → L)
  [ag : AddCommGroup S]
  points : ∀ v, v ∈ S ↔ normalized v ∧ Query.holds (id : K → K) P v
  graph : ∀ a b d : S, Query.holds (id : K → K) G (triple a.val b.val d.val) ↔ a + b = d
  odd : Odd N
  ζ : L
  primitive : IsPrimitiveRoot ζ N
  w : torsionPoints N S →+ torsionPoints N S →+ ZMod N
  card : Nat.card (torsionPoints N S) = N ^ (m+m)
  z : Fin (m+m) → Fin (m+m) → K
  std : ∀ i j, algebraMap K L (z i j) = standardPowers ζ N i j
  A : Fin (m+m) → Fin r → Fin r → Fin n
  U : Fin (m+m) → Matrix (Fin r) (Fin r) L
  entries : ∀ i, (Matrix.of fun a b => x (A i a b)) = U i
  nz : ∀ i j, U j * U i ≠ 0
  comm : ∀ b : Fin (m+m) → torsionPoints N S, (∀ i, x ∘ mark i = (b i).val.val) →
    ∀ i j, U i * U j = (ζ ^ (w (b i) (b j)).val)^2 • (U j * U i)
  tests : Query.holds (id : K → K) (markedTorsion 1 P G N origin mark) x ∧
    ∀ i j, (thetaTest 1 (z i j) (A i) (A j)).holds (id : K → K) x

variable {x : Fin n → L}

def HilbertMarkInput.Full (d : HilbertMarkInput K x r m N) : Prop :=
  letI := d.ag
  x ∘ d.origin = (0 : d.S).val ∧
  ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N d.S,
    (∀ i, x ∘ d.mark i = (e (Pi.single i 1)).val.val) ∧
    (∀ i j, d.w (e (Pi.single i 1)) (e (Pi.single j 1)) = symplecticEntry N i j) ∧
    ∀ u v, d.w (e u) (e v) = ∑ i, u i * (∑ j, v j * symplecticEntry N i j)

theorem HilbertMarkInput.full (d : HilbertMarkInput K x r m N) : d.Full := by
  letI := d.ag
  exact (hilbertFullMark 1 d.P d.G d.origin d.mark id d.S d.points d.graph x
    d.odd d.ζ d.primitive d.w d.card d.z d.std d.A d.U d.entries d.nz d.comm).mp d.tests

noncomputable def hilbertMarkedDecode {Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (valid : Query K (Fin n))
    (read : ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      HilbertMarkInput K z.val r m N)
    (build : ∀ z, (read z).Full →
      H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    {x : Fin n → L // Query.holds (id : K → K) valid x} →
      H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  fun z => build z (read z).full

end Q473Plus.Effect.Payload

