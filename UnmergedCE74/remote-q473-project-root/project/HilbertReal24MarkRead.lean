import HilbertMarkedDecode
import HilbertPreimmersion

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {n r m N : ℕ} [NeZero N]

noncomputable def HilbertMarkInput.read24 [NeZero r] (x : Fin n → L)
    (P : Query K (Fin r)) (G : Query K (Fin 3 × Fin r))
    (origin : Fin r → Fin n) (mark : Fin (m+m) → Fin r → Fin n)
    (S : Set (Fin r → L)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ Query.holds (id : K → K) P v)
    (graph : ∀ a b d : S, Query.holds (id : K → K) G (triple a.val b.val d.val) ↔ a + b = d)
    (odd : Odd N) (ζ : L) (primitive : IsPrimitiveRoot ζ N)
    (w : torsionPoints N S →+ torsionPoints N S →+ ZMod N)
    (card : Nat.card (torsionPoints N S) = N ^ (m+m))
    (z : Fin (m+m) → Fin (m+m) → K)
    (std : ∀ i j, algebraMap K L (z i j) = standardPowers ζ N i j)
    (A : Fin (m+m) → Fin r → Fin r → Fin n)
    (V : Fin (m+m) → Matrix (Fin r) (Fin r) L)
    (left : ∀ i, V i * (Matrix.of fun a b => x (A i a b)) = 1)
    (comm : ∀ b : Fin (m+m) → torsionPoints N S, (∀ i, x ∘ mark i = (b i).val.val) →
      ∀ i j, (Matrix.of fun a c => x (A i a c)) * (Matrix.of fun a c => x (A j a c)) =
        (ζ ^ (w (b i) (b j)).val)^2 •
        ((Matrix.of fun a c => x (A j a c)) * (Matrix.of fun a c => x (A i a c))))
    (tests : Query.holds (id : K → K) (markedTorsion 1 P G N origin mark) x ∧
      ∀ i j, (thetaTest 1 (z i j) (A i) (A j)).holds (id : K → K) x) :
    HilbertMarkInput K x r m N where
  P := P
  G := G
  origin := origin
  mark := mark
  S := S
  ag := inferInstance
  points := points
  graph := graph
  odd := odd
  ζ := ζ
  primitive := primitive
  w := w
  card := card
  z := z
  std := std
  A := A
  U := fun i => Matrix.of fun a b => x (A i a b)
  entries := fun _ => rfl
  nz := by
    intro i j h
    have hi := congrArg (fun M : Matrix (Fin r) (Fin r) L => V j * M) h
    rw [← mul_assoc, left j, one_mul, mul_zero] at hi
    have h1 := left i
    rw [hi, mul_zero] at h1
    exact zero_ne_one h1
  comm := comm
  tests := tests

theorem HilbertParameterCode.markRead24 {X : Scheme.{0}} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {b : ℕ} (w : HilbertParameterCode U p L b)
    [IsPreimmersion (prod.lift p w.g)] (valid : Query K (Fin n))
    (read : ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      HilbertMarkInput K z.val r m N)
    (code : ∀ z, (read z).Full → Fin b → L)
    (defined : ∀ z h, (w.decode (code z h)).isSome = true)
    (meet : ∀ z h t, w.decode (code z h) = Option.some t →
      Nonempty ↥(pullback (prod.lift p w.g)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) t))) :
    ∃ chart : ∀ z, (read z).Full → hilbertChartPoints U p L,
      ∀ z h, w.decode (code z h) =
        Option.some ((chart z h).2.val ≫ U.f (chart z h).1 ≫ w.g) := by
  let test := fun y => ∃ z h, code z h = y
  have recover := w.chartRecovery (test := test)
    (by rintro _ ⟨z,h,rfl⟩; exact defined z h)
    (by
      rintro _ ⟨z,h,rfl⟩ t ht
      exact HilbertParameterCode.preimmersionFibreIso _ _ (meet z h t ht))
  have each : ∀ z h, ∃ a : hilbertChartPoints U p L,
      w.decode (code z h) = Option.some (a.2.val ≫ U.f a.1 ≫ w.g) :=
    fun z h => recover _ ⟨z,h,rfl⟩
  choose chart spec using each
  exact ⟨chart,spec⟩

end Q473Plus.Effect.Payload
