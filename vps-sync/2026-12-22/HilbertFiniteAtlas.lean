import HilbertAffineSum
import HilbertRecognize
import HilbertPointBound

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial

theorem recognize_affine_count {K R : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) [Fintype U.I₀] (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    {n : ℕ} (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (D : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit D = true)
    (interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q f c valid orbit D L))
    {degree : ℕ}
    (A : U.I₀ → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    (j : ∀ i, U.X i ⟶ Spec (.of (A i))) [∀ i, Mono (j i)]
    (overK : ∀ i, j i ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A i))) = U.f i ≫ p)
    (r : U.I₀ → ℕ) (x : ∀ i, Fin (r i) → A i)
    (full : ∀ i, Algebra.adjoin K (Set.range (x i)) = ⊤)
    (eqns : ∀ i, Finset (MvPolynomial (Fin (r i)) K))
    (vanish : ∀ i, ∀ e ∈ eqns i, aeval (x i) e = 0)
    (bound : U.I₀ → ℕ)
    (count : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ degree → ∀ i,
      Finite {z : Fin (r i) → L // ∀ e ∈ eqns i, aeval z e = 0} ∧
        Nat.card {z : Fin (r i) → L // ∀ e ∈ eqns i, aeval z e = 0} ≤ bound i) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ ∑ i, bound i := by
  obtain ⟨g,hg,base,iso⟩ := recognize_hilbert_atlas U p q refs f mapBase c one solve
    correct valid orbit D ok interp
  refine ⟨g,hg,base,iso,?_⟩
  intro L _ _ _ hL
  apply hilbert_points_bound g base
  apply hilbert_affine_sum U p L A j overK r x full bound
  intro i
  let E : {z : Fin (r i) → L // hilbertKernelEquations K (x i) z} ↪
      {z : Fin (r i) → L // ∀ e ∈ eqns i, aeval z e = 0} :=
    ⟨fun z => ⟨z.val, fun e he => z.property e (RingHom.mem_ker.mpr (vanish i e he))⟩,
      fun _ _ h => Subtype.ext (congrArg
        (fun w : {z : Fin (r i) → L // ∀ e ∈ eqns i, aeval z e = 0} => w.val) h)⟩
  obtain ⟨fin,le⟩ := count L hL i
  letI := Finite.of_injective E E.injective
  exact ⟨by assumption,(Nat.card_le_card_of_injective E E.injective).trans le⟩

end Q473Plus.Effect.Payload
