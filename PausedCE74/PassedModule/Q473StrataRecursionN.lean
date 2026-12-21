import AtlasStrat23FibreDrop
import Q473StrataInterfacesL
import Q473StrataRecursionH
import CommonStageTableDrops
namespace Q473Plus.Effect.FiniteProof
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Strat22
open Project19 Atlas Atlas.Query IntermediateField Lift19 Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open TopologicalSpace
open scoped ENat
private theorem recursionVoidDimensionN (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    topologicalKrullDim X < (↑(0 : ℕ) : WithBot ℕ∞) := by
  letI : IsEmpty (IrreducibleCloseds X) := ⟨fun t => by
    obtain ⟨x,_⟩ := t.isIrreducible.1
    exact isEmptyElim x⟩
  unfold topologicalKrullDim
  simp [Order.krullDim]

private theorem zeroFibreLexN (u v : ℕ × ℕ) (hu : u.1 ≤ 0) :
    Prod.Lex (· < ·) (· < ·) u v ↔ (0 < v.1 ∨ u.2 < v.2) := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  change i ≤ 0 at hu
  have hi : i = 0 := Nat.eq_zero_of_le_zero hu
  subst i
  constructor
  · intro h
    cases h with
    | left _ _ h => exact Or.inl h
    | right _ h => exact Or.inr h
  · rintro (h | h)
    · exact Prod.Lex.left _ _ h
    · cases k with
      | zero => exact Prod.Lex.right _ h
      | succ k => exact Prod.Lex.left _ _ (Nat.succ_pos k)

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    {w : I → ℕ} (e : ∀ i, J i ≃ Fin (w i))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat23Support
local notation "tabOK" => (fun w : wideNode J D => Good (Strat23Support.tableFamily J F cs f N w))
local notation "tabRank" => (fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))
local notation "dispatchT" => (inputDispatch J E D (wideStart J))
local notation "readyT" => Preparation (rootCheck dispatchT (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) (geometricRules proj (read21 J F cs f N e z P rep))))
    (entryGood dispatchT tabOK) (entryRank dispatchT tabRank)

variable (a : wideTables J x)
variable {L : Type} [Ideal.IsPrime (equationIdeal21 J F cs f N e x a)] [Field L]
    [Algebra (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [IsFractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L]
set_option maxHeartbeats 9000000 in
theorem recursionSplitOrVoidN {C : Type} [Encodable C]
    (diagram : ∀ u : wideNode J D, wideNode J D → List (wideNode J D) → C → Diagram (F u.2.1))
    (trace : wideNode J D → wideNode J D → List (wideNode J D) → C → Bool)
    (decoder : proj = Project19.read (currentTest F z P rep (fun u : wideNode J D => u.2.1) diagram trace)) {K : Type} [Field K] [CharZero K] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) K] [IsFractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)) K]
    [Algebra K L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (parent : tabOK ⟨x,a⟩) : ∃ θ : algebraicClosure K L, K⟮θ⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ≠ 0 ∧ θ.val * algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) = algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        (let H := Strat23Support.tableFamily J F cs f N ⟨x,a.1,b :: a.2.1,a.2.2⟩
        ((Good H ∧ (∀ u ∈ H.base, ∀ v ∈ H.total, H.π v ≠ u) ∧
            (0 < (tabRank ⟨x,a⟩).1 ∨ (size H).2 < (tabRank ⟨x,a⟩).2)) ∨
          (∃ q : EquationCode (baseIndex x ⊕ pointIndex J x),
            tabOK ⟨x,a.1,q :: b :: a.2.1,a.2.2⟩ ∧
            tabOK ⟨x,a.1,b :: a.2.1,q :: a.2.2⟩ ∧
            (tabRank ⟨x,a.1,q :: b :: a.2.1,a.2.2⟩).2 < (tabRank ⟨x,a⟩).2 ∧
            (tabRank ⟨x,a.1,b :: a.2.1,q :: a.2.2⟩).1 < (tabRank ⟨x,a⟩).1)) →
        ∀ (cert : C) (base : wideNode J D) (fibres : List (wideNode J D)),
          trace ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ base fibres cert = true →
          (diagram ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ base fibres cert).tests.Valid fibres.length →
          ∀ (source : Ranked (F a.1)) (n : ℕ) (stage : Stage source n) (valid : stage.Valid),
          source.r ≤ (tabRank ⟨x,a⟩).1 →
          source.d ≤ (tabRank ⟨x,a⟩).2 →
          ChartBound (Strat23Support.tableFamily J F cs f N base)
            (stage.realizedBranch valid none).val.rank →
          (∀ y ∈ fibres, ∃ i : Fin n, ChartBound (Strat23Support.tableFamily J F cs f N y)
            (stage.realizedBranch valid (some i)).val.rank) →
          readyT (tabRank ⟨x,a⟩) (.inr ⟨x,a⟩)) := by
  obtain ⟨θ,gen,A,B,b,nz,rel,den,t,he,ho,j,d,readGraph,_⟩ :=
    rangeRead21 J F cs f N e x a z P rep (K := K) (L := L) hc
  refine ⟨θ,gen,A,B,b,nz,rel,den,t,he,ho,?_⟩
  intro H branches cert base fibres tr check source n stage valid hr hd bound lifts
  apply wideCut F J D cs f N eB eX z P rep (geometricRules proj (read21 J F cs f N e z P rep)) a b
  · rcases branches with ⟨ok,avoid,smaller⟩ | ⟨q,outside,inside,baseDrop,fibreDrop⟩
    · have hz : (size H).1 ≤ 0 := by
        apply leastFibreBound ok 0
        intro u hu
        letI : IsEmpty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {u})) :=
          ⟨fun v => avoid u hu v.val.val v.property v.val.property⟩
        exact recursionVoidDimensionN _
      exact .lower _ ok ((zeroFibreLexN (size H) (tabRank ⟨x,a⟩) hz).mpr smaller)
    · exact interfacesSplitSupport21 (F := F) (J := J) (D := D) (E := E)
        (cs := cs) (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P)
        (rep := rep) (cross := geometricRules proj (read21 J F cs f N e z P rep))
        (x := x) a.1 a.2.1 a.2.2 b q parent outside inside baseDrop fibreDrop
  apply readyLift readGraph
  have readProj : proj ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩
      (Encodable.encode (base,fibres,cert)) = some (base,fibres) := by
    rw [decoder]
    exact read_emit _ _ _ _ _ ((currentTest_spec F z P rep (fun u : wideNode J D => u.2.1)
      diagram trace _ base fibres cert).mpr ⟨tr,check⟩)
  obtain ⟨eq,bd,fd⟩ := stage.separateDrops valid
  apply readyProjection readProj
  · obtain ⟨g,u,v⟩ := bound.minimal
    refine .lower _ g ?_
    change Prod.Lex (· < ·) (· < ·) (size (Strat23Support.tableFamily J F cs f N base))
      (size (Strat23Support.tableFamily J F cs f N ⟨x,a⟩))
    have le := u.trans (eq.le.trans hr)
    have lt := lt_of_le_of_lt v (lt_of_lt_of_le bd hd)
    have lex : ∀ u v : ℕ × ℕ, u.1 ≤ v.1 → u.2 < v.2 → Prod.Lex (· < ·) (· < ·) u v := by
      rintro ⟨i,j⟩ ⟨k,l⟩ hik hjl
      change i ≤ k at hik
      rcases hik.eq_or_lt with equal | strict
      · subst k
        exact Prod.Lex.right _ hjl
      · exact Prod.Lex.left _ _ strict
    exact lex _ _ le lt
  · intro y hy
    obtain ⟨i,hi⟩ := lifts y hy
    obtain ⟨g,u,_⟩ := hi.minimal
    refine .lower _ g ?_
    exact Prod.Lex.left _ _ (lt_of_le_of_lt u (lt_of_lt_of_le (fd i) hr))
#print axioms recursionSplitOrVoidN
end Q473Plus.Effect.FiniteProof