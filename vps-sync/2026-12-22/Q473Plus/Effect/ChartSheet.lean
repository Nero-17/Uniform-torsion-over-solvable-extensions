import Q473Plus.Effect.SymbolicSurviving
import Q473Plus.Effect.JacobianTransition
namespace Q473Plus.Effect.Payload
open Atlas LineProjector Set
structure ChartSheet (K : Type) (n m : ℕ) where
  projector : Matrix (Fin n) (Fin n) (Formula K (Fin n))
  rows : Finset (Fin (Fintype.card (powersetCard (Fin n) m)))

namespace ChartSheet
variable {K : Type} [Field K] {n m : ℕ}

def ofMatrix (m : ℕ) (P : Matrix (Fin n) (Fin n) (Formula K (Fin n)))
    (test : Formula K (Fin n) → Bool) : ChartSheet K n m :=
  ⟨P,symbolicSurviving P (subsetRows n m) test⟩

def selected (S : ChartSheet K n m) (u : Fin S.rows.card) : Fin m → Fin n :=
  subsetRows n m ((S.rows.orderIsoOfFin rfl) u)

def cut (S : ChartSheet K n m) (u : Fin S.rows.card) : Formula K (Fin n) :=
  minorCode S.projector (S.selected u)

def transition (S T : ChartSheet K n m) (u : Fin S.rows.card) (v : Fin T.rows.card)
    (j : Fin n) : FractionPair K n :=
  projectiveChangeCode S.projector (S.selected u) (T.selected v) j

variable {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    [Encodable K] [DecidableEq K] [DecidableEq R] [Algebra.Smooth K R]
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)

def fromRing (m : ℕ) : ChartSheet K n m :=
  let t := domainTest x E rel
  ofMatrix m (jacobianCode x full E rel t.val t.property).val t.val

theorem rows_eq (m : ℕ) :
    (fromRing x full E rel m).rows =
      surviving (minorProjector (jacobianSearch x full E rel).val (subsetRows n m)) :=
  (symbolicChartList x full E rel (subsetRows n m)).property

def rowEquiv (m : ℕ) :
    Fin (fromRing x full E rel m).rows.card ≃
      surviving (minorProjector (jacobianSearch x full E rel).val (subsetRows n m)) :=
  ((fromRing x full E rel m).rows.orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => by rw [rows_eq])

theorem selected_eq (m : ℕ) (u : Fin (fromRing x full E rel m).rows.card) :
    (fromRing x full E rel m).selected u = subsetRows n m (rowEquiv x full E rel m u) := rfl

theorem cut_eval (m : ℕ) (u : Fin (fromRing x full E rel m).rows.card) :
    chartExpression x ((fromRing x full E rel m).cut u) =
      minorProjector (jacobianSearch x full E rel).val (subsetRows n m)
        (rowEquiv x full E rel m u) (rowEquiv x full E rel m u) := by
  let t := domainTest x E rel
  have ev : (fromRing x full E rel m).projector.map (chartExpression x) =
      (jacobianSearch x full E rel).val :=
    (jacobianCode x full E rel t.val t.property).property
  rw [cut,minorCode,detFormula_eval]
  let i := (rowEquiv x full E rel m u).val
  exact congrArg (fun P => minorProjector P (subsetRows n m) i i) ev

end ChartSheet
end Q473Plus.Effect.Payload
