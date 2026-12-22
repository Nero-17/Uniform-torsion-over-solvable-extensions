import Q473Plus.Effect.BaseChangeRank
import Q473Plus.Effect.ClosedOverOpen
import Q473Plus.Effect.RealizedDirect
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K]
set_option maxHeartbeats 1800000
noncomputable def Stage.realizedBranch {a : Ranked K} {n : ℕ} (s : Stage a n) (h : s.Valid) :
    Option (Fin n) → Smaller rank a
  | none => by
    letI := h.irrBase
    exact a.reducedBaseChild s.V a.d.pred h.hd h.dim (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
  | some i => actualSmaller (s.branch h (some i))
      (h.op i.val i.isLt.le).1 (h.op _ i.isLt).1.isClosed_compl

variable [Encodable K] [DecidableEq K] (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
noncomputable def rebuilt (a : Ranked K) (n u : ℕ) (j : Option (Fin n)) : Ranked K :=
  if ok : atlasTest A a n u = true then
    ((atlasStage A a n u).realizedBranch (atlasStage_sound A a n u ok) j).val else a

theorem rebuilt_spec (a : Ranked K) (n u : ℕ) (ok : atlasTest A a n u = true) :
    (∀ j, Prod.Lex (· < ·) (· < ·) (rebuilt A a n u j).rank a.rank) ∧
    (∀ k, (a.family.powers.basePart (atlasStage A a n u).V).occurs k →
      (rebuilt A a n u none).family.occurs k) ∧
    ∀ i : Fin n, ∀ k, (a.family.powers.fibrePart (atlasStage A a n u).V i.val).occurs k →
      (rebuilt A a n u (some i)).family.occurs k := by
  simp only [rebuilt,ok,↓reduceDIte]
  let s := atlasStage A a n u
  have h : s.Valid := atlasStage_sound A a n u ok
  refine ⟨fun j => (s.realizedBranch h j).property,?_,?_⟩
  · letI := h.irrBase
    exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
  · intro i
    exact actualSmaller_occurs (s.branch h (some i)) (h.op i.val i.isLt.le).1
      (h.op _ i.isLt).1.isClosed_compl
#print axioms rebuilt_spec
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
