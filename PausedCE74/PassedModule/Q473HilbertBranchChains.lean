import Q473HilbertStrictClosure
import Q473HilbertBranchOrder
open TopologicalSpace Order
namespace Q473Plus.Effect.Payload

open AlgebraicGeometry CategoryTheory Topology

theorem hilbertBranchChains473 {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) [LocallyOfFiniteType g] (bij : Function.Bijective g)
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (rank : IrreducibleCloseds Y → Fin (d + 1)) (mono : StrictMono rank)
    (chains : ∀ W : irreducibleComponents X,
      ∃ chain : Fin (d + 1) → IrreducibleCloseds W.val, StrictMono chain) :
    IsIntegral X := by
  have bound : topologicalKrullDim Y ≤ d := by
    change (⨆ t : LTSeries (IrreducibleCloseds Y), (t.length : WithBot ℕ∞)) ≤ d
    refine iSup_le fun t => ?_
    have h := Fintype.card_le_of_injective (rank ∘ t.toFun)
      ((mono.comp t.strictMono).injective)
    simp only [Fintype.card_fin] at h
    exact_mod_cast Nat.le_of_succ_le_succ h
  apply hilbert_integral_of_generic_images g bij
  intro W
  let w := (genericPoints.ofComponent W).val
  have hw : IsGenericPoint w W.val := genericPoints.isGenericPoint_ofComponent W
  refine ⟨w, hw, ?_⟩
  obtain ⟨chain, strict⟩ := chains W
  let s : LTSeries (IrreducibleCloseds W.val) :=
    { length := d
      toFun := chain
      step := fun i => strict Fin.castSucc_lt_succ }
  have lower : (d : WithBot ℕ∞) ≤ topologicalKrullDim W.val :=
    le_iSup (fun t : LTSeries (IrreducibleCloseds W.val) => (t.length : WithBot ℕ∞)) s
  by_contra bad
  have ne : ((closure ({g w} : Set Y))ᶜ).Nonempty := by
    refine ⟨genericPoint Y, ?_⟩
    intro h
    have hs : g w ⤳ genericPoint Y := specializes_iff_mem_closure.mpr h
    exact bad (hs.antisymm (genericPoint_specializes (g w))).eq
  have small := FiniteProof.Strat22.fibreAvoidDim bound isClosed_closure.isOpen_compl ne
    (fun z : closure ({g w} : Set Y) => z.val) IsInducing.subtypeVal
    (fun z h => h z.property)
  exact (not_lt_of_ge (lower.trans (hilbert_branch_image_bound g bij.1 W w hw).2)) small
end Q473Plus.Effect.Payload
