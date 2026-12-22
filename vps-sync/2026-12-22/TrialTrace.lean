import Q473Plus.Effect.SchemeCitations
import Q473Plus.Effect.ProductCurve
import Q473Plus.Effect.DegreeFamilyBound
namespace Q473Plus.Effect.Payload
set_option synthInstance.maxSize 1800 in
structure Receipt (K : Type) [Field K] [NumberField K] (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut) where
  input : Input × ℤ
  answer : Cut
  returned : answer ∈ solver input
  trace : ∃ fuel, Nat.Partrec.Code.evaln fuel machine (Encodable.encode input) = some (Encodable.encode answer)
  law : ∃ (α : K) (field : Coeff) (patch : EqPatch) (packet : Packet),
    Represents field α ∧ input.1 = request field patch packet ∧ returnLaw α patch packet input.2 answer
end Q473Plus.Effect.Payload

namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def tracked_erasedAtlasEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    {W : Type} (solve : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, W × (Σ m : ℕ, {C : (Fin m → Fin l) → K //
        (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (projectiveCut A H C) ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N}))
    : W × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  letI := sectionTopology A h t Ω
  haveI : Algebra.FiniteType K (A j₀) := chart_finite (gens j₀) (generates j₀)
  let result := erasedGeneratedThreshold Ω b₀ M table A gens generates h t j₀ H mem pivot
    f δ ratios unit overlap hn B coord idx piv cuts nz covers refineChart big j
  obtain ⟨⟨a,b,c,N,s,T⟩,proof⟩ := result
  have ht := proof.2.1
  have units := proof.2.2.1
  obtain ⟨receipt,m,C,hC⟩ := solve b c T ht units N
  refine ⟨receipt,?_⟩
  let p := projectiveCut A H C
  let enum := fun i => chartEnum (K := K) (gens i)
  have onto : ∀ i, Function.Surjective (enum i) := fun i => chartEnum_onto (gens i) (generates i)
  let grade : ℤ × ℤ := ((-1:ℤ),(a:ℤ)) + ((m:ℤ),(0:ℤ))
  have hg : s*p ∈ tupleSpace A h t grade :=
    tuple_mul A h t _ _ (Submodule.mul_mem_mul proof.1.2.1 (projectiveCut_mem A h t H mem C))
  suffices good : (s*p).1 ≠ 0 ∧ ∀ i, ∀ v : A i →ₐ[K] K, v ((s*p).2 i) = 0 by
    obtain ⟨r,y,hy,ny,ay⟩ := eliminateTwist A h t H j₀ j mem (hn j) enum onto
      (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
      (s*p) good.1 good.2 grade hg (by simp [grade])
    refine projectiveEquation A h t H mem j (hn j) y hy ny ay ?_
    rw [← coord]
    apply chart_power_regular A h t (B j) _ (idx j) (piv j) (cuts j) (nz j) (covers j)
      (refineChart j)
    rw [← tuple_generic]
    exact ⟨y,hy,rfl⟩
  obtain ⟨ha,hs,ns⟩ := proof.1
  have np : p.1 ≠ 0 := by
    change (AlgHom.fst K S (∀ j, A j)) (projectiveCut A H C) ≠ 0
    simp only [projectiveCut,map_sum,map_smul,map_prod]
    exact hC.1
  have n : s.1 ≠ 0 := fun bad => ns (tuple_injective A h t _ hs (Submodule.zero_mem _) bad)
  have hp := projectiveCut_mem A h t H mem C
  refine ⟨mul_ne_zero n np,?_⟩
  let E := {x : ChartPoint A Ω | sectionAtPoint A x p = 0}
  have ne : Eᶜ.Nonempty := section_nonempty A h t Ω j₀ _ p hp np
  have all := proof.2.2.2 E (zero_closed A h t Ω _ p hp) ne (by
    intro k v hv
    apply hC.2 k v
    intro bad
    apply hv
    change algebraMap K Ω (v (p.2 k)) = 0
    rw [show v (p.2 k) = 0 from bad,map_zero])
  intro k v
  have hit := all.2.2 (show (⟨k,(Algebra.ofId K Ω).comp v⟩ : ChartPoint A Ω) ∈
    {x : ChartPoint A Ω | ∃ w : A x.1 →ₐ[K] K, x.2 = (Algebra.ofId K Ω).comp w} from ⟨v,rfl⟩)
  change v (s.2 k * p.2 k) = 0
  rw [map_mul,mul_eq_zero]
  exact hit.imp (fun bad => (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mp bad)
    (fun bad => (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mp bad)
end Q473Plus.Effect


namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def tracked_erasedAffineSolver (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    {W : Type} (solve : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, W × (Σ q : Fin l, {p : Atlas.Formula K (Fin l) //
        chartExpression (fun i => (H i).1 / (H q).1) p ≠ 0 ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (H q) ≠ 0 → chartExpression (fun i => v (H i) / v (H q)) p ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N}))
    : W × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  refine tracked_erasedAtlasEquation Ω b₀ M table A gens generates h t j₀ H mem pivot f δ ratios unit
    overlap hn B coord idx piv cuts nz covers refineChart big j ?_
  intro b c T ht units N
  obtain ⟨receipt,r,p,np,valid⟩ := solve b c T ht units N
  refine ⟨receipt,?_⟩
  have reg (n : ℕ) (y) (hy : y ∈ chartSpace A h t (n,0)) :
      y / (H r).1 ^ n ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H r).1) := by
    rw [← coord]
    exact chart_power_regular A h t (B r) _ (idx r) (piv r) (cuts r) (nz r) (covers r)
      (refineChart r) n y hy
  obtain ⟨m,C,nC,ok⟩ := patchCut A h t H mem r (hn r) p np reg
  exact ⟨m,C,nC,fun i v hv => valid i v (ok i v hv).1 (ok i v hv).2⟩
end Q473Plus.Effect


namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def tracked_erasedSingleChartSolver (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    (r : I j)
    {W : Type} (solve : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, W × ({w : A (idx j r) // w ≠ 0 ∧
        ∀ v : A (idx j r) →ₐ[K] K, v w ≠ 0 →
          let height := pairHeight A H T b c (idx j r) v
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N}))
    : W × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  refine tracked_erasedAffineSolver Ω b₀ M table A gens generates h t j₀ H mem pivot f δ ratios unit
    overlap hn B coord idx piv cuts nz covers refineChart big j ?_
  intro b c T ht units N
  obtain ⟨receipt,w,nw,valid⟩ := solve b c T ht units N
  refine ⟨receipt,?_⟩
  let P := fun height : ℝ => height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
    Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N
  obtain ⟨p,np,ok⟩ := onePatch A h t H T mem pivot ht units c j (hn j) (B j) (coord j)
    (cuts j r) (nz j r) (idx j r) (refineChart j r) w nw P valid
  exact ⟨j,p,np,ok⟩
end Q473Plus.Effect


namespace Q473Plus.Effect
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 1000 in
def tracked_erasedContactEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    (r : I j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (eqs : List (Atlas.Formula K (Fin (ar (idx j r))))) (rel : relations (gens (idx j r)) eqs)
    {n : ℕ} (coords : Fin n → A (idx j r))
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (correct : ∀ (α : K) (field : Coeff) (hf : Payload.Represents field α), ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ i, T i ∈ tupleSpace A h t (b,-1)) → (∀ i, IsUnit ((T i).2 i)) →
      ∀ p : Packet, realizesPair A H T α b c (idx j r) (gens (idx j r)) p.1 →
        p.2.1 = p.1 → (∃ emb, realizesCoordinates A α (idx j r) (gens (idx j r)) coords emb ∧
          p.2.2 = ([],true,[(emb,[oneEquation])])) →
        ∀ N : ℤ, ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
          returnLaw α (equations α hf.2 eqs) p N out)
    : Receipt K machine solver × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  obtain ⟨α,field,hf⟩ := fieldPresentation basisValues b₀ basisEq
  refine tracked_erasedSingleChartSolver Ω b₀ M table A gens generates h t j₀ H mem pivot f δ ratios unit
    overlap hn B coord idx piv cuts nz covers refineChart big j r ?_
  intro b c T ht units N
  obtain ⟨p,hp,eq,emb⟩ := contactPacket A H T α hf.2 b c (idx j r) (gens (idx j r)) (generates _) coords
  have solved := correct α field hf b c T ht units p hp eq emb N
  let input := (request field (equations α hf.2 eqs) p,N)
  let out := execute machine solver impl input (by
    obtain ⟨y,hy,_⟩ := solved
    exact ⟨y,hy⟩)
  have valid : returnLaw α (equations α hf.2 eqs) p N out.val := by
    obtain ⟨y,hy,ok⟩ := solved
    rw [Part.mem_unique out.property hy]
    exact ok
  have trace := Nat.Partrec.Code.evaln_complete.mp ((impl input out.val).mpr out.property)
  refine ⟨⟨input,out.val,out.property,trace,α,field,equations α hf.2 eqs,p,hf,rfl,valid⟩,?_⟩
  exact unpack A H T α hf.2 b c _ _ (generates _) eqs rel p hp N out.val valid
end Q473Plus.Effect


namespace Q473Plus.Effect
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 1000 in
def tracked_erasedPaddedChartEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) =
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    (r : I j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (back : J → Σ q, I q) (inv : ∀ k, idx (back k).1 (back k).2 = k)
    (E : Fin l → List (Atlas.Formula K (Fin l)))
    (rel : ∀ q, relations (fun i => (H i).1 / (H q).1) (E q))
    {n : ℕ} (lookup : Fin n → Option (Fin l))
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (correct : ∀ (gens : ∀ k, Fin (l+1) → A k),
      (∀ k, Algebra.adjoin K (Set.range (gens k)) = ⊤) →
      ∀ eqs : List (Atlas.Formula K (Fin (l+1))), relations (gens (idx j r)) eqs →
      ∀ (α : K) (field : Coeff) (hf : Payload.Represents field α), ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ i, T i ∈ tupleSpace A h t (b,-1)) → (∀ i, IsUnit ((T i).2 i)) →
      ∀ p : Packet, realizesPair A H T α b c (idx j r) (gens (idx j r)) p.1 →
        p.2.1 = p.1 → (∃ emb, realizesCoordinates A α (idx j r) (gens (idx j r))
          (padCoordinates _ lookup (fun q => (H q).2 (idx j r))) emb ∧
          p.2.2 = ([],true,[(emb,[oneEquation])])) →
        ∀ N : ℤ, ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
          returnLaw α (equations α hf.2 eqs) p N out)
    : Receipt K machine solver × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  let P := indexedPresentations B (fun i => (H i).1) coord idx back inv cuts nz A refineChart E rel
  exact tracked_erasedContactEquation Ω b₀ M table A (ar := fun _ => l+1) P.1 P.2.property.1 h t j₀ H mem
    pivot f δ ratios unit overlap hn B coord idx piv cuts nz covers (fun q k => (refineChart q k).le)
    big j r basisValues basisEq (P.2.val (idx j r)) (P.2.property.2 _)
    (padCoordinates _ lookup (fun q => (H q).2 (idx j r))) solver machine impl (correct P.1 P.2.property.1 _ (P.2.property.2 _))
end Q473Plus.Effect


namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 1400 in
def tracked_smoothAtlasEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (solver : Input × ℤ →. Cut) (applySolver : onEmptyPatch π D g solver)
    (ext : NormalizedExtension) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀ [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) X.functionField]
    (j₀ : J)
    (H : Fin l → X.functionField × (∀ j, A j))
    (he : ∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹)
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹)
    (aux : J → X.functionFieldˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (aux j : X.functionField) * (h q : X.functionField)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : X.functionField) / (t q : X.functionField) ∈
      Algebra.adjoin K (insert (((aux j : X.functionField) * (h q : X.functionField)^(δ j))⁻¹) (A q : Set X.functionField)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K X.functionField)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {L : Fin l → Type} (select : ∀ q, L q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (select q j)) : X.functionField)⁻¹)
    (cuts : ∀ q, L q → B q) (nz : ∀ q j, (cuts q j : X.functionField) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (select q j) =
      Algebra.adjoin K (insert (cuts q j : X.functionField)⁻¹ (B q : Set X.functionField)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    (r : L j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (back : J → Σ q, L q) (inv : ∀ k, select (back k).1 (back k).2 = k)
    (E : Fin l → List (Atlas.Formula K (Fin l)))
    (rel : ∀ q, relations (fun i => (H i).1 / (H q).1) (E q))
    (machine : Nat.Partrec.Code) (_ : Implements machine solver),
    Receipt K machine solver × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let h := fun k => pivots g (idx k)
  dsimp only
  intro normal fraction j₀ H he mem pivot aux δ ratios unit overlap hn B coord L select piv cuts nz covers refineChart big j r basisValues basisEq back inv E rel machine impl
  refine tracked_erasedPaddedChartEquation Ω b₀ M table A h t j₀ H mem pivot aux δ ratios unit overlap hn
    B coord select piv cuts nz covers refineChart big j r basisValues basisEq back inv E rel
    (liveLookup e (fun q => (d q).val)) solver machine impl ?_
  rintro gens full eqs eqrel α field hf b c T ht units p pair same ⟨emb,coords,code⟩ N
  exact atlas_return π U aff g idx sub t (select j r) e d α c D f solver applySolver ext cover hp norm
    H T mem he ht units _ p emb pair coords same code field hf eqs eqrel (full _) N
end
end Q473Plus.Effect.Payload


namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 1400 in
def tracked_generalTypeEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀
    (j₀ : J)
    (H : Fin l → X.functionField × (∀ j, A j))
    (he : ∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹)
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹)
    (aux : J → X.functionFieldˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (aux j : X.functionField) * (h q : X.functionField)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : X.functionField) / (t q : X.functionField) ∈
      Algebra.adjoin K (insert (((aux j : X.functionField) * (h q : X.functionField)^(δ j))⁻¹) (A q : Set X.functionField)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K X.functionField)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {L : Fin l → Type} (select : ∀ q, L q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (select q j)) : X.functionField)⁻¹)
    (cuts : ∀ q, L q → B q) (nz : ∀ q j, (cuts q j : X.functionField) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (select q j) =
      Algebra.adjoin K (insert (cuts q j : X.functionField)⁻¹ (B q : Set X.functionField)))
    (j : Fin l)
    (r : L j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (back : J → Σ q, L q) (inv : ∀ k, select (back k).1 (back k).2 = k)
    (E : Fin l → List (Atlas.Formula K (Fin l)))
    (rel : ∀ q, relations (fun i => (H i).1 / (H q).1) (E q))
    (machine : Nat.Partrec.Code) (_ : Implements machine solver),
    Receipt K machine solver × (Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0}) := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let h := fun k => pivots g (idx k)
  dsimp only
  intro j₀ H he mem pivot aux δ ratios unit overlap hn B coord L select piv cuts nz covers refineChart j r basisValues basisEq back inv E rel machine impl
  have line : isLineModule D := by
    intro x
    have hx : x ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U i,hi,⟨f i⟩⟩
  obtain ⟨big,auxiliary,normal,fraction,nc⟩ := smooth_inputs π D U f hp t
    (by simpa [chartFactor] using norm) refs cover j₀ dimension hd general h (fun q => (H q).1) pivot aff
  letI : ∀ k, IsIntegrallyClosed (A k) := normal
  letI : ∀ k, IsFractionRing (A k) X.functionField := fraction
  have project : IsClosedImmersion (prod.lift (𝟙 X ≫ π) g) := by rw [Category.id_comp]; infer_instance
  have positive : 0 < topologicalKrullDim X := by rw [dimension]; exact_mod_cast hd
  have contact := empty_cuts (X := X) n K
  have law : onEmptyPatch π D g solver := prescribed inferInstance inferInstance inferInstance project nc line big positive contact.1 contact.2
  exact tracked_smoothAtlasEquation π U aff Ω g idx sub t e d b₀ M table D f solver law ext cover hp norm
    j₀ H he mem pivot aux δ ratios unit overlap hn B coord select piv cuts nz covers refineChart
    auxiliary j r basisValues basisEq back inv E rel machine impl
end
end Q473Plus.Effect.Payload


namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem tracked_live_equation [Encodable K] (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (_receipt : Receipt K machine solver) (m : ℕ) (C : (Fin m → Fin l) → K),
      (∑ w, C w • ∏ a, (pivots g (d (w a)) : X.functionField)⁻¹ ≠ 0) ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∃ (i : live g) (h : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i),
        ∑ w, C w * ∏ a, scalarValue y (projectiveRatio g (d (w a)) i) h = 0 := by
  classical
  letI := baseField π
  obtain ⟨r,s,charts,cover,ne,hs,triv,hp,t,f,δ,ratios,unit,overlap,norm⟩ :=
    projective_data π g D line
  let J := Σ i, Fin (r i)
  let U := fun j : J => X.basicOpen (s j.1 j.2)
  letI : ∀ j, Nonempty (U j) := hs
  letI := Fintype.ofFinite (live g)
  letI : Encodable J := Fintype.toEncodable J
  have aff (j : J) : IsAffineOpen (U j) := (projective_affine g π j.1).basicOpen _
  obtain ⟨H,B,cuts,mem,he,pivot,hn,coord,piv,nz,covers,⟨back,inv⟩,refineChart⟩ :=
    live_exact_system π g d r s charts hs t
  choose E rel using fun j => finite_relations (K := K) (fun i => (H i).1 / (H j).1)
  let j₀ : J := ne.some
  obtain ⟨receipt,m,C,nonzero,zero⟩ := tracked_generalTypeEquation π U aff (AlgebraicClosure K) g Sigma.fst
    (fun j => X.basicOpen_le _) t e d b₀ (fun i => Algebra.leftMulMatrix b₀ (b₀ i))
    (fun _ => rfl) D triv solver prescribed refs hd dimension general ext cover hp norm
    j₀ H he mem pivot f δ ratios unit overlap hn B coord (fun q k => ⟨d q,k⟩) piv cuts nz covers
    refineChart (back j₀).1 (back j₀).2 (fun i => (b₀ i : K)) (fun _ => rfl) back inv E rel machine impl
  refine ⟨receipt,m,C,?_,ratio_vanishing π U aff g Sigma.fst (fun j => X.basicOpen_le _) t d cover C H mem he zero⟩
  simpa only [he] using nonzero
end
end Q473Plus.Effect.Payload


namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem tracked_homogeneous_equation [Encodable K] (e : Fin n ≃ I)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (_receipt : Receipt K machine solver) (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, C w * ∏ a, v (w a) = 0 := by
  classical
  letI := baseField π
  letI := Fintype.ofFinite (live g)
  let d := (Fintype.equivFin (live g)).symm
  obtain ⟨receipt,m,C,nz,z⟩ := tracked_live_equation π g e d b₀ D line solver prescribed machine impl refs hd dimension general ext
  exact ⟨receipt,m,liftWords e d C,fullLift e d C π nz z⟩
end
end Q473Plus.Effect.Payload

