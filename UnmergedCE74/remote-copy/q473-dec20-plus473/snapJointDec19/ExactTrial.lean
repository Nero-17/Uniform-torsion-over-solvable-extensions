import PointThreshold
import FamilyExact
import ExactDecode
import TrialCut
namespace Q473Plus.Effect.Payload
set_option synthInstance.maxSize 1800
structure ChartReceipt (K R : Type) [Field K] [NumberField K] [DecidableEq K] [CommRing R] [Algebra K R]
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut) where
  arity : ℕ
  x : Fin arity → R
  full : Algebra.adjoin K (Set.range x) = ⊤
  α : K
  field : Coeff
  hf : Represents field α
  eqs : List (Atlas.Formula K (Fin arity))
  rel : relations x eqs
  packet : Packet
  N : ℤ
  out : Cut
  returned : out ∈ solver (request field (equations α hf.2 eqs) packet,N)
  trace : ∃ fuel, Nat.Partrec.Code.evaln fuel machine
    (Encodable.encode (request field (equations α hf.2 eqs) packet,N)) = some (Encodable.encode out)
  law : returnLaw α (equations α hf.2 eqs) packet N out
  sectionValue : R
  section_ne : sectionValue ≠ 0
  cut_ne : evaluateRing α (List.ofFn x) out.2 ≠ 0
  zero : ∀ v : R →ₐ[K] K, v (evaluateRing α (List.ofFn x) out.2) ≠ 0 → v sectionValue = 0
end Q473Plus.Effect.Payload

namespace Q473Plus.Effect
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 1000 in
def precise_erasedContactEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    : ChartReceipt K (A (idx j r)) machine solver := by
  obtain ⟨α,field,hf⟩ := fieldPresentation basisValues b₀ basisEq
  let result := pointGeneratedThreshold Ω b₀ M table A gens generates h t j₀ H mem pivot
    f δ ratios unit overlap hn B coord idx piv cuts nz covers refineChart big j
  obtain ⟨⟨a,b,c,N,s,T⟩,proof⟩ := result
  have ht := proof.2.1
  have units := proof.2.2.1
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
  let cut := unpack A H T α hf.2 b c (idx j r) _ (generates _) eqs rel p hp N out.val valid
  have sn : s.2 (idx j r) ≠ 0 := by
    have hs := proof.1.2.1
    have hn' : s.1 ≠ 0 := fun e => proof.1.2.2 (tuple_injective A h t _ hs (Submodule.zero_mem _) e)
    obtain ⟨z,rfl⟩ := hs
    intro bad
    have bad' := congrArg (fun y : A (idx j r) => (y : S)) bad
    change z.val * chartFactor h t (-1,(a : ℤ)) (idx j r) = 0 at bad'
    exact (mul_ne_zero hn' (by simp [chartFactor])) bad'
  refine ⟨_,gens (idx j r),generates _,α,field,hf,eqs,rel,p,N,out.val,out.property,trace,
    valid,s.2 (idx j r),sn,cut.property.1,?_⟩
  intro v hv
  exact proof.2.2.2 _ v (cut.property.2 v hv)
end Q473Plus.Effect


namespace Q473Plus.Effect
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 1000 in
def precise_erasedPaddedChartEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    : ChartReceipt K (A (idx j r)) machine solver := by
  let P := indexedPresentations B (fun i => (H i).1) coord idx back inv cuts nz A refineChart E rel
  exact precise_erasedContactEquation Ω b₀ M table A (ar := fun _ => l+1) P.1 P.2.property.1 h t j₀ H mem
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
def precise_smoothAtlasEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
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
    ChartReceipt K (A (select j r)) machine solver := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let h := fun k => pivots g (idx k)
  dsimp only
  intro normal fraction j₀ H he mem pivot aux δ ratios unit overlap hn B coord L select piv cuts nz covers refineChart big j r basisValues basisEq back inv E rel machine impl
  refine precise_erasedPaddedChartEquation Ω b₀ M table A h t j₀ H mem pivot aux δ ratios unit overlap hn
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
def precise_generalTypeEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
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
    ChartReceipt K (A (select j r)) machine solver := by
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
  exact precise_smoothAtlasEquation π U aff Ω g idx sub t e d b₀ M table D f solver law ext cover hp norm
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
theorem precise_live_equation [Encodable K] (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra K R)
      (j : Spec (CommRingCat.of R) ⟶ X) (_ : IsOpenImmersion j),
      j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
      Nonempty (ChartReceipt K R machine solver) := by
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
  let answer := precise_generalTypeEquation π U aff (AlgebraicClosure K) g Sigma.fst
    (fun j => X.basicOpen_le _) t e d b₀ (fun i => Algebra.leftMulMatrix b₀ (b₀ i))
    (fun _ => rfl) D triv solver prescribed refs hd dimension general ext cover hp norm
    j₀ H he mem pivot f δ ratios unit overlap hn B coord (fun q k => ⟨d q,k⟩) piv cuts nz covers
    refineChart (back j₀).1 (back j₀).2 (fun i => (b₀ i : K)) (fun _ => rfl) back inv E rel machine impl
  exact ⟨_,inferInstance,inferInstance,inferInstance,atlasMap π U aff ⟨d (back j₀).1, (back j₀).2⟩,
    inferInstance,atlas_base π U aff ⟨d (back j₀).1, (back j₀).2⟩,⟨answer⟩⟩
end
end Q473Plus.Effect.Payload

