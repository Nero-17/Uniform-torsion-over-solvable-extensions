import Q473Plus.Effect.ContactPacket
namespace Q473Plus.Effect
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 1000 in
def contactEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    {d e : ℕ} (z : Fin d → S) (hz : IsTranscendenceBasis K z)
    (u : S) (hu : u ≠ 0) (he : 0 < e) (j : Fin l)
    (can : ∀ i, u * (t i : S) ^ e ∈ A i)
    (forms : ∀ i q, u * z q * (t i : S) ^ e ∈ A i)
    (r : I j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (eqs : List (Atlas.Formula K (Fin (ar (idx j r))))) (rel : relations (gens (idx j r)) eqs)
    {n : ℕ} (coords : Fin n → A (idx j r))
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (correct : ∀ (α : K) (field : Coeff) (hf : Represents field α), ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ i, T i ∈ tupleSpace A h t (b,-1)) → (∀ i, IsUnit ((T i).2 i)) →
      ∀ p : Packet, realizesPair A H T α b c (idx j r) (gens (idx j r)) p.1 →
        p.2.1 = p.1 → (∃ emb, realizesCoordinates A α (idx j r) (gens (idx j r)) coords emb ∧
          p.2.2 = ([],true,[(emb,[oneEquation])])) →
        ∀ N : ℤ, ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
          returnLaw α (equations α hf.2 eqs) p N out)
    : Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0} := by
  obtain ⟨α,field,hf⟩ := fieldPresentation basisValues b₀ basisEq
  refine singleChartSolver Ω b₀ M table A gens generates h t j₀ H mem pivot f δ ratios unit
    overlap hn B coord idx piv cuts nz covers refineChart z hz u hu he j can forms r ?_
  intro b c T ht units N
  obtain ⟨p,hp,eq,emb⟩ := contactPacket A H T α hf.2 b c (idx j r) (gens (idx j r)) (generates _) coords
  have solved := correct α field hf b c T ht units p hp eq emb N
  let input := (request field (equations α hf.2 eqs) p,N)
  let out := execute machine solver impl input (by
    obtain ⟨y,hy,_⟩ := solved
    exact ⟨y,hy⟩)
  refine unpack A H T α hf.2 b c _ _ (generates _) eqs rel p hp N out.val ?_
  obtain ⟨y,hy,ok⟩ := solved
  rw [Part.mem_unique out.property hy]
  exact ok
end Q473Plus.Effect
