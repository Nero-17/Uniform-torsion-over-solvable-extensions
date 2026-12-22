import Q473Plus.Effect.ErasedPaddedChartEquation
import Q473Plus.Effect.ScaleTuple
import Q473Plus.Effect.ScaleWord
import Q473Plus.Effect.ScaleDen
namespace Q473Plus.Effect
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 1000 in
def normalizedPaddedChartEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
      ∀ (α : K) (field : Coeff) (hf : Represents field α), ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ i, T i ∈ tupleSpace A h t (b,-1)) → (∀ i, IsUnit ((T i).2 i)) →
      ∀ p : Packet, realizesPair A H T α b c (idx j r) (gens (idx j r)) p.1 →
        p.2.1 = p.1 → (∃ emb, realizesCoordinates A α (idx j r) (gens (idx j r))
          (padCoordinates _ lookup (fun q => (H q).2 (idx j r))) emb ∧
          p.2.2 = ([],true,[(emb,[oneEquation])])) →
        ∀ N : ℤ, ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
          returnLaw α (equations α hf.2 eqs) p N out)
    : Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0} := by
  let u := h j₀
  let h' := fun i => h i / u
  let H' := fun i => ((H i).1 * (u : S), (H i).2)
  have mem' (i) : H' i ∈ tupleSpace A h' t (1,0) := by
    simpa only [Prod.fst, zpow_one] using scaleTuple A h t u (1,0) (H i) (mem i)
  have scal (i) : ((h' i : S))⁻¹ = (h i : S)⁻¹ * (u : S) := by
    change ((h i / u : Sˣ) : S)⁻¹ = _
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, _root_.mul_inv_rev, inv_inv, mul_comm]
  have pivot' (i) : ∃ q, (H' q).1 = (h' i : S)⁻¹ := by
    obtain ⟨k,hk⟩ := pivot i
    exact ⟨k, by rw [scal, ← hk]⟩
  have piv' (i) (k : I i) : (H' i).1 = (h' (idx i k) : S)⁻¹ := by
    rw [scal, ← piv i k]
  have hn' (i) : (H' i).1 ≠ 0 := mul_ne_zero (hn i) u.ne_zero
  have ratio (q) : (fun i => (H' i).1 / (H' q).1) = (fun i => (H i).1 / (H q).1) := by
    funext i
    exact mul_div_mul_right _ _ u.ne_zero
  have coord' (q) : B q = Algebra.adjoin K (Set.range fun i => (H' i).1 / (H' q).1) := by
    rw [ratio]; exact coord q
  have rel' (q) : relations (fun i => (H' i).1 / (H' q).1) (E q) := by
    rw [ratio]; exact rel q
  have den := scaleDen A h t f δ ratios unit overlap u
  suffices answer : Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H' (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H' (w i)).2 j) = 0} by
    exact ⟨answer.1, answer.2.val, scaleWord u (fun i => (H i).1) answer.2.val
      answer.2.property.1, answer.2.property.2⟩
  exact erasedPaddedChartEquation Ω b₀ M table A h' t j₀ H' mem' pivot'
    (scaledDen f δ u) δ den.choose den.choose_spec.1 den.choose_spec.2 hn' B coord'
    idx piv' cuts nz covers refineChart (scaleBig A h t u big) j r basisValues basisEq
    back inv E rel' lookup solver machine impl (by
      intro gens full eqs eqrel α field hf b c T ht units p pair same emb N
      let T₀ := fun k => ((T k).1 / (u : S)^((b : ℕ) : ℤ), (T k).2)
      exact correct gens full eqs eqrel α field hf b c T₀
        (fun k => unscaleTuple A h t u (b,-1) (T k) (ht k)) units p pair same emb N)
end Q473Plus.Effect
