import Q473Plus.Effect.ErasedContactEquation
import Q473Plus.Effect.ContactBind
import Q473Plus.Effect.UnpackCode
namespace Q473Plus.Effect.Payload
set_option synthInstance.maxSize 1000
open Payload Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

variable [DecidableEq K] [DecidableEq S] [Encodable K] {m n : ℕ}
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (i : J)
    (x : Fin m → A i) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Atlas.Formula K (Fin m))) (rel : relations x eqs)
    (coords : Fin n → A i)
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (correct : ∀ (α : K) (field : Coeff) (hf : Represents field α), ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ i, T i ∈ tupleSpace A h t (b,-1)) → (∀ i, IsUnit ((T i).2 i)) →
      ∀ p : Packet, realizesPair A H T α b c i x p.1 →
        p.2.1 = p.1 → (∃ emb, realizesCoordinates A α i x coords emb ∧
          p.2.2 = ([],true,[(emb,[oneEquation])])) →
        ∀ N : ℤ, ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
          returnLaw α (equations α hf.2 eqs) p N out)

    (α : K) (field : Coeff) (hf : Represents field α)
include full rel impl correct hf in
set_option synthInstance.maxSize 1000 in
def contactStep : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, {w : A i // w ≠ 0 ∧
        ∀ v : A i →ₐ[K] K, v w ≠ 0 →
          let height := pairHeight A H T b c i v
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N} := by
  intro b c T ht units N
  obtain ⟨p,hp,eq,emb⟩ := contactPacket A H T α hf.2 b c i x full coords
  have solved := correct α field hf b c T ht units p hp eq emb N
  let input := (request field (equations α hf.2 eqs) p,N)
  let out := execute machine solver impl input (by
    obtain ⟨y,hy,_⟩ := solved
    exact ⟨y,hy⟩)
  refine unpack A H T α hf.2 b c i x full eqs rel p hp N out.val ?_
  obtain ⟨y,hy,ok⟩ := solved
  rw [Part.mem_unique out.property hy]
  exact ok

variable {d : ℕ} (test : Atlas.Formula K (Fin d) → Bool)
    (G : Fin m → FractionPair K d) (X : Fin l → FractionPair K d) (Y : J → FractionPair K d)
    (U : Fin n → FractionPair K d) (v : Fin d → S)
    (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (hg : ∀ k, representsFraction v (G k) (x k : S))
    (hx : ∀ k, representsFraction v (X k) ((H k).2 i : S))
    (hu : ∀ k, representsFraction v (U k) (coords k : S))
include hz hg hx hu in
set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 1000000 in
theorem contactStep_code (b c : ℕ) (T : J → S × (∀ j, A j))
    (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1)) (units : ∀ j, IsUnit ((T j).2 j)) (N : ℤ)
    (hy : ∀ k, representsFraction v (Y k) ((T k).2 i : S)) :
    ∃ hit : contactPacketHit test G X Y U b c,
      let p := contactPacketCode test G X Y U α hf.2 b c hit
      let input := (request field (equations α hf.2 eqs) p,N)
      ∃ halts : ∃ y, y ∈ solver input,
        representsFraction v (unpackCode α G (execute machine solver impl input halts).val)
          ((contactStep A h t H i x full eqs rel coords solver machine impl correct α field hf
            b c T ht units N).val : S) := by
  obtain ⟨hit,e⟩ := contactPacketCode_correct test G X Y U α hf.2 v hz A H T b c i x full hg hx hy coords hu
  refine ⟨hit,?_⟩
  rw [e]
  unfold contactStep
  generalize contactPacket A H T α hf.2 b c i x full coords = packet
  rcases packet with ⟨p,hp,he,emb⟩
  obtain ⟨y,hy,_⟩ := correct α field hf b c T ht units p hp he emb N
  refine ⟨⟨y,hy⟩,?_⟩
  exact unpackCode_correct α G v (A i) x hg _
end Q473Plus.Effect.Payload
