import HilbertFullMark

namespace Q473Plus.Effect.Atlas.Query

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {n r m N : ℕ} [NeZero N] [NeZero r]

theorem hilbertFullFromLifts (x : Fin n → L)
    (P : Query K (Fin r)) (G : Query K (Fin 3 × Fin r))
    (origin : Fin r → Fin n) (mark : Fin (m+m) → Fin r → Fin n)
    (S : Set (Fin r → L)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds (id : K → K) P v)
    (graph : ∀ a b d : S, holds (id : K → K) G (triple a.val b.val d.val) ↔ a + b = d)
    (odd : Odd N) (ζ : L) (primitive : IsPrimitiveRoot ζ N)
    (w : torsionPoints N S →+ torsionPoints N S →+ ZMod N)
    (card : Nat.card (torsionPoints N S) = N ^ (m+m))
    (z : Fin (m+m) → Fin (m+m) → K)
    (std : ∀ i j, algebraMap K L (z i j) = standardPowers ζ N i j)
    (A : Fin (m+m) → Fin r → Fin r → Fin n)
    (U V : Fin (m+m) → Matrix (Fin r) (Fin r) L)
    (entries : ∀ i, (Matrix.of fun a b => x (A i a b)) = U i)
    (left : ∀ i, V i * U i = 1)
    (t : Fin (m+m) → torsionPoints N S)
    (ht : ∀ i, x ∘ mark i = (t i).val.val)
    (comm : ∀ i j, U i * U j = (ζ ^ (w (t i) (t j)).val)^2 • (U j * U i))
    (tests : holds (id : K → K) (markedTorsion 1 P G N origin mark) x ∧
      ∀ i j, (thetaTest 1 (z i j) (A i) (A j)).holds (id : K → K) x) :
    x ∘ origin = (0 : S).val ∧
    ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N S,
      (∀ i, t i = e (Pi.single i 1)) ∧
      ∀ u v, w (e u) (e v) = ∑ i, u i * (∑ j, v j * symplecticEntry N i j) := by
  have nz : ∀ i j, U j * U i ≠ 0 := by
    intro i j h
    have hi := congrArg (fun M => V j * M) h
    change V j * (U j * U i) = V j * 0 at hi
    rw [← mul_assoc, left j, one_mul, mul_zero] at hi
    have h1 := left i
    rw [hi, mul_zero] at h1
    exact zero_ne_one h1
  have eq : ∀ b : Fin (m+m) → torsionPoints N S,
      (∀ i, x ∘ mark i = (b i).val.val) → b = t := by
    intro b hb
    funext i
    exact Subtype.ext (Subtype.ext ((hb i).symm.trans (ht i)))
  obtain ⟨ho,e,he,_,hw⟩ := (hilbertFullMark 1 P G origin mark id S points graph x
    odd ζ primitive w card z std A U entries nz (by
      intro b hb
      rw [eq b hb]
      exact comm)).mp tests
  exact ⟨ho,e,fun i => Subtype.ext (Subtype.ext ((ht i).symm.trans (he i))),hw⟩

#print axioms hilbertFullFromLifts
end Q473Plus.Effect.Atlas.Query
