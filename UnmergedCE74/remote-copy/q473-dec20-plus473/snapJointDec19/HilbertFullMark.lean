import HilbertMarkedQuery
import HilbertLevelBasis

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r m N : ℕ} [NeZero N]

theorem hilbertFullMark (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (origin : Fin r → I) (mark : Fin (m+m) → Fin r → I)
    (c : R → k) (S : Set (Fin r → Ω)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d)
    (x : I → Ω) (odd : Odd N) (ζ : Ω) (primitive : IsPrimitiveRoot ζ N)
    (w : torsionPoints N S →+ torsionPoints N S →+ ZMod N)
    (card : Nat.card (torsionPoints N S) = N ^ (m+m))
    (z : Fin (m+m) → Fin (m+m) → R)
    (std : ∀ i j, algebraMap k Ω (c (z i j)) = standardPowers ζ N i j)
    (A : Fin (m+m) → Fin r → Fin r → I)
    (U : Fin (m+m) → Matrix (Fin r) (Fin r) Ω)
    (entries : ∀ i, (Matrix.of fun a b => x (A i a b)) = U i)
    (nz : ∀ i j, U j * U i ≠ 0)
    (comm : ∀ b : Fin (m+m) → torsionPoints N S, (∀ i, x ∘ mark i = (b i).val.val) →
      ∀ i j, U i * U j = (ζ ^ (w (b i) (b j)).val)^2 • (U j * U i)) :
    (holds c (markedTorsion one P G N origin mark) x ∧
      ∀ i j, (thetaTest one (z i j) (A i) (A j)).holds c x) ↔
      x ∘ origin = (0 : S).val ∧
      ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N S,
        (∀ i, x ∘ mark i = (e (Pi.single i 1)).val.val) ∧
        (∀ i j, w (e (Pi.single i 1)) (e (Pi.single j 1)) = symplecticEntry N i j) ∧
        ∀ u v, w (e u) (e v) = ∑ i, u i * (∑ j, v j * symplecticEntry N i j) := by
  rw [hilbertMarkedQuery one P G origin mark c S points graph x odd ζ primitive w card z std A U entries nz comm]
  constructor
  · rintro ⟨ho,e,hm,hpair⟩
    let t := fun i : Fin (m+m) => e (Pi.single i 1)
    have squares := (hilbertMarking odd ζ primitive t w card).mpr ⟨e,fun _ => rfl,hpair⟩
    obtain ⟨f,hf,full⟩ := hilbertLevelBasis odd ζ primitive t w card squares
    refine ⟨ho,f,fun i => ?_,fun i j => ?_,full⟩
    · rw [hf i]
      exact hm i
    · rw [hf i,hf j]
      exact hpair i j
  · rintro ⟨ho,e,hm,hpair,_⟩
    exact ⟨ho,e,hm,hpair⟩

end Q473Plus.Effect.Atlas.Query
