import HilbertMarking
import Q473Plus.Effect.MarkedTorsionQuery

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r m N : ℕ} [NeZero N]

theorem hilbertMarkedQuery (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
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
        ∀ i j, w (e (Pi.single i 1)) (e (Pi.single j 1)) = symplecticEntry N i j := by
  rw [markedTorsion_spec one P G N origin mark c S points graph]
  constructor
  · rintro ⟨⟨ho,b,hb⟩,tests⟩
    let t : Fin (m+m) → torsionPoints N S := fun i => ⟨b i,(hb i).2⟩
    have ht : ∀ i, x ∘ mark i = (t i).val.val := fun i => (hb i).1
    have squares (i j) : (ζ ^ (w (t i) (t j)).val)^2 = (standardPowers ζ N i j)^2 := by
      have eq := tests i j
      rw [thetaTest_spec, entries i, entries j, comm t ht i j, std i j] at eq
      exact smul_left_injective Ω (nz i j) eq
    obtain ⟨e,he,hpair⟩ := (hilbertMarking odd ζ primitive t w card).mp squares
    refine ⟨ho,e,fun i => ?_,hpair⟩
    rw [he i]
    exact ht i
  · rintro ⟨ho,e,hm,hpair⟩
    let t := fun i : Fin (m+m) => e (Pi.single i 1)
    refine ⟨⟨ho,fun i => (t i).val,fun i => ⟨hm i,(t i).property⟩⟩,?_⟩
    have squares := (hilbertMarking odd ζ primitive t w card).mpr ⟨e,fun _ => rfl,hpair⟩
    intro i j
    rw [thetaTest_spec, entries i, entries j, comm t hm i j, std i j, squares i j]

end Q473Plus.Effect.Atlas.Query
