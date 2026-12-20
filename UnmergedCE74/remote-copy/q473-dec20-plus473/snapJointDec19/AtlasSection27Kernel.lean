import AtlasSection25PivotHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 4500000
variable {K L Ω R F : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [Algebra L R] [Field F] {r p c : ℕ}
structure Transition27 (K : Type) (r p c : ℕ) where
  X : Fin r → Fin p → Formula K (Fin p ⊕ Fin c)
  Y : Fin r → Fin p → Formula K (Fin p ⊕ Fin c)
  Z : Fin r → Formula K (Fin p ⊕ Fin c)
  W : Fin r → Formula K (Fin p ⊕ Fin c)

def Transition27.ask (t : Transition27 K r p c) (E : List (Formula K (Fin p ⊕ Fin c)))
    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B U V : Fin r → Formula K (Fin p ⊕ Fin c)) (j : Fin r) : Query K (Fin c) :=
  .both (pivotQuery25 E (A j) (t.X j) (t.Y j) (B j))
    (pivotQuery25 E (fun _ : Fin 1 => U j) (fun _ => t.Z j) (fun _ => t.W j) (V j))

theorem Transition27.read (t : Transition27 K r p c) (z : Fin c → L)
    (E : List (Formula K (Fin p ⊕ Fin c)))
    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B U V : Fin r → Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (φ : R →+* F) (hφ : Function.Injective φ) (w : Fin r → Fin p → F) (h : Fin r → F) :
    let a := fun v : Formula K (Fin p ⊕ Fin c) => φ (chartExpression x (specializeGraphParameter z v))
    (∀ j l, a (t.Y j l) ≠ 0) → (∀ j l, w j l * a (t.Y j l) = a (t.X j l)) →
    (∀ j, a (t.W j) ≠ 0) → (∀ j, h j * a (t.W j) = a (t.Z j)) →
    ((∀ j, Query.holds id (t.ask E A B U V j) (algebraMap L Ω ∘ z)) ↔
      (∀ j, a (B j) ≠ 0) ∧ (∀ j l, w j l * a (B j) = a (A j l)) ∧
      (∀ j, a (V j) ≠ 0) ∧ (∀ j, h j * a (V j) = a (U j))) := by
  intro a ny ex nw ez
  have one (j : Fin r) : Query.holds id (t.ask E A B U V j) (algebraMap L Ω ∘ z) ↔
      (a (B j) ≠ 0 ∧ ∀ l, a (A j l) = w j l * a (B j)) ∧
      (a (V j) ≠ 0 ∧ ∀ _ : Fin 1, a (U j) = h j * a (V j)) := by
    rw [ask, Query.holds]
    exact and_congr (pivotQuery25_iff (Ω := Ω) z E _ _ _ _ x full rel φ hφ (w j) (ny j) (ex j))
      (pivotQuery25_iff (Ω := Ω) z E _ _ _ _ x full rel φ hφ (fun _ : Fin 1 => h j)
        (fun _ => nw j) (fun _ => ez j))
  constructor
  · intro ok
    have u := fun j => (one j).mp (ok j)
    exact ⟨fun j => (u j).1.1,fun j l => ((u j).1.2 l).symm,
      fun j => (u j).2.1,fun j => ((u j).2.2 0).symm⟩
  · rintro ⟨b,xv,v,hv⟩ j
    exact (one j).mpr ⟨⟨b j,fun l => (xv j l).symm⟩,⟨v j,fun _ => (hv j).symm⟩⟩
#print axioms Transition27.read
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
