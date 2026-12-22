import Q473Plus.Effect.Family
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

structure GeometricFamily (K : Type) [Field K] where
  X : Scheme.{0}
  B : Scheme.{0}
  π : X ⟶ B
  t : B ⟶ Spec (CommRingCat.of K)
  base : Set ↥B
  total : Set ↥X

namespace GeometricFamily
variable (F : GeometricFamily K)

def valid (b : Spec (CommRingCat.of K) ⟶ F.B) : Prop :=
  b ≫ F.t = 𝟙 _ ∧ b (IsLocalRing.closedPoint K) ∈ F.base

def points (b : Spec (CommRingCat.of K) ⟶ F.B) :=
  {x : Spec (CommRingCat.of K) ⟶ F.X // x ≫ F.π = b ∧ x (IsLocalRing.closedPoint K) ∈ F.total}

def occurs (k : ℕ) : Prop :=
  ∃ b : Spec (CommRingCat.of K) ⟶ F.B, F.valid b ∧ Nonempty (Fin k ↪ F.points b)

theorem sample {b : Spec (CommRingCat.of K) ⟶ F.B} (hb : F.valid b)
    {A : Type*} (s : Finset A) (j : ↥s → F.points b) (inj : Function.Injective j) :
    F.occurs s.card := by
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact ⟨b,hb,⟨e.toEmbedding.trans ⟨j,inj⟩⟩⟩

theorem count {A : Type*} (family : A → GeometricFamily K) (dim : A → ℕ × ℕ)
    (split : ∀ a, Strata (Smaller dim a))
    (decompose : ∀ a k, (family a).occurs k →
      Represents (fun b : Smaller dim a => (family b.val).occurs) (split a) k)
    (a : A) {b : Spec (CommRingCat.of K) ⟶ (family a).B} (hb : (family a).valid b) :
    Finite ((family a).points b) ∧ Nat.card ((family a).points b) ≤ countFamilies dim split a := by
  classical
  have h (s : Finset ((family a).points b)) : s.card ≤ countFamilies dim split a :=
    countFamilies_correct dim split (fun i => (family i).occurs) decompose a _ ((family a).sample hb s Subtype.val Subtype.val_injective)
  have fin : Finite ((family a).points b) := by
    by_contra hf
    let : Infinite ((family a).points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq ((family a).points b) (countFamilies dim split a + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ h s)
  let := Fintype.ofFinite ((family a).points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using h Finset.univ⟩
end GeometricFamily
end Q473Plus.Effect.Payload
