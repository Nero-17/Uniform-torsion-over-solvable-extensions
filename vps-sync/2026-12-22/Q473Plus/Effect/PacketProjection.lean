import Q473Plus.Effect.ProjectedCodes
import Q473Plus.Effect.StepGeometry
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

open CategoryTheory.Limits
abbrev ProjectionPacket (Input : Type) := Σ n : ℕ, Input × Subtype P × (Fin n → Subtype P)

def readPacket {Input : Type} (_ : Subtype P) (c : ProjectionPacket P Input) :
    Candidate (Subtype P) := .projection c.1 c.2.2.1 c.2.2.2

theorem packet_projection {Input : Type}
    (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)
    (a : Subtype P) [Smooth a.val.family.π]
    [IrreducibleSpace a.val.family.B]
    (n r d : ℕ) (hr : a.val.r = r+1) (hd : a.val.d = d+1)
    (dim : topologicalKrullDim a.val.family.B ≤ d)
    {L : Type} [Field L] (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}}
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (a.val.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.val.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.val.family.powers.p i ⁻¹' {b}) ≤ r)
    (image : ℕ → Input → Input)
    (denote : ∀ i, Input → Set ↥(a.val.family.powers.W i))
    (spec : ∀ i c, denote i (image i c) = a.val.family.powers.p i '' denote (i+1) c)
    (u : Input) (top : denote n u =
      pullback.fst (a.val.family.powers.q n ≫ a.val.family.t) f '' (j '' (p ⁻¹' Zᶜ)))
    (view : ∀ b parts, (checks a (some ⟨n,u,b,parts⟩) n).V =
      fun i => denote i (projectedCodes image n u i))
    (baseOK : ∀ ho hn, P (a.val.baseChild (fun i => denote i (projectedCodes image n u i))
      d hd dim ho hn).val)
    (fibOK : ∀ i bd ho proj hi hf, i < n →
      P (a.val.fibreChild (fun i => denote i (projectedCodes image n u i))
        r hr i (D i) bd ho proj hi hf).val) :
    ∃ (i : ProjectionPacket P Input) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  have h := fixed_power_open _ f j p t compat Z closed proper cover
  dsimp only at h
  rw [← top] at h
  let V := fun i => denote i (projectedCodes image n u i)
  obtain ⟨ht,ho,proj⟩ := projectedCodes_geometry a.val image denote spec n u h.1 h.2.1
  let base : Smaller (measure P) a :=
    ⟨⟨_,baseOK (ho 0 (Nat.zero_le _)).1 (ho 0 (Nat.zero_le _)).2⟩,
      (a.val.baseChild V d hd dim (ho 0 (Nat.zero_le _)).1 (ho 0 (Nat.zero_le _)).2).property⟩
  let part : Fin n → Smaller (measure P) a := fun i =>
    let bd : topologicalKrullDim ↥(V i.val) < D i.val :=
      lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (bound i.val i.isLt)
    let child := a.val.fibreChild V r hr i.val (D i.val) bd (ho _ i.isLt).1 (proj _ i.isLt)
      (fun b _ => irr _ i.isLt b) (fun b _ => fib _ i.isLt b)
    ⟨⟨child.val,fibOK i.val bd (ho _ i.isLt).1 (proj _ i.isLt)
      (fun b _ => irr _ i.isLt b) (fun b _ => fib _ i.isLt b) i.isLt⟩,child.property⟩
  refine ⟨⟨n,u,base.val,fun i => (part i).val⟩,n,base,part,rfl,?_,?_,?_⟩
  · rw [view]
    rfl
  · rw [view]
    exact fun _ => rfl
  · rw [view]
    change ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
      z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ V n
    change V n = denote n u at ht
    rw [ht]
    exact h.2.2
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
