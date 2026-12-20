import MonoModelCharts

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C B D : SeedAtlas a n)
    (l : Query K (Fin C.m ⊕ Fin D.m)) (r : Query K (Fin B.m ⊕ Fin D.m))

def monoModelOverlap : Query K (Fin C.m ⊕ Fin B.m) :=
  .some D.m (.both
    (.both (rename (Sum.elim (fun i => Sum.inr (Sum.inl i)) Sum.inl) l)
      (rename (Sum.elim (fun i => Sum.inr (Sum.inr i)) Sum.inl) r))
    (rename Sum.inl (patchBase D.E)))

theorem monoModelOverlap_eqs
    (left : ∀ (u : D.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω),
      holds id l (Sum.elim (fun j => v (C.x j)) (fun j => u (D.x j))) ↔
        Payload.chartPoint C.chart v = Payload.chartPoint D.chart u)
    (right : ∀ (u : D.R →ₐ[K] Ω) (w : B.R →ₐ[K] Ω),
      holds id r (Sum.elim (fun j => w (B.x j)) (fun j => u (D.x j))) ↔
        Payload.chartPoint B.chart w = Payload.chartPoint D.chart u)
    (cover : ∀ (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω),
      Payload.chartPoint C.chart v = Payload.chartPoint B.chart w →
      ∃ u : D.R →ₐ[K] Ω, Payload.chartPoint C.chart v = Payload.chartPoint D.chart u)
    (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω) :
    holds id (monoModelOverlap C B D l r)
      (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
        Payload.chartPoint C.chart v = Payload.chartPoint B.chart w := by
  unfold monoModelOverlap
  have first (z : Fin D.m → Ω) :
      Sum.elim z (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ∘
        Sum.elim (fun i => Sum.inr (Sum.inl i)) Sum.inl =
      Sum.elim (fun j => v (C.x j)) z := by funext i; cases i <;> rfl
  have second (z : Fin D.m → Ω) :
      Sum.elim z (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ∘
        Sum.elim (fun i => Sum.inr (Sum.inr i)) Sum.inl =
      Sum.elim (fun j => w (B.x j)) z := by funext i; cases i <;> rfl
  simp only [holds, holds_rename, first, second]
  constructor
  · rintro ⟨z,⟨hl,hr⟩,he⟩
    obtain ⟨u,hu⟩ := (patch_points D.x D.full D.E D.rel z).mp ((patchBase_spec _ _).mp he)
    have e : z = fun j => u (D.x j) := (funext hu).symm
    subst z
    exact ((left u v).mp hl).trans ((right u w).mp hr).symm
  · intro h
    obtain ⟨u,hu⟩ := cover w v h
    have he := (patchBase_spec _ _).mpr ((patch_points D.x D.full D.E D.rel
      (fun j => u (D.x j))).mpr ⟨u,fun _ => rfl⟩)
    exact ⟨_,⟨(left u v).mpr hu,(right u w).mpr (h.symm.trans hu)⟩,he⟩

#print axioms monoModelOverlap_eqs
end Q473Plus.Effect.FiniteProof.Project19
