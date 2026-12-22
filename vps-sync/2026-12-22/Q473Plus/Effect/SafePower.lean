import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.ChartPoint
import Q473Plus.Effect.ExceptionalSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)

set_option maxHeartbeats 800000 in
theorem safe_power (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}}
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (A E : Set T) (closed : IsClosed (A ∪ E)) (proper : (A ∪ E)ᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ A ∪ E)
    {m : ℕ} (src aux exc : Query K (Fin m)) (edge : Query K (Fin m ⊕ Fin C.m))
    (ref : (Fin m → Ω) → ↥Y → Prop)
    (sound : ∀ x z, chartPoint C x z → ∀ y, Atlas.Query.holds id edge (Sum.elim y x) →
      Atlas.Query.holds id src y → ∃ w, ref y w ∧ (j ≫ pullback.fst _ f) w = z)
    (write : ∀ (v : C.R →ₐ[K] Ω) (u : Spec (CommRingCat.of Ω) ⟶ Y),
      u ≫ (j ≫ pullback.fst _ f) = Spec.map (CommRingCat.ofHom v.toRingHom) ≫ C.chart →
      ∃ y, Atlas.Query.holds id edge (Sum.elim y (fun i => v (C.x i))) ∧
        Atlas.Query.holds id src y ∧ ref y (u (IsLocalRing.closedPoint Ω)))
    (ha : ∀ y w, Atlas.Query.holds id src y → ref y w → (Atlas.Query.holds id aux y ↔ p w ∈ A))
    (he : ∀ y w, Atlas.Query.holds id src y → ref y w → (Atlas.Query.holds id exc y ↔ p w ∈ E)) :
    let π := a.family.powers.q n ≫ a.family.t
    LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
    ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
      (∀ (x : Fin C.m → Ω) z, chartPoint C x z →
        (Atlas.Query.holds id (exceptionalSeed 1 src aux exc edge) x ↔ z ∈ U)) ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U := by
  have h := fixed_power_open _ f j p t compat (A ∪ E) closed proper cover
  refine ⟨inferInstance,base,_,h.1,h.2.1,?_,h.2.2⟩
  intro x z hx
  rw [Set.image_image]
  refine exceptionalSeed_spec id 1 rfl src aux exc edge
    (fun w => (j ≫ pullback.fst _ f) w) p A E ref x z (sound x z hx) ?_ ha he
  intro w hw
  obtain ⟨v,hv,hz⟩ := hx
  let : Countable (Y.residueField w) :=
    residue_countable (j ≫ pullback.snd _ f) w
  obtain ⟨u,hu,eq⟩ := lift_geometric (j ≫ pullback.fst _ f) large
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ C.chart) w (hw.trans hz.symm)
  have e := write v u hu
  rw [eq,show (fun i => v (C.x i)) = x from funext hv] at e
  exact e
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
