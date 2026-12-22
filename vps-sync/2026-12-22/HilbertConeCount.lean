import HilbertAtlasCode
import HilbertCones
import HilbertFiniteAtlas

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial RankTables

variable {K R : Type} [Field K] {X Y : Scheme.{0}} {n r m l t : ℕ}

noncomputable def hilbertLocalValue (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    {L : Type} [Field L] [Algebra K L] (a : hilbertChartPoints U p L) : markedPoints q L :=
  ⟨a.2.val ≫ f a.1, by rw [Category.assoc,mapBase,a.2.property]⟩

structure HilbertConeModel (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (c : R → K) (one : R) (valid : Query R (Fin n)) (D : PresentationCode R n)
    (slots : Fin m → Fin r → Fin n)
    (ambient : Fin l → Formula (R ⊕ Fin n) (Fin 1 × Fin r))
    (lawGraph : Fin t → Formula (R ⊕ Fin n) (Fin 3 × Fin r))
    (L : Type) [Field L] [Algebra K L] where
  W : markedPoints q L → Type
  [groups : ∀ y, AddCommGroup (W y)]
  [modules : ∀ y, Module L (W y)]
  [dims : ∀ y, FiniteDimensional L (W y)]
  rank : ∀ y, Module.finrank L (W y) = r
  embed : ∀ y, (W y ≃ₗ[L] (Fin r → L)) → Fin n → L
  S : ∀ y, Set (Fin 1 → W y)
  G : ∀ y, Set (Fin 3 → W y)
  hs : ∀ y b z, Query.holds c (Query.coneQuery one ambient) (Sum.elim (embed y b) z) ↔
    Query.inFrame b z ∈ S y
  hg : ∀ y b z, Query.holds c (Query.coneQuery one lawGraph) (Sum.elim (embed y b) z) ↔
    Query.inFrame b z ∈ G y
  v : ∀ y, Fin m → W y
  hn : ∀ y i, v y i ≠ 0
  marks : ∀ y i b, embed y b ∘ slots i = normalizeProjective (b (v y i)) (by simp [hn])
  forget : ∀ y z b d, embed y b = embed z d → y = z
  validSpec : ∀ x, Query.holds c valid x ↔ ∃ y b, embed y b = x
  frame : ∀ a : hilbertChartPoints U p L, W (hilbertLocalValue U p q f mapBase a) ≃ₗ[L] (Fin r → L)
  code : hilbertChartPoints U p L → Fin D.1 → L
  overlap : ∀ a b, code a = code b ↔ a.2.val ≫ U.f a.1 = b.2.val ≫ U.f b.1
  cover : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ a, code a = x
  graph : ∀ a, Joint.relation D.2.2.2 c (embed (hilbertLocalValue U p q f mapBase a) (frame a)) (code a)

set_option maxHeartbeats 2200000 in
theorem hilbert_cone_model_count {K R : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) [Fintype U.I₀] (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    {n : ℕ} (valid : Query R (Fin n))
    (D : PresentationCode R n) (hone : c one = 1)
    {w m l t : ℕ} (slots : Fin m → Fin w → Fin n)
    (ambient : Fin l → Formula (R ⊕ Fin n) (Fin 1 × Fin w))
    (lawGraph : Fin t → Formula (R ⊕ Fin n) (Fin 3 × Fin w))
    (separated : solve (Query.separationSentence one valid slots
      (Query.coneQuery one ambient) (Query.coneQuery one lawGraph)) = true)
    (ok : Query.checkOrbit solve one valid
      (Query.unitExists one w (Query.guardedAction valid slots one
        (Query.familyAction valid one (Query.coneQuery one ambient) (Query.coneQuery one lawGraph)))) D = true)
    (model : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertConeModel U p q f mapBase c one valid D slots ambient lawGraph L))
    {degree : ℕ}
    (A : U.I₀ → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    (j : ∀ i, U.X i ⟶ Spec (.of (A i))) [∀ i, Mono (j i)]
    (overK : ∀ i, j i ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A i))) = U.f i ≫ p)
    (r : U.I₀ → ℕ) (x : ∀ i, Fin (r i) → A i)
    (full : ∀ i, Algebra.adjoin K (Set.range (x i)) = ⊤)
    (eqns : ∀ i, Finset (MvPolynomial (Fin (r i)) K))
    (vanish : ∀ i, ∀ e ∈ eqns i, aeval (x i) e = 0)
    (bound : U.I₀ → ℕ)
    (count : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ degree → ∀ i,
      Finite {z : Fin (r i) → L // ∀ e ∈ eqns i, aeval z e = 0} ∧
        Nat.card {z : Fin (r i) → L // ∀ e ∈ eqns i, aeval z e = 0} ≤ bound i) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ ∑ i, bound i := by
  refine recognize_affine_count U p q refs f mapBase c one solve correct valid _ D ok ?_
    A j overK r x full eqns vanish bound count
  intro L _ _ _
  obtain ⟨M⟩ := model L
  letI := M.groups
  letI := M.modules
  letI := M.dims
  let data := fun a : hilbertChartPoints U p L =>
    M.embed (hilbertLocalValue U p q f mapBase a) (M.frame a)
  obtain ⟨encode,inj,image,rel⟩ :=
    hilbert_atlas_code U p D c data M.code M.overlap M.cover M.graph
  exact interpretHilbertCones U p q f c one hone solve (correct L) valid
    (W := M.W) M.rank M.embed slots ambient lawGraph D encode inj image data rel
    (fun a => ⟨hilbertLocalValue U p q f mapBase a,M.frame a,rfl,rfl⟩)
    separated M.S M.G M.hs M.hg M.v M.hn M.marks M.forget M.validSpec

end Q473Plus.Effect.Payload
