import HilbertRecognize
import Q473Plus.Effect.FrameMove

namespace Q473Plus.Effect.Payload
open Atlas RankTables MvPolynomial CategoryTheory AlgebraicGeometry

set_option maxHeartbeats 1400000 in
theorem interpretHilbertCones {K L R₀ : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {A B : Scheme.{0}} (U : A.OpenCover.{0}) (π : A ⟶ Spec (.of K)) (ρ : B ⟶ Spec (.of K))
    (f : ∀ i, U.X i ⟶ B)
    (c : R₀ → K) (one : R₀) (hone : c one = 1)
    (decideSentence : Query R₀ Empty → Bool)
    (correct : ∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → L))
    {p : ℕ} (validTest : Query R₀ (Fin p))
    {W : markedPoints ρ L → Type} [∀ y, AddCommGroup (W y)]
    [∀ y, Module L (W y)] [∀ y, FiniteDimensional L (W y)]
    {r : ℕ} (rank : ∀ y, Module.finrank L (W y) = r)
    (embed : ∀ y, (W y ≃ₗ[L] (Fin r → L)) →
      Fin p → L)
    {m : ℕ} (slots : Fin m → Fin r → Fin p)
    {l t : ℕ}
    (ambient : Fin l → Formula (R₀ ⊕ Fin p) (Fin 1 × Fin r))
    (lawGraph : Fin t → Formula (R₀ ⊕ Fin p) (Fin 3 × Fin r))
    (D : PresentationCode R₀ p)
    (encode : markedPoints π L → Fin D.1 → L) (inj : Function.Injective encode)
    (image : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ y, encode y = x)
    (data : hilbertChartPoints U π L → Fin p → L)
    (rel : ∀ a, Joint.relation D.2.2.2 c (data a) (encode (chartImage U π a)))
    (evaluation : ∀ a : hilbertChartPoints U π L,
      ∃ (y : markedPoints ρ L) (b : W y ≃ₗ[L] (Fin r → L)), embed y b = data a ∧ a.2.val ≫ f a.1 = y.val) :
    let variety := Query.coneQuery one ambient
    let addition := Query.coneQuery one lawGraph
    let X := Query.coneIdeal (Ω := L) c ambient
    let Z := Query.coneIdeal (Ω := L) c lawGraph
    let hx : ∀ y, Query.holds c validTest y → (X y).IsRadical :=
      fun y _ => Query.coneIdeal_radical c ambient y
    let hg : ∀ y, Query.holds c validTest y → (Z y).IsRadical :=
      fun y _ => Query.coneIdeal_radical c lawGraph y
    let vx : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c variety (Sum.elim y z) ↔
        z ∈ zeroLocus L (X y) := fun y _ => Query.coneQuery_spec c one ambient y
    let vg : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c addition (Sum.elim y z) ↔
        z ∈ zeroLocus L (Z y) := fun y _ => Query.coneQuery_spec c one lawGraph y
    ∀ (separated : decideSentence (Query.separationSentence one validTest slots variety addition) = true)
    (S : ∀ y, Set (Fin 1 → W y)) (G₀ : ∀ y, Set (Fin 3 → W y))
    (hs : ∀ y f z, Query.holds c variety (Sum.elim (embed y f) z) ↔ Query.inFrame f z ∈ S y)
    (hg₀ : ∀ y f z, Query.holds c addition (Sum.elim (embed y f) z) ↔ Query.inFrame f z ∈ G₀ y)
    (v : ∀ y, Fin m → W y) (hn : ∀ y i, v y i ≠ 0)
    (marks : ∀ y i f, embed y f ∘ slots i = normalizeProjective (f (v y i)) (by simp [hn]))
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (hv : ∀ x, Query.holds c validTest x ↔ ∃ y f, embed y f = x),
    Nonempty (HilbertChartInterpretation U π ρ f c validTest
      (Query.unitExists one r (Query.guardedAction validTest slots one
        (Query.familyAction validTest one variety addition))) D L) := by
    intro variety addition X Z hx hg vx vg separated S G₀ hs hg₀ v hn marks forget hv
    let sep : ∀ u y, Query.holds c validTest u → Query.holds c validTest y → X u = X y → Z u = Z y →
        (∀ t, u ∘ slots t = y ∘ slots t) → u = y :=
      (Query.separationSentence_spec c one validTest slots ambient lawGraph).mp
        ((correct _).mp separated)
    let moves := Query.exists_frame_move c one ambient lawGraph slots embed S G₀ hs hg₀ v hn marks
      validTest (fun y f => (hv _).mpr ⟨y,f,rfl⟩) sep
    let move := moves.choose
    let transport := moves.choose_spec
    let cov : ∀ (M : (Matrix (Fin r) (Fin r) L)ˣ) x, Query.holds c validTest x →
      let u := move (Query.frameEquiv M) x
      (∀ z, Query.holds c variety (Sum.elim x z) ↔ Query.actTuple M.val z ∈ zeroLocus L (X u)) ∧
      (∀ z, Query.holds c addition (Sum.elim x z) ↔ Query.actTuple M.val z ∈ zeroLocus L (Z u)) ∧
      ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
        u ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h := by
      intro M x valid
      obtain ⟨y,f,rfl⟩ := (hv x).mp valid
      dsimp only
      rw [show move (Query.frameEquiv M) (embed y f) = _ from transport y f (Query.frameEquiv M)]
      exact ⟨Query.cone_change c one ambient (embed y) (S y) (hs y) f M,
        Query.cone_change c one lawGraph (embed y) (G₀ y) (hg₀ y) f M,
        fun i => Query.slot_change (embed y) (slots i) (v y i) (hn y i) (marks y i) f M⟩
    let q := Query.familyAction validTest one variety addition
    let action : ∀ (M : (Matrix (Fin r) (Fin r) L)ˣ) x y,
      Query.holds c validTest x → (
      (Query.holds c q (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ∧
        ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
          y ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h) ↔
        move (Query.frameEquiv M) x = y) := by
      intro M x y h
      obtain ⟨tx,tg,tm⟩ := cov M x h
      have hu : Query.holds c validTest (move (Query.frameEquiv M) x) := by
        obtain ⟨a,f,rfl⟩ := (hv x).mp h
        exact (hv _).mpr ⟨a,f.trans _,(transport a f _).symm⟩
      exact Query.family_separates c one validTest variety addition X Z hx hg vx vg slots sep
        M x y _ hu tx tg tm
    let orbit := fun x y => Query.holds c validTest x ∧ ∃ g, move g x = y
    let orbitTest := Query.unitExists one r (Query.guardedAction validTest slots one q)
    let ho := Query.guardedAction_spec c one hone validTest slots q move action
    let change : ∀ y f g, orbit (embed y f) (embed y (f.trans g)) :=
      fun y f g => ⟨(hv _).mpr ⟨y,f,rfl⟩,g,transport y f g⟩
    let recover : ∀ y f z, orbit (embed y f) z → ∃ g, embed y (f.trans g) = z :=
      fun y f z h => h.2.imp fun g hg => (transport y f g).symm.trans hg
    exact ⟨{ encode := encode, inj := inj, image := image, data := data, rel := rel
             W := Fin r → L, V := W, embed := embed
             frames := fun y => ⟨LinearEquiv.ofFinrankEq _ _ (by simp [rank])⟩
             change := fun y a b => (ho _ _).mpr (change y a b)
             reflect := fun y a z h => recover y a z ((ho _ _).mp h)
             forget := forget, complete := hv, evaluation := evaluation }⟩

end Q473Plus.Effect.Payload
