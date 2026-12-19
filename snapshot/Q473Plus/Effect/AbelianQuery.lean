import Q473Plus.Effect.PointBind
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
    (one : R) (P : Query R (Fin r ⊕ I))
    (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))

def symOpTest : Query R I :=
  allPt (normPoint one P) (id) <|
  allPt (normPoint one P) (Sum.inr ∘ id) <|
  allPt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ id) <|
  .imp (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id)) <|
  (opAt G (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id))

def assocOpTest : Query R I :=
  allPt (normPoint one P) (id) <|
  allPt (normPoint one P) (Sum.inr ∘ id) <|
  allPt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ id) <|
  allPt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id) <|
  allPt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id) <|
  allPt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id) <|
  .imp (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id)) <|
  .imp (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id)) <|
  .imp (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id)) <|
  (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id))

def unitTest : Query R I :=
  somePt (normPoint one P) (id) <|
  allPt (normPoint one P) (Sum.inr ∘ id) <|
  .both (opAt G (Sum.inr ∘ Sum.inl) (Sum.inl) (Sum.inl) (Sum.inr ∘ Sum.inr ∘ id))
    (somePt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ id) (opAt G (Sum.inr ∘ Sum.inl) (Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ id)))

def abelianQuery : Query R I :=
  .both (symOpTest one P G) (.both (assocOpTest one P G) (unitTest one P G))

variable (c : R → k) (x : I → Ω) (op : normCarrier c P x → normCarrier c P x → normCarrier c P x)
    (graph : ∀ a b d : normCarrier c P x,
      holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) ↔ op a b = d)

include graph in
theorem symOpTest_spec : holds c (symOpTest one P G) x ↔ ∀ a b, op a b = op b a := by
  unfold symOpTest
  rw [allPt_spec]
  apply forall_congr'
  intro a
  rw [allPt_spec]
  apply forall_congr'
  intro b
  rw [allPt_spec]
  have eq (d : normCarrier c P x) := graph a b d
  constructor
  · intro h
    specialize h (op a b)
    rw [holds,opAt_spec,opAt_spec] at h
    exact ((graph b a _).mp (h ((graph a b _).mpr rfl))).symm
  · intro h d
    rw [holds,opAt_spec,opAt_spec]
    exact fun hd => (graph b a d).mpr (h.symm.trans ((eq d).mp hd))

include graph in
theorem assocOpTest_spec : holds c (assocOpTest one P G) x ↔
    ∀ a b d, op (op a b) d = op a (op b d) := by
  unfold assocOpTest
  rw [allPt_spec]
  apply forall_congr'
  intro a
  rw [allPt_spec]
  apply forall_congr'
  intro b
  rw [allPt_spec]
  apply forall_congr'
  intro d
  constructor
  · intro h
    rw [allPt_spec] at h
    specialize h (op a b)
    rw [allPt_spec] at h
    specialize h (op b d)
    rw [allPt_spec] at h
    specialize h (op (op a b) d)
    simp only [holds,opAt_spec] at h
    exact ((graph a (op b d) _).mp (h ((graph a b _).mpr rfl) ((graph b d _).mpr rfl)
      ((graph (op a b) d _).mpr rfl))).symm
  · intro h
    rw [allPt_spec]
    intro l
    rw [allPt_spec]
    intro u
    rw [allPt_spec]
    intro v
    simp only [holds,opAt_spec]
    intro h1 h2 h3
    apply (graph a u v).mpr
    have eq1 := (graph a b l).mp h1
    have eq2 := (graph b d u).mp h2
    have eq3 := (graph l d v).mp h3
    exact (congrArg (op a) eq2.symm).trans (h.symm.trans
      ((congrArg (fun t => op t d) eq1).trans eq3))

include graph in
theorem unitTest_spec : holds c (unitTest one P G) x ↔
    ∃ e, ∀ a, op e a = a ∧ ∃ b, op a b = e := by
  unfold unitTest
  rw [somePt_spec]
  apply exists_congr
  intro e
  rw [allPt_spec]
  apply forall_congr'
  intro a
  rw [holds,opAt_spec,somePt_spec]
  apply and_congr (graph e a a)
  apply exists_congr
  intro b
  rw [opAt_spec]
  exact graph a b e

include graph in
theorem abelianQuery_spec : holds c (abelianQuery one P G) x ↔
    (∀ a b, op a b = op b a) ∧ (∀ a b d, op (op a b) d = op a (op b d)) ∧
    ∃ e, ∀ a, op e a = a ∧ ∃ b, op a b = e := by
  rw [abelianQuery,holds,holds,symOpTest_spec one P G c x op graph,
    assocOpTest_spec one P G c x op graph,unitTest_spec one P G c x op graph]
end Q473Plus.Effect.Atlas.Query
