import SearchProject19Images
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {A C K : Type} [Encodable A] [Encodable C] [Field K]

structure SetUp (A C K : Type) where
  equations : A → A → List A → C → Tests K
  traceOK : A → C → Bool
  solve : Query K Empty → Bool

def SetUp.test (q : SetUp A C K) (a b : A) (fs : List A) (c : C) : Bool :=
  q.traceOK a c && (q.equations a b fs c).run q.solve fs.length

theorem SetUp.realize (q : SetUp A C K) (occ : A → ℕ → Prop)
    (correct : ∀ p, q.solve p = true ↔ holds id p (Empty.elim : Empty → AlgebraicClosure K))
    (interpret : ∀ a b fs c, q.traceOK a c = true → (q.equations a b fs c).Valid fs.length →
      ∀ m, occ a m → Nonempty (Project19Fibre occ b fs m))
    (a : A) (t : ℕ) (b : A) (fs : List A)
    (h : read q.test a t = some (b,fs)) (m : ℕ) (hm : occ a m) :
    Nonempty (Project19Fibre occ b fs m) := by
  obtain ⟨c,_,hc⟩ := read_spec q.test a b fs t h
  rw [SetUp.test, Bool.and_eq_true, Tests.run_spec _ _ correct] at hc
  exact interpret a b fs c hc.1 hc.2 m hm

theorem SetUp.emit (q : SetUp A C K) [DecidableEq A]
    (correct : ∀ p, q.solve p = true ↔ holds id p (Empty.elim : Empty → AlgebraicClosure K))
    (a b : A) (fs : List A) (c : C) (ht : q.traceOK a c = true)
    (hv : (q.equations a b fs c).Valid fs.length) :
    project19Check (read q.test) a (.project (.inr b) (fs.map Sum.inr))
      (Encodable.encode (b,fs,c)) = true := by
  have h : q.test a b fs c = true := by
    rw [SetUp.test, Bool.and_eq_true, Tests.run_spec _ _ correct]
    exact ⟨ht,hv⟩
  unfold project19Check
  rw [read_emit q.test a b fs c h]
  simp

def imageTests {p r : ℕ} (base : Query K Empty) (forward backward : ℕ → Query K Empty)
    (dom : Query K (Fin p)) (graph : Query K (Fin r ⊕ Fin p))
    (outside : Query K (Fin r)) : Tests K :=
  ⟨base,forward,backward,totalQuery dom graph,fibreLeaf 1 graph 1,outsideQuery graph outside⟩

theorem imageTests_last {p r n : ℕ} (base : Query K Empty)
    (forward backward : ℕ → Query K Empty) (dom : Query K (Fin p))
    (graph : Query K (Fin r ⊕ Fin p)) (outside : Query K (Fin r))
    (h : (imageTests base forward backward dom graph outside).Valid n)
    (x : Fin p → AlgebraicClosure K) (hx : holds id dom x) :
    (∃! y : Fin r → AlgebraicClosure K, holds id graph (Sum.elim y x)) ∧
      ∀ y : Fin r → AlgebraicClosure K, holds id graph (Sum.elim y x) → holds id outside y :=
  image_spec dom graph outside h.2.2.1 h.2.2.2.1 h.2.2.2.2 x hx

#print axioms SetUp.realize
#print axioms SetUp.emit
#print axioms imageTests_last
end Q473Plus.Effect.FiniteProof.Project19
