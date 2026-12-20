import CommonTableCertificate
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query Payload
variable {A C : Type} [Encodable A] [Encodable C]
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (layer : A → ℕ)
    (diagram : ∀ a : A, A → List A → C → Diagram (F (layer a)))
    (trace : A → A → List A → C → Bool)

def currentTest (a b : A) (fs : List A) (c : C) : Bool :=
  trace a b fs c && (diagram a b fs c).tests.run
    (fieldDecision decideAtlas (z (layer a)) (P (layer a)) (rep (layer a))) fs.length

theorem currentTest_spec (a b : A) (fs : List A) (c : C) :
    currentTest F z P rep layer diagram trace a b fs c = true ↔
      trace a b fs c = true ∧ (diagram a b fs c).tests.Valid fs.length := by
  rw [currentTest, Bool.and_eq_true, Tests.run_spec _ _
    (fieldDecision_correct decideAtlas (z (layer a)) (P (layer a)) (rep (layer a)) decideAtlas_correct)]

theorem currentSafe (occ : A → ℕ → Prop)
    (geo : ∀ a b fs c, trace a b fs c = true → (diagram a b fs c).tests.Valid fs.length →
      ∀ m, occ a m → Realized occ b fs (diagram a b fs c) m)
    (a : A) (code : ℕ) (b : A) (fs : List A)
    (yes : read (currentTest F z P rep layer diagram trace) a code = some (b,fs))
    (m : ℕ) (hm : occ a m) : Nonempty (Project19Fibre occ b fs m) := by
  obtain ⟨c,_,ok⟩ := read_spec _ _ _ _ _ yes
  obtain ⟨ht,hv⟩ := (currentTest_spec _ _ _ _ _ _ _ _ _ _ _).mp ok
  cases geo a b fs c ht hv m hm with
  | @mk s op bad small child coord top G T act stable target exception receipt t checked sound off =>
    let d := diagram a b fs c
    exact buildOn occ b fs d.base d.rows d.dom d.graph d.outside hv s op bad small child
      coord top act stable target exception receipt t checked sound off
#print axioms currentSafe
end Q473Plus.Effect.FiniteProof.Project19
