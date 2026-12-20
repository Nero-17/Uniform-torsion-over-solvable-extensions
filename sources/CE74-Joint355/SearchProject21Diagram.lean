import SearchProject19BuildOn
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {A C K : Type} [Field K] [Encodable A] [Encodable C]

structure Diagram (K : Type) where
  p : ℕ
  r : ℕ
  base : Query K Empty
  rows : ℕ → Row K
  dom : Query K (Fin p)
  graph : Query K (Fin r ⊕ Fin p)
  outside : Query K (Fin r)

def Diagram.tests (d : Diagram K) : Tests K :=
  imageTests d.base (fun i => (d.rows i).fwd) (fun i => (d.rows i).bwd) d.dom d.graph d.outside

inductive Realized (occ : A → ℕ → Prop) (b : A) (fs : List A)
    (d : Diagram K) : ℕ → Prop where
  | mk
    (s : Finset ℕ) (op : List ℕ → Prop) (bad : List ℕ → Finset ℕ)
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure K) → ¬ op [] → occ b s.card)
    (child : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) → op xs →
      occ (fs[xs.length]?.getD b) (bad xs).card ∧
      bad xs ⊆ s ∧ ∀ j ∈ s, ∃ v : Fin (d.rows xs.length).width → AlgebraicClosure K,
        holds id (d.rows xs.length).prior v ∧
        (j ∈ bad xs ↔ holds id (d.rows xs.length).child v) ∧
        holds id (d.rows xs.length).source v ∧
        (op (j :: xs) ↔ holds id (d.rows xs.length).nextOpen v))
    (coord : List ℕ → Fin d.p → AlgebraicClosure K)
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → holds id d.dom (coord xs))
    {G T : Type} (act : G → (Fin d.r → AlgebraicClosure K) → Fin d.r → AlgebraicClosure K)
    (stable : ∀ xs σ y, holds id d.graph (Sum.elim y (coord xs)) →
      holds id d.graph (Sum.elim (act σ y) (coord xs)))
    (target : Set (Fin d.r → AlgebraicClosure K)) (exception : T → Set (Fin d.r → AlgebraicClosure K))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id d.outside y → y ∈ target ∧ y ∉ exception t) :
      Realized occ b fs d s.card

def setup21 (diagram : A → A → List A → C → Diagram K)
    (trace : A → C → Bool) (solve : Query K Empty → Bool) : SetUp A C K :=
  ⟨fun a b fs c => (diagram a b fs c).tests,trace,solve⟩

theorem projectOK21 (occ : A → ℕ → Prop)
    (diagram : A → A → List A → C → Diagram K)
    (trace : A → C → Bool) (solve : Query K Empty → Bool)
    (correct : ∀ p, solve p = true ↔ holds id p (Empty.elim : Empty → AlgebraicClosure K))
    (geo : ∀ a b fs c, trace a c = true → (diagram a b fs c).tests.Valid fs.length →
      ∀ m, occ a m → Realized occ b fs (diagram a b fs c) m) :
    ∀ a t b fs, read (setup21 diagram trace solve).test a t = some (b,fs) →
      ∀ m, occ a m → Nonempty (Project19Fibre occ b fs m) := by
  refine SetUp.realize (setup21 diagram trace solve) occ correct ?_
  intro a b fs c ht hv m hm
  cases geo a b fs c ht hv m hm with
  | @mk s op bad small child coord top G T act stable target exception receipt t checked sound off =>
    let d := diagram a b fs c
    exact buildOn occ b fs d.base d.rows d.dom d.graph d.outside hv s op bad small child
      coord top act stable target exception receipt t checked sound off

#print axioms projectOK21
end Q473Plus.Effect.FiniteProof.Project19
