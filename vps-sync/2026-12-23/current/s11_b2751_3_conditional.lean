import Mathlib
namespace Q473.CE74.PeriodDescent
variable {S V I : Type*} {Flag : V → Type*}

theorem descend (p : S -> V) (surj : Function.Surjective p)
    (F : forall x, Flag (p x))
    (flat : forall x y (h : p x = p y), Eq.mp (congrArg Flag h) (F x) = F y)
    (U : I -> Set V) (sec : forall i, U i -> S)
    (right : forall i v, p (sec i v) = v.val) :
    Exists fun G : forall v, Flag v => And (forall x, G (p x) = F x)
      (forall i v, Eq.mp (congrArg Flag (right i v)) (F (sec i v)) = G v.val) := by
  choose s hs using surj
  let G : forall v, Flag v := fun v => Eq.mp (congrArg Flag (hs v)) (F (s v))
  have pull : forall x, G (p x) = F x := fun x => flat _ _ (hs (p x))
  have transport (x : S) (v : V) (e : p x = v) :
      Eq.mp (congrArg Flag e) (F x) = G v := by
    subst v
    exact (pull x).symm
  exact Exists.intro G (And.intro pull (fun i v => transport _ _ (right i v)))

theorem transverse {T E D : Type*} (dp : E -> T) (ds : T -> E)
    (up : E -> D) (down : T -> D) (horizontal : D -> Prop)
    (sectionDiff : Function.RightInverse ds dp)
    (chain : forall e, up e = down (dp e))
    (griffiths : forall e, horizontal (up e))
    (full : forall e f, up e = up f -> dp e = dp f) :
    And (forall t, horizontal (down t)) (Function.Injective down) := by
  have compare (t : T) : up (ds t) = down t := by
    rw [chain, sectionDiff t]
  constructor
  · intro t
    rw [← compare t]
    exact griffiths _
  · intro t u h
    have eq := full (ds t) (ds u) ((compare t).trans (h.trans (compare u).symm))
    rwa [sectionDiff t, sectionDiff u] at eq

/-- On the common open, each translated lift lies over the same period. -/
theorem finitePeriodFibres {Deck Level Period Coeff : Type*} [Finite Deck]
    (W : Set V) (period : V -> Period) (forgetLevel : Level -> Period)
    (lifted : V -> Deck -> Level) (coeff : (Deck -> Level) -> Coeff)
    (base : V -> Coeff)
    (liesOver : forall v, v ∈ W -> forall d, forgetLevel (lifted v d) = period v)
    (factor : forall v, v ∈ W -> base v = coeff (lifted v))
    (levelFinite : forall y, Set.Finite {z | forgetLevel z = y})
    (baseFinite : forall c, Set.Finite {v | v ∈ W ∧ base v = c})
    (y : Period) : Set.Finite {v | v ∈ W ∧ period v = y} := by
  let L := {z | forgetLevel z = y}
  letI : Finite L := (levelFinite y).to_subtype
  have h := Set.finite_iUnion (fun t : Deck -> L =>
    baseFinite (coeff (fun d => (t d).val)))
  apply h.subset
  intro v hv
  obtain ⟨hw, hy⟩ := hv
  let t : Deck -> L := fun d => ⟨lifted v d, (liesOver v hw d).trans hy⟩
  exact Set.mem_iUnion.mpr ⟨t, hw, factor v hw⟩

end Q473.CE74.PeriodDescent
#print axioms Q473.CE74.PeriodDescent.descend
#print axioms Q473.CE74.PeriodDescent.transverse
#print axioms Q473.CE74.PeriodDescent.finitePeriodFibres

namespace Q473.CE74.PeriodDescent
variable {S V I : Type*} {Flag : V → Type*}

theorem sections_agree (p : S → V) (surj : Function.Surjective p)
    (F : ∀ x, Flag (p x))
    (flat : ∀ x y (h : p x = p y), Eq.mp (congrArg Flag h) (F x) = F y)
    (U : I → Set V) (sec : ∀ i, U i → S)
    (right : ∀ i v, p (sec i v) = v.val)
    (i j : I) (v : V) (hi : v ∈ U i) (hj : v ∈ U j) :
    Eq.mp (congrArg Flag (right i ⟨v, hi⟩)) (F (sec i ⟨v, hi⟩)) =
      Eq.mp (congrArg Flag (right j ⟨v, hj⟩)) (F (sec j ⟨v, hj⟩)) := by
  obtain ⟨G, _, hG⟩ := descend p surj F flat U sec right
  exact (hG i ⟨v, hi⟩).trans (hG j ⟨v, hj⟩).symm

theorem unique_flag (p : S → V) (surj : Function.Surjective p)
    (F : ∀ x, Flag (p x)) (G H : ∀ v, Flag v)
    (hg : ∀ x, G (p x) = F x) (hh : ∀ x, H (p x) = F x) : G = H := by
  funext v
  obtain ⟨x, rfl⟩ := surj v
  exact (hg x).trans (hh x).symm

end Q473.CE74.PeriodDescent
#print axioms Q473.CE74.PeriodDescent.sections_agree
#print axioms Q473.CE74.PeriodDescent.unique_flag
