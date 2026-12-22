import Q473Plus.Effect.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] {F : GeometricFamily K}

structure Tower (F : GeometricFamily K) where
  W : ℕ → Scheme.{0}
  q : ∀ i, W i ⟶ F.B
  start : IsIso (q 0)
  p : ∀ i, W (i+1) ⟶ W i
  j : ∀ i, W (i+1) ⟶ F.X
  cart : ∀ i, IsPullback (p i) (j i) (q i) F.π
  comp : ∀ i, p i ≫ q i = q (i+1)

namespace Tower
attribute [instance] start
variable (T : Tower F) (V : ∀ i, Set ↥(T.W i))
    {b : Spec (CommRingCat.of K) ⟶ F.B} {k : ℕ} (s : Fin k ↪ F.points b)

def basePart : GeometricFamily K :=
  { F with base := F.base ∩ (inv (T.q 0) ⁻¹' V 0)ᶜ }

def fibrePart (i : ℕ) : GeometricFamily K where
  X := T.W (i+1)
  B := T.W i
  π := T.p i
  t := T.q i ≫ F.t
  base := V i
  total := (V (i+1))ᶜ

def tuple : (xs : List ℕ) → (∀ x ∈ xs, x < k) →
    {z : Spec (CommRingCat.of K) ⟶ T.W xs.length // z ≫ T.q xs.length = b}
  | [], _ => ⟨b ≫ inv (T.q 0),by simp⟩
  | x :: xs, h =>
    let z := tuple xs (fun a ha => h a (List.mem_cons_of_mem _ ha))
    let y := s ⟨x,h x (List.mem_cons_self ..)⟩
    let e := z.property.trans y.property.1.symm
    ⟨(T.cart xs.length).lift z.val y.val e, by
      erw [← T.comp xs.length,← Category.assoc,IsPullback.lift_fst,z.property]⟩

theorem tuple_step (xs : List ℕ) (x : ℕ) (h : ∀ a ∈ x :: xs, a < k) :
    (T.tuple s (x :: xs) h).val ≫ T.p xs.length =
      (T.tuple s xs (fun a ha => h a (List.mem_cons_of_mem _ ha))).val ∧
    (T.tuple s (x :: xs) h).val ≫ T.j xs.length =
      (s ⟨x,h x (List.mem_cons_self ..)⟩).val := by
  rw [tuple]
  exact ⟨IsPullback.lift_fst .., IsPullback.lift_snd ..⟩

def good (xs : List ℕ) : Prop :=
  ∃ h : ∀ x ∈ xs, x < k, (T.tuple s xs h).val (IsLocalRing.closedPoint K) ∈ V xs.length

theorem bad_sample (hb : F.valid b) (xs : List ℕ) (h : ∀ x ∈ xs, x < k)
    (hx : (T.tuple s xs h).val (IsLocalRing.closedPoint K) ∈ V xs.length)
    (a : Finset ℕ) (sub : ∀ x ∈ a, x < k)
    (avoid : ∀ x ∈ a, ¬ T.good V s (x :: xs)) :
    (T.fibrePart V xs.length).occurs a.card := by
  have valid : (T.fibrePart V xs.length).valid (T.tuple s xs h).val :=
    ⟨by change _ ≫ T.q xs.length ≫ F.t = _; rw [← Category.assoc,(T.tuple s xs h).property,hb.1],hx⟩
  have hh (x : ↥a) : ∀ y ∈ x.val :: xs, y < k := fun y hy =>
    (List.mem_cons.mp hy).elim (fun e => e.symm ▸ sub _ x.property) (h y)
  let v : ↥a → (T.fibrePart V xs.length).points (T.tuple s xs h).val := fun x =>
    ⟨(T.tuple s (x.val :: xs) (hh x)).val,(T.tuple_step s xs x.val (hh x)).1,
      fun hit => avoid _ x.property ⟨hh x,hit⟩⟩
  apply (T.fibrePart V xs.length).sample valid a v
  intro x y eq
  have he := congrArg (fun u => u ≫ T.j xs.length) (congrArg Subtype.val eq)
  change (T.tuple s (x.val :: xs) (hh x)).val ≫ T.j xs.length =
    (T.tuple s (y.val :: xs) (hh y)).val ≫ T.j xs.length at he
  rw [(T.tuple_step s xs x.val (hh x)).2,(T.tuple_step s xs y.val (hh y)).2] at he
  exact Subtype.ext (congrArg Fin.val (s.injective (Subtype.ext he)))

theorem represents_power {Child : Type*} (family : Child → GeometricFamily K)
    (n : ℕ) (base : Child) (f : ℕ → Child)
    (hb : family base = T.basePart V)
    (hf : ∀ i < n, family (f i) = T.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ T.W n, z ≫ T.q n ≫ F.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V n)
    (occ : F.occurs k) :
    Represents (fun c => (family c).occurs) (.power n base f) k := by
  classical
  obtain ⟨b,hvalid,⟨s⟩⟩ := occ
  have result : Represents (fun c => (family c).occurs) (.power n base f) (Finset.range k).card := by
    refine Represents.power _ (T.good V s) ?_ ?_ ?_
    · intro h
      rw [hb,Finset.card_range]
      refine ⟨b,⟨hvalid.1,hvalid.2,?_⟩,⟨s⟩⟩
      intro hit
      exact h ⟨by simp,by rw [tuple]; exact hit⟩
    · rintro xs hi ⟨h,hx⟩
      rw [hf _ hi]
      let a := (Finset.range k).filter (fun x => ¬ T.good V s (x :: xs))
      refine ⟨a,T.bad_sample V s hvalid xs h hx a ?_ ?_,fun x hy hz => Finset.mem_filter.mpr ⟨hy,hz⟩⟩
      · exact fun x ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      · exact fun x ha => (Finset.mem_filter.mp ha).2
    · rintro xs h _ ⟨hh,hit⟩
      subst n
      exact avoid _ (by rw [← Category.assoc,(T.tuple s xs hh).property,hvalid.1]) hit
  simpa using result
end Tower
end
end Q473Plus.Effect.Payload.GeometricFamily
