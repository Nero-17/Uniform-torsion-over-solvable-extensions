import ExactJoinLie19Check
import ExactJoinLie19Local

namespace Q473Plus.Lie.Greenberg.RawOps

variable {C A T : Type} [CommRing A] [DecidableEq A]
  {o : RawOps C} {e : C → A} (h : o.Models e)

abbrev MinorPacket (C T : Type) := List C × C × T × List (Expression C)

def checkMinor (o : RawOps C) (computeDet : List C → T → C)
    (F : List C) (z : C) (w : MinorPacket C T) : Bool :=
  (w.1.all fun g => F.any fun f => o.eqB g f) &&
    o.eqB z (o.mul w.2.1 (computeDet w.1 w.2.2.1)) &&
    o.checkKills F w.1 w.2.1 w.2.2.2

def decodedMinor (det : List A → T → A)
    (F : Finset A) (z : A) (w : MinorPacket A T) : Prop :=
  (∀ g ∈ w.1, g ∈ F) ∧
    z = w.2.1 * det w.1 w.2.2.1 ∧
    ∀ a ∈ F, ∃ u ∈ w.2.2.2, u.value w.1.toFinset = w.2.1 * a

def readMinor (e : C → A) (w : MinorPacket C T) : MinorPacket A T :=
  (w.1.map e,e w.2.1,w.2.2.1,w.2.2.2.map (expr e))

include h in
theorem checkMinor_spec (computeDet : List C → T → C) (det : List A → T → A)
    (hcalc : ∀ G t, e (computeDet G t) = det (G.map e) t)
    (F : List C) (z : C) (w : MinorPacket C T) :
    o.checkMinor computeDet F z w = true ↔
      decodedMinor det (inputs e F) (e z) (readMinor e w) := by
  obtain ⟨G,q,t,w⟩ := w
  simp only [checkMinor, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, h.eqB, h.mul, hcalc, checkKills_spec h,
    readMinor, decodedMinor, and_assoc]
  constructor
  · rintro ⟨hsub, hz, hw⟩
    refine ⟨?_, hz, ?_⟩
    · intro g hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      obtain ⟨f, hf, he⟩ := hsub b hb
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, he.symm⟩)
    · intro a ha
      obtain ⟨u, hu, hv⟩ := hw a ha
      exact ⟨expr e u, List.mem_map.mpr ⟨u, hu, rfl⟩, hv⟩
  · rintro ⟨hsub, hz, hw⟩
    refine ⟨?_, hz, ?_⟩
    · intro b hb
      have hg := hsub (e b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      obtain ⟨f, hf, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
      exact ⟨f, hf, he.symm⟩
    · intro a ha
      obtain ⟨v, hv, he⟩ := hw a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact ⟨u, hu, he⟩

theorem lift_list {U V : Type} {f : U → V} (hf : Function.Surjective f) (l : List V) :
    ∃ k : List U, k.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨b,rfl⟩ := hf a
    obtain ⟨k,rfl⟩ := ih
    exact ⟨b::k,rfl⟩

include h in
theorem readMinor_onto : Function.Surjective (readMinor (T := T) e) := by
  rintro ⟨G,q,t,w⟩
  obtain ⟨L,rfl⟩ := lift_list h.onto G
  obtain ⟨r,rfl⟩ := h.onto q
  obtain ⟨v,rfl⟩ := lift_list (expr_onto h.onto) w
  exact ⟨(L,r,t,v),rfl⟩

theorem chart_of_local_generation (I : Ideal A) (hp : I.IsPrime)
    (F : Finset A) (det : List A → T → A) (G : List A) (t : T)
    (sub : ∀ a ∈ G, a ∈ F) (hJ : det G t ∉ I)
    (gen : ∀ a ∈ F, ∃ q : A, q ∉ I ∧ q*a ∈ Ideal.span (G.toFinset : Set A)) :
    ∃ z w, z ∉ I ∧ decodedMinor det F z w := by
  obtain ⟨q,_,hz,hq⟩ := common_local_denominator_jacobian I hp F G.toFinset gen _ hJ
  choose f hf using fun a : ↥F => hq a.val a.property
  refine ⟨q*det G t,(G,q,t,F.attach.toList.map f),hz,sub,rfl,?_⟩
  intro a ha
  exact ⟨f ⟨a,ha⟩,List.mem_map.mpr ⟨⟨a,ha⟩,by simp,rfl⟩,hf ⟨a,ha⟩⟩

end Q473Plus.Lie.Greenberg.RawOps
