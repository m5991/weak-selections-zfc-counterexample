/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# Extension of weak selections does not give collectionwise normality

Let `F_2(X)` be the family of the subsets of `X` with one or two points, with the Vietoris topology. A weak selection for `X` is a
map `f : F_2(X) → X` with `f S ∈ S` for every `S`. V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2, asks:

Question 2: "Let X be a space such that for every discrete Z ∈ F(X), each weak selection for Z can be extended to a continuous
weak selection for X. Then, is it true that for every discrete Z ∈ F(X) there exists a pairwise-disjoint collection
{U_z : z ∈ Z} of clopen sets such that z ∈ U_z for each z ∈ Z? In particular, is it true that X is (strongly) cwH?"

Question 11: "Let X be a space such that for every Z ∈ F(X), each continuous weak selection for Z can be extended to a
continuous weak selection for X. Then, is it true that X is collectionwise normal?"

Here `F(X)` is the family of the nonempty closed sets, and cwH means collectionwise Hausdorff.

* `exists_space`: if a graph `E` on a linearly ordered set `D` has the combinatorial property `TournamentSpace.MarkedGraph D E`,
  then there is an ultranormal Hausdorff space in which every continuous weak selection for a nonempty closed set extends, with
  a nonempty closed discrete set whose points have no pairwise disjoint open neighbourhoods.
* `question_2_of_graph`, `question_11_of_graph`: so, if there is such a graph, the answer to both questions is no.

The property `MarkedGraph D E` is a HYPOTHESIS of these theorems. That a graph with this property exists on the ordinal `ω₂`
follows from a theorem of S. Shelah (*Colouring and non-productivity of ℵ₂-c.c.*, Ann. Pure Appl. Logic 84 (1997)), which is
proved in ZFC; this step is in `PROOF.md`, section 2, and is NOT formalised here.

The space is `TournamentSpace.Pt D E`. `TournamentSpace.extend`: every continuous weak selection for a nonempty closed set
extends. `TournamentSpace.not_expansion`: the closed discrete set of the centres has no pairwise disjoint open neighbourhoods.
The written proof is in `PROOF.md`. The first section (namespace `BingSelections`; some of its lemmas are not needed here) and
the lemmas `exists_selection_two` and `eq_of_rel` are taken from https://github.com/m5991/weak-selections-normal-space and
https://github.com/m5991/weak-selections-cantor-tree (Apache License 2.0).
-/

/-! ## Definitions

The definitions of `IsSelection`, `HasSelection` and `finiteFamily` are copied unchanged from google-deepmind/formal-conjectures
(Apache License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `X` is weakly orderable: there is a linear order whose order topology is contained in the
topology of `X`. -/
def WeaklyOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X

open Topology Filter

/-- Every continuous weak selection for `Z` can be extended to a continuous weak selection
for `X`. -/
def WeakSelectionsExtend {X : Type*} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∀ η, IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η →
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S

/-- `X` is strongly zero-dimensional: if `f` is a continuous function, then the sets `{f ≤ 0}` and `{1 ≤ f}` are separated by a
clopen set. For completely regular spaces this means that the covering dimension is at most zero (with finite covers by
functionally open sets, as usual for spaces that are not normal). -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ C : Set X, IsClopen C ∧ (∀ x, f x ≤ 0 → x ∈ C) ∧ ∀ x, 1 ≤ f x → x ∉ C

/-- `X` is ultranormal: any two disjoint closed sets are separated by a clopen set. -/
def Ultranormal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ H K : Set X, IsClosed H → IsClosed K → Disjoint H K → ∃ C : Set X, IsClopen C ∧ H ⊆ C ∧ Disjoint C K

/-! ## The proof -/

namespace BingSelections

/-! ### Neighbourhoods in the hyperspace, and weak selections from relations -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-- A relation that decides every pair of different points and is stable near every such pair gives
a continuous weak selection. -/
theorem hasSelection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') : HasSelection (finiteFamily X 2) := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ?_, hmem⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6

end Topology

section Separate

variable {X : Type*} [TopologicalSpace X]

theorem weaklyOrderable_of_injective {h : X → ℝ} (hc : Continuous h) (hi : Function.Injective h) :
    WeaklyOrderable X := by
  refine ⟨LinearOrder.lift' h hi, ?_⟩
  refine le_generateFrom ?_
  rintro s ⟨a, rfl | rfl⟩
  · exact isOpen_Ioi.preimage hc
  · exact isOpen_Iio.preimage hc

theorem lt_separated {Y : Type*} [LinearOrder Y] {a b : Y} (h : a < b) :
    ∃ U V : Set Y, @IsOpen Y (Preorder.topology Y) U ∧ @IsOpen Y (Preorder.topology Y) V ∧
      a ∈ U ∧ b ∈ V ∧ ∀ a' ∈ U, ∀ b' ∈ V, a' < b' := by
  let := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  exact order_separated h

theorem hasSelection_of_weaklyOrderable [T2Space X] [Nonempty X] (h : WeaklyOrderable X) :
    HasSelection (finiteFamily X 2) := by
  obtain ⟨o, ho⟩ := h
  refine hasSelection_two (fun p q => p < q) (fun p q hpq => ?_) (fun p q _ h => ?_)
  · exact ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) hpq⟩
  · obtain ⟨U, V, hU, hV, hp, hq, h1⟩ := lt_separated h
    exact ⟨U, V, ho U hU, ho V hV, hp, hq, h1⟩

end Separate

/-! ### Selections for discrete sets, and extensions -/

section Extend

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

omit [TopologicalSpace X] in
theorem finite_of_mem {n : ℕ} {S : Set X} (h : S ∈ finiteFamily X n) : S.Finite :=
  Set.finite_of_encard_le_coe h.2

/-- Every selection for the small subsets of a discrete set is continuous. -/
theorem isSelection_of_discrete {Z : Set X} [DiscreteTopology Z] {n : ℕ} {η : Set X → X}
    (h : ∀ S ∈ finiteFamily X n, S ⊆ Z → η S ∈ S) :
    IsSelection {S | S ∈ finiteFamily X n ∧ S ⊆ Z} η := by
  refine ⟨?_, fun S hS => h S hS.1 hS.2⟩
  have h1 : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (x ∈ Z → V ∩ Z ⊆ {x}) := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨V, hV, h2⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨x, hx⟩} : Set Z))
      refine ⟨V, hV, ?_, fun _ y hy => ?_⟩
      · have : (⟨x, hx⟩ : Z) ∈ Subtype.val ⁻¹' V := by rw [h2]; rfl
        exact this
      · have : (⟨y, hy.2⟩ : Z) ∈ Subtype.val ⁻¹' V := hy.1
        rw [h2] at this
        exact congrArg Subtype.val this
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hx⟩
  choose V hV hxV hVZ using h1
  rintro S ⟨hS, hSZ⟩
  obtain ⟨T, rfl⟩ := (finite_of_mem hS).exists_finset_coe
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_close (S := T) hV fun x _ => hxV x] with A hA hAZ
  congr 1
  refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨y, hy, h3⟩ := hA.2 x hx
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hy
  · obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 (hA.1 hy)
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hx

omit [TopologicalSpace X] in
theorem pair_mem (x b : X) : ({x, b} : Set X) ∈ finiteFamily X 2 :=
  ⟨⟨x, Or.inl rfl⟩, (Set.encard_insert_le ({b} : Set X) x).trans (by
    rw [Set.encard_singleton]; norm_num)⟩

end Extend

/-- A continuous weak selection chooses `u n` from `{u n, v n}` for large `n`, if it chooses the limit of the `u n` from the pair of
the two limits. -/
theorem eventually_chosen {X : Type*} [TopologicalSpace X] [T2Space X] {f : Set X → X} (hf : IsSelection (finiteFamily X 2) f)
    {a b : X} (hab : a ≠ b) (h : f {a, b} = a) {u v : ℕ → X} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    ∀ᶠ n in atTop, f {u n, v n} = u n ∧ u n ≠ v n := by
  classical
  let := TopologicalSpace.vietoris X
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have h1 : ∀ᶠ B in 𝓝 ((({a, b} : Finset X)) : Set X), B ∈ finiteFamily X 2 → f B ∈ U := by
    have h2 := hf.1 _ (pair_mem a b)
    have h3 := h2 (hU.mem_nhds (h.symm ▸ haU))
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
    simpa using h3
  obtain ⟨W, hW, hxW, h2⟩ := exists_close h1
  filter_upwards [hu ((hW a).mem_nhds (hxW a (by simp))), hv ((hW b).mem_nhds (hxW b (by simp))), hv (hV.mem_nhds hbV),
    hu (hU.mem_nhds haU)] with n h3 h4 h5 h6
  have h7 : f {u n, v n} ∈ U := by
    refine h2 _ ⟨?_, ?_⟩ (pair_mem _ _)
    · rintro y (rfl | rfl)
      · exact mem_iUnion₂.2 ⟨a, by simp, h3⟩
      · exact mem_iUnion₂.2 ⟨b, by simp, h4⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨u n, Or.inl rfl, h3⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨v n, Or.inr rfl, h4⟩
  have h8 : ∀ y, y ∈ U → y ∉ V := fun y hy hy' => Set.disjoint_left.1 hUV hy hy'
  refine ⟨?_, fun h9 => h8 _ h6 (h9 ▸ h5)⟩
  rcases hf.2 _ (pair_mem (u n) (v n)) with h9 | h9
  · exact h9
  · exact (h8 _ h7 (h9.symm ▸ h5)).elim


end BingSelections

/-! ## The tournament space over a graph `E` on a linearly ordered set `D`

Part A: the combinatorial hypothesis `MarkedGraph`, records, the space `Pt D E`, its topology, the Hausdorff property, the closed
discrete set of centres, the existence of records, and ultranormality. -/

open TopologicalSpace Set Topology Filter

namespace TournamentSpace

/-- The combinatorial hypothesis on a graph `E` on a linearly ordered set `D`. -/
structure MarkedGraph (D : Type) [LinearOrder D] (E : D → D → Prop) : Prop where
  symm : ∀ a b, E a b → E b a
  irrefl : ∀ a, ¬ E a a
  regular : (Cardinal.mk D).IsRegular
  uncountable : Cardinal.aleph0 < Cardinal.mk D
  small : ∀ x : D, Cardinal.mk {y : D // y ≤ x} < Cardinal.mk D
  marked : ∀ (S : Set D) (P : D → Finset D), Cardinal.mk S = Cardinal.mk D → (∀ a ∈ S, a ∈ P a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (P a) (P b)) →
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ E a b ∧ ∀ x ∈ P a, ∀ y ∈ P b, E x y → x = a ∧ y = b

/-- The tournaments on `D`: `T a b = true` means that `a` beats `b`. -/
def Tour (D : Type) : Type := {T : D → D → Bool // ∀ a b, a ≠ b → T b a = !T a b}

/-- A record: a set `C` of centres (one point, or the two ends of an edge of `E`), a rank `n`, a finite partial function `u` from
the subsets of `D` to the bits, and a finite set of claims `(a, T, b)` (the centre `a` pays attention to `b` with respect to the
tournament `T`; the bit of the claim is `T a b`), such that two claims with the same tournament and different sources have the
same bit if their targets are equal, or are adjacent and the smaller source is below both targets. -/
structure Rec (D : Type) [LinearOrder D] (E : D → D → Prop) where
  /-- the set of centres -/
  C : Set D
  /-- the rank -/
  n : ℕ
  /-- the unary coordinates -/
  u : Set D → Option Bool
  /-- the claims -/
  claims : Set (D × Tour D × D)
  hC : (∃ a, C = {a}) ∨ ∃ a b, a ≠ b ∧ E a b ∧ C = {a, b}
  hu : {A | u A ≠ none}.Finite
  hfin : claims.Finite
  hcl : ∀ a T b, (a, T, b) ∈ claims → a ∈ C ∧ b ∉ C
  rule : ∀ a T b a' b', (a, T, b) ∈ claims → (a', T, b') ∈ claims → a ≠ a' →
    (b = b' ∨ (E b b' ∧ min a a' < min b b')) → T.1 a b = T.1 a' b'

/-- The points of the tournament space: the centres (the points of `D`) and the records. -/
inductive Pt (D : Type) [LinearOrder D] (E : D → D → Prop)
  | cen (a : D)
  | rcd (r : Rec D E)

export Pt (cen rcd)

variable {D : Type} [LinearOrder D] {E : D → D → Prop}

/-- The record `r` satisfies the finitely many requirements `F`, `N`, `𝓑`, `L` at the centre `a`. -/
def InNb (r : Rec D E) (a : D) (F : Finset D) (N : ℕ) (𝓑 : Finset (Set D)) (L : Finset (Tour D × D)) : Prop :=
  a ∈ r.C ∧ (∀ b ∈ F, b ≠ a → b ∉ r.C) ∧ N ≤ r.n ∧
    (∀ A ∈ 𝓑, (a ∈ A → r.u A = some true) ∧ (a ∉ A → r.u A = some false)) ∧
    ∀ p ∈ L, p.2 ≠ a → (a, p.1, p.2) ∈ r.claims

/-- The basic neighbourhood of the centre `a` with the requirements `F`, `N`, `𝓑`, `L`. -/
def Nb (a : D) (F : Finset D) (N : ℕ) (𝓑 : Finset (Set D)) (L : Finset (Tour D × D)) : Set (Pt D E) :=
  {p | p = cen a ∨ ∃ r, p = rcd r ∧ InNb r a F N 𝓑 L}

theorem mem_Nb (a : D) (F : Finset D) (N : ℕ) (𝓑 : Finset (Set D)) (L : Finset (Tour D × D)) :
    (cen a : Pt D E) ∈ Nb a F N 𝓑 L := Or.inl rfl

theorem rcd_mem_Nb {r : Rec D E} {a : D} {F : Finset D} {N : ℕ} {𝓑 : Finset (Set D)} {L : Finset (Tour D × D)} :
    rcd r ∈ Nb a F N 𝓑 L ↔ InNb r a F N 𝓑 L := by
  constructor
  · rintro (h | ⟨r', h, h'⟩)
    · cases h
    · cases h
      exact h'
  · exact fun h => Or.inr ⟨r, rfl, h⟩

theorem cen_mem_Nb {b a : D} {F : Finset D} {N : ℕ} {𝓑 : Finset (Set D)} {L : Finset (Tour D × D)} :
    (cen b : Pt D E) ∈ Nb a F N 𝓑 L ↔ b = a := by
  constructor
  · rintro (h | ⟨r', h, -⟩)
    · exact Pt.cen.inj h
    · cases h
  · rintro rfl
    exact mem_Nb _ _ _ _ _

open scoped Classical in
/-- Two families of requirements at `a` combine. -/
theorem Nb_union_subset (a : D) (F F' : Finset D) (N N' : ℕ) (𝓑 𝓑' : Finset (Set D)) (L L' : Finset (Tour D × D)) :
    (Nb a (F ∪ F') (max N N') (𝓑 ∪ 𝓑') (L ∪ L') : Set (Pt D E)) ⊆ Nb a F N 𝓑 L ∩ Nb a F' N' 𝓑' L' := by
  rintro p (rfl | ⟨r, rfl, h1, h2, h3, h4, h5⟩)
  · exact ⟨mem_Nb _ _ _ _ _, mem_Nb _ _ _ _ _⟩
  · exact ⟨rcd_mem_Nb.2 ⟨h1, fun b hb => h2 b (Finset.mem_union_left _ hb), le_of_max_le_left h3,
        fun A hA => h4 A (Finset.mem_union_left _ hA), fun p hp => h5 p (Finset.mem_union_left _ hp)⟩,
      rcd_mem_Nb.2 ⟨h1, fun b hb => h2 b (Finset.mem_union_right _ hb), le_of_max_le_right h3,
        fun A hA => h4 A (Finset.mem_union_right _ hA), fun p hp => h5 p (Finset.mem_union_right _ hp)⟩⟩

/-- The topology of the tournament space: a set is open iff it contains a basic neighbourhood of each of its centres. So every
record is isolated. -/
instance : TopologicalSpace (Pt D E) where
  IsOpen U := ∀ a, cen a ∈ U → ∃ F N 𝓑 L, Nb a F N 𝓑 L ⊆ U
  isOpen_univ := fun _ _ => ⟨∅, 0, ∅, ∅, Set.subset_univ _⟩
  isOpen_inter := fun U V hU hV a ha => by
    classical
    obtain ⟨F, N, 𝓑, L, h⟩ := hU a ha.1
    obtain ⟨F', N', 𝓑', L', h'⟩ := hV a ha.2
    exact ⟨F ∪ F', max N N', 𝓑 ∪ 𝓑', L ∪ L',
      (Nb_union_subset a F F' N N' 𝓑 𝓑' L L').trans (Set.inter_subset_inter h h')⟩
  isOpen_sUnion := fun S hS a ⟨U, hU, ha⟩ => by
    obtain ⟨F, N, 𝓑, L, h⟩ := hS U hU a ha
    exact ⟨F, N, 𝓑, L, h.trans (Set.subset_sUnion_of_mem hU)⟩

theorem isOpen_iff {U : Set (Pt D E)} : IsOpen U ↔ ∀ a, cen a ∈ U → ∃ F N 𝓑 L, Nb a F N 𝓑 L ⊆ U := Iff.rfl

theorem isOpen_Nb (a : D) (F : Finset D) (N : ℕ) (𝓑 : Finset (Set D)) (L : Finset (Tour D × D)) :
    IsOpen (Nb a F N 𝓑 L : Set (Pt D E)) := by
  rw [isOpen_iff]
  intro b hb
  rw [cen_mem_Nb.1 hb]
  exact ⟨F, N, 𝓑, L, subset_rfl⟩

theorem isOpen_singleton_rcd (r : Rec D E) : IsOpen ({rcd r} : Set (Pt D E)) := by
  rw [isOpen_iff]
  intro a h
  cases h

/-- A set is a neighbourhood of the centre `a` iff it contains a basic neighbourhood of `a`. -/
theorem mem_nhds_cen {a : D} {S : Set (Pt D E)} : S ∈ 𝓝 (cen a : Pt D E) ↔ ∃ F N 𝓑 L, Nb a F N 𝓑 L ⊆ S := by
  constructor
  · intro h
    obtain ⟨U, hUS, hU, ha⟩ := mem_nhds_iff.1 h
    obtain ⟨F, N, 𝓑, L, h1⟩ := isOpen_iff.1 hU a ha
    exact ⟨F, N, 𝓑, L, h1.trans hUS⟩
  · rintro ⟨F, N, 𝓑, L, h⟩
    exact Filter.mem_of_superset ((isOpen_Nb a F N 𝓑 L).mem_nhds (mem_Nb _ _ _ _ _)) h

/-- Every set of records is open. -/
theorem isOpen_of_rcd {U : Set (Pt D E)} (h : ∀ a, cen a ∉ U) : IsOpen U :=
  isOpen_iff.2 fun a ha => absurd ha (h a)

/-- Every set of centres is closed. -/
theorem isClosed_of_cen {S : Set (Pt D E)} (h : ∀ r, rcd r ∉ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro a ha
  refine ⟨∅, 0, ∅, ∅, ?_⟩
  rintro p (rfl | ⟨r, rfl, -⟩)
  · exact ha
  · exact h r

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

omit [LinearOrder D] in
theorem finite_claims (a : D) (L : Finset (Tour D × D)) :
    {c : D × Tour D × D | c.1 = a ∧ (c.2.1, c.2.2) ∈ L ∧ c.2.2 ≠ a}.Finite := by
  refine (L.finite_toSet.image (fun p : Tour D × D => (a, p.1, p.2))).subset ?_
  rintro ⟨x, T, b⟩ ⟨h1, h2, -⟩
  exact ⟨(T, b), h2, by rw [← h1]⟩

omit [LinearOrder D] in
theorem finite_support (𝓑 : Finset (Set D)) (u : Set D → Option Bool) (h : ∀ A, A ∉ 𝓑 → u A = none) :
    {A | u A ≠ none}.Finite :=
  𝓑.finite_toSet.subset fun A hA => by_contra fun h' => hA (h A h')

open scoped Classical in
/-- One-centre records realize every family of requirements. -/
theorem exists_rec₁ (a : D) (F : Finset D) (N : ℕ) (𝓑 : Finset (Set D)) (L : Finset (Tour D × D)) :
    ∃ r : Rec D E, r.C = {a} ∧ rcd r ∈ Nb a F N 𝓑 L := by
  refine ⟨⟨{a}, N, fun A => if A ∈ 𝓑 then some (decide (a ∈ A)) else none,
    {c | c.1 = a ∧ (c.2.1, c.2.2) ∈ L ∧ c.2.2 ≠ a}, Or.inl ⟨a, rfl⟩,
    finite_support 𝓑 _ (fun A hA => ite_f hA), finite_claims a L, ?_, ?_⟩, rfl, rcd_mem_Nb.2 ⟨rfl, ?_, le_rfl, ?_, ?_⟩⟩
  · rintro x T b ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro x T b x' b' ⟨h1, -⟩ ⟨h1', -⟩ hne
    exact absurd (h1.trans h1'.symm) hne
  · intro b _ hb hb'
    exact hb hb'
  · intro A hA
    constructor
    · intro h
      show (if A ∈ 𝓑 then some (decide (a ∈ A)) else none) = some true
      rw [ite_t hA, decide_eq_true h]
    · intro h
      show (if A ∈ 𝓑 then some (decide (a ∈ A)) else none) = some false
      rw [ite_t hA, decide_eq_false h]
  · intro p hp hpa
    exact ⟨rfl, hp, hpa⟩

/-- The symmetric form of the condition in the rule. -/
theorem rule_symm (hs : ∀ a b, E a b → E b a) {a a' b b' : D}
    (h : b = b' ∨ (E b b' ∧ min a a' < min b b')) : b' = b ∨ (E b' b ∧ min a' a < min b' b) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hs _ _ h1, by rwa [min_comm a' a, min_comm b' b]⟩

open scoped Classical in
/-- Two-centre records realize two families of requirements at the two ends of an edge, if the requirements are compatible. -/
theorem exists_rec₂ (hs : ∀ a b, E a b → E b a) {a a' : D} (hne : a ≠ a') (hE : E a a')
    (F F' : Finset D) (N N' : ℕ) (𝓑 𝓑' : Finset (Set D)) (L L' : Finset (Tour D × D))
    (hF : a' ∉ F) (hF' : a ∉ F') (hu : ∀ A ∈ 𝓑, A ∈ 𝓑' → (a ∈ A ↔ a' ∈ A))
    (hL : ∀ p ∈ L, p.2 ≠ a') (hL' : ∀ p ∈ L', p.2 ≠ a)
    (hrule : ∀ p ∈ L, ∀ p' ∈ L', p.1 = p'.1 → p.2 ≠ a → p'.2 ≠ a' →
      (p.2 = p'.2 ∨ (E p.2 p'.2 ∧ min a a' < min p.2 p'.2)) → p.1.1 a p.2 = p'.1.1 a' p'.2) :
    ∃ r : Rec D E, rcd r ∈ Nb a F N 𝓑 L ∧ rcd r ∈ Nb a' F' N' 𝓑' L' := by
  refine ⟨⟨{a, a'}, max N N',
    fun A => if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none,
    {c | c.1 = a ∧ (c.2.1, c.2.2) ∈ L ∧ c.2.2 ≠ a} ∪ {c | c.1 = a' ∧ (c.2.1, c.2.2) ∈ L' ∧ c.2.2 ≠ a'},
    Or.inr ⟨a, a', hne, hE, rfl⟩, finite_support (𝓑 ∪ 𝓑') _ ?_, (finite_claims a L).union (finite_claims a' L'), ?_, ?_⟩,
    rcd_mem_Nb.2 ⟨Or.inl rfl, ?_, le_max_left _ _, ?_, ?_⟩, rcd_mem_Nb.2 ⟨Or.inr rfl, ?_, le_max_right _ _, ?_, ?_⟩⟩
  · intro A hA
    rw [Finset.mem_union, not_or] at hA
    show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = none
    rw [ite_f hA.1, ite_f hA.2]
  · rintro x T b (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨Or.inl h1, ?_⟩
      rintro (h | h)
      · exact h3 h
      · exact hL _ h2 h
    · refine ⟨Or.inr h1, ?_⟩
      rintro (h | h)
      · exact hL' _ h2 h
      · exact h3 h
  · rintro x T b x' b' (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) (⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩) hxx hc
    · exact absurd (h1.trans h1'.symm) hxx
    · simp only at h1 h1' h2 h2' h3 h3'
      subst h1 h1'
      exact hrule _ h2 _ h2' rfl h3 h3' hc
    · simp only at h1 h1' h2 h2' h3 h3'
      subst h1 h1'
      exact (hrule _ h2' _ h2 rfl h3' h3 (rule_symm hs hc)).symm
    · exact absurd (h1.trans h1'.symm) hxx
  · rintro b hb hba (h | h)
    · exact hba h
    · exact hF (h ▸ hb)
  · intro A hA
    constructor
    · intro h
      show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = some true
      rw [ite_t hA, decide_eq_true h]
    · intro h
      show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = some false
      rw [ite_t hA, decide_eq_false h]
  · intro p hp hpa
    exact Or.inl ⟨rfl, hp, hpa⟩
  · rintro b hb hba (h | h)
    · exact hF' (h ▸ hb)
    · exact hba h
  · intro A hA
    by_cases hA' : A ∈ 𝓑
    · constructor
      · intro h
        show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = some true
        rw [ite_t hA', decide_eq_true ((hu A hA' hA).2 h)]
      · intro h
        show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = some false
        rw [ite_t hA', decide_eq_false (fun h' => h ((hu A hA' hA).1 h'))]
    · constructor
      · intro h
        show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = some true
        rw [ite_f hA', ite_t hA, decide_eq_true h]
      · intro h
        show (if A ∈ 𝓑 then some (decide (a ∈ A)) else if A ∈ 𝓑' then some (decide (a' ∈ A)) else none) = some false
        rw [ite_f hA', ite_t hA, decide_eq_false h]
  · intro p hp hpa
    exact Or.inr ⟨rfl, hp, hpa⟩

end TournamentSpace

/-! ## The tournament space: separation properties

Part A2: the Hausdorff property, the closed discrete set of centres, the clopen sets `A ∪ {r | r.u A = true}`, ultranormality. -/

open TopologicalSpace Set Topology Filter

namespace TournamentSpace

variable {D : Type} [LinearOrder D] {E : D → D → Prop}

theorem sep_rcd (r : Rec D E) (q : Pt D E) (h : rcd r ≠ q) :
    ∃ u v : Set (Pt D E), IsOpen u ∧ IsOpen v ∧ rcd r ∈ u ∧ q ∈ v ∧ Disjoint u v := by
  cases q with
  | rcd s =>
    exact ⟨{rcd r}, {rcd s}, isOpen_singleton_rcd r, isOpen_singleton_rcd s, rfl, rfl, Set.disjoint_singleton.2 h⟩
  | cen a =>
    refine ⟨{rcd r}, Nb a ∅ (r.n + 1) ∅ ∅, isOpen_singleton_rcd r, isOpen_Nb _ _ _ _ _, rfl, mem_Nb _ _ _ _ _, ?_⟩
    rw [Set.disjoint_singleton_left, rcd_mem_Nb]
    rintro ⟨-, -, h1, -⟩
    omega

theorem sep_cen (a b : D) (h : a ≠ b) :
    ∃ u v : Set (Pt D E), IsOpen u ∧ IsOpen v ∧ cen a ∈ u ∧ cen b ∈ v ∧ Disjoint u v := by
  refine ⟨Nb a {b} 0 ∅ ∅, Nb b {a} 0 ∅ ∅, isOpen_Nb _ _ _ _ _, isOpen_Nb _ _ _ _ _, mem_Nb _ _ _ _ _, mem_Nb _ _ _ _ _, ?_⟩
  rw [Set.disjoint_left]
  rintro p (rfl | ⟨r, rfl, h1, h2, -⟩) hp
  · exact h (cen_mem_Nb.1 hp)
  · exact h2 b (Finset.mem_singleton_self b) h.symm (rcd_mem_Nb.1 hp).1

/-- The tournament space is a Hausdorff space. -/
instance : T2Space (Pt D E) :=
  ⟨fun p q h => by
    cases p with
    | rcd r => exact sep_rcd r q h
    | cen a =>
      cases q with
      | rcd s =>
        obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := sep_rcd s (cen a) (Ne.symm h)
        exact ⟨v, u, hv, hu, h2, h1, h3.symm⟩
      | cen b => exact sep_cen a b (fun h' => h (by rw [h']))⟩

/-- The set of centres is closed in the tournament space. -/
theorem isClosed_range_cen : IsClosed (Set.range (cen : D → Pt D E)) :=
  isClosed_of_cen (by rintro r ⟨a, h⟩; cases h)

/-- The set of centres is a discrete subspace of the tournament space. -/
theorem discreteTopology_range_cen : DiscreteTopology (Set.range (cen : D → Pt D E)) := by
  refine ⟨eq_bot_of_singletons_open ?_⟩
  rintro ⟨_, a, rfl⟩
  refine isOpen_induced_iff.2 ⟨Nb a ∅ 0 ∅ ∅, isOpen_Nb _ _ _ _ _, ?_⟩
  ext ⟨_, b, rfl⟩
  constructor
  · intro h
    exact Subtype.ext (congrArg cen (cen_mem_Nb.1 h))
  · intro h
    rw [Set.mem_singleton_iff] at h
    have h' : (cen b : Pt D E) = cen a := congrArg Subtype.val h
    exact cen_mem_Nb.2 (Pt.cen.inj h')

theorem range_cen_nonempty [Nonempty D] : (Set.range (cen : D → Pt D E)).Nonempty := Set.range_nonempty _

/-- The set `A ∪ {r | r.u A = true}` for a set `A` of centres. -/
def W (A : Set D) : Set (Pt D E) :=
  {p | (∃ a ∈ A, p = cen a) ∨ ∃ r : Rec D E, p = rcd r ∧ r.u A = some true}

/-- The sets `A ∪ {r | r.u A = true}` are clopen. -/
theorem isClopen_W (A : Set D) : IsClopen (W A : Set (Pt D E)) := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff]
    intro a ha
    have haA : a ∉ A := fun h => ha (Or.inl ⟨a, h, rfl⟩)
    refine ⟨∅, 0, {A}, ∅, ?_⟩
    rintro p (rfl | ⟨r, rfl, -, -, -, h4, -⟩)
    · exact ha
    · rintro (⟨b, -, h⟩ | ⟨s, h, hs⟩)
      · cases h
      · cases h
        rw [(h4 A (Finset.mem_singleton_self A)).2 haA] at hs
        cases hs
  · rw [isOpen_iff]
    rintro a (⟨b, hb, h⟩ | ⟨s, h, -⟩)
    · cases h
      refine ⟨∅, 0, {A}, ∅, ?_⟩
      rintro p (rfl | ⟨r, rfl, -, -, -, h4, -⟩)
      · exact Or.inl ⟨a, hb, rfl⟩
      · exact Or.inr ⟨r, rfl, (h4 A (Finset.mem_singleton_self A)).1 hb⟩
    · cases h

/-- A set is open if it is a neighbourhood of each of its centres. -/
theorem isOpen_of_cen_nhds {U : Set (Pt D E)} (h : ∀ a, cen a ∈ U → U ∈ 𝓝 (cen a : Pt D E)) : IsOpen U :=
  isOpen_iff.2 fun a ha => mem_nhds_cen.1 (h a ha)

/-- The tournament space is ultranormal. -/
theorem ultranormal : Ultranormal (Pt D E) := by
  intro H K hH hK hd
  have hW := isClopen_W (E := E) {a | (cen a : Pt D E) ∈ H}
  set V : Set (Pt D E) := W {a | (cen a : Pt D E) ∈ H} with hV
  have hHV : ∀ a, (cen a : Pt D E) ∈ H → (cen a : Pt D E) ∈ V := fun a ha => Or.inl ⟨a, ha, rfl⟩
  have hVH : ∀ a, (cen a : Pt D E) ∈ V → (cen a : Pt D E) ∈ H := by
    rintro a (⟨b, hb, h⟩ | ⟨s, h, -⟩)
    · cases h
      exact hb
    · cases h
  refine ⟨(V \ K) ∪ H, ⟨?_, ?_⟩, Set.subset_union_right, ?_⟩
  · rw [← isOpen_compl_iff]
    refine isOpen_of_cen_nhds fun a ha => ?_
    have h1 : (cen a : Pt D E) ∉ H := fun h => ha (Or.inr h)
    refine Filter.mem_of_superset ((hW.1.isOpen_compl.inter hH.isOpen_compl).mem_nhds ⟨fun h => h1 (hVH a h), h1⟩) ?_
    rintro q ⟨hq1, hq2⟩ (hq | hq)
    · exact hq1 hq.1
    · exact hq2 hq
  · refine isOpen_of_cen_nhds fun a ha => ?_
    have h1 : (cen a : Pt D E) ∈ H := by
      rcases ha with ha | ha
      · exact hVH a ha.1
      · exact ha
    exact Filter.mem_of_superset ((hW.2.inter hK.isOpen_compl).mem_nhds
      ⟨hHV a h1, fun h => Set.disjoint_left.1 hd h1 h⟩) Set.subset_union_left
  · rw [Set.disjoint_left]
    rintro q (hq | hq) hqK
    · exact hq.2 hqK
    · exact Set.disjoint_left.1 hd hq hqK

end TournamentSpace

/-! ## General lemmas on weak selections

Part C: continuous weak selections from relations (copied from the Cantor tree formalisation), and the local constancy of a
continuous weak selection for a closed set `Z`. -/

open TopologicalSpace Set Topology Filter

namespace TournamentSpace

open BingSelections

section Selection

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- A relation that decides every pair of different points and is stable near every such pair gives a continuous weak selection
`f` with `f {p, q} = p` whenever `R p q` (a version of `BingSelections.hasSelection_two` that returns the function). -/
theorem exists_selection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') :
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ p q, p ≠ q → R p q → f {p, q} = p := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ⟨?_, hmem⟩, ?_⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6
  · intro p q hpq hR
    obtain ⟨b, hAb, hab⟩ := hf {p, q} (pair_mem p q)
    by_contra hne
    have h3 : f {p, q} = q := by
      rcases hmem _ (pair_mem p q) with h | h
      · exact absurd h hne
      · exact h
    have h4 : p ∈ ({f {p, q}, b} : Set X) := by rw [← hAb]; exact Or.inl rfl
    have h5 : p = b := by
      rcases h4 with h | h
      · exact absurd (h.trans h3) hpq
      · exact h
    rw [h3, ← h5] at hab
    rcases hab with h | h
    · exact hpq h.symm
    · exact (htot p q hpq).1 hR h

omit [TopologicalSpace X] in
/-- A selection that follows a relation `R` agrees with a selection `η` on the subsets of `Z`, if `R` contains the relation
of `η` on `Z`. -/
theorem eq_of_rel {Z : Set X} {R : X → X → Prop} {f η : Set X → X}
    (hf : ∀ S ∈ finiteFamily X 2, f S ∈ S) (hfR : ∀ p q, p ≠ q → R p q → f {p, q} = p)
    (hη : ∀ S ∈ finiteFamily X 2, S ⊆ Z → η S ∈ S)
    (hR : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → η {p, q} = p → R p q) :
    ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S := by
  intro S hS hSZ
  by_contra hne
  have h1 := hf S hS
  have h2 := hη S hS hSZ
  have h3 : ({η S, f S} : Set X) = S := by
    refine (Set.toFinite _).eq_of_subset_of_encard_le ?_ ?_
    · rintro z (rfl | rfl)
      · exact h2
      · exact h1
    · rw [Set.encard_pair (Ne.symm hne)]
      exact hS.2
  have h4 : η {η S, f S} = η S := by rw [h3]
  have h5 := hfR _ _ (Ne.symm hne) (hR _ (hSZ h2) _ (hSZ h1) (Ne.symm hne) h4)
  rw [h3] at h5
  exact hne h5

omit [TopologicalSpace X] in
theorem eta_swap {η : Set X → X} {p q : X} (h : p ≠ q) (hm : η {p, q} = p ∨ η {p, q} = q) :
    (η {q, p} = q ↔ ¬ η {p, q} = p) := by
  rw [Set.pair_comm q p]
  constructor
  · intro h1 h2
    exact h (h2.symm.trans h1)
  · intro h1
    exact hm.resolve_left h1

omit [TopologicalSpace X] in
theorem pair_subset {Z : Set X} {p q : X} (hp : p ∈ Z) (hq : q ∈ Z) :
    ({p, q} : Set X) ∈ {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} :=
  ⟨pair_mem p q, by rintro z (rfl | rfl); exacts [hp, hq]⟩

/-- A continuous weak selection for `Z` that chooses `a` from `{a, b}` chooses `p` from `{p, q}` for `p` near `a`, `q` near `b`. -/
theorem eta_const [T2Space X] {Z : Set X} {η : Set X → X} (hη : IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η)
    {a b : X} (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≠ b) (h : η {a, b} = a) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V ∧
      ∀ p ∈ U, ∀ q ∈ V, p ∈ Z → q ∈ Z → η {p, q} = p := by
  classical
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have h1 : ∀ᶠ B in 𝓝 ((({a, b} : Finset X)) : Set X), B ∈ {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} → η B ∈ U := by
    have h2 := hη.1 _ (pair_subset ha hb)
    have h3 := h2 (hU.mem_nhds (h.symm ▸ haU))
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
    simpa using h3
  obtain ⟨W, hW, hxW, h2⟩ := exists_close h1
  refine ⟨W a ∩ U, W b ∩ V, (hW a).inter hU, (hW b).inter hV, ⟨hxW a (by simp), haU⟩, ⟨hxW b (by simp), hbV⟩,
    hUV.mono inter_subset_right inter_subset_right, ?_⟩
  intro p hp q hq hpZ hqZ
  have h7 : η {p, q} ∈ U := by
    refine h2 _ ⟨?_, ?_⟩ (pair_subset hpZ hqZ)
    · rintro y (rfl | rfl)
      · exact mem_iUnion₂.2 ⟨a, by simp, hp.1⟩
      · exact mem_iUnion₂.2 ⟨b, by simp, hq.1⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨p, Or.inl rfl, hp.1⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨q, Or.inr rfl, hq.1⟩
  rcases hη.2 _ (pair_subset hpZ hqZ) with h9 | h9
  · exact h9
  · exact (Set.disjoint_left.1 hUV h7 (h9.symm ▸ hq.2)).elim

/-- Near a point `x` the choice of a continuous weak selection for a closed set `Z` against a fixed point `q` of `Z` is constant. -/
theorem eta_nhds [T2Space X] {Z : Set X} {η : Set X → X} (hη : IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η)
    (hZ : IsClosed Z) {x q : X} (hq : q ∈ Z) (hxq : x ≠ q) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ q ∉ U ∧ ∀ p ∈ U, p ∈ Z → (η {p, q} = p ↔ (x ∈ Z → η {x, q} = x)) := by
  by_cases hx : x ∈ Z
  · rcases hη.2 _ (pair_subset hx hq) with h | h
    · obtain ⟨U, V, hU, hV, hxU, hqV, hd, h1⟩ := eta_const hη hx hq hxq h
      exact ⟨U, hU, hxU, fun hqU => Set.disjoint_left.1 hd hqU hqV,
        fun p hp hpZ => iff_of_true (h1 p hp q hqV hpZ hq) (fun _ => h)⟩
    · have h' : η {q, x} = q := by rw [Set.pair_comm]; exact h
      obtain ⟨V, U, hV, hU, hqV, hxU, hd, h1⟩ := eta_const hη hq hx hxq.symm h'
      refine ⟨U, hU, hxU, fun hqU => Set.disjoint_left.1 hd hqV hqU, fun p hp hpZ => iff_of_false ?_ ?_⟩
      · intro h2
        have h3 := h1 q hqV p hp hq hpZ
        rw [Set.pair_comm] at h3
        have h4 : p = q := h2.symm.trans h3
        exact Set.disjoint_left.1 hd hqV (h4 ▸ hp)
      · intro h2
        exact hxq ((h2 hx).symm.trans h)
  · exact ⟨Zᶜ, hZ.isOpen_compl, hx, fun h => h hq, fun p hp hpZ => absurd hpZ hp⟩

/-- Near two points `x`, `y` such that `x ∉ Z` or the selection chooses `x` from `{x, y}`, the selection chooses the point near
`x`. -/
theorem eta_nhds₂ [T2Space X] {Z : Set X} {η : Set X → X} (hη : IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η)
    (hZ : IsClosed Z) {x y : X} (hxy : x ≠ y) (h : x ∈ Z → y ∈ Z ∧ η {x, y} = x) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ p ∈ U, p ∈ Z → y ∈ Z ∧ ∀ q ∈ V, q ∈ Z → η {p, q} = p := by
  by_cases hx : x ∈ Z
  · obtain ⟨hy, h1⟩ := h hx
    obtain ⟨U, V, hU, hV, hxU, hyV, -, h2⟩ := eta_const hη hx hy hxy h1
    exact ⟨U, V, hU, hV, hxU, hyV, fun p hp hpZ => ⟨hy, fun q hq hqZ => h2 p hp q hq hpZ hqZ⟩⟩
  · exact ⟨Zᶜ, univ, hZ.isOpen_compl, isOpen_univ, hx, trivial, fun p hp hpZ => absurd hpZ hp⟩

end Selection

end TournamentSpace

/-! ## The relation that extends a continuous weak selection for a closed set

Part C2: the bits `G` for a centre and a record, witnesses, the fallback order `Higher`, the relation `Rel`, and its totality. -/

open TopologicalSpace Set Topology Filter

namespace TournamentSpace

open BingSelections

variable {D : Type} [LinearOrder D] {E : D → D → Prop}

theorem ifp_t {c : Prop} {d : Decidable c} {a b : Prop} (h : c) : (if c then a else b) = a := by simp [h]

theorem ifp_f {c : Prop} {d : Decidable c} {a b : Prop} (h : ¬ c) : (if c then a else b) = b := by simp [h]

omit [LinearOrder D] in
theorem tour_ne (T : Tour D) {a b : D} (h : a ≠ b) : (T.1 b a = true ↔ ¬ T.1 a b = true) := by
  rw [T.2 a b h]
  cases T.1 a b <;> simp

theorem claim_ne (r : Rec D E) {a b : D} {T : Tour D} (h : (a, T, b) ∈ r.claims) : a ≠ b :=
  fun e => (r.hcl a T b h).2 (e ▸ (r.hcl a T b h).1)

/-- Two different centres of a record are adjacent. -/
theorem edge_of_mem (hs : ∀ a b, E a b → E b a) (r : Rec D E) {a a' : D} (ha : a ∈ r.C) (ha' : a' ∈ r.C) (hne : a ≠ a') :
    E a a' := by
  rcases r.hC with ⟨c, hc⟩ | ⟨c, d, -, hE, hc⟩
  · rw [hc] at ha ha'
    exact absurd (ha.trans ha'.symm) hne
  · rw [hc] at ha ha'
    rcases ha with h1 | h1 <;> rcases ha' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
      exact hE
    · rw [h1, h2]
      exact hs _ _ hE
    · exact absurd (h1.trans h2.symm) hne

/-- Mutual claims of two records give the same bit. -/
theorem wit_unique (hs : ∀ a b, E a b → E b a) {r s : Rec D E} {T : Tour D} {a b a' b' : D}
    (h : (a, T, b) ∈ r.claims) (h2 : (b, T, a) ∈ s.claims) (h' : (a', T, b') ∈ r.claims) (h2' : (b', T, a') ∈ s.claims) :
    T.1 a b = T.1 a' b' := by
  have ha := r.hcl _ _ _ h
  have ha' := r.hcl _ _ _ h'
  have hb := s.hcl _ _ _ h2
  have hb' := s.hcl _ _ _ h2'
  have hab : a ≠ b := claim_ne r h
  have hab' : a' ≠ b' := claim_ne r h'
  have hab2 : a ≠ b' := fun e => ha'.2 (e ▸ ha.1)
  have hab3 : a' ≠ b := fun e => ha.2 (e ▸ ha'.1)
  by_cases e1 : a = a'
  · subst e1
    by_cases e2 : b = b'
    · rw [e2]
    · have h3 := s.rule b T a b' a h2 h2' e2 (Or.inl rfl)
      rw [T.2 a b hab, T.2 a b' hab2] at h3
      revert h3
      cases T.1 a b <;> cases T.1 a b' <;> simp
  · by_cases e2 : b = b'
    · subst e2
      exact r.rule a T b a' b h h' e1 (Or.inl rfl)
    · have hE1 : E a a' := edge_of_mem hs r ha.1 ha'.1 e1
      have hE2 : E b b' := edge_of_mem hs s hb.1 hb'.1 e2
      rcases lt_trichotomy (min a a') (min b b') with h3 | h3 | h3
      · exact r.rule a T b a' b' h h' e1 (Or.inr ⟨hE2, h3⟩)
      · exfalso
        rcases min_choice a a' with h4 | h4 <;> rcases min_choice b b' with h5 | h5 <;> rw [h4, h5] at h3
        exacts [hab h3, hab2 h3, hab3 h3, hab' h3]
      · have h4 := s.rule b T a b' a' h2 h2' e2 (Or.inr ⟨hE1, h3⟩)
        rw [T.2 a b hab, T.2 a' b' hab'] at h4
        revert h4
        cases T.1 a b <;> cases T.1 a' b' <;> simp

variable {Z : Set (Pt D E)} {η : Set (Pt D E) → Pt D E} {T : Tour D}

open scoped Classical in
/-- The bit of a centre `x` against a record `r` ("`x` beats `r`"): given by `η` if `r ∈ Z` (centres outside `Z` beat `r`), and
by the tournament `T` and a claim of `r` about `x` if `r ∉ Z` (false if there is no such claim). -/
def G (Z : Set (Pt D E)) (η : Set (Pt D E) → Pt D E) (T : Tour D) (r : Rec D E) (x : D) : Prop :=
  if rcd r ∈ Z then (cen x ∈ Z → η {cen x, rcd r} = cen x) else ∃ b, (b, T, x) ∈ r.claims ∧ T.1 x b = true

theorem G_mem {r : Rec D E} (hr : rcd r ∈ Z) (x : D) : G Z η T r x ↔ (cen x ∈ Z → η {cen x, rcd r} = cen x) := by
  unfold G
  rw [ifp_t hr]

/-- For a record outside `Z` with a claim `(a, T, x)` the bit of `x` against the record is `T x a`. -/
theorem G_claim {r : Rec D E} (hr : rcd r ∉ Z) {a x : D} (h : (a, T, x) ∈ r.claims) : G Z η T r x ↔ T.1 x a = true := by
  unfold G
  rw [ifp_f hr]
  constructor
  · rintro ⟨b, hb, hT⟩
    by_cases hba : b = a
    · rw [← hba]
      exact hT
    · have h1 := r.rule b T x a x hb h hba (Or.inl rfl)
      rw [T.2 x b (claim_ne r hb).symm, T.2 x a (claim_ne r h).symm, hT] at h1
      revert h1
      cases T.1 x a <;> simp
  · exact fun hT => ⟨a, h, hT⟩

/-- A witness for the pair `(r, s)` of records: mutual claims whose bits agree with the bits of the centres against the records. -/
def Wit (Z : Set (Pt D E)) (η : Set (Pt D E) → Pt D E) (T : Tour D) (r s : Rec D E) (a b : D) : Prop :=
  (a, T, b) ∈ r.claims ∧ (b, T, a) ∈ s.claims ∧ (G Z η T s a ↔ T.1 a b = true) ∧ (G Z η T r b ↔ T.1 b a = true)

theorem wit_symm {r s : Rec D E} {a b : D} (h : Wit Z η T r s a b) : Wit Z η T s r b a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- The record `r` is higher than `s`: it has a larger rank, or the same rank and comes later in a fixed well-order. -/
def Higher (r s : Rec D E) : Prop :=
  s.n < r.n ∨ (s.n = r.n ∧ WellOrderingRel s r)

theorem higher_or {r s : Rec D E} (h : r ≠ s) (h1 : ¬ Higher r s) : Higher s r := by
  rcases lt_trichotomy r.n s.n with h3 | h3 | h3
  · exact Or.inl h3
  · rcases trichotomous_of WellOrderingRel r s with h2 | h2 | h2
    · exact Or.inr ⟨h3, h2⟩
    · exact absurd h2 h
    · exact absurd (Or.inr ⟨h3.symm, h2⟩) h1
  · exact absurd (Or.inl h3) h1

theorem not_higher {r s : Rec D E} (h : Higher r s) : ¬ Higher s r := by
  rintro (h1 | ⟨h1, h2⟩) <;> rcases h with h3 | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · exact asymm_of WellOrderingRel h2 h4

open scoped Classical in
/-- The relation "`p` beats `q`" on the tournament space: `T` on the centres, the bits `G` for a centre and a record, `η` for two
records in `Z`; for other pairs of records the bit of a witness if there is one, and otherwise the unary coordinate of the higher
record at the set of the centres that beat the lower record. -/
def Rel (Z : Set (Pt D E)) (η : Set (Pt D E) → Pt D E) (T : Tour D) : Pt D E → Pt D E → Prop
  | Pt.cen x, Pt.cen y => T.1 x y = true
  | Pt.cen x, Pt.rcd r => G Z η T r x
  | Pt.rcd r, Pt.cen x => ¬ G Z η T r x
  | Pt.rcd r, Pt.rcd s =>
    if rcd r ∈ Z ∧ rcd s ∈ Z then η {rcd r, rcd s} = rcd r
    else if ∃ a b, Wit Z η T r s a b then ∃ a b, Wit Z η T r s a b ∧ T.1 a b = true
    else if Higher r s then r.u {x | G Z η T s x} = some true else ¬ s.u {x | G Z η T r x} = some true

theorem rel_cen_cen (x y : D) : Rel Z η T (cen x) (cen y) = (T.1 x y = true) := rfl

theorem rel_cen_rcd (x : D) (r : Rec D E) : Rel Z η T (cen x) (rcd r) = G Z η T r x := rfl

theorem rel_rcd_cen (x : D) (r : Rec D E) : Rel Z η T (rcd r) (cen x) = ¬ G Z η T r x := rfl

open scoped Classical in
theorem rel_rcd_rcd (r s : Rec D E) : Rel Z η T (rcd r) (rcd s) =
    if rcd r ∈ Z ∧ rcd s ∈ Z then η {rcd r, rcd s} = rcd r
    else if ∃ a b, Wit Z η T r s a b then ∃ a b, Wit Z η T r s a b ∧ T.1 a b = true
    else if Higher r s then r.u {x | G Z η T s x} = some true else ¬ s.u {x | G Z η T r x} = some true := rfl

/-- The relation decides every pair of different points. -/
theorem rel_tot (hs : ∀ a b, E a b → E b a) (hη : ∀ p ∈ Z, ∀ q ∈ Z, η {p, q} = p ∨ η {p, q} = q) :
    ∀ p q, p ≠ q → (Rel Z η T p q ↔ ¬ Rel Z η T q p) := by
  intro p q hpq
  cases p with
  | cen x =>
    cases q with
    | cen y =>
      rw [rel_cen_cen, rel_cen_cen]
      exact tour_ne T (fun h => hpq (by rw [h]))
    | rcd t =>
      rw [rel_cen_rcd, rel_rcd_cen]
      exact not_not.symm
  | rcd r =>
    cases q with
    | cen x => rw [rel_cen_rcd, rel_rcd_cen]
    | rcd s =>
      have hrs : r ≠ s := fun h => hpq (by rw [h])
      rw [rel_rcd_rcd, rel_rcd_rcd]
      by_cases hZ : rcd r ∈ Z ∧ rcd s ∈ Z
      · rw [ifp_t hZ, ifp_t hZ.symm]
        exact eta_swap hpq.symm (hη _ hZ.2 _ hZ.1)
      · rw [ifp_f hZ, ifp_f (c := rcd s ∈ Z ∧ rcd r ∈ Z) (fun h => hZ h.symm)]
        by_cases hw : ∃ a b, Wit Z η T r s a b
        · have hw' : ∃ a b, Wit Z η T s r a b := by
            obtain ⟨a, b, h⟩ := hw
            exact ⟨b, a, wit_symm h⟩
          rw [ifp_t hw, ifp_t hw']
          constructor
          · rintro ⟨a, b, h1, h2⟩ ⟨b', a', h3, h4⟩
            have h5 := wit_unique hs h1.1 h1.2.1 h3.2.1 h3.1
            rw [h2] at h5
            exact (tour_ne T (claim_ne r h3.2.1)).1 h4 h5.symm
          · intro h
            obtain ⟨a, b, h1⟩ := hw
            refine ⟨a, b, h1, ?_⟩
            by_contra h2
            exact h ⟨b, a, wit_symm h1, (tour_ne T (claim_ne r h1.1)).2 h2⟩
        · have hw' : ¬ ∃ a b, Wit Z η T s r a b := by
            rintro ⟨a, b, h⟩
            exact hw ⟨b, a, wit_symm h⟩
          rw [ifp_f hw, ifp_f hw']
          by_cases hl : Higher r s
          · rw [ifp_t hl, ifp_f (not_higher hl)]
            exact not_not.symm
          · rw [ifp_f hl, ifp_t (higher_or hrs hl)]

/-- The relation contains the relation of the selection `η` on `Z`, if `T` does on the centres in `Z`. -/
theorem rel_ext (H2 : ∀ x y : D, cen x ∈ Z → cen y ∈ Z → x ≠ y → (T.1 x y = true ↔ η {cen x, cen y} = cen x))
    (hη : ∀ p ∈ Z, ∀ q ∈ Z, η {p, q} = p ∨ η {p, q} = q) :
    ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → η {p, q} = p → Rel Z η T p q := by
  intro p hp q hq hpq h
  cases p with
  | cen x =>
    cases q with
    | cen y => exact (H2 x y hp hq (fun h' => hpq (by rw [h']))).2 h
    | rcd t =>
      rw [rel_cen_rcd, G_mem hq]
      exact fun _ => h
  | rcd s =>
    cases q with
    | cen x =>
      rw [rel_rcd_cen, G_mem hp]
      exact fun h1 => (eta_swap hpq.symm (hη _ hq _ hp)).1 h (h1 hq)
    | rcd t =>
      rw [rel_rcd_rcd, ifp_t ⟨hp, hq⟩]
      exact h

end TournamentSpace

/-! ## Extension of continuous weak selections from closed sets of the tournament space

Part C3: the relation `Rel` is stable near every pair of different points; the tournament on the centres; the theorem `extend`. -/

open TopologicalSpace Set Topology Filter

namespace TournamentSpace

open BingSelections

variable {D : Type} [LinearOrder D] {E : D → D → Prop}

variable {Z : Set (Pt D E)} {η : Set (Pt D E) → Pt D E} {T : Tour D}

/-- Near a centre `x` the relation to a fixed record `s` is constant. -/
theorem near_rcd (hη : IsSelection {S | S ∈ finiteFamily (Pt D E) 2 ∧ S ⊆ Z} η) (hZ : IsClosed Z) (x : D) (s : Rec D E) :
    ∃ U : Set (Pt D E), IsOpen U ∧ cen x ∈ U ∧ ∀ p ∈ U, p ≠ rcd s ∧ (Rel Z η T p (rcd s) ↔ G Z η T s x) := by
  classical
  have h1 : ∃ U₁ : Set (Pt D E), IsOpen U₁ ∧ cen x ∈ U₁ ∧
      ∀ p ∈ U₁, p ∈ Z → rcd s ∈ Z → (η {p, rcd s} = p ↔ G Z η T s x) := by
    by_cases hsZ : rcd s ∈ Z
    · obtain ⟨U, hU, hxU, -, h⟩ := eta_nhds hη hZ hsZ (x := cen x) (by intro h; cases h)
      exact ⟨U, hU, hxU, fun p hp hpZ _ => (h p hp hpZ).trans (G_mem hsZ x).symm⟩
    · exact ⟨univ, isOpen_univ, trivial, fun _ _ _ h => absurd h hsZ⟩
  obtain ⟨U₁, hU₁, hxU₁, h2⟩ := h1
  refine ⟨Nb x (s.hfin.toFinset.image (fun c => c.2.2)) (s.n + 1) {{y | G Z η T s y}} ∅ ∩ U₁,
    (isOpen_Nb _ _ _ _ _).inter hU₁, ⟨mem_Nb _ _ _ _ _, hxU₁⟩, ?_⟩
  rintro p ⟨(rfl | ⟨r, rfl, h3, h4, h5, h6, -⟩), hpU⟩
  · exact ⟨fun h => (by cases h), by rw [rel_cen_rcd]⟩
  · have hrs : r ≠ s := by
      rintro rfl
      omega
    refine ⟨fun h => hrs (Pt.rcd.inj h), ?_⟩
    have hu := h6 _ (Finset.mem_singleton_self _)
    rw [rel_rcd_rcd]
    by_cases hZ' : rcd r ∈ Z ∧ rcd s ∈ Z
    · rw [ifp_t hZ']
      exact h2 _ hpU hZ'.1 hZ'.2
    · rw [ifp_f hZ']
      have key : ∀ a b, Wit Z η T r s a b → a = x := by
        intro a b hw
        by_contra hax
        exact h4 a (Finset.mem_image.2 ⟨(b, T, a), s.hfin.mem_toFinset.2 hw.2.1, rfl⟩) hax (r.hcl _ _ _ hw.1).1
      by_cases hw : ∃ a b, Wit Z η T r s a b
      · rw [ifp_t hw]
        constructor
        · rintro ⟨a, b, h7, h8⟩
          have e := key a b h7
          rw [e] at h7 h8
          exact h7.2.2.1.2 h8
        · intro hg
          obtain ⟨a, b, h7⟩ := hw
          have e := key a b h7
          rw [e] at h7
          exact ⟨x, b, h7, h7.2.2.1.1 hg⟩
      · have hl : Higher r s := Or.inl (by omega)
        rw [ifp_f hw, ifp_t hl]
        constructor
        · intro h7
          by_contra hg
          rw [hu.2 hg] at h7
          cases h7
        · exact fun hg => hu.1 hg

/-- Near two different centres `x`, `y` with `T x y` the relation holds. -/
theorem near_cen (hη : IsSelection {S | S ∈ finiteFamily (Pt D E) 2 ∧ S ⊆ Z} η) (hZ : IsClosed Z)
    (HT : ∀ x y : D, x ≠ y → T.1 x y = true → cen x ∈ Z → cen y ∈ Z ∧ η {cen x, cen y} = cen x)
    (x y : D) (hxy : x ≠ y) (hT : T.1 x y = true) :
    ∃ U V : Set (Pt D E), IsOpen U ∧ IsOpen V ∧ cen x ∈ U ∧ cen y ∈ V ∧ ∀ p ∈ U, ∀ q ∈ V, Rel Z η T p q := by
  obtain ⟨U₁, V₁, hU₁, hV₁, hxU, hyV, h1⟩ := eta_nhds₂ hη hZ (x := cen x) (y := cen y)
    (fun h => hxy (Pt.cen.inj h)) (HT x y hxy hT)
  have hV : ∀ s : Rec D E, rcd s ∈ (Nb y {x} 0 ∅ {(T, x)} : Set (Pt D E)) → rcd s ∈ V₁ → G Z η T s x := by
    intro s hs1 hs2
    have hcl : (y, T, x) ∈ s.claims := (rcd_mem_Nb.1 hs1).2.2.2.2 (T, x) (Finset.mem_singleton_self _) hxy
    by_cases hsZ : rcd s ∈ Z
    · rw [G_mem hsZ]
      exact fun hxZ => (h1 _ hxU hxZ).2 _ hs2 hsZ
    · rw [G_claim hsZ hcl]
      exact hT
  have hU : ∀ r : Rec D E, rcd r ∈ (Nb x {y} 0 ∅ {(T, y)} : Set (Pt D E)) → rcd r ∈ U₁ → ¬ G Z η T r y := by
    intro r hr1 hr2
    have hcl : (x, T, y) ∈ r.claims := (rcd_mem_Nb.1 hr1).2.2.2.2 (T, y) (Finset.mem_singleton_self _) hxy.symm
    by_cases hrZ : rcd r ∈ Z
    · rw [G_mem hrZ]
      intro h
      obtain ⟨hyZ, h3⟩ := h1 _ hr2 hrZ
      have h4 := h3 _ hyV hyZ
      have h5 := h hyZ
      rw [Set.pair_comm, h4] at h5
      cases h5
    · rw [G_claim hrZ hcl]
      exact (tour_ne T hxy.symm).1 hT
  refine ⟨Nb x {y} 0 ∅ {(T, y)} ∩ U₁, Nb y {x} 0 ∅ {(T, x)} ∩ V₁, (isOpen_Nb _ _ _ _ _).inter hU₁,
    (isOpen_Nb _ _ _ _ _).inter hV₁, ⟨mem_Nb _ _ _ _ _, hxU⟩, ⟨mem_Nb _ _ _ _ _, hyV⟩, ?_⟩
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
  cases p with
  | cen x' =>
    cases q with
    | cen y' =>
      rw [cen_mem_Nb.1 hp1, cen_mem_Nb.1 hq1, rel_cen_cen]
      exact hT
    | rcd s =>
      rw [cen_mem_Nb.1 hp1, rel_cen_rcd]
      exact hV s hq1 hq2
  | rcd r =>
    cases q with
    | cen y' =>
      rw [cen_mem_Nb.1 hq1, rel_rcd_cen]
      exact hU r hp1 hp2
    | rcd s =>
      rw [rel_rcd_rcd]
      by_cases hZ' : rcd r ∈ Z ∧ rcd s ∈ Z
      · rw [ifp_t hZ']
        exact (h1 _ hp2 hZ'.1).2 _ hq2 hZ'.2
      · have hw : Wit Z η T r s x y :=
          ⟨(rcd_mem_Nb.1 hp1).2.2.2.2 (T, y) (Finset.mem_singleton_self _) hxy.symm,
            (rcd_mem_Nb.1 hq1).2.2.2.2 (T, x) (Finset.mem_singleton_self _) hxy,
            iff_of_true (hV s hq1 hq2) hT, iff_of_false (hU r hp1 hp2) ((tour_ne T hxy.symm).1 hT)⟩
        rw [ifp_f hZ', ifp_t (⟨x, y, hw⟩ : ∃ a b, Wit Z η T r s a b)]
        exact ⟨x, y, hw, hT⟩

/-- The relation is stable near every pair of different points. -/
theorem rel_open (hs : ∀ a b, E a b → E b a) (hη : IsSelection {S | S ∈ finiteFamily (Pt D E) 2 ∧ S ⊆ Z} η) (hZ : IsClosed Z)
    (hηm : ∀ p ∈ Z, ∀ q ∈ Z, η {p, q} = p ∨ η {p, q} = q)
    (HT : ∀ x y : D, x ≠ y → T.1 x y = true → cen x ∈ Z → cen y ∈ Z ∧ η {cen x, cen y} = cen x) :
    ∀ p q, p ≠ q → Rel Z η T p q → ∃ U V : Set (Pt D E), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, Rel Z η T p' q' := by
  intro p q hpq hR
  cases p with
  | rcd r =>
    cases q with
    | rcd s =>
      refine ⟨{rcd r}, {rcd s}, isOpen_singleton_rcd r, isOpen_singleton_rcd s, rfl, rfl, ?_⟩
      rintro _ rfl _ rfl
      exact hR
    | cen x =>
      obtain ⟨U, hU, hxU, h⟩ := near_rcd (T := T) hη hZ x r
      refine ⟨{rcd r}, U, isOpen_singleton_rcd r, hU, rfl, hxU, ?_⟩
      rintro _ rfl q hq
      rw [rel_tot hs hηm _ _ (h q hq).1.symm, (h q hq).2]
      exact hR
  | cen x =>
    cases q with
    | rcd s =>
      obtain ⟨U, hU, hxU, h⟩ := near_rcd (T := T) hη hZ x s
      refine ⟨U, {rcd s}, hU, isOpen_singleton_rcd s, hxU, rfl, ?_⟩
      rintro p hp _ rfl
      exact (h p hp).2.2 hR
    | cen y => exact near_cen hη hZ HT x y (fun h => hpq (by rw [h])) hR

open scoped Classical in
/-- The relation on the centres: the relation of `η` on the centres in `Z`, the centres outside `Z` beat the centres in `Z`, and
the linear order of `D` on the centres outside `Z`. -/
def Hc (Z : Set (Pt D E)) (η : Set (Pt D E) → Pt D E) (x y : D) : Prop :=
  if cen x ∈ Z ∧ cen y ∈ Z then η {cen x, cen y} = cen x else if cen x ∈ Z then False else if cen y ∈ Z then True else x < y

theorem hc_tot (hηm : ∀ p ∈ Z, ∀ q ∈ Z, η {p, q} = p ∨ η {p, q} = q) (a b : D) (hab : a ≠ b) :
    (Hc Z η b a ↔ ¬ Hc Z η a b) := by
  unfold Hc
  by_cases ha : cen a ∈ Z <;> by_cases hb : cen b ∈ Z
  · rw [ifp_t ⟨hb, ha⟩, ifp_t ⟨ha, hb⟩]
    exact eta_swap (fun h => hab (Pt.cen.inj h)) (hηm _ ha _ hb)
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, and_self, ↓reduceIte]
    exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (not_lt.1 h) hab.symm⟩

open scoped Classical in
/-- The tournament on the centres. -/
theorem exists_T (hηm : ∀ p ∈ Z, ∀ q ∈ Z, η {p, q} = p ∨ η {p, q} = q) :
    ∃ T : Tour D, ∀ x y, T.1 x y = true ↔ Hc Z η x y := by
  refine ⟨⟨fun x y => decide (Hc Z η x y), ?_⟩, fun x y => decide_eq_true_iff⟩
  intro a b hab
  have h1 := hc_tot hηm a b hab
  show decide (Hc Z η b a) = !decide (Hc Z η a b)
  by_cases h : Hc Z η a b
  · rw [decide_eq_true h, decide_eq_false (fun h' => h1.1 h' h)]
    rfl
  · rw [decide_eq_false h, decide_eq_true (h1.2 h)]
    rfl

/-- In the tournament space every continuous weak selection for a nonempty closed set `Z` extends to a continuous weak selection
for the whole space. -/
theorem extend (hs : ∀ a b, E a b → E b a) {Z : Set (Pt D E)} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    WeakSelectionsExtend Z := by
  intro η hη
  have hηm : ∀ p ∈ Z, ∀ q ∈ Z, η {p, q} = p ∨ η {p, q} = q := fun p hp q hq => hη.2 _ (pair_subset hp hq)
  obtain ⟨T, hT⟩ := exists_T (Z := Z) (η := η) hηm
  have HT : ∀ x y : D, x ≠ y → T.1 x y = true → cen x ∈ Z → cen y ∈ Z ∧ η {cen x, cen y} = cen x := by
    intro x y _ h hx
    have h1 := (hT x y).1 h
    unfold Hc at h1
    by_cases hy : cen y ∈ Z
    · rw [ifp_t ⟨hx, hy⟩] at h1
      exact ⟨hy, h1⟩
    · rw [ifp_f (c := cen x ∈ Z ∧ cen y ∈ Z) (fun h => hy h.2), ifp_t hx] at h1
      exact h1.elim
  have H2 : ∀ x y : D, cen x ∈ Z → cen y ∈ Z → x ≠ y → (T.1 x y = true ↔ η {cen x, cen y} = cen x) := by
    intro x y hx hy _
    rw [hT x y]
    unfold Hc
    rw [ifp_t ⟨hx, hy⟩]
  have : Nonempty (Pt D E) := ⟨hne.some⟩
  obtain ⟨f, hf, hfR⟩ := exists_selection_two (Rel Z η T) (rel_tot hs hηm) (rel_open hs hη hZ hηm HT)
  exact ⟨f, hf, eq_of_rel hf.2 hfR (fun S hS hSZ => hη.2 S ⟨hS, hSZ⟩) (rel_ext H2 hηm)⟩

end TournamentSpace

/-! Cardinal pigeonhole lemmas and the Δ-system lemma at a regular cardinal `κ`.
A set `S` is "small" if `#S < κ` and "large" if `κ ≤ #S`. -/

namespace RegularDelta

universe u

open Set Cardinal

/-- A subset of a small set is small. -/
theorem small_mono {α : Type u} {κ : Cardinal.{u}} {A B : Set α} (h : A ⊆ B) (hB : #B < κ) : #A < κ :=
  (mk_le_mk_of_subset h).trans_lt hB

/-- A finite set is small. -/
theorem small_of_finite {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {A : Set α} (hA : A.Finite) : #A < κ :=
  (lt_aleph0_iff_set_finite.2 hA).trans_le hκ

/-- A union of fewer than `κ` small sets is small, for regular `κ`. -/
theorem small_iUnion {ι α : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : ι → Set α) (hι : #ι < κ)
    (hf : ∀ i, #(f i) < κ) : #(⋃ i, f i) < κ :=
  (card_iUnion_lt_iff_forall_of_isRegular hκ hι).2 hf

/-- A union of small sets indexed by a small set is small, for regular `κ`. -/
theorem small_biUnion {ι α : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular) (I : Set ι) (f : ι → Set α) (hI : #I < κ)
    (hf : ∀ i ∈ I, #(f i) < κ) : #(⋃ i ∈ I, f i) < κ := by
  rw [biUnion_eq_iUnion]
  exact small_iUnion hκ _ hI fun i => hf i i.2

/-- The union of two small sets is small. -/
theorem small_union {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {A B : Set α} (hA : #A < κ) (hB : #B < κ) :
    #(A ∪ B : Set α) < κ :=
  (mk_union_le A B).trans_lt (add_lt_of_lt hκ hA hB)

/-- Removing a small set from a large set leaves a large set. -/
theorem large_diff {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {A B : Set α} (hA : κ ≤ #A) (hB : #B < κ) :
    κ ≤ #(A \ B : Set α) := by
  by_contra hcon
  rw [not_le] at hcon
  exact absurd hA (not_le.2 (small_mono (fun x hx => by
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩) (small_union hκ hcon hB)))

/-- Pigeonhole: a large set coloured with fewer than `κ` colours has a large set of one colour. -/
theorem pigeon {ι γ : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular) (g : ι → γ) (hγ : #γ < κ) (E : Set ι)
    (hE : κ ≤ #E) : ∃ k, κ ≤ #{x | x ∈ E ∧ g x = k} := by
  by_contra hcon
  push Not at hcon
  refine absurd hE (not_le.2 (small_mono (fun x hx => ?_) (small_iUnion hκ (fun k => {x | x ∈ E ∧ g x = k}) hγ hcon)))
  exact mem_iUnion.2 ⟨g x, hx, rfl⟩

/-- Pigeonhole with finitely many colours (in any universe). -/
theorem pigeon_finite {ι : Type u} {γ : Type*} [Finite γ] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (g : ι → γ) (E : Set ι)
    (hE : κ ≤ #E) : ∃ k, κ ≤ #{x | x ∈ E ∧ g x = k} := by
  obtain ⟨k, hk⟩ := pigeon hκ (fun x => (ULift.up (Finite.equivFin γ (g x)) : ULift.{u} (Fin (Nat.card γ))))
    ((lt_aleph0_of_finite _).trans_le hκ.aleph0_le) E hE
  refine ⟨(Finite.equivFin γ).symm k.down, hk.trans (mk_le_mk_of_subset fun x hx => ⟨hx.1, ?_⟩)⟩
  have := congrArg ULift.down hx.2
  simp only at this
  simp [← this]

/-- A weak form of the Δ-system lemma at a regular cardinal, for finite sets with at most `n` elements. -/
theorem delta_aux {ι β : Type u} [DecidableEq β] {κ : Cardinal.{u}} (hκ : κ.IsRegular) : ∀ (n : ℕ) (F : ι → Finset β)
    (E : Set ι), κ ≤ #E → (∀ x ∈ E, (F x).card ≤ n) →
    ∃ (R : Finset β) (E' : Set ι), E' ⊆ E ∧ κ ≤ #E' ∧ ∀ x ∈ E', ∀ y ∈ E', x ≠ y → F x ∩ F y ⊆ R := by
  intro n
  induction n with
  | zero =>
    intro F E hE hF
    refine ⟨∅, E, subset_rfl, hE, fun x hx y hy _ => ?_⟩
    have : F x = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hF x hx))
    simp [this]
  | succ n ih =>
    intro F E hE hF
    obtain ⟨D, hD, hmax⟩ := zorn_subset {D : Set ι | D ⊆ E ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (F x) (F y)} (by
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
      rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 x (h hxs) y hyt hxy
      · exact (hc hs).2 x hxs y (h hyt) hxy)
    by_cases hDc : #D < κ
    · have hU : #(⋃ x ∈ D, (F x : Set β)) < κ :=
        small_biUnion hκ D _ hDc fun x _ => small_of_finite hκ.aleph0_le (F x).finite_toSet
      have hcov : E \ D ⊆ ⋃ u ∈ (⋃ x ∈ D, (F x : Set β)), {x | x ∈ E ∧ u ∈ F x} := by
        intro x hx
        by_contra hcon
        have hins : insert x D ∈ {D : Set ι | D ⊆ E ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (F x) (F y)} := by
          have key : ∀ y ∈ D, Disjoint (F x) (F y) := by
            intro y hy
            rw [Finset.disjoint_left]
            intro u hux huy
            exact hcon (mem_iUnion₂.2 ⟨u, mem_iUnion₂.2 ⟨y, hy, huy⟩, hx.1, hux⟩)
          refine ⟨insert_subset hx.1 hD.1, ?_⟩
          rintro a (rfl | ha) b (rfl | hb) hab
          · exact absurd rfl hab
          · exact key b hb
          · exact (key a ha).symm
          · exact hD.2 a ha b hb hab
        exact hx.2 (hmax hins (subset_insert x D) (mem_insert x D))
      have hED : κ ≤ #(E \ D : Set ι) := large_diff hκ.aleph0_le hE hDc
      have hex : ∃ u, κ ≤ #{x | x ∈ E ∧ u ∈ F x} := by
        by_contra hcon
        push Not at hcon
        exact absurd hED (not_le.2 (small_mono hcov (small_biUnion hκ _ _ hU fun u _ => hcon u)))
      obtain ⟨u, hu⟩ := hex
      obtain ⟨R, E', hE'sub, hE'unc, hR⟩ := ih (fun x => (F x).erase u) {x | x ∈ E ∧ u ∈ F x} hu (by
        intro x hx
        have h1 := Finset.card_erase_of_mem hx.2
        have h2 := hF x hx.1
        show ((F x).erase u).card ≤ n
        omega)
      refine ⟨insert u R, E', fun x hx => (hE'sub hx).1, hE'unc, fun x hx y hy hxy => ?_⟩
      intro s hs
      rw [Finset.mem_inter] at hs
      by_cases hsu : s = u
      · simp [hsu]
      · exact Finset.mem_insert_of_mem (hR x hx y hy hxy (by simp [hsu, hs.1, hs.2]))
    · refine ⟨∅, D, hD.1, not_lt.1 hDc, fun x hx y hy hxy => ?_⟩
      have := hD.2 x hx y hy hxy
      rw [Finset.disjoint_iff_inter_eq_empty] at this
      simp [this]

/-- A weak form of the Δ-system lemma at a regular uncountable cardinal `κ`: a family of finite sets indexed by a set of
cardinality at least `κ` has a subfamily of cardinality at least `κ` such that the intersections of any two of its members
are contained in one finite set `R`. -/
theorem delta_regular {ι β : Type u} [DecidableEq β] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (F : ι → Finset β) (E : Set ι) (hE : κ ≤ #E) :
    ∃ (R : Finset β) (E' : Set ι), E' ⊆ E ∧ κ ≤ #E' ∧ ∀ x ∈ E', ∀ y ∈ E', x ≠ y → F x ∩ F y ⊆ R := by
  obtain ⟨n, hn⟩ := pigeon hκ (fun x => (ULift.up (F x).card : ULift.{u} ℕ)) (mk_le_aleph0.trans_lt hunc) E hE
  obtain ⟨R, E', h1, h2, h3⟩ := delta_aux hκ n.down F _ hn fun x hx => (congrArg ULift.down hx.2).le
  exact ⟨R, E', fun x hx => (h1 hx).1, h2, h3⟩

/-- Fewer than `κ` points meet fewer than `κ` members of a family of sets which is disjoint outside `R`: the set of
indices `x` in `E` such that `F x \ R` meets the small set `B` is small. -/
theorem small_meet {ι β : Type u} [DecidableEq β] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (F : ι → Finset β) (R : Finset β)
    (E : Set ι) (hR : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → F x ∩ F y ⊆ R) (B : Set β) (hB : #B < κ) :
    #{x | x ∈ E ∧ ∃ b ∈ B, b ∈ F x ∧ b ∉ R} < κ := by
  have hsub : {x | x ∈ E ∧ ∃ b ∈ B, b ∈ F x ∧ b ∉ R} ⊆ ⋃ b ∈ B, {x | x ∈ E ∧ b ∈ F x ∧ b ∉ R} := by
    rintro x ⟨hx, b, hb, h1, h2⟩
    exact mem_iUnion₂.2 ⟨b, hb, hx, h1, h2⟩
  refine small_mono hsub (small_biUnion hκ B _ hB fun b _ => small_of_finite hκ.aleph0_le (Set.Subsingleton.finite ?_))
  rintro x ⟨hx, h1, h2⟩ y ⟨hy, h3, _⟩
  by_contra hxy
  exact h2 (hR x hx y hy hxy (Finset.mem_inter.2 ⟨h1, h3⟩))

end RegularDelta

/-! ## The tournament space, part B: the centres have no pairwise disjoint open neighbourhoods -/

open TopologicalSpace Set Topology Filter Cardinal RegularDelta

namespace TournamentSpace

variable {D : Type} [LinearOrder D] {E : D → D → Prop}

/-- The combinatorial heart of the non-expansion: for any choice of requirements `F a`, `𝓑 a`, `L a` at all centres `a`, there
are two adjacent centres `a`, `a'` whose requirements are compatible in the sense of `exists_rec₂`. -/
theorem thin (h : MarkedGraph D E) (F : D → Finset D) (𝓑 : D → Finset (Set D)) (L : D → Finset (Tour D × D)) :
    ∃ a a', a ≠ a' ∧ E a a' ∧ a' ∉ F a ∧ a ∉ F a' ∧ (∀ A ∈ 𝓑 a, A ∈ 𝓑 a' → (a ∈ A ↔ a' ∈ A)) ∧
      (∀ p ∈ L a, p.2 ≠ a') ∧ (∀ p ∈ L a', p.2 ≠ a) ∧
      ∀ p ∈ L a, ∀ p' ∈ L a', p.1 = p'.1 → p.2 ≠ a → p'.2 ≠ a' →
        (p.2 = p'.2 ∨ (E p.2 p'.2 ∧ min a a' < min p.2 p'.2)) → p.1.1 a p.2 = p'.1.1 a' p'.2 := by
  classical
  have hreg := h.regular
  have hinf := hreg.aleph0_le
  let S : D → Finset D := fun a => insert a (F a ∪ (L a).image Prod.snd)
  obtain ⟨R, E1, -, hE1, hR⟩ := delta_regular hreg h.uncountable S univ (by rw [mk_univ])
  have hE2 : #D ≤ #(E1 \ (R : Set D) : Set D) := large_diff hinf hE1 (small_of_finite hinf R.finite_toSet)
  have hB : #(⋃ r ∈ (R : Set D), {y : D | y ≤ r}) < #D :=
    small_biUnion hreg _ _ (small_of_finite hinf R.finite_toSet) fun r _ => h.small r
  have hR2 : ∀ x ∈ E1 \ (R : Set D), ∀ y ∈ E1 \ (R : Set D), x ≠ y → S x ∩ S y ⊆ R := fun x hx y hy => hR x hx.1 y hy.1
  have hE3 := large_diff hinf hE2 (small_meet hreg S R _ hR2 _ hB)
  obtain ⟨RB, E4, hE43, hE4, hRB⟩ := delta_regular hreg h.uncountable 𝓑 _ hE3
  obtain ⟨RT, E5, hE54, hE5, hRT⟩ := delta_regular hreg h.uncountable (fun a => (L a).image Prod.fst) _ hE4
  let g : D → (RB → Bool) × (RT × R → Bool) := fun a => (fun A => decide (a ∈ A.1), fun p => p.1.1.1 a p.2.1)
  obtain ⟨k, hE6⟩ := pigeon_finite hreg g E5 hE5
  have hmem : ∀ x ∈ {x | x ∈ E5 ∧ g x = k}, x ∈ E1 ∧ x ∉ R ∧ ∀ r ∈ R, r < x := by
    intro x hx
    have h3 := hE43 (hE54 hx.1)
    refine ⟨h3.1.1, h3.1.2, fun r hr => ?_⟩
    by_contra hc
    exact h3.2 ⟨h3.1, x, mem_iUnion₂.2 ⟨r, hr, not_lt.1 hc⟩, Finset.mem_insert_self _ _, h3.1.2⟩
  obtain ⟨a, ha, a', ha', hne, hE, hcross⟩ := h.marked {x | x ∈ E5 ∧ g x = k} (fun a => S a \ R)
    (le_antisymm (mk_set_le _) hE6) (fun a ha => Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, (hmem a ha).2.1⟩)
    (fun a ha b hb hab => Finset.disjoint_left.2 fun x hx hy => (Finset.mem_sdiff.1 hx).2
      (hR a (hmem a ha).1 b (hmem b hb).1 hab (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hy).1⟩)))
  have key : ∀ b, b ∈ S a → b ∈ S a' → b ∈ R := fun b h1 h2 =>
    hR a (hmem a ha).1 a' (hmem a' ha').1 hne (Finset.mem_inter.2 ⟨h1, h2⟩)
  have hSF : ∀ x, ∀ b ∈ F x, b ∈ S x := fun x b hb => Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)
  have hSL : ∀ x, ∀ p ∈ L x, p.2 ∈ S x := fun x p hp =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  have hSa : ∀ x, x ∈ S x := fun x => Finset.mem_insert_self _ _
  have hg : g a = g a' := ha.2.trans ha'.2.symm
  refine ⟨a, a', hne, hE, fun hc => (hmem a' ha').2.1 (key a' (hSF a a' hc) (hSa a')),
    fun hc => (hmem a ha).2.1 (key a (hSa a) (hSF a' a hc)), ?_,
    fun p hp hc => (hmem a' ha').2.1 (key a' (hc ▸ hSL a p hp) (hSa a')),
    fun p hp hc => (hmem a ha).2.1 (key a (hSa a) (hc ▸ hSL a' p hp)), ?_⟩
  · intro A hA hA'
    have hAR := hRB a (hE54 ha.1) a' (hE54 ha'.1) hne (Finset.mem_inter.2 ⟨hA, hA'⟩)
    have h1 : decide (a ∈ A) = decide (a' ∈ A) := congrFun (congrArg Prod.fst hg) ⟨A, hAR⟩
    exact decide_eq_decide.1 h1
  · intro p hp p' hp' hT hpa hpa' hc
    have hT' : p.1 ∈ (L a').image Prod.fst := by
      rw [hT]
      exact Finset.mem_image_of_mem _ hp'
    have hTR : p.1 ∈ RT := hRT a ha.1 a' ha'.1 hne (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hp, hT'⟩)
    rcases hc with hc | ⟨hc1, hc2⟩
    · have hbR : p.2 ∈ R := key _ (hSL a p hp) (hc ▸ hSL a' p' hp')
      have h1 : p.1.1 a p.2 = p.1.1 a' p.2 := congrFun (congrArg Prod.snd hg) (⟨p.1, hTR⟩, ⟨p.2, hbR⟩)
      rw [h1, hT, hc]
    · exfalso
      by_cases h1 : p.2 ∈ R
      · have h2 := (hmem a ha).2.2 _ h1
        have h3 := (hmem a' ha').2.2 _ h1
        exact absurd hc2 (not_lt.2 ((min_le_left _ _).trans (le_min h2.le h3.le)))
      · by_cases h2 : p'.2 ∈ R
        · have h3 := (hmem a ha).2.2 _ h2
          have h4 := (hmem a' ha').2.2 _ h2
          exact absurd hc2 (not_lt.2 ((min_le_right _ _).trans (le_min h3.le h4.le)))
        · exact hpa (hcross p.2 (Finset.mem_sdiff.2 ⟨hSL a p hp, h1⟩) p'.2 (Finset.mem_sdiff.2 ⟨hSL a' p' hp', h2⟩) hc1).1

/-- The points of the set Z have pairwise disjoint open neighbourhoods. -/
def DisjointExpansion (X : Type*) [TopologicalSpace X] (Z : Set X) : Prop :=
  ∃ U : X → Set X, (∀ z ∈ Z, IsOpen (U z) ∧ z ∈ U z) ∧ ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → Disjoint (U z) (U w)

/-- If the graph `E` satisfies the combinatorial hypothesis, then the centres of the tournament space do not have pairwise
disjoint open neighbourhoods. -/
theorem not_expansion {D : Type} [LinearOrder D] {E : D → D → Prop} (h : MarkedGraph D E) :
    ¬ DisjointExpansion (Pt D E) (Set.range cen) := by
  rintro ⟨U, hU, hdis⟩
  have hx : ∀ a, ∃ F N 𝓑 L, Nb a F N 𝓑 L ⊆ U (cen a) := fun a =>
    isOpen_iff.1 (hU (cen a) ⟨a, rfl⟩).1 a (hU (cen a) ⟨a, rfl⟩).2
  choose F N 𝓑 L hsub using hx
  obtain ⟨a, a', hne, hE, h1, h2, h3, h4, h5, h6⟩ := thin h F 𝓑 L
  obtain ⟨r, hr, hr'⟩ := exists_rec₂ h.symm hne hE (F a) (F a') (N a) (N a') (𝓑 a) (𝓑 a') (L a) (L a') h1 h2 h3 h4 h5 h6
  exact Set.disjoint_left.1 (hdis (cen a) ⟨a, rfl⟩ (cen a') ⟨a', rfl⟩ (fun hc => hne (Pt.cen.inj hc))) (hsub a hr) (hsub a' hr')

end TournamentSpace

/-! ## The answers to Questions 2 and 11 of V. Gutev, *Extension of hyperspace selections*, from a marked graph

Part E: the final theorems. If there is a graph with the combinatorial property `MarkedGraph`, then the tournament space over it
is an ultranormal Hausdorff space in which every continuous weak selection for a nonempty closed set extends, but its closed
discrete set of centres has no pairwise disjoint open expansion; so the space is not collectionwise normal. -/

open TopologicalSpace Set Topology Filter

/-- X is collectionwise normal: every discrete family of closed sets has a pairwise disjoint family of open sets around its
members. -/
def CollectionwiseNormal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type) (F : ι → Set X), (∀ i, IsClosed (F i)) →
    (∀ x, ∃ U ∈ 𝓝 x, ∀ i j, (U ∩ F i).Nonempty → (U ∩ F j).Nonempty → i = j) →
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ F i ⊆ U i) ∧ ∀ i j, i ≠ j → Disjoint (U i) (U j)

namespace TournamentSpace

variable {D : Type} [LinearOrder D] {E : D → D → Prop}

/-- If the graph `E` satisfies the combinatorial hypothesis, then the tournament space is not collectionwise normal: the
singletons of the centres form a discrete family without a pairwise disjoint open expansion. -/
theorem not_collectionwiseNormal (h : MarkedGraph D E) : ¬ CollectionwiseNormal (Pt D E) := by
  intro hc
  obtain ⟨U, hU, hd⟩ := hc D (fun a => {cen a}) (fun a => isClosed_singleton) (fun x => by
    cases x with
    | cen a =>
      refine ⟨Nb a ∅ 0 ∅ ∅, (isOpen_Nb _ _ _ _ _).mem_nhds (mem_Nb _ _ _ _ _), ?_⟩
      rintro i j ⟨p, hp, hpi⟩ ⟨q, hq, hqj⟩
      rw [Set.mem_singleton_iff] at hpi hqj
      rw [hpi] at hp
      rw [hqj] at hq
      exact (cen_mem_Nb.1 hp).trans (cen_mem_Nb.1 hq).symm
    | rcd r =>
      refine ⟨{rcd r}, (isOpen_singleton_rcd r).mem_nhds rfl, ?_⟩
      rintro i j ⟨p, hp, hpi⟩ -
      rw [Set.mem_singleton_iff] at hp hpi
      rw [hp] at hpi
      cases hpi)
  let U' : Pt D E → Set (Pt D E) := fun z => {p | ∃ a, z = cen a ∧ p ∈ U a}
  have e : ∀ a, U' (cen a) = U a := by
    intro a
    ext p
    constructor
    · rintro ⟨b, hb, hp⟩
      rw [Pt.cen.inj hb]
      exact hp
    · exact fun hp => ⟨a, rfl, hp⟩
  refine not_expansion h ⟨U', ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [e a]
    exact ⟨(hU a).1, (hU a).2 (Set.mem_singleton _)⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    rw [e a, e b]
    exact hd a b (fun h' => hne (by rw [h']))

end TournamentSpace

open TournamentSpace

/-- If the graph `E` on `D` satisfies the combinatorial hypothesis `MarkedGraph`, then there is an ultranormal Hausdorff space in
which every continuous weak selection for a nonempty closed set extends to a continuous weak selection for the space, but which
has a nonempty closed discrete set whose points have no pairwise disjoint open neighbourhoods. -/
theorem exists_space {D : Type} [LinearOrder D] {E : D → D → Prop} (h : MarkedGraph D E) :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ Ultranormal X ∧
      (∀ Z : Set X, Z.Nonempty → IsClosed Z → WeakSelectionsExtend Z) ∧
      ∃ Z : Set X, Z.Nonempty ∧ IsClosed Z ∧ DiscreteTopology Z ∧ ¬ DisjointExpansion X Z := by
  have hD : Nonempty D := Cardinal.mk_ne_zero_iff.1 (fun h0 => by
    have h1 := h.uncountable
    rw [h0] at h1
    exact lt_irrefl _ (zero_le.trans_lt h1))
  exact ⟨Pt D E, inferInstance, inferInstance, ultranormal, fun Z hne hZ => extend h.symm hZ hne, Set.range cen,
    range_cen_nonempty, isClosed_range_cen, discreteTopology_range_cen, not_expansion h⟩

/-- If there is a graph with the combinatorial property `MarkedGraph`, then the answer to Question 2 of V. Gutev, *Extension of
hyperspace selections*, is negative: there is a Hausdorff space in which every weak selection for a closed discrete set extends to
a continuous weak selection, but some closed discrete set has no pairwise disjoint family of open neighbourhoods of its points. -/
theorem question_2_of_graph (h : ∃ (D : Type) (_ : LinearOrder D) (E : D → D → Prop), MarkedGraph D E) :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X],
      (∀ Z : Set X, Z.Nonempty → IsClosed Z → DiscreteTopology Z → WeakSelectionsExtend Z) →
      ∀ Z : Set X, Z.Nonempty → IsClosed Z → DiscreteTopology Z → DisjointExpansion X Z := by
  obtain ⟨D, iD, E, h⟩ := h
  intro hall
  obtain ⟨X, iX, hT2, -, hext, Z, hne, hZ, hd, hno⟩ := exists_space h
  exact hno (@hall X iX hT2 (fun Z hne hZ _ => hext Z hne hZ) Z hne hZ hd)

/-- If there is a graph with the combinatorial property `MarkedGraph`, then the answer to Question 11 of V. Gutev, *Extension of
hyperspace selections*, is negative: there is a Hausdorff space in which every continuous weak selection for a nonempty closed set
extends to a continuous weak selection for the space, but which is not collectionwise normal. -/
theorem question_11_of_graph (h : ∃ (D : Type) (_ : LinearOrder D) (E : D → D → Prop), MarkedGraph D E) :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X],
      (∀ Z : Set X, Z.Nonempty → IsClosed Z → WeakSelectionsExtend Z) → CollectionwiseNormal X := by
  obtain ⟨D, iD, E, h⟩ := h
  intro hall
  exact not_collectionwiseNormal h (hall (Pt D E) (fun Z hne hZ => extend h.symm hZ hne))

#print axioms exists_space
#print axioms question_2_of_graph
#print axioms question_11_of_graph
