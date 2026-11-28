import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Finite sums and products in a concrete ultrapower

A companion to Chapters 3, 12, and 17. The finite sums-and-products theorem
is the input to the forward direction, not a result reproved here.
-/

namespace Goldblatt.HindmanHyperfinite

open Filter
open scoped BigOperators

/-- All elements are positive; all nonempty subset sums and products have color `j`. -/
def Witness {C : Type*} (color : ℕ → C) (j : C) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧
    ∀ B ⊆ A, B.Nonempty →
      color (∑ a ∈ B, a) = j ∧ color (∏ a ∈ B, a) = j

theorem Witness.mono {C : Type*} {color : ℕ → C} {j : C} {A B : Finset ℕ}
    (h : Witness color j A) (hBA : B ⊆ A) : Witness color j B :=
  ⟨fun a ha => h.1 a (hBA ha), fun D hDB => h.2 D (hDB.trans hBA)⟩

/-- The finite theorem for this coloring, at positive sizes. -/
def FiniteProblem {C : Type*} (color : ℕ → C) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ A : Finset ℕ, A.card = k ∧ ∃ j, Witness color j A

/-- An internal hyperfinite subset of the naturals is a germ of finite subsets. -/
abbrev InternalFinset (U : Ultrafilter ℕ) := Germ (U : Filter ℕ) (Finset ℕ)

/-- The hypernatural cardinality, not the external cardinality. -/
def hypercard {U : Ultrafilter ℕ} (A : InternalFinset U) : Germ (U : Filter ℕ) ℕ :=
  Germ.map Finset.card A

/-- Positivity and the subset tests lifted along the ultrafilter. -/
def HyperWitness {C : Type*} {U : Ultrafilter ℕ} (color : ℕ → C) (j : C)
    (A : InternalFinset U) : Prop :=
  Germ.LiftPred (Witness color j) A

/-- The color test for an internal subset itself, with no standard size hypothesis. -/
def HyperColor {C : Type*} {U : Ultrafilter ℕ} (color : ℕ → C) (j : C)
    (B : InternalFinset U) : Prop :=
  Germ.map (fun s : Finset ℕ => color (∑ a ∈ s, a)) B = (↑j : Germ (U : Filter ℕ) C) ∧
  Germ.map (fun s : Finset ℕ => color (∏ a ∈ s, a)) B = (↑j : Germ (U : Filter ℕ) C)

theorem HyperWitness.internal_subset {C : Type*} {U : Ultrafilter ℕ}
    {color : ℕ → C} {j : C} {A B : InternalFinset U}
    (h : HyperWitness color j A)
    (hsub : Germ.LiftRel (fun s t : Finset ℕ => s ⊆ t) B A)
    (hne : Germ.LiftPred Finset.Nonempty B) : HyperColor color j B := by
  induction A using Germ.inductionOn with
  | _ a =>
    induction B using Germ.inductionOn with
    | _ b =>
      rw [HyperWitness, Germ.liftPred_coe] at h
      rw [Germ.liftRel_coe] at hsub
      rw [Germ.liftPred_coe] at hne
      constructor
      · apply Germ.coe_eq.2
        filter_upwards [h, hsub, hne] with i hi hs hn
        exact (hi.2 _ hs hn).1
      · apply Germ.coe_eq.2
        filter_upwards [h, hsub, hne] with i hi hs hn
        exact (hi.2 _ hs hn).2

/-- Conversely, a bad subset at each of a large set of coordinates would itself
represent an internal counterexample. -/
theorem hyperWitness_iff_internal_subsets {C : Type*} {U : Ultrafilter ℕ}
    {color : ℕ → C} {j : C} {A : InternalFinset U} :
    HyperWitness color j A ↔
      Germ.LiftPred (fun s : Finset ℕ => ∀ a ∈ s, 0 < a) A ∧
      ∀ B : InternalFinset U, Germ.LiftRel (fun s t : Finset ℕ => s ⊆ t) B A →
        Germ.LiftPred Finset.Nonempty B → HyperColor color j B := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun _ hs hn => h.internal_subset hs hn⟩
    induction A using Germ.inductionOn with
    | _ a =>
      rw [HyperWitness, Germ.liftPred_coe] at h
      exact Germ.liftPred_coe.2 (h.mono fun _ hi => hi.1)
  · induction A using Germ.inductionOn with
    | _ a =>
      rintro ⟨hp, htest⟩
      apply Germ.liftPred_coe.2
      let Bad (i : ℕ) (B : Finset ℕ) :=
        B ⊆ a i ∧ B.Nonempty ∧
          ¬ (color (∑ x ∈ B, x) = j ∧ color (∏ x ∈ B, x) = j)
      by_contra h
      have hnot : ∀ᶠ i in (U : Filter ℕ), ¬ Witness color j (a i) :=
        Ultrafilter.eventually_not.2 h
      have hbad : ∀ᶠ i in (U : Filter ℕ), ∃ B : Finset ℕ, Bad i B := by
        filter_upwards [Germ.liftPred_coe.1 hp, hnot] with i hpi hni
        by_contra hnone
        apply hni
        refine ⟨hpi, fun B hs hn => ?_⟩
        by_contra hc
        exact hnone ⟨B, hs, hn, hc⟩
      let b (i : ℕ) := if hi : ∃ B, Bad i B then hi.choose else ∅
      have hb : ∀ᶠ i in (U : Filter ℕ), Bad i (b i) :=
        hbad.mono fun i hi => by simpa only [b, hi, ↓reduceDIte] using hi.choose_spec
      obtain ⟨hs, hm⟩ := htest (b : InternalFinset U)
        (Germ.liftRel_coe.2 (hb.mono fun _ hi => hi.1))
        (Germ.liftPred_coe.2 (hb.mono fun _ hi => hi.2.1))
      have hs' : ∀ᶠ i in (U : Filter ℕ), color (∑ x ∈ b i, x) = j := Germ.coe_eq.1 hs
      have hm' : ∀ᶠ i in (U : Filter ℕ), color (∏ x ∈ b i, x) = j := Germ.coe_eq.1 hm
      have hf : ∀ᶠ i in (U : Filter ℕ), False := by
        filter_upwards [hb, hs', hm'] with i hbi hsi hmi
        exact hbi.2.2 ⟨hsi, hmi⟩
      obtain ⟨_, hf'⟩ := hf.exists
      exact hf'

/-- Transfer to every eventually positive represented size, with one standard color. -/
theorem finite_to_hyperfinite {C : Type*} [Finite C] {U : Ultrafilter ℕ}
    {color : ℕ → C} (h : FiniteProblem color) (H : ℕ → ℕ)
    (hH : ∀ᶠ i in (U : Filter ℕ), 0 < H i) :
    ∃ A : InternalFinset U, hypercard A = (H : Germ (U : Filter ℕ) ℕ) ∧
      ∃ j, HyperWitness color j A := by
  classical
  have hw : ∀ᶠ i in (U : Filter ℕ),
      ∃ j, ∃ A : Finset ℕ, A.card = H i ∧ Witness color j A :=
    hH.mono fun i hi => by
      obtain ⟨A, hA, j, hj⟩ := h (H i) hi
      exact ⟨j, A, hA, hj⟩
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp hw
  let a (i : ℕ) : Finset ℕ :=
    if hi : ∃ A : Finset ℕ, A.card = H i ∧ Witness color j A then hi.choose else ∅
  have ha : ∀ᶠ i in (U : Filter ℕ), (a i).card = H i ∧ Witness color j (a i) :=
    hj.mono fun i hi => by simpa only [a, hi, ↓reduceDIte] using hi.choose_spec
  refine ⟨(a : InternalFinset U), Germ.coe_eq.2 (ha.mono fun _ hi => hi.1), j, ?_⟩
  exact Germ.liftPred_coe.2 (ha.mono fun _ hi => hi.2)

/-- Restriction and extraction of an ordinary coordinate, not standard part. -/
theorem hyperfinite_to_finiteWithColor {C : Type*} {U : Ultrafilter ℕ} {color : ℕ → C}
    (H : ℕ → ℕ) (hH : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k ≤ H i)
    {A : InternalFinset U} (hcard : hypercard A = (H : Germ (U : Filter ℕ) ℕ))
    {j : C} (h : HyperWitness color j A) :
    ∀ k : ℕ, ∃ B : Finset ℕ, B.card = k ∧ Witness color j B := by
  induction A using Germ.inductionOn with
  | _ a =>
    intro k
    have hc : ∀ᶠ i in (U : Filter ℕ), (a i).card = H i := Germ.coe_eq.1 hcard
    have hw : ∀ᶠ i in (U : Filter ℕ), Witness color j (a i) := Germ.liftPred_coe.1 h
    have hk : ∀ᶠ i in (U : Filter ℕ), k ≤ (a i).card ∧ Witness color j (a i) := by
      filter_upwards [hc, hw, hH k] with i hci hwi hki
      exact ⟨hci ▸ hki, hwi⟩
    obtain ⟨i, hki, hwi⟩ := hk.exists
    obtain ⟨B, hB, hBk⟩ := Finset.exists_subset_card_eq hki
    exact ⟨B, hBk, hwi.mono hB⟩

/-- Forget the fixed-color conclusion to recover the original finite statement. -/
theorem hyperfinite_to_finite {C : Type*} {U : Ultrafilter ℕ} {color : ℕ → C}
    (H : ℕ → ℕ) (hH : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k ≤ H i)
    {A : InternalFinset U} (hcard : hypercard A = (H : Germ (U : Filter ℕ) ℕ))
    {j : C} (h : HyperWitness color j A) : FiniteProblem color := by
  intro k _
  obtain ⟨B, hBk, hB⟩ := hyperfinite_to_finiteWithColor H hH hcard h k
  exact ⟨B, hBk, j, hB⟩

/-- The canonical free ultrapower already suffices: take `[i ↦ i]`. -/
theorem finite_iff_hyperfinite {C : Type*} [Finite C] (color : ℕ → C) :
    FiniteProblem color ↔
      ∃ A : InternalFinset (hyperfilter ℕ),
        hypercard A = ((fun i : ℕ => i) : Germ (hyperfilter ℕ : Filter ℕ) ℕ) ∧
        ∃ j, HyperWitness color j A := by
  have hu (k : ℕ) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), k ≤ i :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop k)
  constructor
  · intro h
    exact finite_to_hyperfinite h id (hu 1)
  · rintro ⟨A, hA, j, hj⟩
    exact hyperfinite_to_finite id hu hA hj

/-- One color works for every ordinary finite size, without requiring the
witnesses at different sizes to be nested. -/
theorem finiteProblem_uniform_color {C : Type*} [Finite C] {color : ℕ → C}
    (h : FiniteProblem color) :
    ∃ j, ∀ k : ℕ, ∃ B : Finset ℕ, B.card = k ∧ Witness color j B := by
  obtain ⟨A, hA, j, hj⟩ := (finite_iff_hyperfinite color).1 h
  exact ⟨j, hyperfinite_to_finiteWithColor id
    (fun k => Nat.hyperfilter_le_atTop (eventually_ge_atTop k)) hA hj⟩

end Goldblatt.HindmanHyperfinite

#print axioms Goldblatt.HindmanHyperfinite.finite_iff_hyperfinite
#print axioms Goldblatt.HindmanHyperfinite.hyperWitness_iff_internal_subsets
