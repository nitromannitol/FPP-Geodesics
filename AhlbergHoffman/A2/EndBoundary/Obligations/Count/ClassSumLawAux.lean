/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupShiftAuxEnds
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmCovariance
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique

/-!
# Covariance of the class sum: deterministic part

Helpers for `exists_measurable_covariant_slopeClass_sum`. The class sum of a collection with respect to a
relation `E` ("same asymptote") is `classSumLaw_sum`. Here we prove, without any probability:

* the relation "both Busemann functions are asymptotically linear to a common form" is symmetric and
  transitive (`classSumLaw_rel_symm`, `classSumLaw_rel_trans`);
* it is carried by translation of members (`classSumLaw_bl_iff`);
* the face supremum of a class is the face supremum of the translated class
  (`classSumLaw_faceSup_transfer`);
* a sum over first members of classes only depends on the classes up to a relabelling
  (`classSumLaw_tsum_le`).
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- The relation "the Busemann functions of `g` and `h` are asymptotically linear to a common form". -/
def ClassSumLawRel (ω : Config) (g h : ℕ → ℤ × ℤ) : Prop :=
  ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω g r ∧ BusemannLinearTo ω h r

/-- The class sum over first members of the classes of the relation `E` on indices, of the face
suprema of the classes at the unit face with corner `c`. -/
noncomputable def classSumLaw_sum (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (ω : Config) (E : ℕ → ℕ → Prop) (c : ℤ × ℤ) :
    ENNReal :=
  ∑' i : ℕ, Set.indicator {i : ℕ | ∀ m < i, ¬ E i m}
    (fun i => faceSup ω (fun l : {l : ℕ // E i l} => H l.1 ω) (fun l => B l.1 ω) (unitFace c)) i

/-- The relation of common asymptote is symmetric. -/
theorem classSumLaw_rel_symm {ω : Config} {g h : ℕ → ℤ × ℤ} (hgh : ClassSumLawRel ω g h) :
    ClassSumLawRel ω h g := by
  obtain ⟨r, hg, hh⟩ := hgh
  exact ⟨r, hh, hg⟩

/-- The relation of common asymptote is transitive (the asymptote of a Busemann function is
unique). -/
theorem classSumLaw_rel_trans {ω : Config} {g h k : ℕ → ℤ × ℤ} (hgh : ClassSumLawRel ω g h)
    (hhk : ClassSumLawRel ω h k) : ClassSumLawRel ω g k := by
  obtain ⟨r, hg, hh⟩ := hgh
  obtain ⟨s, hh', hk⟩ := hhk
  have hrs : r = s := Prescribed.busemannLinearTo_unique ω h r s hh hh'
  exact ⟨r, hg, hrs ▸ hk⟩

/-- Asymptotic linearity of the Busemann function of the translate of a represented end under the
shifted weights is that of the original end. -/
theorem classSumLaw_bl_iff (z : ℤ × ℤ) (ω : Config) {Hi Hj : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hHi : IsRepresentedEnd ω Hi) (hrel : ∀ x k, Hj x k = Hi (x + z) k - z)
    (r : Plane →L[ℝ] ℝ) :
    BusemannLinearTo (latticeShift z ω) (Hj 0) r ↔ BusemannLinearTo ω (Hi 0) r := by
  have e : Hj 0 = fun k => Hi z k - z := funext fun k => by rw [hrel, zero_add]
  rw [e, (arm_properties_latticeShift ω z).2.1 (Hi z) r]
  exact (arm_properties_latticeShift ω z).2.2.2 _ _ r (hHi.coalesce z 0)

/-- Translation of members carries the relation of common asymptote. -/
theorem classSumLaw_rel_iff (z : ℤ × ℤ) (ω : Config) {Hi Hi' Hj Hj' : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hHi : IsRepresentedEnd ω Hi) (hHi' : IsRepresentedEnd ω Hi')
    (hrel : ∀ x k, Hj x k = Hi (x + z) k - z) (hrel' : ∀ x k, Hj' x k = Hi' (x + z) k - z) :
    ClassSumLawRel (latticeShift z ω) (Hj 0) (Hj' 0) ↔ ClassSumLawRel ω (Hi 0) (Hi' 0) := by
  unfold ClassSumLawRel
  simp only [classSumLaw_bl_iff z ω hHi hrel, classSumLaw_bl_iff z ω hHi' hrel']

/-- A sum over the first members of the classes of a relation is dominated by the corresponding sum for
a relation on the image: the relabelling `φ` carries the relation `E'` to `E` and the value `f'` to
`f`, and `f` is constant on classes of `E` and vanishes off the diagonal of `E`. -/
theorem classSumLaw_tsum_le {E E' : ℕ → ℕ → Prop} (hsymm : ∀ a b, E a b → E b a)
    (htrans : ∀ a b c, E a b → E b c → E a c) (f f' : ℕ → ENNReal) (φ : ℕ → ℕ)
    (hE : ∀ j j', E' j j' ↔ E (φ j) (φ j')) (hf : ∀ j, f' j = f (φ j))
    (hfc : ∀ i m, E i m → f i = f m) (hf0 : ∀ i, ¬ E i i → f i = 0) :
    ∑' j : ℕ, Set.indicator {j : ℕ | ∀ m < j, ¬ E' j m} f' j ≤
      ∑' i : ℕ, Set.indicator {i : ℕ | ∀ m < i, ¬ E i m} f i := by
  classical
  set F' : Set ℕ := {j | E' j j ∧ ∀ m < j, ¬ E' j m} with hF'
  set F : Set ℕ := {i | E i i ∧ ∀ m < i, ¬ E i m} with hF
  have h1 : ∀ j, Set.indicator {j : ℕ | ∀ m < j, ¬ E' j m} f' j = Set.indicator F' f' j := by
    intro j
    by_cases hj : ∀ m < j, ¬ E' j m
    · by_cases hjj : E' j j
      · simp [Set.indicator, hjj, hF']
      · have h0 : f' j = 0 := by
          rw [hf]
          exact hf0 _ fun h => hjj ((hE j j).2 h)
        simp [Set.indicator, h0]
    · have : j ∉ F' := fun h => hj h.2
      simp [Set.indicator, hj, this]
  have h2 : ∀ i, Set.indicator {i : ℕ | ∀ m < i, ¬ E i m} f i = Set.indicator F f i := by
    intro i
    by_cases hi : ∀ m < i, ¬ E i m
    · by_cases hii : E i i
      · simp [Set.indicator, hii, hF]
      · simp [Set.indicator, hf0 i hii]
    · have : i ∉ F := fun h => hi h.2
      simp [Set.indicator, hi, this]
  rw [tsum_congr h1, tsum_congr h2, ← tsum_subtype F' f', ← tsum_subtype F f]
  have hex : ∀ j : F', ∃ i : F, E (φ j.1) i.1 := by
    rintro ⟨j, hj⟩
    have hne : ∃ m, E (φ j) m := ⟨φ j, (hE j j).1 hj.1⟩
    have hm0 : E (φ j) (Nat.find hne) := Nat.find_spec hne
    refine ⟨⟨Nat.find hne, htrans _ _ _ (hsymm _ _ hm0) hm0, fun m hm hEm => ?_⟩, hm0⟩
    exact Nat.find_min hne hm (htrans _ _ _ hm0 hEm)
  choose e he using hex
  have hinj : Function.Injective e := by
    intro j j' hjj
    have h1 : E (φ j.1) (φ j'.1) := by
      have a1 := he j
      have a2 := he j'
      rw [hjj] at a1
      exact htrans _ _ _ a1 (hsymm _ _ a2)
    have h2 : E' j.1 j'.1 := (hE _ _).2 h1
    have h3 : E' j'.1 j.1 := (hE _ _).2 (hsymm _ _ h1)
    rcases lt_trichotomy j.1 j'.1 with hlt | heq | hgt
    · exact absurd h3 (j'.2.2 _ hlt)
    · exact Subtype.ext heq
    · exact absurd h2 (j.2.2 _ hgt)
  calc ∑' j : F', f' j.1 = ∑' j : F', (fun i : F => f i.1) (e j) :=
        tsum_congr fun j => by
          rw [hf]
          exact hfc _ _ (he j)
    _ ≤ ∑' i : F, f i.1 := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun i : F => f i.1)

/-- The face supremum of a class of members of the shifted collection is the face supremum of the
corresponding class of members of the original collection at the translated face. -/
theorem classSumLaw_faceSup_transfer (z c : ℤ × ℤ) (ω : Config) (hω : IsMetricConfig ω)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (h3 : ∀ i, IsRepresentedEnd ω (H i ω) ∧ IsBusemann ω (H i ω 0) (B i ω))
    (h3' : ∀ j, IsBusemann (latticeShift z ω) (H j (latticeShift z ω) 0)
      (B j (latticeShift z ω)))
    (φ ψ : ℕ → ℕ)
    (hφ : ∀ j x k, H j (latticeShift z ω) x k = H (φ j) ω (x + z) k - z)
    (hψ : ∀ i x k, H (ψ i) (latticeShift z ω) x k = H i ω (x + z) k - z)
    (Q' Q : ℕ → Prop) (hQ : ∀ l, Q' l → Q (φ l)) (hQ' : ∀ i, Q i → Q' (ψ i)) :
    faceSup (latticeShift z ω) (fun l : {l : ℕ // Q' l} => H l.1 (latticeShift z ω))
        (fun l => B l.1 (latticeShift z ω)) (unitFace c) =
      faceSup ω (fun l : {l : ℕ // Q l} => H l.1 ω) (fun l => B l.1 ω) (unitFace (c + z)) := by
  refine le_antisymm (iSup₂_le fun L hL => ?_) (iSup₂_le fun L hL => ?_)
  · obtain ⟨hiff, hsum⟩ := Faces.faceSupShift_transfer z c ω hω H B h3 h3' L
      (fun a => a.1) (fun a => φ a.1) (fun a _ => hφ a.1)
    have hl' : IsCCWEndList ((L.map fun a : {l : ℕ // Q' l} =>
        (⟨φ a.1, hQ _ a.2⟩ : {l : ℕ // Q l})).map fun l => H l.1 ω 0) := by
      rw [List.map_map]
      exact hiff.1 hL
    calc ENNReal.ofReal (listSum (latticeShift z ω)
          (L.map fun l : {l : ℕ // Q' l} => B l.1 (latticeShift z ω) 0) (unitFace c))
        = ENNReal.ofReal (listSum ω ((L.map fun a : {l : ℕ // Q' l} =>
            (⟨φ a.1, hQ _ a.2⟩ : {l : ℕ // Q l})).map fun l => B l.1 ω 0) (unitFace (c + z))) := by
          rw [List.map_map]
          exact congrArg _ hsum
      _ ≤ _ := le_faceSup ω (fun l : {l : ℕ // Q l} => H l.1 ω) (fun l => B l.1 ω) _ _ hl'
  · obtain ⟨hiff, hsum⟩ := Faces.faceSupShift_transfer z c ω hω H B h3 h3' L
      (fun a => ψ a.1) (fun a => a.1) (fun a _ => hψ a.1)
    have hl' : IsCCWEndList ((L.map fun a : {l : ℕ // Q l} =>
        (⟨ψ a.1, hQ' _ a.2⟩ : {l : ℕ // Q' l})).map fun l => H l.1 (latticeShift z ω) 0) := by
      rw [List.map_map]
      exact hiff.2 hL
    calc ENNReal.ofReal (listSum ω (L.map fun l : {l : ℕ // Q l} => B l.1 ω 0)
          (unitFace (c + z)))
        = ENNReal.ofReal (listSum (latticeShift z ω) ((L.map fun a : {l : ℕ // Q l} =>
            (⟨ψ a.1, hQ' _ a.2⟩ : {l : ℕ // Q' l})).map fun l => B l.1 (latticeShift z ω) 0)
            (unitFace c)) := by
          rw [List.map_map]
          exact congrArg _ hsum.symm
      _ ≤ _ := le_faceSup (latticeShift z ω) (fun l : {l : ℕ // Q' l} => H l.1 (latticeShift z ω))
        (fun l => B l.1 (latticeShift z ω)) _ _ hl'

/-- The face supremum of the class of `i` only depends on the class. -/
theorem classSumLaw_faceSup_congr {E : ℕ → ℕ → Prop} (hsymm : ∀ a b, E a b → E b a)
    (htrans : ∀ a b c, E a b → E b c → E a c) {i m : ℕ} (him : E i m) (ω : Config)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (W : List (ℤ × ℤ)) :
    faceSup ω (fun l : {l : ℕ // E i l} => H l.1 ω) (fun l => B l.1 ω) W =
      faceSup ω (fun l : {l : ℕ // E m l} => H l.1 ω) (fun l => B l.1 ω) W := by
  have h : E i = E m := funext fun l => propext
    ⟨fun h => htrans m i l (hsymm _ _ him) h, fun h => htrans i m l him h⟩
  exact congrArg (fun Q : ℕ → Prop =>
    faceSup ω (fun l : {l : ℕ // Q l} => H l.1 ω) (fun l => B l.1 ω) W) h

/-- The class of an index off the diagonal of the relation is empty, so its face supremum vanishes. -/
theorem classSumLaw_faceSup_of_not_refl {E : ℕ → ℕ → Prop} (hsymm : ∀ a b, E a b → E b a)
    (htrans : ∀ a b c, E a b → E b c → E a c) {i : ℕ} (hi : ¬ E i i) (ω : Config)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (W : List (ℤ × ℤ)) :
    faceSup ω (fun l : {l : ℕ // E i l} => H l.1 ω) (fun l => B l.1 ω) W = 0 := by
  have : IsEmpty {l : ℕ // E i l} :=
    ⟨fun ⟨l, hl⟩ => hi (htrans i l i hl (hsymm _ _ hl))⟩
  exact faceSup_of_isEmpty ω _ _ W

/-- **Covariance of the class sum** (deterministic form of the second clause of `exists_measurable_covariant_slopeClass_sum`): for
almost every `ω`, the class sum at the unit face `c` of the shifted configuration is the class sum of the
original configuration at the unit face `c + z`. -/
theorem classSumLaw_sum_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) (z c : ℤ × ℤ) :
    ∀ᵐ ω ∂P, classSumLaw_sum H B (latticeShift z ω)
        (fun i l => ClassSumLawRel (latticeShift z ω) (H i (latticeShift z ω) 0)
          (H l (latticeShift z ω) 0)) c =
      classSumLaw_sum H B ω (fun i l => ClassSumLawRel ω (H i ω 0) (H l ω 0)) (c + z) := by
  obtain ⟨-, -, h3, h4, h5⟩ := hHB
  have h3' := (hP.ergodic.1 z).quasiMeasurePreserving.ae
    (p := fun ω' : Config => ∀ i, IsRepresentedEnd ω' (H i ω') ∧
      IsBusemann ω' (H i ω' 0) (B i ω')) h3
  filter_upwards [ae_isMetricConfig P hP, h3, h3', h4, h5] with ω hω h3 h3' h4 h5
  choose φ hφ using h5 z
  choose ψ hψ using h4 z
  set E : ℕ → ℕ → Prop := fun i l => ClassSumLawRel ω (H i ω 0) (H l ω 0) with hE
  set E' : ℕ → ℕ → Prop := fun i l => ClassSumLawRel (latticeShift z ω) (H i (latticeShift z ω) 0)
    (H l (latticeShift z ω) 0) with hE'
  have hsymm : ∀ a b, E a b → E b a := fun a b h => classSumLaw_rel_symm h
  have htrans : ∀ a b c, E a b → E b c → E a c := fun a b c h h' => classSumLaw_rel_trans h h'
  have hsymm' : ∀ a b, E' a b → E' b a := fun a b h => classSumLaw_rel_symm h
  have htrans' : ∀ a b c, E' a b → E' b c → E' a c := fun a b c h h' => classSumLaw_rel_trans h h'
  have hφφ : ∀ j j', E' j j' ↔ E (φ j) (φ j') := fun j j' =>
    classSumLaw_rel_iff z ω (h3 (φ j)).1 (h3 (φ j')).1 (hφ j) (hφ j')
  have hφψ : ∀ j i, E' j (ψ i) ↔ E (φ j) i := fun j i =>
    classSumLaw_rel_iff z ω (h3 (φ j)).1 (h3 i).1 (hφ j) (hψ i)
  have hψφ : ∀ i l, E' (ψ i) l ↔ E i (φ l) := fun i l =>
    classSumLaw_rel_iff z ω (h3 i).1 (h3 (φ l)).1 (hψ i) (hφ l)
  have hψψ : ∀ i i', E' (ψ i) (ψ i') ↔ E i i' := fun i i' =>
    classSumLaw_rel_iff z ω (h3 i).1 (h3 i').1 (hψ i) (hψ i')
  unfold classSumLaw_sum
  refine le_antisymm ?_ ?_
  · refine classSumLaw_tsum_le (E := E) (E' := E') hsymm htrans
      (fun i => faceSup ω (fun l : {l : ℕ // E i l} => H l.1 ω) (fun l => B l.1 ω)
        (unitFace (c + z)))
      (fun j => faceSup (latticeShift z ω) (fun l : {l : ℕ // E' j l} =>
        H l.1 (latticeShift z ω)) (fun l => B l.1 (latticeShift z ω)) (unitFace c)) φ hφφ
      (fun j => ?_) (fun i m him => classSumLaw_faceSup_congr hsymm htrans him ω H B _)
      (fun i hi => classSumLaw_faceSup_of_not_refl hsymm htrans hi ω H B _)
    exact classSumLaw_faceSup_transfer z c ω hω H B h3 (fun j => (h3' j).2) φ ψ hφ hψ
      (fun l => E' j l) (fun l => E (φ j) l) (fun l hl => (hφφ j l).1 hl)
      (fun i hi => (hφψ j i).2 hi)
  · refine classSumLaw_tsum_le (E := E') (E' := E) hsymm' htrans'
      (fun j => faceSup (latticeShift z ω) (fun l : {l : ℕ // E' j l} =>
        H l.1 (latticeShift z ω)) (fun l => B l.1 (latticeShift z ω)) (unitFace c))
      (fun i => faceSup ω (fun l : {l : ℕ // E i l} => H l.1 ω) (fun l => B l.1 ω)
        (unitFace (c + z))) ψ (fun i i' => (hψψ i i').symm)
      (fun i => ?_) (fun i m him => classSumLaw_faceSup_congr hsymm' htrans' him _ H B _)
      (fun i hi => classSumLaw_faceSup_of_not_refl hsymm' htrans' hi _ H B _)
    exact (classSumLaw_faceSup_transfer z c ω hω H B h3 (fun j => (h3' j).2) φ ψ hφ hψ
      (fun l => E' (ψ i) l) (fun l => E i l) (fun l hl => (hψφ i l).1 hl)
      (fun i' hi' => (hψψ i i').2 hi')).symm

end AhlbergHoffman.A2.EndBoundary
