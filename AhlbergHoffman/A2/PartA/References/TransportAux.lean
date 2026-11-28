/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.Infra.MassTransportAE
public import Mathlib.Data.Prod.Lex

import AhlbergHoffman.R418.Back.Measurable

/-!
# Endpoint slopes, reference construction: least-ancestor transport

For a nonzero integer normal, its normal and transverse coordinates jointly distinguish lattice
vertices. Each vertex can therefore send one unit to its least ancestor in the resulting lexicographic
order, when such an ancestor exists. The relation is measurable and covariant, so a.e. mass transport
gives finite receiver sets simultaneously at every vertex.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private def receiverOrder (n z : Z2) :=
  toLex (normalCoord n z, transverseCoord n z)

private def isLeastAncestorOf (d : Z2 → Z2) (n x z : Z2) : Prop :=
  z ∈ ancestors (arrowPath d) x ∧
    ∀ a ∈ ancestors (arrowPath d) x, receiverOrder n z ≤ receiverOrder n a

private theorem normalCoord_add (n x y : Z2) :
    normalCoord n (x + y) = normalCoord n x + normalCoord n y := by
  simp only [normalCoord, Prod.fst_add, Prod.snd_add]
  ring

private theorem transverseCoord_add (n x y : Z2) :
    transverseCoord n (x + y) = transverseCoord n x + transverseCoord n y := by
  simp only [transverseCoord, Prod.fst_add, Prod.snd_add]
  ring

private theorem receiverOrder_translate (n x y v : Z2) :
    receiverOrder n x ≤ receiverOrder n y ↔
      receiverOrder n (x + v) ≤ receiverOrder n (y + v) := by
  change toLex (normalCoord n x, transverseCoord n x) ≤
      toLex (normalCoord n y, transverseCoord n y) ↔
    toLex (normalCoord n (x + v), transverseCoord n (x + v)) ≤
      toLex (normalCoord n (y + v), transverseCoord n (y + v))
  rw [normalCoord_add, transverseCoord_add, normalCoord_add, transverseCoord_add]
  simp only [Prod.Lex.toLex_le_toLex]
  omega

private theorem coordinatePair_injective (n : Z2) (hn : n ≠ 0) {x y : Z2}
    (hN : normalCoord n x = normalCoord n y)
    (hT : transverseCoord n x = transverseCoord n y) : x = y := by
  have h1 : n.1 * (x.1 - y.1) + n.2 * (x.2 - y.2) = 0 := by
    dsimp [normalCoord] at hN
    linear_combination hN
  have h2 : -n.2 * (x.1 - y.1) + n.1 * (x.2 - y.2) = 0 := by
    dsimp [transverseCoord] at hT
    linear_combination hT
  have hsq : 0 < n.1 ^ 2 + n.2 ^ 2 := by
    by_cases h1n : n.1 = 0
    · have h2n : n.2 ≠ 0 := by
        intro h
        apply hn
        exact Prod.ext h1n h
      have hp : 0 < n.2 ^ 2 := sq_pos_of_ne_zero h2n
      nlinarith [sq_nonneg n.1]
    · have hp : 0 < n.1 ^ 2 := sq_pos_of_ne_zero h1n
      nlinarith [sq_nonneg n.2]
  have hu1 : (n.1 ^ 2 + n.2 ^ 2) * (x.1 - y.1) = 0 := by
    linear_combination n.1 * h1 - n.2 * h2
  have hu2 : (n.1 ^ 2 + n.2 ^ 2) * (x.2 - y.2) = 0 := by
    linear_combination n.2 * h1 + n.1 * h2
  have hx : x.1 = y.1 := by
    rcases mul_eq_zero.mp hu1 with h | h
    · exact False.elim ((ne_of_gt hsq) h)
    · omega
  have hy : x.2 = y.2 := by
    rcases mul_eq_zero.mp hu2 with h | h
    · exact False.elim ((ne_of_gt hsq) h)
    · omega
  exact Prod.ext hx hy

private theorem isLeastAncestorOf_unique (d : Z2 → Z2) (n : Z2)
    (hn : n ≠ 0) (x z z' : Z2)
    (hz : isLeastAncestorOf d n x z) (hz' : isLeastAncestorOf d n x z') : z = z' := by
  have hzz' := hz.2 z' hz'.1
  have hz'z := hz'.2 z hz.1
  have hPair : (normalCoord n z, transverseCoord n z) =
      (normalCoord n z', transverseCoord n z') :=
    toLex.injective (le_antisymm hzz' hz'z)
  exact coordinatePair_injective n hn (congrArg Prod.fst hPair) (congrArg Prod.snd hPair)

private theorem arrowPath_covariant_aux (d₁ d₂ : Z2 → Z2)
    (v x : Z2) (h : ∀ a, d₁ a = d₂ (a + v)) (k : ℕ) :
    arrowPath d₁ x k = arrowPath d₂ (x + v) k - v := by
  induction k with
  | zero => simp [arrowPath]
  | succ k ih =>
      calc
        arrowPath d₁ x (k + 1) = arrowPath d₁ x k + d₁ (arrowPath d₁ x k) :=
          arrowPath_succ d₁ x k
        _ = (arrowPath d₂ (x + v) k - v) + d₂ (arrowPath d₂ (x + v) k) := by
          rw [ih, h, sub_add_cancel]
        _ = arrowPath d₂ (x + v) (k + 1) - v := by
          rw [arrowPath_succ]
          abel

private theorem ancestors_covariant (d₁ d₂ : Z2 → Z2)
    (v x y : Z2) (h : ∀ a, d₁ a = d₂ (a + v)) :
    x ∈ ancestors (arrowPath d₁) y ↔ x + v ∈ ancestors (arrowPath d₂) (y + v) := by
  simp only [ancestors, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpath := arrowPath_covariant_aux d₁ d₂ v x h k
    rw [hpath] at hk
    exact (sub_eq_iff_eq_add.mp hk)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [arrowPath_covariant_aux d₁ d₂ v x h k, hk]
    simp

private theorem isLeastAncestorOf_covariant (d₁ d₂ : Z2 → Z2)
    (n v : Z2) (h : ∀ a, d₁ a = d₂ (a + v)) (x z : Z2) :
    isLeastAncestorOf d₁ n x z ↔ isLeastAncestorOf d₂ n (x + v) (z + v) := by
  unfold isLeastAncestorOf
  constructor
  · rintro ⟨hz, hmin⟩
    refine ⟨(ancestors_covariant d₁ d₂ v z x h).mp hz, ?_⟩
    intro a ha
    have ha' : a - v ∈ ancestors (arrowPath d₁) x :=
      (ancestors_covariant d₁ d₂ v (a - v) x h).mpr (by simpa using ha)
    simpa using (receiverOrder_translate n z (a - v) v).mp (hmin (a - v) ha')
  · rintro ⟨hz, hmin⟩
    refine ⟨(ancestors_covariant d₁ d₂ v z x h).mpr hz, ?_⟩
    intro a ha
    have ha' : a + v ∈ ancestors (arrowPath d₂) (x + v) :=
      (ancestors_covariant d₁ d₂ v a x h).mp ha
    exact (receiverOrder_translate n z a v).mpr (hmin (a + v) ha')

private theorem measurable_arrowPath_aux {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (x : Z2) (k : ℕ) :
    Measurable fun w => arrowPath (d w) x k := by
  have hs : ∀ y, Measurable fun w => y + d w y := fun y => measurable_const.add (hd y)
  change Measurable fun w => (fun y => y + d w y)^[k] x
  exact AhlbergHoffman.R418.Back.measurable_iterate hs k x

private theorem measurableSet_isLeastAncestorOf {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (n x z : Z2) : MeasurableSet {w | isLeastAncestorOf (d w) n x z} := by
  classical
  have hanc (a : Z2) : MeasurableSet {w | a ∈ ancestors (arrowPath (d w)) x} := by
    rw [show {w | a ∈ ancestors (arrowPath (d w)) x} =
        ⋃ k : ℕ, {w | arrowPath (d w) a k = x} by
          ext w
          simp only [mem_iUnion, mem_ofPred_eq, ancestors]]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun (measurable_arrowPath_aux hd a k) measurable_const
  have horder (a : Z2) : MeasurableSet {w : Ω | receiverOrder n z ≤ receiverOrder n a} := by
    by_cases h : receiverOrder n z ≤ receiverOrder n a <;> simp [h]
  have hset : {w | isLeastAncestorOf (d w) n x z} =
      {w | z ∈ ancestors (arrowPath (d w)) x} ∩
        ⋂ a : Z2,
          ({w | a ∈ ancestors (arrowPath (d w)) x}ᶜ ∪
            {w | receiverOrder n z ≤ receiverOrder n a}) := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      isLeastAncestorOf, imp_iff_not_or]
  rw [hset]
  exact (hanc z).inter (MeasurableSet.iInter fun a => (hanc a).compl.union (horder a))

/-- Almost surely each vertex is the least ancestor of only finitely many vertices, for the
lexicographic order formed from any nonzero integer normal and its transverse coordinate. -/
theorem ae_finite_least_ancestor_receivers
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (n : Z2) (hn : n ≠ 0) :
    ∀ᵐ w ∂Q, ∀ z : Z2,
      {y : Z2 | z ∈ ancestors (arrowPath (d w)) y ∧
        ∀ a ∈ ancestors (arrowPath (d w)) y,
          toLex (normalCoord n z, transverseCoord n z) ≤
            toLex (normalCoord n a, transverseCoord n a)}.Finite := by
  classical
  have hQfinite : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    rw [hE.isProbabilityMeasure.measure_univ]
    exact ENNReal.one_lt_top
  let transport : Ω → Z2 → Z2 → ℝ≥0∞ := fun w x z =>
    if isLeastAncestorOf (d w) n x z then 1 else 0
  have hm : ∀ x z, AEMeasurable (fun w => transport w x z) Q := by
    intro x z
    exact (Measurable.ite (measurableSet_isLeastAncestorOf hd n x z)
      measurable_const measurable_const).aemeasurable
  have hmcov : ∀ z x y, ∀ᵐ w ∂Q,
      transport (τ z w) x y = transport w (x + z) (y + z) := by
    intro z x y
    filter_upwards [hcov] with w hw
    have hd' : ∀ a, d (τ z w) a = d w (a + z) := fun a => hw z a
    simp only [transport, isLeastAncestorOf_covariant (d (τ z w)) (d w) n z hd' x y]
  have hout : ∀ᵐ w ∂Q, ∑' y, transport w 0 y ≤ 1 := by
    filter_upwards [] with w
    change ∑' y, (if isLeastAncestorOf (d w) n 0 y then (1 : ℝ≥0∞) else 0) ≤ 1
    rw [AhlbergHoffman.R418.Back.tsum_ite_one_eq_encard]
    have hsub : {y | isLeastAncestorOf (d w) n 0 y}.Subsingleton := by
      intro y hy y' hy'
      exact isLeastAncestorOf_unique (d w) n hn 0 y y' hy hy'
    exact_mod_cast Set.encard_le_one_iff_subsingleton.2 hsub
  obtain ⟨_, hin⟩ :=
    @AhlbergHoffman.MassTransport.ae_forall_tsum_in_lt_top_ae
      Z2 Ω inferInstance inferInstance inferInstance Q τ transport hQfinite
      hE.measurePreserving_act hm hmcov hout
  filter_upwards [hin] with w hw
  intro z
  have hencNat : ({y | isLeastAncestorOf (d w) n y z}.encard : ℕ∞) < ⊤ := by
    have hsum := hw z
    have hsumEq : (∑' y, transport w y z) =
        ({y | isLeastAncestorOf (d w) n y z}.encard : ℝ≥0∞) := by
      calc
        _ = ∑' y, (if isLeastAncestorOf (d w) n y z then (1 : ℝ≥0∞) else 0) := by rfl
        _ = _ := AhlbergHoffman.R418.Back.tsum_ite_one_eq_encard _
    rw [hsumEq] at hsum
    exact_mod_cast hsum
  have hfinite : {y | isLeastAncestorOf (d w) n y z}.Finite :=
    Set.encard_ne_top_iff.1 hencNat.ne
  have hset :
      {y : Z2 | z ∈ ancestors (arrowPath (d w)) y ∧
        ∀ a ∈ ancestors (arrowPath (d w)) y,
          toLex (normalCoord n z, transverseCoord n z) ≤
            toLex (normalCoord n a, transverseCoord n a)} =
      {y | isLeastAncestorOf (d w) n y z} := by
    ext y
    simp [isLeastAncestorOf, receiverOrder]
  simpa only [hset] using hfinite

end AhlbergHoffman.A2.PartA
