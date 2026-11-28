/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FiniteNetAuxCoordinate
public import AhlbergHoffman.A2.PartA.FiniteNetAuxModulus
public import AhlbergHoffman.A2.PartA.FiniteNetAuxSupport

/-!
# Finite meshes of the supporting set in a cut angle coordinate
-/

@[expose] public section

open Set Metric
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_angle_Q_of_cover_nonzero (q : Plane →L[ℝ] ℝ)
    (Q : Set (Plane →L[ℝ] ℝ)) (t : ℝ) (ht : t ∈ slopeAngleCover q Q)
    (hzero : t ≠ 0) : ∃ r : Q, slopeAngle q r.1 = t := by
  rcases ht with ⟨r, hr, hrt⟩ | hz
  · exact ⟨⟨r, hr⟩, hrt⟩
  · simp only [mem_singleton_iff] at hz
    exact (hzero hz).elim

noncomputable def slopeAngleDecode (q : Plane →L[ℝ] ℝ) (Q : Set (Plane →L[ℝ] ℝ))
    (hqQ : q ∈ Q) (t : ℝ) (ht : t ∈ slopeAngleCover q Q) : Q := by
  classical
  by_cases hzero : t = 0
  · exact ⟨q, hqQ⟩
  · exact Classical.choose (exists_angle_Q_of_cover_nonzero q Q t ht hzero)

theorem slopeAngleDecode_mem (q : Plane →L[ℝ] ℝ) (Q : Set (Plane →L[ℝ] ℝ))
    (hqQ : q ∈ Q) (t : ℝ) (ht : t ∈ slopeAngleCover q Q) :
    (slopeAngleDecode q Q hqQ t ht).1 ∈ Q :=
  (slopeAngleDecode q Q hqQ t ht).2

theorem slopeAngleDecode_angle (q : Plane →L[ℝ] ℝ) (Q : Set (Plane →L[ℝ] ℝ))
    (hqQ : q ∈ Q) (t : ℝ) (ht : t ∈ slopeAngleCover q Q) (hzero : t ≠ 0) :
    slopeAngle q (slopeAngleDecode q Q hqQ t ht).1 = t := by
  classical
  unfold slopeAngleDecode
  simp only [hzero, ↓reduceDIte]
  exact Classical.choose_spec (exists_angle_Q_of_cover_nonzero q Q t ht hzero)

theorem slopeAngleDecode_phase {μ : PlaneNorm} {D Q : Set (Plane →L[ℝ] ℝ)}
    (hDs : D ⊆ {r | IsSupporting μ r}) (hQsub : Q ⊆ D)
    (q : Plane →L[ℝ] ℝ) (hqQ : q ∈ Q) (hq : IsSupporting μ q)
    (t : ℝ) (ht : t ∈ slopeAngleCover q Q) :
    slopeAnglePhase t = slopeTurn q (slopeAngleDecode q Q hqQ t ht).1 := by
  classical
  by_cases hzero : t = 0
  · have hdec : (slopeAngleDecode q Q hqQ t ht).1 = q := by
      simp [slopeAngleDecode, hzero]
    calc
      slopeAnglePhase t = slopeAnglePhase 0 := by rw [hzero]
      _ = -1 := slopeAnglePhase_zero
      _ = slopeTurn q q := (slopeTurn_self hq).symm
      _ = slopeTurn q (slopeAngleDecode q Q hqQ t ht).1 :=
        congrArg (slopeTurn q) hdec.symm
  · have hangle := slopeAngleDecode_angle q Q hqQ t ht hzero
    have hr : IsSupporting μ (slopeAngleDecode q Q hqQ t ht).1 :=
      hDs (hQsub (slopeAngleDecode q Q hqQ t ht).2)
    calc
      slopeAnglePhase t = slopeAnglePhase
          (slopeAngle q (slopeAngleDecode q Q hqQ t ht).1) :=
        congrArg slopeAnglePhase hangle.symm
      _ = slopeTurn q (slopeAngleDecode q Q hqQ t ht).1 :=
        slopeAnglePhase_eq_turn (q := q) hr

theorem isGap_of_angle_interval_gap {μ : PlaneNorm} {D : Set (Plane →L[ℝ] ℝ)}
    (hDs : D ⊆ {r | IsSupporting μ r}) {q : Plane →L[ℝ] ℝ}
    {u v : ℝ}
    (huK : u ∈ closure (slopeAngleCover q D))
    (hvK : v ∈ closure (slopeAngleCover q D))
    (huv : u < v) (hnot : ¬ (u = 0 ∧ v = 2 * Real.pi))
    (hno : ∀ t ∈ closure (slopeAngleCover q D), t ∉ Ioo u v)
    {a b : Plane →L[ℝ] ℝ} (haD : a ∈ D) (hbD : b ∈ D)
    (ha : slopeAngle q a = if u = 0 then 2 * Real.pi else u)
    (hb : slopeAngle q b = v) : IsGap D a b := by
  have hbounds : closure (slopeAngleCover q D) ⊆ Icc 0 (2 * Real.pi) :=
    closure_minimal (slopeAngleCover_bounded (q := q) hDs) isClosed_Icc
  have hangleNe : slopeAngle q a ≠ slopeAngle q b := by
    intro he
    by_cases hu0 : u = 0
    · have hvlt : v < 2 * Real.pi := by
        have hvle := (hbounds hvK).2
        by_contra hvnot
        have hv2 : v = 2 * Real.pi := le_antisymm hvle (le_of_not_gt hvnot)
        exact hnot ⟨hu0, hv2⟩
      rw [ha, hb, ite_eq_left hu0] at he
      linarith
    · have hupos : 0 < u := by
        have huge := (hbounds huK).1
        exact lt_of_le_of_ne huge (Ne.symm hu0)
      rw [ha, hb, ite_eq_right hu0] at he
      linarith
  have hab : a ≠ b := by
    intro he
    apply hangleNe
    rw [he]
  refine ⟨haD, hbD, hab, ?_⟩
  intro r hrD harc
  have hrcyc := (slopeCCW_iff_cyclic_slopeAngle (q := q) (hDs haD) (hDs hrD) (hDs hbD)).mp harc
  have hB : slopeAngle q b =
      (if v = 2 * Real.pi then 2 * Real.pi else v) := by
    by_cases hv : v = 2 * Real.pi
    · simp [hv, hb]
    · simp [hv, hb]
  have hcyc : cyclicAngle (if u = 0 then 2 * Real.pi else u)
      (slopeAngle q r) (if v = 2 * Real.pi then 2 * Real.pi else v) := by
    simpa [ha, hB] using hrcyc
  have htK : slopeAngle q r ∈ closure (slopeAngleCover q D) :=
    subset_closure (Or.inl ⟨r, hrD, rfl⟩)
  have hbetween := (cyclicAngle_iff_coord_between (hbounds huK).1 (hbounds hvK).2
    huv hnot (slopeAngle_mem (q := q) (hDs hrD))).mp hcyc
  exact hno (slopeAngle q r) htK hbetween

theorem exists_finset_slope_angle_mesh (μ : PlaneNorm) {D Q : Set (Plane →L[ℝ] ℝ)}
    (hDc : IsCompact D) (hDs : D ⊆ {r | IsSupporting μ r})
    (hQ : IsLabelSkeleton D Q) (F : Finset (Plane →L[ℝ] ℝ))
    (hF : (F : Set (Plane →L[ℝ] ℝ)) ⊆ Q) {δ : ℝ} (hδ : 0 < δ)
    (q : Plane →L[ℝ] ℝ) (hqQ : q ∈ Q) :
    ∃ U : Finset ℝ,
      (U : Set ℝ) ⊆ slopeAngleCover q Q ∧
      (insert 0 (insert (2 * Real.pi) (F.image (slopeAngle q))) : Finset ℝ) ⊆ U ∧
      0 ∈ U ∧
      (∀ t ∈ closure (slopeAngleCover q D),
        ∃ u ∈ U, dist t u < δ) ∧
      (∀ u v, u ∈ closure (slopeAngleCover q D) →
        v ∈ closure (slopeAngleCover q D) → u < v →
        (∀ t ∈ closure (slopeAngleCover q D), t ∉ Ioo u v) →
        δ ≤ v - u → u ∈ U ∧ v ∈ U) := by
  classical
  rcases hQ with ⟨hQsub, hQcount, hDdense, hGapEnds, hRefs⟩
  have hQskel : IsLabelSkeleton D Q := ⟨hQsub, hQcount, hDdense, hGapEnds, hRefs⟩
  have hqD : q ∈ D := hQsub hqQ
  have hq : IsSupporting μ q := hDs hqD
  have hneD : ∀ r ∈ D, r ≠ 0 := by
    intro r hr hzero
    subst r
    obtain ⟨p, -, hp, -⟩ := hDs hr
    simp at hp
  obtain ⟨q₂, hq₂Q, hq₂ne⟩ := exists_mem_skeleton_ne_pair hQskel hneD q q
  have hq₂D : q₂ ∈ D := hQsub hq₂Q
  have hq₂S : IsSupporting μ q₂ := hDs hq₂D
  have hq₂angle : slopeAngle q q₂ ∈ Ioo 0 (2 * Real.pi) := by
    have hm := slopeAngle_mem (q := q) hq₂S
    exact ⟨hm.1, slopeAngle_ne_two_pi hq hq₂S hq₂ne.1⟩
  let T := slopeAngleCover q Q
  let K := closure (slopeAngleCover q D)
  have hKcompact : IsCompact K := isCompact_slopeAngleClosure (q := q) hDs
  have hKbound : K ⊆ Icc 0 (2 * Real.pi) :=
    closure_minimal (slopeAngleCover_bounded (q := q) hDs) isClosed_Icc
  have hKDense : K ⊆ closure T := by
    apply closure_minimal
    · exact slopeAngleCover_dense hDs hQsub hDdense hqQ
    · exact isClosed_closure
  let CF : Finset ℝ := insert 0 (insert (2 * Real.pi) (F.image (slopeAngle q)))
  have hCF : (CF : Set ℝ) ⊆ T := by
    intro t ht
    rcases Finset.mem_insert.mp ht with ht | ht
    · subst t
      exact Or.inr (mem_singleton 0)
    · rcases Finset.mem_insert.mp ht with ht | ht
      · subst t
        have hqangle : slopeAngle q q = 2 * Real.pi :=
          (slopeAngle_eq_two_pi_iff hq hq).2 rfl
        exact Or.inl ⟨q, hqQ, hqangle⟩
      · rcases Finset.mem_image.mp ht with ⟨f, hfF, rfl⟩
        exact Or.inl ⟨f, hF hfF, rfl⟩
  obtain ⟨U₀, hU₀T, hCFU₀, hU₀net⟩ :=
    exists_finset_net_of_compact_dense hKcompact hKDense CF hCF hδ
  obtain ⟨G, hGprops, hGcover⟩ := exists_finset_large_interval_gaps hKcompact hδ
  have hnotWhole (u v : ℝ) (huK : u ∈ K) (hvK : v ∈ K) (huv : u < v)
      (hno : ∀ t ∈ K, t ∉ Ioo u v) : ¬ (u = 0 ∧ v = 2 * Real.pi) := by
    rintro ⟨hu0, hv2⟩
    have htK : slopeAngle q q₂ ∈ K := subset_closure (Or.inl ⟨q₂, hq₂D, rfl⟩)
    exact hno (slopeAngle q q₂) htK (by simpa [hu0, hv2] using hq₂angle)
  have hGendT : ∀ p ∈ G, p.1 ∈ T ∧ p.2 ∈ T := by
    intro p hpG
    rcases p with ⟨u, v⟩
    have hp := hGprops (u, v) hpG
    have huK := hp.1
    have hvK := hp.2.1
    have huv := hp.2.2.1
    have hno := hp.2.2.2.1
    have hnot := hnotWhole u v huK hvK huv hno
    have hcoords : ∃ a b : Plane →L[ℝ] ℝ,
        a ∈ D ∧ b ∈ D ∧ IsGap D a b ∧
        slopeAngle q a = (if u = 0 then 2 * Real.pi else u) ∧
        slopeAngle q b = v := by
      by_cases hu0 : u = 0
      · have hv0 : 0 < v := by rw [hu0] at huv; exact huv
        have hvlt : v < 2 * Real.pi := by
          have hvle := (hKbound hvK).2
          by_contra hvnot
          have hv2 : v = 2 * Real.pi := le_antisymm hvle (le_of_not_gt hvnot)
          exact hnot ⟨hu0, hv2⟩
        obtain ⟨b, hbD, hbAngle⟩ := slopeAngle_closure_interior_mem
          hDc hDs hqD hq hvK hv0 hvlt
        have hqa : slopeAngle q q = 2 * Real.pi :=
          (slopeAngle_eq_two_pi_iff hq hq).2 rfl
        refine ⟨q, b, hqD, hbD, ?_, ?_, hbAngle⟩
        · exact isGap_of_angle_interval_gap hDs huK hvK huv hnot hno hqD hbD
            (by simpa [hu0] using hqa) hbAngle
        · simp [hu0, hqa]
      · have huPos : 0 < u := lt_of_le_of_ne (hKbound huK).1 (Ne.symm hu0)
        have huLt : u < 2 * Real.pi := lt_of_lt_of_le huv (hKbound hvK).2
        obtain ⟨a, haD, haAngle⟩ := slopeAngle_closure_interior_mem
          hDc hDs hqD hq huK huPos huLt
        by_cases hv2 : v = 2 * Real.pi
        · have hqb : slopeAngle q q = v := by
            rw [hv2]
            exact (slopeAngle_eq_two_pi_iff hq hq).2 rfl
          refine ⟨a, q, haD, hqD, ?_, ?_, hqb⟩
          · exact isGap_of_angle_interval_gap hDs huK hvK huv hnot hno haD hqD
              (by simpa [hu0] using haAngle) hqb
          · simp [hu0, haAngle]
        · have hvPos : 0 < v := lt_trans huPos huv
          have hvLt : v < 2 * Real.pi := lt_of_le_of_ne (hKbound hvK).2 hv2
          obtain ⟨b, hbD, hbAngle⟩ := slopeAngle_closure_interior_mem
            hDc hDs hqD hq hvK hvPos hvLt
          refine ⟨a, b, haD, hbD, ?_, ?_, hbAngle⟩
          · exact isGap_of_angle_interval_gap hDs huK hvK huv hnot hno haD hbD
              (by simpa [hu0] using haAngle) hbAngle
          · simpa [hu0] using haAngle
    rcases hcoords with ⟨a, b, haD, hbD, hgap, haAngle, hbAngle⟩
    have hends := hGapEnds a b hgap
    constructor
    · by_cases hu0 : u = 0
      · subst u
        exact Or.inr (mem_singleton 0)
      · have heq : slopeAngle q a = u := by simpa [hu0] using haAngle
        exact Or.inl ⟨a, hends.1, heq⟩
    · exact Or.inl ⟨b, hends.2, hbAngle⟩
  let U := U₀ ∪ (G.image (fun p => p.1) ∪ G.image (fun p => p.2))
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hU₀T ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
        exact (hGendT p hp).1
      · rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
        exact (hGendT p hp).2
  · intro t ht
    have htU₀ : t ∈ U₀ := hCFU₀ ht
    exact Finset.mem_union.mpr (Or.inl htU₀)
  · have hzero : (0 : ℝ) ∈ CF := by simp [CF]
    have hzeroU₀ : (0 : ℝ) ∈ U₀ := hCFU₀ hzero
    exact Finset.mem_union.mpr (Or.inl hzeroU₀)
  · intro t ht
    obtain ⟨u, huU₀, htu⟩ := hU₀net t ht
    exact ⟨u, Finset.mem_union.mpr (Or.inl huU₀), htu⟩
  · intro u v huK hvK huv hno hlen
    have hpG := hGcover u v huK hvK huv hno hlen
    constructor
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨(u, v), hpG, rfl⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨(u, v), hpG, rfl⟩))))

end AhlbergHoffman.A2.PartA
