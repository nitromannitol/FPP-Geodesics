/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Chart.DomainOrder

/-!
# Two-sided approximation by a slope net

The angular coordinate cut at a net member turns the complementary arc
endpoint condition into the corresponding condition for a compact subset
of a real interval.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.ChartAux

open PartA

theorem slopeAngleCover_endpoints {μ : PlaneNorm} {D : Set Slope}
    (hDs : D ⊆ {r | IsSupporting μ r}) {q : Slope} (hqD : q ∈ D) :
    0 ∈ closure (slopeAngleCover q D) ∧
      2 * Real.pi ∈ closure (slopeAngleCover q D) := by
  refine ⟨subset_closure (Or.inr (mem_singleton 0)), ?_⟩
  apply subset_closure
  exact Or.inl ⟨q, hqD, (slopeAngle_eq_two_pi_iff (hDs hqD) (hDs hqD)).mpr rfl⟩

theorem exists_slope_at_coord {μ : PlaneNorm} {D : Set Slope}
    (hDc : IsCompact D) (hDs : D ⊆ {r | IsSupporting μ r})
    {q : Slope} (hqD : q ∈ D) {t : ℝ}
    (ht : t ∈ closure (slopeAngleCover q D)) :
    ∃ r ∈ D, slopeAngle q r = (if t = 0 then 2 * Real.pi else t) := by
  classical
  have hb := closure_minimal (slopeAngleCover_bounded (q := q) hDs) isClosed_Icc ht
  by_cases ht0 : t = 0
  · exact ⟨q, hqD, by simp only [ite_eq_left ht0]; exact
      (slopeAngle_eq_two_pi_iff (hDs hqD) (hDs hqD)).mpr rfl⟩
  · rw [ite_eq_right ht0]
    by_cases ht2 : t = 2 * Real.pi
    · exact ⟨q, hqD, by rw [ht2]; exact
        (slopeAngle_eq_two_pi_iff (hDs hqD) (hDs hqD)).mpr rfl⟩
    · exact slopeAngle_closure_interior_mem hDc hDs hqD (hDs hqD) ht
        (lt_of_le_of_ne hb.1 (Ne.symm ht0)) (lt_of_le_of_ne hb.2 ht2)

theorem exists_net_both_sides {μ : PlaneNorm} {D Q : Set Slope}
    (hDc : IsCompact D) (hDs : D ⊆ {r | IsSupporting μ r})
    (hQ : IsSlopeNet D Q) {q ρ : Slope} (hqQ : q ∈ Q)
    (hρD : ρ ∈ D) (hρQ : ρ ∉ Q) {ε : ℝ} (hε : 0 < ε) :
    (∃ a ∈ Q, slopeAngle q ρ - ε < slopeAngle q a ∧ slopeAngle q a < slopeAngle q ρ) ∧
      ∃ b ∈ Q, slopeAngle q ρ < slopeAngle q b ∧ slopeAngle q b < slopeAngle q ρ + ε := by
  classical
  have hqD := hQ.1 hqQ
  have hq := hDs hqD
  have hρ := hDs hρD
  have hρq : ρ ≠ q := fun he => hρQ (he ▸ hqQ)
  let K := closure (slopeAngleCover q D)
  let E := slopeAngleCover q Q
  have ht : slopeAngle q ρ ∈ K := subset_closure (Or.inl ⟨ρ, hρD, rfl⟩)
  have htE : slopeAngle q ρ ∉ E := by
    rintro (⟨r, hr, he⟩ | hz)
    · exact hρQ ((slopeAngle_injective (hDs (hQ.1 hr)) hρ he) ▸ hr)
    · exact ne_of_gt (slopeAngle_mem (q := q) hρ).1 (mem_singleton_iff.mp hz)
  have hends := slopeAngleCover_endpoints hDs hqD
  have hdense : K ⊆ closure E :=
    closure_minimal (slopeAngleCover_dense hDs hQ.1 hQ.2.2.1 hqQ) isClosed_closure
  have hgap : ∀ a ∈ K, ∀ b ∈ K, a < b → (∀ z ∈ K, z ∉ Ioo a b) →
      a ∈ E ∧ b ∈ E := by
    intro a ha b hb hab hno
    have haB := closure_minimal (slopeAngleCover_bounded (q := q) hDs) isClosed_Icc ha
    have hbB := closure_minimal (slopeAngleCover_bounded (q := q) hDs) isClosed_Icc hb
    obtain ⟨ra, hra, hea⟩ := exists_slope_at_coord hDc hDs hqD ha
    obtain ⟨rb, hrb, heb⟩ := exists_slope_at_coord hDc hDs hqD hb
    have hnot : ¬ (a = 0 ∧ b = 2 * Real.pi) := by
      rintro ⟨rfl, rfl⟩
      exact hno _ ht ⟨(slopeAngle_mem (q := q) hρ).1, slopeAngle_ne_two_pi hq hρ hρq⟩
    have hebe : slopeAngle q rb = if b = 2 * Real.pi then 2 * Real.pi else b := by
      have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt haB.1 hab)
      rw [ite_eq_right hb0] at heb
      rw [heb]
      split <;> simp_all
    have hiff (r : Slope) (hr : r ∈ D) :
        SlopeCCW ra r rb ↔ a < slopeAngle q r ∧ slopeAngle q r < b := by
      rw [slopeCCW_iff_cyclic_slopeAngle (q := q) (hDs hra) (hDs hr) (hDs hrb), hea, hebe]
      exact cyclicAngle_iff_coord_between haB.1 hbB.2 hab hnot (slopeAngle_mem (q := q) (hDs hr))
    have hne : ra ≠ rb := by
      intro he
      have hae := hea
      rw [he, hebe] at hae
      by_cases ha0 : a = 0
      · rw [ite_eq_left ha0] at hae
        by_cases hb2 : b = 2 * Real.pi
        · exact hnot ⟨ha0, hb2⟩
        · rw [ite_eq_right hb2] at hae
          exact hb2 hae
      · rw [ite_eq_right ha0] at hae
        by_cases hb2 : b = 2 * Real.pi
        · rw [ite_eq_left hb2] at hae
          linarith
        · rw [ite_eq_right hb2] at hae
          linarith
    have hgapD : IsGap D ra rb := by
      refine ⟨hra, hrb, hne, fun r hr ho => ?_⟩
      exact hno _ (subset_closure (Or.inl ⟨r, hr, rfl⟩)) ((hiff r hr).mp ho)
    obtain ⟨hraQ, hrbQ⟩ := hQ.2.2.2.1 ra rb hgapD
    constructor
    · by_cases ha0 : a = 0
      · exact Or.inr (mem_singleton_iff.mpr ha0)
      · exact Or.inl ⟨ra, hraQ, by simpa only [ite_eq_right ha0] using hea⟩
    · have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt haB.1 hab)
      exact Or.inl ⟨rb, hrbQ, by simpa only [ite_eq_right hb0] using heb⟩
  obtain ⟨hl, hr⟩ := exists_both_sides_of_not_mem
    (isCompact_slopeAngleClosure (q := q) hDs) hends.1 hends.2 hdense hgap ht htE
    (slopeAngle_mem (q := q) hρ).1 (slopeAngle_ne_two_pi hq hρ hρq) (show 0 < min ε (slopeAngle q ρ / 2) from lt_min hε (half_pos (slopeAngle_mem (q := q) hρ).1))
  constructor
  · obtain ⟨a, ha, halo, hahi⟩ := hl
    rcases ha with ⟨r, hr, rfl⟩ | hz
    · exact ⟨r, hr, by linarith [min_le_left ε (slopeAngle q ρ / 2)], hahi⟩
    · have ha0 := mem_singleton_iff.mp hz
      subst a
      exfalso
      linarith [(slopeAngle_mem (q := q) hρ).1, min_le_right ε (slopeAngle q ρ / 2)]

  · obtain ⟨b, hb, hblo, hbhi⟩ := hr
    rcases hb with ⟨r, hr, rfl⟩ | hz
    · exact ⟨r, hr, hblo, by linarith [min_le_left ε (slopeAngle q ρ / 2)]⟩
    · have hb0 := mem_singleton_iff.mp hz
      subst b
      linarith [(slopeAngle_mem (q := q) hρ).1]

end AhlbergHoffman.A2.PartF.ChartAux
