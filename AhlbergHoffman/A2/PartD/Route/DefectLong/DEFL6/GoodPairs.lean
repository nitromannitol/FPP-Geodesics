/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.Joining
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Good site pairs on the joining

Poincare recurrence for the joint shift gives sites `0` and `m` whose intersections of restricted rays
of the two copies are disjoint, once these intersections are finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- `z` lies in the box of radius `ρ` around `p`. -/
def dlNear (p : ℤ × ℤ) (ρ : ℕ) (z : ℤ × ℤ) : Prop := |z.1 - p.1| ≤ ρ ∧ |z.2 - p.2| ≤ ρ

def dlGoodSet (R : Config → ℤ → ℕ → ℤ × ℤ) (p : ℤ × ℤ) (ρ : ℕ) : Set (Config × Config) :=
  {q | ∀ k l, R q.1 0 k = R q.2 0 l → dlNear p ρ (R q.1 0 k)}

theorem measurableSet_dlGoodSet {R : Config → ℤ → ℕ → ℤ × ℤ}
    (hR : ∀ i k, Measurable fun ω => R ω i k) (p : ℤ × ℤ) (ρ : ℕ) :
    MeasurableSet (dlGoodSet R p ρ) := by
  have : dlGoodSet R p ρ = ⋂ k, ⋂ l, {q | R q.1 0 k = R q.2 0 l → dlNear p ρ (R q.1 0 k)} := by
    ext q; simp [dlGoodSet]
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => ?_
  have h1 : Measurable fun q : Config × Config => R q.1 0 k := (hR 0 k).comp measurable_fst
  have h2 : Measurable fun q : Config × Config => R q.2 0 l := (hR 0 l).comp measurable_snd
  have hA : MeasurableSet {q : Config × Config | R q.1 0 k = R q.2 0 l} :=
    measurableSet_eq_fun h1 h2
  have hB : MeasurableSet {q : Config × Config | dlNear p ρ (R q.1 0 k)} :=
    h1 (MeasurableSet.of_discrete (s := {z : ℤ × ℤ | dlNear p ρ z}))
  have : {q : Config × Config | R q.1 0 k = R q.2 0 l → dlNear p ρ (R q.1 0 k)} =
      {q : Config × Config | R q.1 0 k = R q.2 0 l}ᶜ ∪ {q | dlNear p ρ (R q.1 0 k)} := by
    ext q; simp [imp_iff_not_or]
  rw [this]
  exact hA.compl.union hB

theorem dl_far {x p c m ρ : ℤ} (hc : |c| = 1) (h0 : |x - p| ≤ ρ) (h1 : |x - m * c - p| ≤ ρ) :
    |m| ≤ 2 * ρ := by
  have : |m| = |m * c| := by rw [abs_mul, hc, mul_one]
  have h2 : |m * c| ≤ |x - p| + |x - m * c - p| := by
    have h3 := abs_sub (x - p) (x - m * c - p)
    have h4 : x - p - (x - m * c - p) = m * c := by ring
    rwa [h4] at h3
  omega

theorem dl_tangent_abs {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) :
    |(tangent n).1| = 1 ∨ |(tangent n).2| = 1 := by
  obtain ⟨h0, h1, h2⟩ := hn
  simp only [tangent]
  rcases n with ⟨a, b⟩
  simp only [abs_neg] at *
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact h0 (by simp [h.1, h.2])
  rcases this with h | h
  · right; rcases abs_cases a with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  · left; rcases abs_cases b with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega

theorem ae_good_site_pairs_of (P : Measure Config) [IsProbabilityMeasure P]
    {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ)
    (hfin : ∀ᵐ q ∂(P.compProd κ), ¬ Coalesce (G q.1 0) (G q.2 0) →
      (range (R q.1 0) ∩ range (R q.2 0)).Finite) :
    ∀ᵐ q ∂(P.compProd κ), ¬ Coalesce (G q.1 0) (G q.2 0) → ∀ σ : Bool, ∃ i j : ℤ,
      (if σ then i < j else j < i) ∧
        ¬ ∃ z, z ∈ range (R q.1 i) ∧ z ∈ range (R q.1 j) ∧ z ∈ range (R q.2 i) ∧ z ∈ range (R q.2 j) := by
  have := hκ.1
  set μ := P.compProd κ with hμ
  set p := bdrySite n t 0 with hp
  have hrec : ∀ ρ : ℕ, ∀ᵐ q ∂μ, q ∈ dlGoodSet R p ρ →
      ∃ᶠ m in atTop, (dlJointShift (tangent n))^[m] q ∈ dlGoodSet R p ρ := fun ρ =>
    ((measurePreserving_dlJointShift hκ).conservative).ae_mem_imp_frequently_image_mem
      (measurableSet_dlGoodSet hR.1 p ρ).nullMeasurableSet
  have hall := ae_all_iff.2 hrec
  have hfst : ∀ᵐ q ∂μ, ∀ m : ℤ, R (latticeShift (m • tangent n) q.1) =
      fun i k => R q.1 (i + m) k - m • tangent n :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [dl_fst_compProd_map P κ]; exact hR.2.2)
  have hsnd : ∀ᵐ q ∂μ, ∀ m : ℤ, R (latticeShift (m • tangent n) q.2) =
      fun i k => R q.2 (i + m) k - m • tangent n :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hκ.2.2.2.1]; exact hR.2.2)
  filter_upwards [hfin, hall, hfst, hsnd] with q hq hρ h1 h2 hnc σ
  have hS := hq hnc
  obtain ⟨M, hM⟩ := (hS.image (fun z : ℤ × ℤ => max |z.1 - p.1| |z.2 - p.2|)).bddAbove
  set ρ : ℕ := M.toNat with hρdef
  have hmem : q ∈ dlGoodSet R p ρ := by
    intro k l hkl
    have hz : R q.1 0 k ∈ range (R q.1 0) ∩ range (R q.2 0) := ⟨⟨k, rfl⟩, ⟨l, hkl.symm⟩⟩
    have := hM (mem_image_of_mem _ hz)
    have hM' : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
    refine ⟨?_, ?_⟩ <;> [have := le_trans (le_max_left _ _) this; have := le_trans (le_max_right _ _) this] <;>
      omega
  obtain ⟨m, hm, hmg⟩ := ((hρ ρ hmem).forall_exists_of_atTop (2 * ρ + 1))
  rw [dlJointShift_iterate, ← natCast_zsmul] at hmg
  have hmg' : ∀ k l, R (latticeShift ((m : ℤ) • tangent n) q.1) 0 k =
      R (latticeShift ((m : ℤ) • tangent n) q.2) 0 l →
      dlNear p ρ (R (latticeShift ((m : ℤ) • tangent n) q.1) 0 k) := hmg
  have key : ¬ ∃ z, z ∈ range (R q.1 0) ∧ z ∈ range (R q.1 (m : ℤ)) ∧ z ∈ range (R q.2 0) ∧
      z ∈ range (R q.2 (m : ℤ)) := by
    rintro ⟨z, ⟨k, hk⟩, ⟨a, ha⟩, ⟨l, hl⟩, ⟨b, hb⟩⟩
    have e0 := hmem k l (hk.trans hl.symm)
    have e1 := hmg' a b (by
      rw [h1 m, h2 m]; simp only [zero_add]; rw [ha, hb])
    have hc1 : R (latticeShift ((m : ℤ) • tangent n) q.1) 0 a = z - (m : ℤ) • tangent n := by
      rw [h1 m]; simp only [zero_add]; rw [ha]
    rw [hc1] at e1
    rw [hk] at e0
    obtain ⟨e0a, e0b⟩ := e0
    obtain ⟨e1a, e1b⟩ := e1
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1a e1b
    have hm' : |(m : ℤ)| ≤ 2 * ρ := by
      rcases dl_tangent_abs hn with h | h
      · exact dl_far h e0a (by simpa [sub_right_comm] using e1a)
      · exact dl_far h e0b (by simpa [sub_right_comm] using e1b)
    rw [abs_of_nonneg (Int.natCast_nonneg m)] at hm'
    omega
  refine ⟨if σ then 0 else (m : ℤ), if σ then (m : ℤ) else 0, ?_, ?_⟩
  · cases σ <;> simp <;> omega
  · cases σ
    · rintro ⟨z, h1', h2', h3', h4'⟩
      exact key ⟨z, h2', h1', h4', h3'⟩
    · exact key
end AhlbergHoffman.A2.PartD
