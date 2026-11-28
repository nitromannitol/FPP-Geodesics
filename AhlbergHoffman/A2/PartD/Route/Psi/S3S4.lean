/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Cov
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.A2.Core.Metric

/-!
# Good rays, cylinder maxima and shift covariance (in the proof of the flow-label proposition)
-/

@[expose] public section

open Set MeasureTheory

namespace AhlbergHoffman.A2.PartD

theorem isGoodRay_of_isMax {E : ℕ → ℤ × ℤ} {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    {g : ℕ → ℤ × ℤ} (hQ : Q ≠ pathPrefix E Q.length) (hg : g ∈ cyl ω v Q)
    (hmax : ∀ g' ∈ cyl ω v Q, EndsLE E g' g) : IsGoodRay E ω v Q.length g := by
  have hpre : pathPrefix g Q.length = Q := by
    apply List.ext_getElem (by simp [pathPrefix])
    intro i h1 h2
    rw [getElem_pathPrefix]
    exact hg.2 i h2
  rw [IsGoodRay, hpre]
  exact ⟨hg.1, hQ, hmax⟩

theorem eq_of_isGoodRay_of_isMax {ω : Config} (hω : IsMetricConfig ω) {E : ℕ → ℤ × ℤ}
    {v : ℤ × ℤ} {k : ℕ} {g g₀ : ℕ → ℤ × ℤ} (hg : IsGoodRay E ω v k g)
    (hg₀ : g₀ ∈ cyl ω v (pathPrefix g k)) (hmax : ∀ g' ∈ cyl ω v (pathPrefix g k), EndsLE E g' g₀) :
    g₀ = g :=
  A2.eq_of_coalesce_of_mem_rays hω hg₀.1 hg.1
    (coalesce_of_endsLE_of_endsLE (hg.2.2 g₀ hg₀) (hmax g (mem_cyl_pathPrefix hg.1 k)))

theorem mem_cyl_latticeShift_iff (z : ℤ × ℤ) (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (g : ℕ → ℤ × ℤ) :
    g ∈ cyl (latticeShift z ω) v Q ↔ (fun k => g k + z) ∈ cyl ω (v + z) (Q.map (· + z)) := by
  refine and_congr PartA.theoremC_mem_rays_latticeShift_iff ?_
  constructor
  · intro h i hi
    simp only [List.getElem_map]
    rw [h i (by simpa using hi)]
  · intro h i hi
    have := h i (by simpa using hi)
    simp only [List.getElem_map] at this
    exact add_right_cancel this

private theorem s4_pathPrefix_add (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) (k : ℕ) :
    pathPrefix (fun i => g i + z) k = (pathPrefix g k).map (· + z) := by
  simp [pathPrefix, List.map_map, Function.comp_def]

private theorem s4_endsLE_add_iff {ω : Config} {z : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift z ω))
    {E g h : ℕ → ℤ × ℤ} (hE : E ∈ rays (latticeShift z ω) (E 0))
    (hg : g ∈ rays (latticeShift z ω) (g 0)) (hh : h ∈ rays (latticeShift z ω) (h 0)) :
    EndsLE E g h ↔ EndsLE (fun k => E k + z) (fun k => g k + z) (fun k => h k + z) := by
  unfold EndsLE
  rw [PartB.B10.coalesce_add_iff, PartB.B10.coalesce_add_iff,
    PartB.B10.endsCCW_shift_iff hθ hE hg hh]

theorem ae_endsLE_latticeShift_iff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays (latticeShift z ω) (g 0) →
      h ∈ rays (latticeShift z ω) (h 0) →
      (EndsLE (Gm (latticeShift z ω) 0) g h ↔
        EndsLE (Gm ω 0) (fun k => g k + z) (fun k => h k + z)) := by
  obtain ⟨⟨-, hray, hcov, hcoal⟩, -⟩ := hGm
  filter_upwards [ae_isMetricConfig P hP, hray, hcov, hcoal] with ω hω hr hc hco
  intro z g h hg hh
  have hθ := PartC.isMetricConfig_latticeShift hω z
  have hE : Gm (latticeShift z ω) 0 = fun k => Gm ω (0 + z) k - z := hc 0 z
  have hEr : Gm (latticeShift z ω) 0 ∈ rays (latticeShift z ω) 0 := by
    rw [PartA.theoremC_mem_rays_latticeShift_iff, hE]
    simpa using hr (0 + z)
  have hE0 : Gm (latticeShift z ω) 0 0 = 0 := hEr.1
  have hEr' : Gm (latticeShift z ω) 0 ∈ rays (latticeShift z ω) (Gm (latticeShift z ω) 0 0) := by
    rw [hE0]; exact hEr
  rw [s4_endsLE_add_iff hθ hEr' hg hh]
  have hEz : (fun k => Gm (latticeShift z ω) 0 k + z) = Gm ω (0 + z) := by
    rw [hE]; funext k; simp
  rw [hEz]
  have hcc : Coalesce (fun k => g k + z) (fun k => g k + z) := ⟨0, 0, fun _ => rfl⟩
  have hch : Coalesce (fun k => h k + z) (fun k => h k + z) := ⟨0, 0, fun _ => rfl⟩
  exact endsLE_congr (hco (0 + z) 0) hcc hch

theorem ae_isGoodRay_latticeShift_iff (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm r) :
    ∀ᵐ ω ∂P, ∀ (z v : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
      IsGoodRay (Gm (latticeShift z ω) v) (latticeShift z ω) v k g ↔
        IsGoodRay (Gm ω (v + z)) ω (v + z) k (fun i => g i + z) := by
  obtain ⟨⟨-, hray, hcov, -⟩, -⟩ := hGm
  filter_upwards [ae_isMetricConfig P hP, hray, hcov] with ω hω hr hc
  intro z v k g
  have hθ := PartC.isMetricConfig_latticeShift hω z
  have hE : Gm (latticeShift z ω) v = fun k => Gm ω (v + z) k - z := hc v z
  have hEz : (fun k => Gm (latticeShift z ω) v k + z) = Gm ω (v + z) := by
    rw [hE]; funext k; simp
  have hEr : Gm (latticeShift z ω) v ∈ rays (latticeShift z ω) v := by
    rw [PartA.theoremC_mem_rays_latticeShift_iff, hEz]
    exact hr (v + z)
  have hE0 : Gm (latticeShift z ω) v 0 = v := hEr.1
  have hEr' : Gm (latticeShift z ω) v ∈
      rays (latticeShift z ω) (Gm (latticeShift z ω) v 0) := by
    rw [hE0]; exact hEr
  unfold IsGoodRay
  by_cases hgr : g ∈ rays (latticeShift z ω) v
  swap
  · have : (fun i => g i + z) ∉ rays ω (v + z) := fun h =>
      hgr (PartA.theoremC_mem_rays_latticeShift_iff.2 h)
    simp [hgr, this]
  have hgr' := PartA.theoremC_mem_rays_latticeShift_iff.1 hgr
  simp only [hgr, hgr', true_and]
  refine and_congr ?_ ?_
  · rw [← hEz, s4_pathPrefix_add, s4_pathPrefix_add]
    exact not_congr (List.map_inj_right (fun a b h => add_right_cancel h)).symm
  · rw [← hEz, s4_pathPrefix_add]
    constructor
    · intro H g'' hg''
      have hg' : (fun i => g'' i - z) ∈ cyl (latticeShift z ω) v (pathPrefix g k) := by
        rw [mem_cyl_latticeShift_iff, ← s4_pathPrefix_add] at *
        simpa using hg''
      have hgg : (fun i => (fun i => g'' i - z) i + z) = g'' := by funext i; simp
      have h0 : (fun i => g'' i - z) ∈ rays (latticeShift z ω) ((fun i => g'' i - z) 0) := by
        have := hg'.1
        rw [← this.1] at this
        exact this
      have := (s4_endsLE_add_iff hθ hEr' h0 (by rw [hgr.1]; exact hgr)).1 (H _ hg')
      rwa [hgg] at this
    · intro H g' hg'
      have hg'' := hg'
      rw [mem_cyl_latticeShift_iff] at hg''
      have h0 : g' ∈ rays (latticeShift z ω) (g' 0) := by
        have := hg'.1
        rw [← this.1] at this
        exact this
      exact (s4_endsLE_add_iff hθ hEr' h0 (by rw [hgr.1]; exact hgr)).2 (H _ hg'')

theorem ae_endsCCW_gap_latticeShift_iff (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ (z x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays (latticeShift z ω) x →
      (EndsCCW (Ga (latticeShift z ω) x) g (Gb (latticeShift z ω) x) ↔
        EndsCCW (Ga ω (x + z)) (fun i => g i + z) (Gb ω (x + z))) := by
  obtain ⟨⟨-, hrayA, hcovA, -⟩, -⟩ := hGa
  obtain ⟨⟨-, hrayB, hcovB, -⟩, -⟩ := hGb
  filter_upwards [ae_isMetricConfig P hP, hrayA, hcovA, hrayB, hcovB] with ω hω hrA hcA hrB hcB
  intro z x g hg
  have hθ := PartC.isMetricConfig_latticeShift hω z
  have key : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      (∀ x, G ω x ∈ rays ω x) → (∀ x z, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) →
      G (latticeShift z ω) x ∈ rays (latticeShift z ω) x ∧
        (fun k => G (latticeShift z ω) x k + z) = G ω (x + z) := by
    intro G hr hc
    have hEz : (fun k => G (latticeShift z ω) x k + z) = G ω (x + z) := by
      rw [hc x z]; funext k; simp
    refine ⟨?_, hEz⟩
    rw [PartA.theoremC_mem_rays_latticeShift_iff, hEz]
    exact hr (x + z)
  obtain ⟨hA, hAz⟩ := key hrA hcA
  obtain ⟨hB, hBz⟩ := key hrB hcB
  have h0 : ∀ {y : ℕ → ℤ × ℤ}, y ∈ rays (latticeShift z ω) x → y ∈ rays (latticeShift z ω) (y 0) :=
    fun hy => by rw [hy.1]; exact hy
  have := PartB.B10.endsCCW_shift_iff hθ (h0 hA) (h0 hg) (h0 hB)
  rw [hAz, hBz] at this
  exact this.symm

end AhlbergHoffman.A2.PartD
