/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeNeighborhoods
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Angles

/-! # Angular neighborhoods for bracket directions -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC

def bracketPairing (ξ : ℤ × ℤ) (z : Plane) : ℝ :=
  (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1

@[simp] theorem bracketPairing_neg_left (ξ : ℤ × ℤ) (z : Plane) :
    bracketPairing (-ξ) z = -bracketPairing ξ z := by
  simp only [bracketPairing, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul]
  ring

@[simp] theorem dotZ_neg_left (ξ z : ℤ × ℤ) :
    AhlbergHoffman.A2.dotZ (-ξ) z = -AhlbergHoffman.A2.dotZ ξ z := by
  simp [AhlbergHoffman.A2.dotZ]
  ring

@[simp] theorem dotZ_neg_right (ξ z : ℤ × ℤ) :
    AhlbergHoffman.A2.dotZ ξ (-z) = -AhlbergHoffman.A2.dotZ ξ z := by
  simp [AhlbergHoffman.A2.dotZ]
  ring

theorem bracketPairing_unitDir (ξ z : ℤ × ℤ) :
    bracketPairing ξ (AhlbergHoffman.unitDir z) =
      ‖toPlane z‖⁻¹ * (AhlbergHoffman.A2.dotZ ξ z : ℝ) := by
  simp [bracketPairing, AhlbergHoffman.unitDir, AhlbergHoffman.A2.dotZ,
    toPlane, smul_eq_mul]
  ring

theorem dotZ_lt_of_bracketPairing_unitDir_gt {ξ z : ℤ × ℤ} {c : ℝ}
    (hz : 0 < ‖toPlane z‖)
    (h : c < bracketPairing ξ (AhlbergHoffman.unitDir z)) :
    c * ‖toPlane z‖ < (AhlbergHoffman.A2.dotZ ξ z : ℝ) := by
  rw [bracketPairing_unitDir] at h
  have hn : ‖toPlane z‖ ≠ 0 := ne_of_gt hz
  field_simp [hn] at h ⊢
  nlinarith

/-- A compact connected direction arc strictly inside a half-plane has an open angular
neighborhood with connected spherical complement. The neighborhood can be chosen to miss any
specified direction outside the arc, while retaining a strict lower bound for the normal pairing. -/
theorem exists_bracket_angular_neighborhood {ξ : ℤ × ℤ} {A : Set Plane} {c : ℝ}
    {a₀ : Plane} (ha₀ : a₀ ∈ A)
    (hc : 0 < c) (hA_sphere : A ⊆ Metric.sphere (0 : Plane) 1)
    (hA_compact : IsCompact A) (hA_connected : IsConnected A)
    (hA_pairing : ∀ z ∈ A, 2 * c < bracketPairing ξ z)
    {e : Plane} (he_sphere : e ∈ Metric.sphere (0 : Plane) 1) (heA : e ∉ A) :
    ∃ N : Set Plane, IsOpen N ∧ IsConnected (Metric.sphere (0 : Plane) 1 \ N) ∧
      A ⊆ N ∧ e ∉ closure N ∧
      (∀ z ∈ N, ‖z‖ = 1 → c < bracketPairing ξ z) ∧
      ∃ (m M l u : ℝ), 0 < m ∧ m ≤ M ∧ M < 2 * Real.pi ∧ l < m ∧ M < u ∧
        0 < l ∧ l < u ∧ u < 2 * Real.pi ∧
        (∀ a ∈ A, Circle.angleDiff (InnerCone.directionCircle (-a₀))
          (InnerCone.directionCircle a) ∈ Icc m M) ∧
        N = InnerCone.angularRegion (InnerCone.circleArc (InnerCone.directionCircle (-a₀)) l u) := by
  classical
  have ha₀norm : ‖a₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sphere ha₀)
  have ha₀ne : a₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [ha₀norm]; norm_num)
  let p₀ : Circle := InnerCone.directionCircle (-a₀)
  have hp₀plane : InnerCone.planeOfCircle p₀ = -a₀ := by
    exact InnerCone.planeOfCircle_directionCircle (by simpa using ha₀norm)
  have hp₀not : p₀ ∉ InnerCone.directionCircle '' A := by
    rintro ⟨a, ha, hdir⟩
    have hanorm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sphere ha)
    have heq : a = -a₀ := by
      have h := congrArg InnerCone.planeOfCircle hdir
      rw [InnerCone.planeOfCircle_directionCircle hanorm, hp₀plane] at h
      exact h
    have hpos := hA_pairing a ha
    rw [heq] at hpos
    have hneg : bracketPairing ξ (-a₀) = -bracketPairing ξ a₀ := by
      simp only [bracketPairing, WithLp.ofLp_neg, Pi.neg_apply]
      ring_nf
    rw [hneg] at hpos
    linarith [hA_pairing a₀ ha₀]
  have hdir_cont : ContinuousOn InnerCone.directionCircle A := by
    intro z hz
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sphere hz)
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
    exact (InnerCone.continuousAt_directionCircle hz_ne).continuousWithinAt
  let S : Set Circle := InnerCone.directionCircle '' A
  have hScompact : IsCompact S := hA_compact.image_of_continuousOn hdir_cont
  have hSconnected : IsConnected S := hA_connected.image _ hdir_cont
  have hSnonempty : S.Nonempty := ⟨InnerCone.directionCircle a₀, ⟨a₀, ha₀, rfl⟩⟩
  have hp₀S : p₀ ∉ S := hp₀not
  have hangle_cont : ContinuousOn (Circle.angleDiff p₀) S := by
    intro s hs
    exact (InnerCone.continuousAt_angleDiff p₀ s (by
      intro h
      exact hp₀S (h ▸ hs))).continuousWithinAt
  obtain ⟨sₗ, hsₗ, hmin⟩ := hScompact.exists_isMinOn hSnonempty hangle_cont
  obtain ⟨sᵤ, hsᵤ, hmax⟩ := hScompact.exists_isMaxOn hSnonempty hangle_cont
  let m : ℝ := Circle.angleDiff p₀ sₗ
  let M : ℝ := Circle.angleDiff p₀ sᵤ
  have hmpos : 0 < m := Circle.angleDiff_pos (by
    intro h
    apply hp₀S
    rw [h]
    exact hsₗ)
  have hMlt : M < 2 * Real.pi := Circle.angleDiff_lt_two_pi _ _
  have hmM : m ≤ M := hmin (a := sᵤ) hsᵤ
  have hTconnected : IsConnected ((Circle.angleDiff p₀) '' S) :=
    hSconnected.image _ hangle_cont
  have hangle_interval : Icc m M ⊆ (Circle.angleDiff p₀) '' S := by
    apply hTconnected.2.Icc_subset
    · exact ⟨sₗ, hsₗ, rfl⟩
    · exact ⟨sᵤ, hsᵤ, rfl⟩
  have hangle_bounds : ∀ s ∈ S, Circle.angleDiff p₀ s ∈ Icc m M := by
    intro s hs
    exact ⟨hmin (a := s) hs, hmax (a := s) hs⟩
  let chart : ℝ → Plane := fun t => InnerCone.planeOfCircle (Circle.exp t * p₀)
  have hchart_cont : Continuous (fun t => bracketPairing ξ (chart t)) := by
    have hc : Continuous chart := by
      dsimp [chart]
      exact InnerCone.continuous_planeOfCircle.comp
        (Circle.exp.continuous.mul continuous_const)
    have hp : Continuous (fun z : Plane => bracketPairing ξ z) := by
      unfold bracketPairing
      fun_prop
    exact hp.comp hc
  let U : Set ℝ := {t | c < bracketPairing ξ (chart t)}
  have hUopen : IsOpen U := by
    exact isOpen_Ioi.preimage hchart_cont
  have hIccU : Icc m M ⊆ U := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := hangle_interval ht
    obtain ⟨a, ha, rfl⟩ := hs
    have hanorm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sphere ha)
    have hchart : chart t = a := by
      dsimp [chart]
      rw [← hst, Circle.exp_angleDiff_mul]
      exact InnerCone.planeOfCircle_directionCircle hanorm
    change c < bracketPairing ξ (chart t)
    rw [hchart]
    linarith [hc, hA_pairing a ha]
  obtain ⟨δ₀, hδ₀, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hUopen hIccU
  let qₑ : Circle := InnerCone.directionCircle e
  have hqₑ_notS : qₑ ∉ S := by
    rintro ⟨a, ha, heq⟩
    have hanorm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sphere ha)
    have henorm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he_sphere
    have h : e = a := by
      have hh := congrArg InnerCone.planeOfCircle heq
      rw [InnerCone.planeOfCircle_directionCircle henorm,
        InnerCone.planeOfCircle_directionCircle hanorm] at hh
      exact hh.symm
    exact heA (h ▸ ha)
  let te : ℝ := Circle.angleDiff p₀ qₑ
  have hte_gap : te < m ∨ M < te := by
    by_contra h
    have hte : m ≤ te ∧ te ≤ M := by push Not at h; exact h
    obtain ⟨s, hs, hst⟩ := hangle_interval hte
    have hse : s = qₑ := by
      have hsEq : Circle.exp te * p₀ = s := by
        have h := Circle.exp_angleDiff_mul (x := p₀) (y := s)
        rw [hst] at h
        exact h
      have hqEq : Circle.exp te * p₀ = qₑ := by
        simpa only [te] using Circle.exp_angleDiff_mul (x := p₀) (y := qₑ)
      exact hsEq.symm.trans hqEq
    exact hqₑ_notS (hse ▸ hs)
  let gap : ℝ := if te < m then m - te else te - M
  have hgap : 0 < gap := by
    dsimp [gap]
    split_ifs with h
    · linarith
    · have h' : M < te := by
        rcases hte_gap with hlow | hhigh
        · exact (h hlow).elim
        · exact hhigh
      linarith
  let d : ℝ := min (δ₀ / 2) (min (m / 2) (min ((2 * Real.pi - M) / 2) (gap / 2)))
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdδ : d < δ₀ := by
    have hle : d ≤ δ₀ / 2 := by dsimp [d]; exact min_le_left _ _
    linarith [hδ₀]
  have hdm : d < m := by
    have hle : d ≤ m / 2 := by
      dsimp [d]
      exact (min_le_right _ _).trans (min_le_left _ _)
    linarith [hmpos]
  have hdM : d < 2 * Real.pi - M := by
    have hle : d ≤ (2 * Real.pi - M) / 2 := by
      dsimp [d]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [hMlt]
  have hdgap : d < gap := by
    have hle : d ≤ gap / 2 := by
      dsimp [d]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hgap]
  let l : ℝ := m - d
  let u : ℝ := M + d
  have hl : 0 < l := by dsimp [l]; linarith
  have hlu : l < u := by dsimp [l, u]; linarith [hmM, hdpos]
  have hu : u < 2 * Real.pi := by dsimp [u]; linarith [hdM]
  have hte_out : te < l ∨ u < te := by
    rcases hte_gap with hlow | hhigh
    · left
      dsimp [l]
      have hgap_eq : gap = m - te := by simp [gap, hlow]
      rw [hgap_eq] at hdgap
      linarith
    · right
      dsimp [u]
      have hnot : ¬ te < m := by linarith [hmM, hhigh]
      have hgap_eq : gap = te - M := by simp [gap, hnot]
      rw [hgap_eq] at hdgap
      linarith
  have hinterval_thick : Ioo l u ⊆ Metric.thickening δ₀ (Icc m M) := by
    intro t ht
    rw [Metric.mem_thickening_iff]
    rcases lt_or_ge t m with htm | htm
    · refine ⟨m, ⟨le_rfl, hmM⟩, ?_⟩
      rw [Real.dist_eq]
      dsimp [l] at ht
      rw [abs_of_nonpos (by linarith)]
      have hnear : m - t < d := by linarith [ht.1]
      nlinarith [hnear, hdδ]
    · rcases le_or_gt t M with htM | htM
      · refine ⟨t, ⟨htm, htM⟩, ?_⟩
        simpa using hδ₀
      · refine ⟨M, ⟨hmM, le_rfl⟩, ?_⟩
        rw [Real.dist_eq]
        dsimp [u] at ht
        rw [abs_of_nonneg (by linarith)]
        have hnear : t - M < d := by linarith [ht.2]
        exact (lt_trans hnear hdδ)
  have hUexpanded : ∀ t ∈ Ioo l u, t ∈ U := by
    intro t ht
    exact hthick (hinterval_thick ht)
  let O : Set Circle := InnerCone.circleArc p₀ l u
  let N : Set Plane := InnerCone.angularRegion O
  have hNo : IsOpen N := InnerCone.isOpen_angularRegion (InnerCone.isOpen_circleArc p₀ l u)
  have hNc : IsConnected (Metric.sphere (0 : Plane) 1 \ N) := by
    rw [InnerCone.sphere_diff_angularRegion]
    exact (InnerCone.isConnected_compl_circleArc p₀ hl hlu hu).image _
      InnerCone.continuous_planeOfCircle.continuousOn
  have hAN : A ⊆ N := by
    intro a ha
    have hanorm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sphere ha)
    have hdir_mem : InnerCone.directionCircle a ∈ S := ⟨a, ha, rfl⟩
    have ht := hangle_bounds (InnerCone.directionCircle a) hdir_mem
    have hq0ne : InnerCone.directionCircle a ≠ p₀ := by
      intro h
      exact hp₀not (h ▸ hdir_mem)
    have hO : InnerCone.directionCircle a ∈ O := ⟨hq0ne, by dsimp [l]; linarith [ht.1, hdpos],
      by dsimp [u]; linarith [ht.2, hdpos]⟩
    have hane : a ≠ 0 := norm_ne_zero_iff.mp (by rw [hanorm]; norm_num)
    exact ⟨hane, hO⟩
  have hnotO : qₑ ∉ closure O :=
    InnerCone.notMem_closure_circleArc p₀ qₑ hl hu hte_out
  have heN : e ∉ closure N := by
    have heq : InnerCone.planeOfCircle qₑ = e :=
      InnerCone.planeOfCircle_directionCircle (mem_sphere_zero_iff_norm.mp he_sphere)
    rw [← heq]
    exact InnerCone.notMem_closure_angularRegion hnotO
  have hNpairing : ∀ z ∈ N, ‖z‖ = 1 → c < bracketPairing ξ z := by
    intro z hzN hznorm
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hznorm]; norm_num)
    have hO : InnerCone.directionCircle z ∈ O := hzN.2
    have ht : Circle.angleDiff p₀ (InnerCone.directionCircle z) ∈ Ioo l u := ⟨hO.2.1, hO.2.2⟩
    have hUmem := hUexpanded _ ht
    have hchart : chart (Circle.angleDiff p₀ (InnerCone.directionCircle z)) = z := by
      dsimp [chart]
      rw [Circle.exp_angleDiff_mul]
      exact InnerCone.planeOfCircle_directionCircle hznorm
    rw [← hchart]
    exact hUmem
  refine ⟨N, hNo, hNc, hAN, heN, hNpairing, m, M, l, u, hmpos, hmM, hMlt, ?_, ?_, hl, hlu, hu, ?_, rfl⟩
  · dsimp [l]
    linarith [hdpos]
  · dsimp [u]
    linarith [hdpos]
  · intro a ha
    exact hangle_bounds (InnerCone.directionCircle a) ⟨a, ha, rfl⟩

/-- The separating angular neighborhood can be selected from a countable family of rational
arcs. This form is useful when the excluded direction depends on the environment. -/
theorem exists_rational_bracket_neighborhood {ξ : ℤ × ℤ} {A : Set Plane} {c : ℝ}
    {a₀ : Plane} (ha₀ : a₀ ∈ A)
    (hc : 0 < c) (hA_sphere : A ⊆ Metric.sphere (0 : Plane) 1)
    (hA_compact : IsCompact A) (hA_connected : IsConnected A)
    (hA_pairing : ∀ z ∈ A, 2 * c < bracketPairing ξ z)
    {e : Plane} (he_sphere : e ∈ Metric.sphere (0 : Plane) 1) (heA : e ∉ A) :
    ∃ q r : ℚ,
      let N : Set Plane := InnerCone.angularRegion
        (InnerCone.circleArc (InnerCone.directionCircle (-a₀)) q r)
      IsOpen N ∧ IsConnected (Metric.sphere (0 : Plane) 1 \ N) ∧
        A ⊆ N ∧ e ∉ closure N ∧
        ∀ z ∈ N, ‖z‖ = 1 → c < bracketPairing ξ z := by
  obtain ⟨N, hNo, hNc, hAN, heN, hpair, m, M, l, u, hm, hmM, hM, hlm, hMu, hl, hlu, hu,
    hangle, hN⟩ := exists_bracket_angular_neighborhood ha₀ hc hA_sphere hA_compact
      hA_connected hA_pairing he_sphere heA
  obtain ⟨q, hlq, hqm⟩ := exists_rat_btwn hlm
  obtain ⟨r, hMr, hru⟩ := exists_rat_btwn hMu
  let N' : Set Plane := InnerCone.angularRegion
    (InnerCone.circleArc (InnerCone.directionCircle (-a₀)) q r)
  have hq0 : 0 < (q : ℝ) := lt_trans hl hlq
  have hqr : (q : ℝ) < (r : ℝ) := lt_trans (lt_of_lt_of_le hqm hmM) hMr
  have hr2 : (r : ℝ) < 2 * Real.pi := lt_trans hru hu
  have hNo' : IsOpen N' :=
    InnerCone.isOpen_angularRegion (InnerCone.isOpen_circleArc _ _ _)
  have hNc' : IsConnected (Metric.sphere (0 : Plane) 1 \ N') := by
    rw [InnerCone.sphere_diff_angularRegion]
    exact (InnerCone.isConnected_compl_circleArc _ hq0 hqr hr2).image _
      InnerCone.continuous_planeOfCircle.continuousOn
  have hAN' : A ⊆ N' := by
    intro a ha
    have haN := hAN ha
    rw [hN] at haN
    change a ≠ 0 ∧ InnerCone.directionCircle a ∈
      InnerCone.circleArc (InnerCone.directionCircle (-a₀)) l u at haN
    have hdir : InnerCone.directionCircle a ∈
        InnerCone.circleArc (InnerCone.directionCircle (-a₀)) l u := by
      exact haN.2
    have ht := hangle a ha
    refine ⟨haN.1, ?_⟩
    exact ⟨hdir.1, lt_of_lt_of_le hqm ht.1, lt_of_le_of_lt ht.2 hMr⟩
  have hN'sub : N' ⊆ N := by
    intro z hz
    change z ≠ 0 ∧ InnerCone.directionCircle z ∈
      InnerCone.circleArc (InnerCone.directionCircle (-a₀)) q r at hz
    rw [hN]
    change z ≠ 0 ∧ InnerCone.directionCircle z ∈
      InnerCone.circleArc (InnerCone.directionCircle (-a₀)) l u
    refine ⟨hz.1, ?_⟩
    rcases hz.2 with ⟨hne, hlow, hhigh⟩
    exact ⟨hne, lt_trans hlq hlow, lt_trans hhigh hru⟩
  have heN' : e ∉ closure N' := by
    intro he
    exact heN (closure_mono hN'sub he)
  have hpair' : ∀ z ∈ N', ‖z‖ = 1 → c < bracketPairing ξ z := by
    intro z hz hznorm
    exact hpair z (hN'sub hz) hznorm
  exact ⟨q, r, hNo', hNc', hAN', heN', hpair'⟩

/-- Compactness upgrades strict positivity on a connected compact arc to a uniform margin. -/
theorem exists_bracket_margin {ξ : ℤ × ℤ} {A : Set Plane}
    (hA_compact : IsCompact A) (hA_connected : IsConnected A)
    (hA_pairing : ∀ z ∈ A, 0 < bracketPairing ξ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ A, 2 * c < bracketPairing ξ z := by
  have hcont : ContinuousOn (fun z => bracketPairing ξ z) A := by
    unfold bracketPairing
    fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hA_compact.exists_isMinOn hA_connected.nonempty hcont
  have hz₀pos := hA_pairing z₀ hz₀
  refine ⟨bracketPairing ξ z₀ / 3, by positivity, ?_⟩
  intro z hz
  have hle := hmin (a := z) hz
  change bracketPairing ξ z₀ ≤ bracketPairing ξ z at hle
  linarith [hA_pairing z₀ hz₀]

end AhlbergHoffman.A2.PartC
