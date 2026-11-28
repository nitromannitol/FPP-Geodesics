/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.GapCountAux
public import AhlbergHoffman.A2.PartA.SlopeCompactAux
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Order facts for the realized slope set

Two components of `𝒮 \ D` that both contain a functional `q` coincide, and a supporting functional
outside a compact `D` with two points lies in some component.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- Two components of `𝒮 \ D` containing a common functional are equal. -/
theorem gap_eq_of_common {μ : PlaneNorm} {D : Set (Plane →L[ℝ] ℝ)}
    (hD : ∀ r ∈ D, IsSupporting μ r) {a b c d q : Plane →L[ℝ] ℝ}
    (hab : IsGap D a b) (hcd : IsGap D c d) (h1 : SlopeCCW a q b) (h2 : SlopeCCW c q d) :
    a = c ∧ b = d := by
  have hA : IsSupporting μ a := hD a hab.1
  have hB : IsSupporting μ b := hD b hab.2.1
  have hC : IsSupporting μ c := hD c hcd.1
  have hD' : IsSupporting μ d := hD d hcd.2.1
  have hq : slopeComplex q ≠ 0 := h1.2.1
  have hs := fun x y => isSupporting_ne_zero_slopeComplex (μ := μ) (r := x) y
  have hc1 := (slopeCCW_iff_cyclicAngle (hs a hA) hq (hs b hB)).1 h1
  have hc2 := (slopeCCW_iff_cyclicAngle (hs c hC) hq (hs d hD')).1 h2
  have hmem : ∀ x : Plane →L[ℝ] ℝ, (slopeComplex x).arg ∈ Ioc (-Real.pi) Real.pi :=
    fun x => Complex.arg_mem_Ioc _
  have hn : ∀ x y z : Plane →L[ℝ] ℝ, IsSupporting μ x → IsSupporting μ y → IsSupporting μ z →
      IsGap D x z → y ∈ D → ¬ cyclicAngle (slopeComplex x).arg (slopeComplex y).arg
        (slopeComplex z).arg := by
    intro x y z hx hy hz hg hyD hcyc
    exact hg.2.2.2 y hyD ((slopeCCW_iff_cyclicAngle (hs x hx) (hs y hy) (hs z hz)).2 hcyc)
  obtain ⟨e1, e2⟩ := cyclic_gap_endpoints_eq (q := (slopeComplex q).arg) (hmem a)
    (hmem b) (hmem c) (hmem d) hc1 hc2 (hn a c b hA hC hB hab hcd.1)
    (hn a d b hA hD' hB hab hcd.2.1) (hn c a d hC hA hD' hcd hab.1)
    (hn c b d hC hB hD' hcd hab.2.1)
  exact ⟨eq_of_slopeComplex_arg_eq hA hC e1, eq_of_slopeComplex_arg_eq hB hD' e2⟩

theorem slopeNormal_neg' (s : Plane →L[ℝ] ℝ) : slopeNormal (-s) = -slopeNormal s := by
  apply Complex.ext <;> simp [slopeNormal]

/-- A supporting functional outside a compact set `D` of supporting functionals with two points lies
in a component of `𝒮 \ D`. -/
theorem exists_isGap_around {μ : PlaneNorm} {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsCompact D)
    (hD : ∀ r ∈ D, IsSupporting μ r) {d₁ d₂ : Plane →L[ℝ] ℝ} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D)
    (hd : d₁ ≠ d₂) {s : Plane →L[ℝ] ℝ} (hs : IsSupporting μ s) (hsD : s ∉ D) :
    ∃ a b, IsGap D a b ∧ SlopeCCW a s b := by
  have hs0 := slopeNormal_ne_zero_of_supporting hs
  have hr0 : slopeNormal (-s) ≠ 0 := by rw [slopeNormal_neg']; exact neg_ne_zero.2 hs0
  have hslit : ∀ x ∈ D, slopeNormal x * star (slopeNormal (-s)) ∈ Complex.slitPlane := by
    intro x hx
    have hx0 := slopeNormal_ne_zero_of_supporting (hD x hx)
    have hne : slopeNormal x * star (slopeNormal (-s)) ≠ 0 :=
      mul_ne_zero hx0 (by simpa using hr0)
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => ?_, hne⟩
    rw [Complex.arg_eq_pi_iff] at harg
    obtain ⟨hre, him⟩ := harg
    -- `n_x * conj(-n_s)` is a negative real number
    set t : ℝ := -(slopeNormal x * star (slopeNormal (-s))).re with ht
    have htpos : 0 < t := by rw [ht]; linarith
    have hz : slopeNormal x * star (slopeNormal (-s)) = ((-t : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, ht]; ring
      · rw [Complex.ofReal_im]; exact him
    have hns : (Complex.normSq (slopeNormal s) : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.2 hs0).ne'
    have hc : slopeNormal x = ((t / Complex.normSq (slopeNormal s) : ℝ) : ℂ) * slopeNormal s := by
      have h1 : slopeNormal x * (Complex.normSq (slopeNormal s) : ℂ) = (t : ℂ) * slopeNormal s := by
        have := hz
        rw [slopeNormal_neg'] at this
        simp only [star_neg, mul_neg] at this
        have h3 : slopeNormal x * star (slopeNormal s) = (t : ℂ) := by
          have := congrArg (fun w => -w) this
          simpa using this
        calc slopeNormal x * (Complex.normSq (slopeNormal s) : ℂ)
            = slopeNormal x * (slopeNormal s * star (slopeNormal s)) := by
              have : slopeNormal s * star (slopeNormal s) = (Complex.normSq (slopeNormal s) : ℂ) := by
                simp [Complex.mul_conj]
              rw [this]
          _ = (slopeNormal x * star (slopeNormal s)) * slopeNormal s := by ring
          _ = (t : ℂ) * slopeNormal s := by rw [h3]
      push_cast
      field_simp
      linear_combination h1
    have hxc : x = (t / Complex.normSq (slopeNormal s)) • s := by
      apply slopeNormal_injective
      rw [slopeNormal_smul, hc]
    exact hsD ((supporting_eq_of_pos_smul hs (hD x hx)
        (div_pos htpos (Complex.normSq_pos.2 hs0)) hxc) ▸ hx)
  have hcont : ContinuousOn (slopeTheta (-s)) D := by
    intro x hx
    unfold slopeTheta
    have hc : Continuous fun y : Plane →L[ℝ] ℝ => slopeNormal y * star (slopeNormal (-s)) :=
      continuous_slopeNormal.mul continuous_const
    exact (ContinuousAt.comp (f := fun y : Plane →L[ℝ] ℝ => slopeNormal y * star (slopeNormal (-s)))
      (Complex.continuousAt_arg (hslit x hx)) hc.continuousAt).continuousWithinAt
  have hne : D.Nonempty := ⟨d₁, hd₁⟩
  obtain ⟨amax, hamax, hmax⟩ := hDc.exists_isMaxOn hne hcont
  obtain ⟨bmin, hbmin, hmin⟩ := hDc.exists_isMinOn hne hcont
  have hinj : ∀ x ∈ D, ∀ y ∈ D, slopeTheta (-s) x = slopeTheta (-s) y → x = y :=
    fun x hx y hy h => eq_of_slopeTheta_eq hr0 (hD x hx) (hD y hy) h
  have hab : amax ≠ bmin := by
    intro h
    subst h
    apply hd
    apply hinj d₁ hd₁ d₂ hd₂
    have h1 : slopeTheta (-s) d₁ ≤ slopeTheta (-s) amax := hmax hd₁
    have h2 : slopeTheta (-s) amax ≤ slopeTheta (-s) d₁ := hmin hd₁
    have h3 : slopeTheta (-s) d₂ ≤ slopeTheta (-s) amax := hmax hd₂
    have h4 : slopeTheta (-s) amax ≤ slopeTheta (-s) d₂ := hmin hd₂
    linarith
  have hθs : slopeTheta (-s) s = Real.pi := by
    unfold slopeTheta
    rw [slopeNormal_neg']
    have : slopeNormal s * star (-slopeNormal s) = ((-(Complex.normSq (slopeNormal s)) : ℝ) : ℂ) := by
      simp [Complex.mul_conj]
    rw [this]
    exact Complex.arg_ofReal_of_neg (neg_neg_iff_pos.2 (Complex.normSq_pos.2 hs0))
  have hθlt : ∀ x ∈ D, slopeTheta (-s) x < Real.pi := by
    intro x hx
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_
    have := hslit x hx
    rw [Complex.mem_slitPlane_iff_arg] at this
    exact this.1 h
  have hbl : slopeTheta (-s) bmin < slopeTheta (-s) amax :=
    lt_of_le_of_ne (hmin hamax) fun h => hab (hinj _ hamax _ hbmin h.symm)
  have hn0 : ∀ x ∈ D, slopeNormal x ≠ 0 := fun x hx => slopeNormal_ne_zero_of_supporting (hD x hx)
  refine ⟨amax, bmin, ⟨hamax, hbmin, hab, ?_⟩, ?_⟩
  · intro r hr hccw
    have h1 : slopeTheta (-s) bmin ≤ slopeTheta (-s) r := hmin hr
    have h2 : slopeTheta (-s) r ≤ slopeTheta (-s) amax := hmax hr
    rcases h1.eq_or_lt with h1 | h1
    · have := hinj _ hbmin _ hr h1
      subst this
      exact (slopeCCW_pairwise_ne hccw).2.1 rfl
    rcases h2.eq_or_lt with h2 | h2
    · have := hinj _ hr _ hamax h2
      subst this
      exact (slopeCCW_pairwise_ne hccw).1 rfl
    have := slopeCCW_of_slopeTheta_lt hr0 (hn0 _ hbmin) (hn0 _ hr) (hn0 _ hamax) h1 h2
    exact slopeCCW_not_swap hccw this.rotate.rotate
  · exact (slopeCCW_of_slopeTheta_lt hr0 (hn0 _ hbmin) (hn0 _ hamax) hs0 hbl
      (hθs ▸ hθlt _ hamax)).rotate

end AhlbergHoffman.A2.PartA
