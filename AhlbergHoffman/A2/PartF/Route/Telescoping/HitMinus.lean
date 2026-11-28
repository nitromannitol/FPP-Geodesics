/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainHit

/-!
# The ray `G_{-β}(y)` meets the backward half of the bigeodesic outside `K₁(x)`

The argument for `G_α(y)` with the roles of the two cones exchanged. By the statement on the side of the first return the first return `y` lies to the right of
`q` and the remote tail of `G_{-β}(y)` to its left, so the ray meets the line `q`. The meeting vertex lies in
`Q⁻(y, H₀)` (cone confinement of `G_{-β}(y)`), which misses `Q⁺(x, H₀) ⊇ q⁺` (the cone separation applied to the
vertices reflected in the horizontal axis) and `K₁(x)`; hence it is a vertex of `q⁻` outside `K₁(x)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- The downward cone of `y` misses the upward cone of `x` for `y₂ = x₂`, `y₁ - x₁ ≥ ℓ` (the cone separation,
applied to the vertices reflected in the horizontal axis). -/
theorem Qminus_inter_Qplus_eq_empty (hF250 : Stmt.F250) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {x y : Vertex}
    (hy : y.2 = x.2) (hℓ : (ell H₀ : ℤ) ≤ y.1 - x.1) : Qminus y H₀ ∩ Qplus x H₀ = ∅ := by
  have h := (@hF250 H₀ hH₀ (x.1, -x.2) (y.1, -y.2) (by simp [hy]) hℓ).1
  refine Set.eq_empty_of_forall_notMem ?_
  rintro w ⟨h1, h2⟩
  have hw : ((w.1, -w.2) : Vertex) ∈ Qplus (y.1, -y.2) H₀ ∩ Qminus (x.1, -x.2) H₀ := by
    refine ⟨?_, ?_⟩
    · rw [mem_Qminus] at h1
      rw [mem_Qplus]
      push_cast
      linarith
    · rw [mem_Qplus] at h2
      rw [mem_Qminus]
      push_cast
      linarith
  rw [h] at hw
  exact hw

end TelescopingAux

open TelescopingAux

/-- **`G_{-β}(y_I(x))` meets `q⁻` outside `K₁(x)`.** -/
theorem Route.F312 (hF309 : Stmt.F309) (hF238 : Stmt.F238) (hF239 : Stmt.F239) (hF250 : Stmt.F250)
    (hF138 : Stmt.F138) : Stmt.F312 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  have hβD : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  have hCβ := hC (-β) hβD
  have hβarc : β ∈ J.arc μ := hαβ.2.2.2.1
  filter_upwards [ae_isMetricConfig P hP, hF309 P hP hμ hQ hC hJ hαβ hH₀ hB,
    hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ, hF138 P hP hμ hQ, hCβ.1.1.2.1, hCβ.1.2,
    hCβ.2] with ω hω h309 h238 h239 h138 hGβ hlin0 hbus
  intro x hx hωB y hy q hq
  obtain ⟨hR, -, hLβ⟩ := h309 x hx hωB y hy q hq
  obtain ⟨hq0, hqi, hqb, ⟨ρ, hρI, hρlin⟩, -⟩ := hq
  obtain ⟨hρarc, -, -⟩ := hρI
  obtain ⟨hρsm, -, -, -⟩ := h138 q hqi hqb ρ hρlin
  have hqp : (fun n : ℕ => q n) ∈ rays ω x := ⟨by simpa using hq0, by simpa using hqb 0⟩
  have hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x :=
    ⟨by simpa using hq0, by simpa using R418.Sector.isBigeodesic_neg hqb 0⟩
  have hconex : coneHeight C J ω x ≤ (H₀ : EReal) := ((hB x hx).2.1 hωB).1
  have hconey : coneHeight C J ω y ≤ (H₀ : EReal) := ((hB y hy.1).2.1 hy.2.2.1).1
  have hqpQ := h238 x H₀ hconex _ hqp ρ ⟨hρsm.1, hρarc⟩ hρlin
  have hlinG : BusemannLinearTo ω (C.G (-β) ω y) (-β) := by
    obtain ⟨b', hb', ht⟩ := hlin0
    exact ⟨C.B (-β) ω, hbus y, by rw [R418.isBusemann_unique (hbus 0) hb']; exact ht⟩
  have hgQ := h239 y H₀ hconey _ (hGβ y) (-β) hβD (by rwa [neg_neg]) hlinG
  have hy2 : y.2 = x.2 := by
    rw [snd_eq_zero_of_mem_horizLattice hy.1, snd_eq_zero_of_mem_horizLattice hx]
  have hℓ := ell_le_sub_of_lt hx hy.1 hy.2.1
  have hsep := hF250 hH₀ hy2 hℓ
  have hsep' := Qminus_inter_Qplus_eq_empty hF250 hH₀ hy2 hℓ
  obtain ⟨n, m, hm⟩ := exists_mem_range_of_right_of_eventually_left hω hqi hqp hqm (hGβ y) hR hLβ
  rcases le_or_gt 0 m with hm0 | hm0
  · exfalso
    have hmQ : q m ∈ Qplus x H₀ := by
      have h := hqpQ m.toNat
      rwa [show ((m.toNat : ℕ) : ℤ) = m by omega] at h
    have hgm : C.G (-β) ω y n ∈ Qminus y H₀ ∩ Qplus x H₀ := ⟨hgQ n, hm ▸ hmQ⟩
    rw [hsep'] at hgm
    exact hgm
  · refine ⟨q m, ⟨n, hm.symm⟩, ⟨(-m).toNat, by simp [Int.toNat_of_nonneg (by omega : 0 ≤ -m)]⟩, ?_⟩
    intro hbox
    have hmem : q m ∈ Qminus y H₀ := hm ▸ hgQ n
    have hinter : q m ∈ (Qplus y H₀ ∪ Qminus y H₀) ∩ boxK 1 x := ⟨Or.inr hmem, hbox⟩
    rw [hsep.2] at hinter
    exact hinter

end AhlbergHoffman.A2.PartF
