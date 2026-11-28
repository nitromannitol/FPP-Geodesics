/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainSide
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides
public import AhlbergHoffman.Infra.Planar.TreeSides

/-!
# The ray `G_α(y)` meets the forward half of the bigeodesic outside `K₁(x)`

By the statement on the side of the first return, the first return `y` lies to the right of `q` and the remote tail of `G_α(y)` to its left, so the ray cannot
avoid the line `q` (a ray avoiding a line keeps its side, and no vertex lies on both sides). The meeting vertex lies in
`Q⁺(y, H₀)` (cone confinement of `G_α(y)`), which misses `Q⁻(x, H₀) ⊇ q⁻` and `K₁(x)` (cone separation); hence it
is a vertex of `q⁺` outside `K₁(x)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open PartA

namespace TelescopingAux

theorem snd_eq_zero_of_mem_horizLattice {H₀ : ℝ} {x : Vertex} (hx : x ∈ horizLattice H₀) : x.2 = 0 := by
  obtain ⟨k, rfl⟩ := hx
  rfl

/-- Distinct points of the horizontal lattice are at least `ℓ` apart (in the first coordinate). -/
theorem ell_le_sub_of_lt {H₀ : ℝ} {x y : Vertex} (hx : x ∈ horizLattice H₀) (hy : y ∈ horizLattice H₀)
    (hxy : x.1 < y.1) : (ell H₀ : ℤ) ≤ y.1 - x.1 := by
  obtain ⟨k', rfl⟩ := hx
  obtain ⟨k₀, rfl⟩ := hy
  have hℓ : (0 : ℤ) < (ell H₀ : ℤ) := by
    have := two_le_ell H₀
    omega
  have hkk : k' < k₀ := by
    by_contra hcon
    push Not at hcon
    have : (ell H₀ : ℤ) * k₀ ≤ (ell H₀ : ℤ) * k' := mul_le_mul_of_nonneg_left hcon hℓ.le
    simp only at hxy
    omega
  have : (ell H₀ : ℤ) * (k₀ - k') ≥ (ell H₀ : ℤ) * 1 := mul_le_mul_of_nonneg_left (by omega) hℓ.le
  simp only
  linarith

/-- A ray that stays right of a line on a tail it started on the right of cannot be left of the line at a remote
index unless it meets the line. -/
theorem exists_mem_range_of_right_of_eventually_left {ω : Config} (hω : IsMetricConfig ω) {x y : Vertex}
    {q : ℤ → Vertex} (hqi : Function.Injective q) (hqp : (fun n : ℕ => q n) ∈ rays ω x)
    (hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x) {g : ℕ → Vertex} (hg : g ∈ rays ω y)
    (hR : Planar.IsRightOf q y) (hL : ∀ᶠ n in atTop, Planar.IsLeftOf q (g n)) :
    ∃ n, g n ∈ range q := by
  by_contra hcon
  push Not at hcon
  have hrays := Glue.isRay_planar hω.1 hg.2
  have hRn : ∀ n, Planar.IsRightOf q (g n) := fun n =>
    (Planar.isRightOf_iff_of_seq hrays.adj (Nat.zero_le n) (fun k _ _ => hcon k)).1
      (by rwa [hg.1])
  obtain ⟨n, hn⟩ := hL.exists
  have hq' := lineOfRays_neg_pos_eq hqi
  exact PartC.not_isLeftOf_and_isRightOf_lineOfRays hω hqm hqp (posHalf_ne_negHalf hqi).symm (g n)
    ⟨by rw [hq']; exact hn, by rw [hq']; exact hRn n⟩

end TelescopingAux

open TelescopingAux

/-- **`G_α(y_I(x))` meets `q⁺` outside `K₁(x)`.** -/
theorem Route.F311 (hF309 : Stmt.F309) (hF238 : Stmt.F238) (hF239 : Stmt.F239) (hF250 : Stmt.F250)
    (hF138 : Stmt.F138) : Stmt.F311 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  have hαD : α ∈ slopeSet P := hQ.1 hαβ.1
  have hCα := hC α hαD
  have hαarc : α ∈ J.arc μ := hαβ.2.1
  filter_upwards [ae_isMetricConfig P hP, hF309 P hP hμ hQ hC hJ hαβ hH₀ hB,
    hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ, hF138 P hP hμ hQ, hCα.1.1.2.1, hCα.1.2,
    hCα.2] with ω hω h309 h238 h239 h138 hGα hlin0 hbus
  intro x hx hωB y hy q hq
  obtain ⟨hR, hLα, -⟩ := h309 x hx hωB y hy q hq
  obtain ⟨hq0, hqi, hqb, ⟨ρ, hρI, hρlin⟩, -⟩ := hq
  obtain ⟨hρarc, -, -⟩ := hρI
  obtain ⟨hρsm, ⟨hlinm, -⟩, hρsm', -⟩ := h138 q hqi hqb ρ hρlin
  have hqp : (fun n : ℕ => q n) ∈ rays ω x := ⟨by simpa using hq0, by simpa using hqb 0⟩
  have hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x :=
    ⟨by simpa using hq0, by simpa using R418.Sector.isBigeodesic_neg hqb 0⟩
  have hconex : coneHeight C J ω x ≤ (H₀ : EReal) := ((hB x hx).2.1 hωB).1
  have hconey : coneHeight C J ω y ≤ (H₀ : EReal) := ((hB y hy.1).2.1 hy.2.2.1).1
  have hqmQ := h239 x H₀ hconex _ hqm (-ρ) hρsm'.1 (by rwa [neg_neg]) hlinm
  have hlinG : BusemannLinearTo ω (C.G α ω y) α := by
    obtain ⟨b', hb', ht⟩ := hlin0
    exact ⟨C.B α ω, hbus y, by rw [R418.isBusemann_unique (hbus 0) hb']; exact ht⟩
  have hgQ := h238 y H₀ hconey _ (hGα y) α ⟨hαD, hαarc⟩ hlinG
  have hy2 : y.2 = x.2 := by
    rw [snd_eq_zero_of_mem_horizLattice hy.1, snd_eq_zero_of_mem_horizLattice hx]
  have hsep := hF250 hH₀ hy2 (ell_le_sub_of_lt hx hy.1 hy.2.1)
  obtain ⟨n, m, hm⟩ := exists_mem_range_of_right_of_eventually_left hω hqi hqp hqm (hGα y) hR hLα
  rcases le_or_gt m 0 with hm0 | hm0
  · exfalso
    have hmQ : q m ∈ Qminus x H₀ := by
      have h := hqmQ (-m).toNat
      rwa [show (-((-m).toNat : ℤ)) = m by omega] at h
    have hgm : C.G α ω y n ∈ Qplus y H₀ ∩ Qminus x H₀ := ⟨hgQ n, hm ▸ hmQ⟩
    rw [hsep.1] at hgm
    exact hgm
  · refine ⟨q m, ⟨n, hm.symm⟩, ⟨m.toNat, by simp [Int.toNat_of_nonneg hm0.le]⟩, ?_⟩
    intro hbox
    have hmem : q m ∈ Qplus y H₀ := hm ▸ hgQ n
    have hinter : q m ∈ (Qplus y H₀ ∪ Qminus y H₀) ∩ boxK 1 x := ⟨Or.inl hmem, hbox⟩
    rw [hsep.2] at hinter
    exact hinter

end AhlbergHoffman.A2.PartF
