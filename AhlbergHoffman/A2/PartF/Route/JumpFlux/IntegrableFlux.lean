/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableFluxSummand
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableFluxTele
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableBirkhoff
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Comparison of the flux average with the `g_K` average

For each
slope `ρ ∈ 𝒥'(ω)` the `ρ`-summands of `g_K(θ_{m ℓ e₁} ω)`, `m` in the window, sum to at most
`(B_{ρ+} - B_{ρ-})(0, N e₁)` (`IntegrableFluxTele`); the sum over `ρ` and the finite sum over `m`
are exchanged, each `ρ`-sum being summable by the summability of the flux and its shifts (`IntegrableBirkhoff`).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- The indicator of an intersection with a set containing the point. -/
theorem indicator_inter_of_mem {α β : Type*} [Zero β] {s t : Set α} {f : α → β} {x : α}
    (hx : x ∈ s) : (s ∩ t).indicator f x = t.indicator f x := by
  by_cases h : x ∈ t
  · have h' : x ∈ s ∩ t := ⟨hx, h⟩
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
  · have h' : x ∉ s ∩ t := fun h' => h h'.2
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

end JumpFluxAux

open JumpFluxAux in
/-- **Comparison of the flux average with the `g_K` average.** -/
theorem Route.F540 (hF219 : Stmt.F219) (hF500 : Stmt.F500) (hF502 : Stmt.F502) (hF258 : Stmt.F258)
    (hF508 : Stmt.F508) (hF535 : Stmt.F535) : Stmt.F540 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX J' hJ' gK hgK
  have h500 := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  have h535 := (hF535 P hP hμ hQ hC hJ hO hJ').1
  have hB : ∀ᵐ ω ∂P, ∀ (x : Vertex), ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ y z : Vertex,
      O.Bp ρ (latticeShift x ω) y z = O.Bp ρ ω (y + x) (z + x) ∧
        O.Bm ρ (latticeShift x ω) y z = O.Bm ρ ω (y + x) (z + x) := by
    filter_upwards [hF502 P hP hμ hQ hC hJ hO] with ω h x ρ hρ y z
    exact ⟨(h x ρ hρ y z).2.2.2.2.1, (h x ρ hρ y z).2.2.2.2.2.1⟩
  have hedge := ae_summable_edge_jumps hP hJ' hB (by filter_upwards [h535] with ω h using h.1)
  have h508 := hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX
  have h508' : ∀ᵐ ω ∂P, ∀ u : Vertex, ∀ ρ : Slope,
      (latticeShift u ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
        IsSiteEnumeration μ C J t₀ (H₀ : ℝ) (latticeShift u ω) ρ (X (latticeShift u ω) ρ) :=
    ae_all_iff.2 fun u => (hP.ergodic.1 u).quasiMeasurePreserving.ae h508
  filter_upwards [hF219 P hP hμ hQ hC hJ hO, hB, hF258 P hP hμ hQ hC hJ hO, h500.2, h508', hedge]
    with ω h219 hBω h258 h500ω h508ω hedgeω
  intro K hK H₁ hH₁ h0H M hM hNH
  have hmem : ∀ ρ ∈ J' ω, ρ ∈ slopeSet P ∩ J.int μ := fun ρ hρ =>
    mem_slopeSet_inter_int_of_mem hJ' hρ
  have hcoc : ∀ ρ ∈ J' ω, IsCocycle (O.Bp ρ ω) ∧ IsCocycle (O.Bm ρ ω) := fun ρ hρ =>
    ⟨(h219 ρ (hmem ρ hρ) (O.Gp ρ ω, O.Bp ρ ω) (by simp)).1,
      (h219 ρ (hmem ρ hρ) (O.Gm ρ ω, O.Bm ρ ω) (by simp)).1⟩
  have hNe : ((((ell (H₀ : ℝ) * M : ℕ) : ℤ), (0 : ℤ)) : Vertex) =
      (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) := by
    simp only [Nat.cast_mul]
  have hsumN := summable_horizontal_jump_sums ω hcoc hedgeω (ell (H₀ : ℝ) * M)
  rw [hNe] at hsumN
  set m₀ : ℕ := ⌈((ell (H₁ : ℝ) : ℕ) : ℝ) / ((ell (H₀ : ℝ) : ℕ) : ℝ)⌉₊ with hm₀
  set m₁ : ℕ := M - ⌈(((ell (H₁ : ℝ) : ℕ) : ℝ) + K) / ((ell (H₀ : ℝ) : ℕ) : ℝ)⌉₊ with hm₁
  set Ffun : ℕ → Slope → ℝ := fun m ρ => (J' ω ∩ heavyBigeoSlopes μ J t₀
    (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω) 0).indicator
      (gKsummand μ C J t₀ (H₀ : ℝ) O X K
        (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω)) ρ with hFfun
  have hgKm : ∀ m : ℕ, gK K (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω) =
      ∑' ρ : Slope, Ffun m ρ := by
    intro m
    rw [hgK K (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω),
      hJ'.2.1 (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω]
    exact tsum_subtype _ (gKsummand μ C J t₀ (H₀ : ℝ) O X K
      (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω))
  have hpoint : ∀ ρ : Slope, (∀ m ∈ Finset.Icc m₀ m₁, 0 ≤ Ffun m ρ) ∧
      ∑ m ∈ Finset.Icc m₀ m₁, Ffun m ρ ≤ (J' ω).indicator (fun ρ =>
        O.Bp ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) -
          O.Bm ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex)) ρ := by
    intro ρ
    by_cases hρJ : ρ ∈ J' ω
    · have hρ := hmem ρ hρJ
      rw [Set.indicator_of_mem hρJ]
      have hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
          coneHeight C J ω x ≤ (H : EReal) → coneHeight C J ω y ≤ (H : EReal) →
            0 ≤ O.Bp ρ ω x y - O.Bm ρ ω x y := by
        intro H hH x y h2 h3 h4 h5
        obtain ⟨z₁, z₂, -, -, hle, hnn⟩ := h258 H hH x y h2 h3 h4 h5 ρ hρ
        exact hnn.trans hle
      have hH₀' : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀
      have hHH : (H₀ : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hH₁
      have hcoc' : ∀ x y z : Vertex, (O.Bp ρ ω x z - O.Bm ρ ω x z) =
          (O.Bp ρ ω x y - O.Bm ρ ω x y) + (O.Bp ρ ω y z - O.Bm ρ ω y z) := fun x y z => by
        rw [(hcoc ρ hρJ).1 x y z, (hcoc ρ hρJ).2 x y z]
        ring
      have hprops : ∀ m : ℕ, 0 ≤ Ffun m ρ ∧ (Ffun m ρ ≠ 0 →
          (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), (0 : ℤ)) ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω ∧
            ∃ a' ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω, (ell (H₀ : ℝ) : ℤ) * (m : ℤ) < a'.1 ∧
              a'.2 = 0 ∧ a'.1 - (ell (H₀ : ℝ) : ℤ) * (m : ℤ) ≤ K ∧
              (∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω,
                (ell (H₀ : ℝ) : ℤ) * (m : ℤ) < y.1 → a'.1 ≤ y.1) ∧
              Ffun m ρ ≤ O.Bp ρ ω (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), (0 : ℤ))) a' -
                O.Bm ρ ω (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), (0 : ℤ))) a')) := by
        intro m
        have hlat : (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ∈ horizLattice (H₀ : ℝ) :=
          ⟨m, rfl⟩
        have hFρ : Ffun m ρ = (heavyBigeoSlopes μ J t₀
            (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω) 0).indicator
            (gKsummand μ C J t₀ (H₀ : ℝ) O X K
              (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω)) ρ :=
          indicator_inter_of_mem hρJ
        obtain ⟨h1, h2⟩ := gKsummand_props hH₀' K hK hlat hρ (h500.1 ω _)
          (h500ω (H₀ : ℝ) _).1.symm ((h500ω (H₀ : ℝ) _).2 ρ) (h508ω _ ρ) (hBω _ ρ hρ) hnn
        rw [hFρ]
        refine ⟨h1, fun hne => ?_⟩
        obtain ⟨hmS, a', ha'S, hlt, h2', h3, h5, h6⟩ := h2 hne
        exact ⟨hmS, a', ha'S, hlt, h2', h3, h5, h6⟩
      exact ⟨fun m _ => (hprops m).1, sum_summands_le (ch := coneHeight C J ω)
        (Δ := fun x y => O.Bp ρ ω x y - O.Bm ρ ω x y) hcoc' hnn hH₀' hHH
        (horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω)
        (fun y hy => mem_horizLattice_of_mem_horizontalSet hy)
        (fun y hy => coneHeight_le_of_mem_horizontalSet hy) K M hM h0H hNH (fun m => Ffun m ρ)
        (fun m _ _ => hprops m)⟩
    · rw [Set.indicator_of_notMem hρJ]
      have h0 : ∀ m, Ffun m ρ = 0 := fun m => Set.indicator_of_notMem (fun h => hρJ h.1) _
      simp [h0]
  have hGsum : Summable ((J' ω).indicator (fun ρ =>
      O.Bp ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) -
        O.Bm ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex))) :=
    (summable_subtype_iff_indicator (s := J' ω) (f := fun ρ =>
      O.Bp ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) -
        O.Bm ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex))).1 hsumN
  have hFsum : ∀ m ∈ Finset.Icc m₀ m₁, Summable (Ffun m) := fun m hm =>
    Summable.of_nonneg_of_le (fun ρ => (hpoint ρ).1 m hm)
      (fun ρ => (Finset.single_le_sum (fun m' hm' => (hpoint ρ).1 m' hm') hm).trans (hpoint ρ).2)
      hGsum
  calc ∑ m ∈ Finset.Icc m₀ m₁, gK K (latticeShift (((ell (H₀ : ℝ) : ℤ) * (m : ℤ), 0) : Vertex) ω)
      = ∑ m ∈ Finset.Icc m₀ m₁, ∑' ρ, Ffun m ρ := Finset.sum_congr rfl fun m _ => hgKm m
    _ = ∑' ρ, ∑ m ∈ Finset.Icc m₀ m₁, Ffun m ρ := (Summable.tsum_finsetSum hFsum).symm
    _ ≤ ∑' ρ, (J' ω).indicator (fun ρ =>
        O.Bp ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) -
          O.Bm ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex)) ρ :=
      Summable.tsum_le_tsum (fun ρ => (hpoint ρ).2) (summable_sum hFsum) hGsum
    _ = ∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) -
          O.Bm ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex)) :=
      (tsum_subtype (J' ω) (fun ρ => O.Bp ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex) -
          O.Bm ρ ω 0 (((ell (H₀ : ℝ) : ℤ) * (M : ℤ), 0) : Vertex))).symm

end AhlbergHoffman.A2.PartF
