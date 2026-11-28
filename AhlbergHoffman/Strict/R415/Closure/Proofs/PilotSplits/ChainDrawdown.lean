/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.DrawdownRoutes
import Mathlib.Tactic

/-! # Drawdown of the aligned chain (helper for U9d)

With `r = s/1000`, the drawdown of each piece of a block, in the horizontal position, is:
* `2r` for road and wall portions;
* `s/20 + s²/25` for selected links;
* `s/10` for the chain of 62 transition links (`tChain_drawdown_world`).

So it is `s/10 + 6r` for incoming and outgoing routes. It is `s/20 + s²/25 + 4r` for the selected
primary walk, which is the primary walk on the cut event. It is `2(s/10 + 6r) + 2r` for a
replacement (arrival, spare portion, departure).

All of these are at most `s/4` (`blockPath_drawdown`). Inside a block, the vertex positions follow
the block path (`chain_vertex_drawdown`). The interpolated horizontal coordinate then has
`pieceMaximum − value ≤ s/4` (`pieceMaximum_sub_le`). `ae_chain_drawdown_of` is U9d's bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Concatenations and blocks -/

theorem WalkDrawdown.append_le {f : ℤ × ℤ → ℝ} {d₁ d₂ d : ℝ} {x y z : ℤ × ℤ}
    {p : grid.Walk x y} {q : grid.Walk y z} (hp : WalkDrawdown f d₁ p) (hq : WalkDrawdown f d₂ q)
    (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d) (h₁₂ : d₁ + d₂ ≤ d) : WalkDrawdown f d (p.append q) :=
  WalkDrawdown.append (hp.mono h₁) (hq.mono h₂) (fun u hu v hv => by
    have := hp.le_finish u hu
    have := hq.start_le v hv
    linarith)

theorem replacementForward_drawdown (f : ℤ × ℤ → ℝ) (d : ℝ) (R : ParametrizedWalk) (i j : ℤ)
    (hij : i ≤ j) (hR : ∀ m m' : ℤ, m ≤ m' → f (R.1.1 m) - f (R.1.1 m') ≤ d) :
    WalkDrawdown f d (Deterministic.Replacement.forwardPortion R i j hij) := by
  intro a b hab hb
  rw [Deterministic.Replacement.forwardPortion_length] at hb
  rw [Deterministic.Replacement.forwardPortion_getVert R i j hij a (hab.trans hb),
    Deterministic.Replacement.forwardPortion_getVert R i j hij b hb]
  exact hR _ _ (by omega)

/-- **Drawdown of a block path** from the drawdowns of its pieces. -/
theorem blockPath_drawdown {Um Up F : ℤ → Prop} {G L B T : ℤ}
    (Q : Deterministic.Replacement.ReplacementPieces Um Up T) (hG : 2 * B ≤ G) (hT : 1 ≤ T)
    (hBT : T < B) (f : ℤ × ℤ → ℝ) (dP dR dS d : ℝ)
    (hprim : ∀ i, WalkDrawdown f dP (Q.primary i))
    (hin : ∀ i (hi : Um i), WalkDrawdown f dR (Q.incoming i hi).path)
    (hspare : ∀ m m' : ℤ, m ≤ m' → f (Q.spare.1.1 m) - f (Q.spare.1.1 m') ≤ dS)
    (hout : ∀ i (hi : Up i), WalkDrawdown f dR (Q.outgoing i hi).suffix)
    (hdP : dP ≤ d) (hd : dR + dS + dR ≤ d) (hdR : 0 ≤ dR) (hdS : 0 ≤ dS) (i : ℤ) :
    WalkDrawdown f d (Q.blockPath (F := F) (L := L) hG hT hBT i) := by
  unfold Deterministic.Replacement.ReplacementPieces.blockPath
  split_ifs with hc
  · refine (WalkDrawdown.copy_iff _ _ _).mpr ?_
    unfold Deterministic.Replacement.ReplacementPieces.replacement
    refine (WalkDrawdown.copy_iff _ _ _).mpr ?_
    unfold Deterministic.Replacement.replacementWalk
    refine WalkDrawdown.append_le (d₁ := dR + dS) (d₂ := dR)
      (WalkDrawdown.append_le (hin _ _) (replacementForward_drawdown f dS _ _ _ _ hspare)
        (by linarith) (by linarith) le_rfl) (hout _ _) (by linarith) (by linarith) hd
  · exact (WalkDrawdown.copy_iff _ _ _).mpr ((hprim i).mono hdP)

/-- Inside block `k`, the vertex positions follow the block path. -/
theorem chain_vertex_drawdown (A : Deterministic.Replacement.WalkChain) (f : ℤ × ℤ → ℝ) (d : ℝ)
    (k : ℤ) (hk : WalkDrawdown f d (A.path k)) {q q' : ℤ}
    (hq : Roads.blockStart A.lengths k ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ Roads.blockStart A.lengths (k + 1)) :
    f (A.vertex q) - f (A.vertex q') ≤ d := by
  rw [A.vertex_on_interval k q ⟨hq, hqq.trans hq'⟩, A.vertex_on_interval k q' ⟨hq.trans hqq, hq'⟩]
  have h1 := Roads.blockStart_add_one A.lengths k
  have h2 : (((A.lengths k : ℕ+) : ℕ) : ℤ) = ((A.path k).length : ℤ) := rfl
  exact hk _ _ (by omega) (by omega)

/-- **The interpolated chain has drawdown at most `d` in block `k`.** -/
theorem pieceMaximum_sub_le (A : Deterministic.Replacement.WalkChain) (f : ℤ × ℤ → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (k : ℤ) (hk : WalkDrawdown f d (A.path k)) (x : C(ℝ, ℝ))
    (hx : ∀ v, x v = Roads.interpolateSequence (fun i => f (A.vertex i)) v) {v : ℝ}
    (hv : v ∈ Icc (A.starts k) (A.starts (k + 1))) :
    Deterministic.Replacement.pieceMaximum x (A.starts k) v - x v ≤ d := by
  have ha : ((Roads.blockStart A.lengths k : ℤ) : ℝ) ≤ v := hv.1
  have hb : v ≤ ((Roads.blockStart A.lengths (k + 1) : ℤ) : ℝ) := hv.2
  rw [show A.starts k = ((Roads.blockStart A.lengths k : ℤ) : ℝ) from rfl,
    Recipes.Output.pieceMaximum_interpolate _ x hx ha, sub_le_iff_le_add]
  refine max_le (by linarith) (Finset.sup'_le _ _ (fun q hq => ?_))
  obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
  have hfl : ⌊v⌋ ≤ Roads.blockStart A.lengths (k + 1) := by
    have := Int.floor_mono hb
    rwa [Int.floor_intCast] at this
  have e1 := chain_vertex_drawdown A f d k hk hq1 hq2 hfl
  rw [hx]
  unfold Roads.interpolateSequence
  have hθ0 : 0 ≤ v - ⌊v⌋ := sub_nonneg.mpr (Int.floor_le v)
  have hθ1 : v - ⌊v⌋ < 1 := by linarith [Int.lt_floor_add_one v]
  rcases eq_or_lt_of_le hθ0 with h0 | h0
  · rw [← h0]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith
  · have hfl1 : ⌊v⌋ + 1 ≤ Roads.blockStart A.lengths (k + 1) := by
      by_contra hcon
      have heq : ⌊v⌋ = Roads.blockStart A.lengths (k + 1) := by omega
      have hv' : v = ((Roads.blockStart A.lengths (k + 1) : ℤ) : ℝ) := by
        have := Int.floor_le v
        rw [heq] at this
        linarith
      rw [hv', Int.floor_intCast] at h0
      simp at h0
    have e2 := chain_vertex_drawdown A f d k hk hq1 (hq2.trans (by omega)) hfl1
    have m1 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 - (v - ⌊v⌋))
    have m2 := mul_le_mul_of_nonneg_left e2 h0.le
    nlinarith

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Routes -/

theorem forwardSI_drawdown {f : ℤ × ℤ → ℝ} {d : ℝ} {R : ParametrizedWalk} {a b : ℤ} {r : SIPath}
    (h : Recipes.Output.forwardSI R a b = some r)
    (hR : ∀ hab : a ≤ b, WalkDrawdown f d (forwardPortion R a b hab)) :
    WalkDrawdown f d r.walk := by
  unfold Recipes.Output.forwardSI at h
  split_ifs at h with hab
  obtain rfl := Option.some.inj h
  exact hR hab

theorem chainSI_three_some {p₀ p₁ p₂ p₃ r : SIPath}
    (h : Recipes.Output.chainSI p₀ [p₁, p₂, p₃] = some r) :
    ∃ r₁ r₂, Recipes.Output.appendSI p₀ p₁ = some r₁ ∧ Recipes.Output.appendSI r₁ p₂ = some r₂ ∧
      Recipes.Output.appendSI r₂ p₃ = some r := by
  simp only [Recipes.Output.chainSI] at h
  obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  exact ⟨r₁, r₂, h₁, h₂, h₃⟩

/-- **Incoming routes have drawdown at most `s/10 + 6r`.** -/
theorem incomingRoute_drawdown (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hph : Recipes.Primary.PhaseExact I o)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hTW : ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    {m : ℤ} {r : SIPath}
    (h : Closure.Output.incomingRoute hPF hp hMoment hμ I o i ω = some (m, r)) :
    WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 10 + 6 * ((I.plan.g.s : ℝ) / 1000)) r.walk := by
  have hs := PilotPrimary.slope_pos I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  unfold Closure.Output.incomingRoute at h
  dsimp only at h
  obtain ⟨⟨⟨a₁, b₁⟩, ⟨a, b⟩, cp⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₀, hp₀, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pₑ, hpₑ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hr', hmr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj hmr
  obtain ⟨-, -, hcD⟩ := tChain_drawdown_world hPF hp hMoment hμ I o 0 i i ω hph (hTW 0 i) _ _ _ hc
  have hB' : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (baselineRoad I o ω) u -
      ((baselineRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        (0 : ℝ) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000 := fun u => by rw [zero_smul, add_zero]; exact hB u
  have h0 := forwardSI_drawdown hp₀ (fun hab => road_drawdown I o _ 0 hB' _ _ hab)
  have h1 := forwardSI_drawdown hp₁
    (fun hab => wall_drawdown I o (transitionWall I o 0 i (i + 1) ω) (i + 1) _ (hTW 0 i _) _ _ hab)
  have he := forwardSI_drawdown hpₑ
    (fun hab => wall_drawdown I o (transitionWall I o 0 i (i + 63) ω) (i + 63) _ (hTW 0 i _) _ _
      hab)
  rw [hsl] at h0 h1 he
  obtain ⟨r₁, r₂, e₁, e₂, e₃⟩ := chainSI_three_some hr'
  have d₁ := appendSI_drawdown (d := 4 * ((I.plan.g.s : ℝ) / 1000)) e₁ h0 h1 (by linarith)
    (by linarith) (by linarith)
  have d₂ := appendSI_drawdown (d := (I.plan.g.s : ℝ) / 10 + 4 * ((I.plan.g.s : ℝ) / 1000)) e₂ d₁
    hcD (by linarith) (by linarith) (by linarith)
  exact appendSI_drawdown e₃ d₂ he (by linarith) (by linarith) (by linarith)

/-- **Outgoing routes have drawdown at most `s/10 + 6r`.** -/
theorem outgoingRoute_drawdown (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (hph : Recipes.Primary.PhaseExact I o)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hTW : ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    {m : ℤ} {r : SIPath}
    (h : Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω = some (m, r)) :
    WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 10 + 6 * ((I.plan.g.s : ℝ) / 1000)) r.walk := by
  have hs := PilotPrimary.slope_pos I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  unfold Closure.Output.outgoingRoute at h
  dsimp only at h
  obtain ⟨⟨⟨a₁, b₁⟩, ⟨a, b⟩, cp⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pₑ, hpₑ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p_b, hp_b, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hr', hmr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj hmr
  obtain ⟨-, -, hcD⟩ :=
    tChain_drawdown_world hPF hp hMoment hμ I o 1 j (j - 63) ω hph (hTW 1 j) _ _ _ hc
  have hB' : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (baselineRoad I o ω) u -
      ((baselineRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        (0 : ℝ) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000 := fun u => by rw [zero_smul, add_zero]; exact hB u
  have h1 := forwardSI_drawdown hp₁
    (fun hab => wall_drawdown I o (transitionWall I o 1 j (j - 63 + 1) ω) (j - 63 + 1) _
      (hTW 1 j _) _ _ hab)
  have he := forwardSI_drawdown hpₑ
    (fun hab => wall_drawdown I o (transitionWall I o 1 j (j - 63 + 63) ω) (j - 63 + 63) _
      (hTW 1 j _) _ _ hab)
  have hb := forwardSI_drawdown hp_b (fun hab => road_drawdown I o _ 0 hB' _ _ hab)
  rw [hsl] at h1 he hb
  obtain ⟨r₁, r₂, e₁, e₂, e₃⟩ := chainSI_three_some hr'
  have d₁ := appendSI_drawdown (d := (I.plan.g.s : ℝ) / 10 + 2 * ((I.plan.g.s : ℝ) / 1000)) e₁
    h1 hcD (by linarith) (by linarith) (by linarith)
  have d₂ := appendSI_drawdown (d := (I.plan.g.s : ℝ) / 10 + 4 * ((I.plan.g.s : ℝ) / 1000)) e₂ d₁
    he (by linarith) (by linarith) (by linarith)
  exact appendSI_drawdown e₃ d₂ hb (by linarith) (by linarith) (by linarith)

theorem incomingArrival_walk (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) {A}
    (hA : Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω = some A) {f : ℤ × ℤ → ℝ}
    {d : ℝ}
    (hR : ∀ m r, Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω = some (m, r) →
      WalkDrawdown f d r.walk) :
    WalkDrawdown f d A.path := by
  unfold Closure.Output.incomingArrival at hA
  obtain ⟨⟨m, r⟩, hq, hA⟩ := Option.bind_eq_some_iff.mp hA
  split_ifs at hA with h
  obtain rfl := Option.some.inj hA
  exact (WalkDrawdown.copy_iff _ _ _).mpr (hR m r hq)

theorem outgoingDeparture_walk (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) {A}
    (hA : Closure.Output.outgoingDeparture hPF hp hMoment hμ I o k ω = some A) {f : ℤ × ℤ → ℝ}
    {d : ℝ}
    (hR : ∀ m r, Closure.Output.outgoingRoute hPF hp hMoment hμ I o k ω = some (m, r) →
      WalkDrawdown f d r.walk) :
    WalkDrawdown f d A.suffix := by
  unfold Closure.Output.outgoingDeparture at hA
  obtain ⟨⟨m, r⟩, hq, hA⟩ := Option.bind_eq_some_iff.mp hA
  split_ifs at hA with h
  obtain rfl := Option.some.inj hA
  exact (WalkDrawdown.copy_iff _ _ _).mpr (hR m r hq)

/-! ### Primary walks -/

/-- **Primary walks have drawdown at most `s/20 + s²/25 + 4r`** on the cut and tracking events. -/
theorem primaryPath_drawdown (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (i : ℤ) :
    WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 20 + (I.plan.g.s : ℝ) ^ 2 / 25 +
      4 * ((I.plan.g.s : ℝ) / 1000)) (Closure.Output.primaryPath hPF hp hMoment hμ I o i ω) := by
  have hs := PilotPrimary.slope_pos I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hs2 : 0 ≤ (I.plan.g.s : ℝ) ^ 2 / 25 := by positivity
  have hB' : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (baselineRoad I o ω) u -
      ((baselineRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        (0 : ℝ) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000 := fun u => by rw [zero_smul, add_zero]; exact hB u
  have hag := congrArg (fun q : SIPath => WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 20 +
      (I.plan.g.s : ℝ) ^ 2 / 25 + 4 * ((I.plan.g.s : ℝ) / 1000)) q.walk)
    (primaryPath_eq_selected hPF hp hMoment hμ I o ω hB hW hcut i)
  simp only at hag
  rw [hag]
  have hbase : ∀ (a b : ℤ) (hab : a ≤ b), WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 20 +
      (I.plan.g.s : ℝ) ^ 2 / 25 + 4 * ((I.plan.g.s : ℝ) / 1000))
      (forwardPortion (baselineRoad I o ω) a b hab) := fun a b hab =>
    (road_drawdown I o _ 0 hB' a b hab).mono (by rw [hsl]; linarith)
  have hbase' : WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 20 + (I.plan.g.s : ℝ) ^ 2 / 25 +
      4 * ((I.plan.g.s : ℝ) / 1000)) (totalPrimaryBaseline (baselineRoad I o ω)
        (Closure.Output.walls I o ω) (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
        (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω)
        (Recipes.Output.two_cutRadius_lt_one I) i) := by
    unfold totalPrimaryBaseline
    exact hbase _ _ _
  unfold Closure.Output.selectedPrimary selectPrimary
  split_ifs
  · exact hbase'
  · unfold Closure.Output.crossingPiece
    rcases hroute : Closure.Output.primaryRoute hPF hp hMoment hμ I o i ω with _ | ⟨⟨a, b⟩, q⟩
    · exact hbase'
    · have hq' : Closure.Output.selectedLink hPF hp hMoment hμ I
          (Gauges.worldKey WorldKind.primary o ((0 : ℤ) • I.periods o)) i
          (Recipes.Primary.primaryRow I i) ω = some ((a, b), q) := by
        rw [zero_smul]
        exact hroute
      have hqD := selectedLink_drawdown hPF hp hMoment hμ I WorldKind.primary o 0 i _ ω hq'
      dsimp only [totalPrimaryCrossing]
      split_ifs with h₀ h₁ ht
      · refine (WalkDrawdown.copy_iff _ _ _).mpr ?_
        have hw₀ := (wall_drawdown I o (primaryWall I o i ω) i _ (hW i) _ _ ht.2.2.1).mono
          (d' := 2 * ((I.plan.g.s : ℝ) / 1000)) le_rfl
        have hw₁ := (wall_drawdown I o (primaryWall I o (i + 1) ω) (i + 1) _ (hW (i + 1)) _ _
          ht.2.2.2).mono (d' := 2 * ((I.plan.g.s : ℝ) / 1000)) le_rfl
        refine WalkDrawdown.append_le
          (d₁ := 2 * ((I.plan.g.s : ℝ) / 1000) + ((I.plan.g.s : ℝ) / 20 +
            (I.plan.g.s : ℝ) ^ 2 / 25)) (d₂ := 2 * ((I.plan.g.s : ℝ) / 1000))
          (WalkDrawdown.append_le hw₀ ((WalkDrawdown.copy_iff _ _ _).mpr hqD) (by linarith)
            (by linarith) le_rfl) hw₁ (by linarith) (by linarith) (by linarith)
      · exact hbase'
      · exact hbase'
      · exact hbase'

/-! ### The chain -/

/-- **Every block of the aligned chain has drawdown at most `s/4`**, on the cut and tracking
events. -/
theorem chain_drawdown (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (ω : I.Ω)
    (hph : Recipes.Primary.PhaseExact I o)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hS : ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hTW : ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (k : ℤ) :
    ∀ v ∈ Icc ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts k)
        ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts (k + 1)),
      Deterministic.Replacement.pieceMaximum
          (Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω))
          ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts k) v -
        Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω) v ≤
      (I.plan.g.s : ℝ) / 4 := by
  intro v hv
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hss : (I.plan.g.s : ℝ) ^ 2 ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  have hspare : ∀ m m' : ℤ, m ≤ m' → xpos I o ((spareRoad I o ω).1.1 m) -
      xpos I o ((spareRoad I o ω).1.1 m') ≤ 2 * ((I.plan.g.s : ℝ) / 1000) := by
    intro m m' hmm'
    have e := abs_le.mp (xpos_road I o _ _ hS m)
    have e' := abs_le.mp (xpos_road I o _ _ hS m')
    have hc : (spareRoad I o ω).1.2 m ≤ (spareRoad I o ω).1.2 m' :=
      (spareRoad I o ω).2.2.1 (by exact_mod_cast hmm')
    rw [hsl] at e e'
    linarith [e.1, e.2, e'.1, e'.2]
  have hblock := blockPath_drawdown
    (F := Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω)
    (L := Recipes.Output.clusterLength R) (Closure.Output.pieces hPF hp hMoment hμ I o ω)
    (Recipes.Output.clusterGap_ge R) Recipes.Output.one_le_transitionLength
    (Recipes.Output.transitionLength_lt_clusterMargin hR) (xpos I o)
    ((I.plan.g.s : ℝ) / 20 + (I.plan.g.s : ℝ) ^ 2 / 25 + 4 * ((I.plan.g.s : ℝ) / 1000))
    ((I.plan.g.s : ℝ) / 10 + 6 * ((I.plan.g.s : ℝ) / 1000)) (2 * ((I.plan.g.s : ℝ) / 1000))
    ((I.plan.g.s : ℝ) / 4)
    (primaryPath_drawdown hPF hp hMoment hμ I o ω hB hW hcut)
    (fun i hi => incomingArrival_walk hPF hp hMoment hμ I o i ω (Option.some_get hi.2).symm
      (fun _ _ hr => incomingRoute_drawdown hPF hp hMoment hμ I o i ω hph hB hTW hr))
    hspare
    (fun i hi => outgoingDeparture_walk hPF hp hMoment hμ I o i ω (Option.some_get hi.2).symm
      (fun _ _ hr => outgoingRoute_drawdown hPF hp hMoment hμ I o i ω hph hB hTW hr))
    (by linarith) (by linarith) (by positivity) (by positivity)
  have hpath : WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 4)
      ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).path k) :=
    (WalkDrawdown.copy_iff ((Closure.Output.pieces hPF hp hMoment hμ I o ω).blockPath
      (F := Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω)
      (L := Recipes.Output.clusterLength R) (Recipes.Output.clusterGap_ge R)
      Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
      ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary k)) _ _).mpr (hblock _)
  exact pieceMaximum_sub_le _ (xpos I o) _ (by positivity) k hpath _ (fun _ => rfl) hv

/-- **U9d (helper).** Almost surely the aligned chain has drawdown at most `s/4` inside every
block, given the cut event (I6). -/
theorem ae_chain_drawdown_of (I : Run P p S) (hI : Closure.Improvement.Side I) (R : ℕ)
    (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (hcutAE : ∀ᵐ ω ∂I.Q F, ∀ i, CutHit I o i ω) :
    ∀ᵐ ω ∂I.Q F, ∀ k, ∀ v ∈ Icc ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts k)
        ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts (k + 1)),
      Deterministic.Replacement.pieceMaximum
          (Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω))
          ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts k) v -
        Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω) v ≤
      (I.plan.g.s : ℝ) / 4 := by
  have hph := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have htw : ∀ᵐ ω ∂I.Q F, ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
    rw [ae_all_iff]
    intro side
    rw [ae_all_iff]
    intro i
    exact PilotPrimary.ae_wall_tracking I hPF o _ (i • I.periods o) hph
  filter_upwards [hcutAE, PilotPrimary.ae_baseline_tracking I hPF o,
    PilotPrimary.ae_spare_tracking I hPF hI o, PilotPrimary.ae_primaryWall_tracking I hPF hI o,
    htw] with ω hcut hB hS hW hTW k
  exact chain_drawdown hPF hp hMoment hμ I R hR M o ω hph hB hS hW hTW hcut k

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
