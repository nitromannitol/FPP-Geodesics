/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Infra.Convex.Ray

/-!
# Asymptotically linear Busemann functions are supporting

Second part of the `rayb` lemma. The almost-sure input is the
shape theorem, taken pointwise as the hypothesis `hshape`. The ray is assumed injective
(automatic when all weights are positive, see `isRay_injective_of_pos`).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.R418

/-- Lattice points escape to infinity along the cofinite filter. -/
theorem tendsto_norm_toPlane_cofinite :
    Tendsto (fun z : ℤ × ℤ => ‖toPlane z‖) cofinite atTop := by
  refine tendsto_atTop.2 fun b => ?_
  rw [eventually_cofinite]
  refine (Set.finite_Icc ((-⌈b⌉, -⌈b⌉) : ℤ × ℤ) (⌈b⌉, ⌈b⌉)).subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq, not_le] at hz
  have h0 : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane] using PiLp.norm_apply_le (toPlane z) 0
  have h1 : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane] using PiLp.norm_apply_le (toPlane z) 1
  have hb : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
  have a0 : |(z.1 : ℝ)| ≤ (⌈b⌉ : ℝ) := by linarith
  have a1 : |(z.2 : ℝ)| ≤ (⌈b⌉ : ℝ) := by linarith
  rw [abs_le] at a0 a1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> [skip; skip; skip; skip] <;> first
    | exact_mod_cast a0.1 | exact_mod_cast a0.2 | exact_mod_cast a1.1 | exact_mod_cast a1.2

/-- A ray with positive weights is injective. -/
theorem isRay_injective_of_pos {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℕ → ℤ × ℤ}
    (hr : IsRay ω g) : Function.Injective g :=
  (Glue.isRay_planar hpos hr).injective

local notation "ℝ²" => Plane

private lemma toPlane_nsmul (n : ℕ) (z : ℤ × ℤ) : toPlane (n • z) = (n : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

private lemma toPlane_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
  intro h
  apply hz
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

/-- If `ρ z ≤ μ z + ε |z|` along the lattice for every `ε > 0` (for all large `z`), then
`ρ ≤ μ`. -/
theorem le_of_lattice_asymptotics (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ)
    (h : ∀ ε > 0, ∀ᶠ z : ℤ × ℤ in cofinite,
      ρ (toPlane z) ≤ μ.1 (toPlane z) + ε * ‖toPlane z‖) (q : Plane) : ρ q ≤ μ.1 q := by
  have hlat : ∀ z : ℤ × ℤ, ρ (toPlane z) ≤ μ.1 (toPlane z) := by
    intro z
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hz : z ≠ 0 := by
      rintro rfl
      have e : toPlane (0 : ℤ × ℤ) = 0 := by
        ext i
        fin_cases i <;> simp [toPlane]
      rw [e] at hlt
      simp at hlt
    have hn : 0 < ‖toPlane z‖ := norm_pos_iff.2 (toPlane_ne_zero hz)
    have hinj : Function.Injective fun n : ℕ => n • z := fun a b hab => by
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      simp only [nsmul_eq_mul] at h1 h2
      have h1' : a = b ∨ z.1 = 0 := by simpa using h1
      have h2' : a = b ∨ z.2 = 0 := by simpa using h2
      rcases h1' with h | h
      · exact h
      rcases h2' with h' | h'
      · exact h'
      exact absurd (Prod.ext h h') hz
    have hδ : 0 < (ρ (toPlane z) - μ.1 (toPlane z)) / (2 * ‖toPlane z‖) := by
      apply div_pos <;> linarith
    have hev := hinj.tendsto_cofinite.eventually (h _ hδ)
    rw [Nat.cofinite_eq_atTop] at hev
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop 1)).exists
    simp only [toPlane_nsmul, map_smul, smul_eq_mul, map_smul_eq_mul, norm_smul,
      Real.norm_natCast] at hn1
    have hn2' : (1 : ℝ) ≤ n := by exact_mod_cast hn2
    have : (n : ℝ) * (ρ (toPlane z) - μ.1 (toPlane z)) ≤
        (n : ℝ) * ((ρ (toPlane z) - μ.1 (toPlane z)) / 2) := by
      have e : (ρ (toPlane z) - μ.1 (toPlane z)) / (2 * ‖toPlane z‖) * (n * ‖toPlane z‖) =
          n * ((ρ (toPlane z) - μ.1 (toPlane z)) / 2) := by field_simp
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (ρ (toPlane z) - μ.1 (toPlane z)) / 2 ≤
        ρ (toPlane z) - μ.1 (toPlane z)) (by linarith : (0 : ℝ) ≤ n)]
  have hrat : ∀ p : Fin 2 → ℚ, ρ (WithLp.toLp 2 fun i => (p i : ℝ)) ≤
      μ.1 (WithLp.toLp 2 fun i => (p i : ℝ)) := by
    intro p
    set m : ℕ := (p 0).den * (p 1).den with hm
    have hmpos : (0 : ℝ) < m := by
      have : 0 < m := Nat.mul_pos (p 0).pos (p 1).pos
      exact_mod_cast this
    set z : ℤ × ℤ := ((p 0).num * (p 1).den, (p 1).num * (p 0).den) with hz
    have hq : toPlane z = (m : ℝ) • WithLp.toLp 2 fun i => (p i : ℝ) := by
      ext i
      fin_cases i
      · simp [toPlane, hz, hm]
        have := Rat.mul_den_eq_num (p 0)
        have h' : ((p 0).num : ℝ) = (p 0 : ℝ) * (p 0).den := by exact_mod_cast this.symm
        rw [h']; ring
      · simp [toPlane, hz, hm]
        have := Rat.mul_den_eq_num (p 1)
        have h' : ((p 1).num : ℝ) = (p 1 : ℝ) * (p 1).den := by exact_mod_cast this.symm
        rw [h']; ring
    have := hlat z
    rw [hq, map_smul, map_smul_eq_mul, smul_eq_mul, Real.norm_natCast] at this
    exact le_of_mul_le_mul_left this hmpos
  have hdense : Dense (Set.range fun p : Fin 2 → ℚ => (WithLp.toLp 2 fun i => (p i : ℝ) : Plane)) := by
    have h1 : DenseRange (Pi.map fun _ : Fin 2 => ((↑) : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    exact DenseRange.comp (g := (EuclideanSpace.equiv (Fin 2) ℝ).symm)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.surjective.denseRange) h1
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hclosed : IsClosed {q : Plane | ρ q ≤ μ.1 q} :=
    isClosed_le ρ.continuous (Convex.continuous_seminorm μ.1)
  have hsub : Set.range (fun p : Fin 2 → ℚ => (WithLp.toLp 2 fun i => (p i : ℝ) : Plane)) ⊆
      {q : Plane | ρ q ≤ μ.1 q} := by
    rintro _ ⟨p, rfl⟩
    exact hrat p
  have := hclosed.closure_subset_iff.2 hsub
  rw [hdense.closure_eq] at this
  exact this (Set.mem_univ q)

/-- **Lemma `rayb`, supporting functional and direction confinement (pointwise).** Let `ω` satisfy
the shape theorem with norm `μ` (`hshape`), let `g` be an injective ray of `ω` whose Busemann
function is asymptotically linear to `ρ`. Then `ρ` is supporting for `μ` and `dir g` lies in the
contact arc of `ρ`. -/
theorem rayb_supporting_direction (ω : Config) (μ : PlaneNorm)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) (hinj : Function.Injective g)
    {ρ : Plane →L[ℝ] ℝ} (hρ : BusemannLinearTo ω g ρ) :
    IsSupporting μ ρ ∧ dir g ⊆ contactArc μ ρ := by
  obtain ⟨B, hB, hlin⟩ := hρ
  have hesc := tendsto_norm_toPlane_cofinite
  have hpos : ∀ᶠ z : ℤ × ℤ in cofinite, 0 < ‖toPlane z‖ := hesc.eventually_gt_atTop 0
  -- the two error terms, in multiplied-out form
  have herr : ∀ ε > 0, ∀ᶠ z : ℤ × ℤ in cofinite,
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| ≤ ε / 2 * ‖toPlane z‖ ∧
      |B 0 z - ρ (toPlane z)| ≤ ε / 2 * ‖toPlane z‖ := by
    intro ε hε
    have hh : 0 < ε / 2 := by positivity
    filter_upwards [hpos, hshape.eventually (gt_mem_nhds hh), hlin.eventually (gt_mem_nhds hh)]
      with z hz h1 h2
    exact ⟨((div_lt_iff₀ hz).1 h1).le, ((div_lt_iff₀ hz).1 h2).le⟩
  have hρμ : ∀ q, ρ q ≤ μ.1 q := by
    refine le_of_lattice_asymptotics μ ρ fun ε hε => ?_
    filter_upwards [herr ε hε] with z ⟨h1, h2⟩
    have hd := isBusemann_abs_le hB 0 z
    have a1 := (abs_le.1 h1).2
    have a2 := (abs_le.1 h2).1
    have a3 := (abs_le.1 hd).2
    have a4 := (abs_le.1 h2).2
    linarith
  have hg : Tendsto g atTop cofinite := by
    have := hinj.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  have hz : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop := hesc.comp hg
  have hs : Tendsto (fun n => |(passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n))| /
      ‖toPlane (g n)‖) atTop (𝓝 0) := by
    exact hshape.comp hg
  have he : Tendsto (fun n => |B 0 (g n) - ρ (toPlane (g n))| / ‖toPlane (g n)‖) atTop (𝓝 0) := by
    exact hlin.comp hg
  set C : ℝ := (passageTime ω 0 (g 0) : ℝ) - B 0 (g 0) with hC
  have hCn : Tendsto (fun n => C / ‖toPlane (g n)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hz
  have key : Tendsto (fun n => (μ.1 (toPlane (g n)) - ρ (toPlane (g n))) / ‖toPlane (g n)‖)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun n => |(passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n))| /
        ‖toPlane (g n)‖ + C / ‖toPlane (g n)‖ +
        |B 0 (g n) - ρ (toPlane (g n))| / ‖toPlane (g n)‖) atTop (𝓝 0) := by
      simpa using (hs.add hCn).add he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => div_nonneg (sub_nonneg.2 (hρμ _)) (norm_nonneg _)) ?_
    filter_upwards [hz.eventually_gt_atTop 0] with n hn
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h2 := le_abs_self ((passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n)))
    have h3 := le_abs_self (B 0 (g n) - ρ (toPlane (g n)))
    have hadd := isBusemann_add hB 0 (g 0) (g n)
    have hcal := isBusemann_calibration hB hr (Nat.zero_le n)
    have htri : (passageTime ω 0 (g n) : ℝ) ≤ passageTime ω 0 (g 0) + passageTime ω (g 0) (g n) := by
      exact_mod_cast Shape.passageTime_triangle ω 0 (g 0) (g n)
    have h4 := neg_abs_le ((passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n)))
    linarith
  have H := Convex.isSupporting_of_tendsto (μ := μ.1) (ρ := ρ) μ.2 hρμ hz key
  exact ⟨H.1, fun u hu => H.2 u hu.2⟩

/-- Almost-sure form: whenever `IsShapeNorm P μ` holds, almost every environment with positive
weights has the conclusion for all rays at once. -/
theorem rayb_supporting_direction_ae (P : MeasureTheory.Measure Config) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, (∀ e : Edge, 0 < ω e) → ∀ (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      IsRay ω g → BusemannLinearTo ω g ρ → IsSupporting μ ρ ∧ dir g ⊆ contactArc μ ρ := by
  filter_upwards [hμ] with ω hω hpos g ρ hr hρ
  exact rayb_supporting_direction ω μ hω hr (isRay_injective_of_pos hpos hr) hρ

end AhlbergHoffman.R418
