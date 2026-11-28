/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Graphs calibrated by limits of recovering cocycles

Recovery is closed under pointwise convergence, because the set of neighbors is finite.
Choosing the first tight neighbor in the fixed order of the four lattice steps gives a
measurable, translation covariant compatible graph. No assertion about its directions or
coalescence follows from this construction alone.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418.Exist

theorem isCocycle_of_tendsto {b : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {c : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hb : ∀ n, IsCocycle (b n))
    (hlim : ∀ x y, Tendsto (fun n => b n x y) atTop (𝓝 (c x y))) : IsCocycle c := by
  intro x y z
  exact tendsto_nhds_unique (hlim x z)
    (((hlim x y).add (hlim y z)).congr fun n => (hb n x y z).symm)

theorem isDominated_of_tendsto {ω : Config} {b : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {c : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hb : ∀ n, IsDominated ω (b n))
    (hlim : ∀ x y, Tendsto (fun n => b n x y) atTop (𝓝 (c x y))) : IsDominated ω c := by
  intro x y
  exact le_of_tendsto (hlim x y).abs (Eventually.of_forall fun n => hb n x y)

theorem isRecovering_of_tendsto {ω : Config} {b : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {c : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hb : ∀ n, IsRecovering ω (b n))
    (hlim : ∀ x y, Tendsto (fun n => b n x y) atTop (𝓝 (c x y))) : IsRecovering ω c := by
  intro x
  refine ⟨fun y h => le_of_tendsto (hlim x y)
    (Eventually.of_forall fun n => (hb n x).1 y h), ?_⟩
  have hclosed : IsClosed {v : Fin 4 → ℝ | ∃ i, v i = (ω (nbrEdge x i) : ℝ)} := by
    have heq : {v : Fin 4 → ℝ | ∃ i, v i = (ω (nbrEdge x i) : ℝ)} =
        ⋃ i : Fin 4, {v | v i = (ω (nbrEdge x i) : ℝ)} := by ext v; simp
    rw [heq]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  have hmem : ∀ n, (fun i : Fin 4 => b n x (x + Planar.unitVec i)) ∈
      {v : Fin 4 → ℝ | ∃ i, v i = (ω (nbrEdge x i) : ℝ)} := by
    intro n
    obtain ⟨y, hxy, heq⟩ := (hb n x).2
    obtain ⟨i, rfl⟩ := exists_unitVec_of_adj hxy
    exact ⟨i, heq⟩
  obtain ⟨i, hi⟩ := hclosed.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun i => hlim x (x + Planar.unitVec i))
    (Eventually.of_forall hmem)
  exact ⟨x + Planar.unitVec i, grid_adj_add_unitVec x i, hi⟩

/-- The first tight lattice step, with the fourth step chosen if none of the first three is tight. -/
noncomputable def firstTightCode (ω : Config) (b : (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (x : ℤ × ℤ) : Fin 4 :=
  if b x (x + Planar.unitVec 0) = (ω (nbrEdge x 0) : ℝ) then 0 else
  if b x (x + Planar.unitVec 1) = (ω (nbrEdge x 1) : ℝ) then 1 else
  if b x (x + Planar.unitVec 2) = (ω (nbrEdge x 2) : ℝ) then 2 else 3

/-- Displacements of the graph selected by the first tight step. -/
noncomputable def firstTightDisplacement (ω : Config) (b : (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (x : ℤ × ℤ) : ℤ × ℤ := Planar.unitVec (firstTightCode ω b x)

theorem firstTightDisplacement_tight {ω : Config} {b : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hb : IsRecovering ω b) (x : ℤ × ℤ) :
    IsTightSuccessor ω b x (x + firstTightDisplacement ω b x) := by
  classical
  obtain ⟨y, hxy, heq⟩ := (hb x).2
  obtain ⟨i, rfl⟩ := exists_unitVec_of_adj hxy
  change b x (x + Planar.unitVec i) = (ω (nbrEdge x i) : ℝ) at heq
  refine ⟨grid_adj_add_unitVec x _, ?_⟩
  change b x (x + Planar.unitVec (firstTightCode ω b x)) =
    (ω (nbrEdge x (firstTightCode ω b x)) : ℝ)
  unfold firstTightCode
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · fin_cases i <;> simp_all

theorem measurable_firstTightDisplacement {Ω : Type*} [MeasurableSpace Ω]
    {π : Ω → Config} (hπ : Measurable π) {b : Ω → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hb : ∀ x y, Measurable fun w => b w x y) (x : ℤ × ℤ) :
    Measurable fun w => firstTightDisplacement (π w) (b w) x := by
  classical
  have htest (i : Fin 4) : MeasurableSet
      {w | b w x (x + Planar.unitVec i) = ((π w) (nbrEdge x i) : ℝ)} :=
    measurableSet_eq_fun (hb _ _) (measurable_coe_nnreal_real.comp ((measurable_pi_apply _).comp hπ))
  have hm : Measurable fun w => firstTightCode (π w) (b w) x :=
    Measurable.ite (htest 0) measurable_const
      (Measurable.ite (htest 1) measurable_const
        (Measurable.ite (htest 2) measurable_const measurable_const))
  exact (measurable_of_countable Planar.unitVec).comp hm

theorem firstTightDisplacement_covariant {ω : Config} {b c : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {z : ℤ × ℤ} (h : ∀ x y, c x y = b (x + z) (y + z)) (x : ℤ × ℤ) :
    firstTightDisplacement (R418.envAct z ω) c x = firstTightDisplacement ω b (x + z) := by
  have hw := nbrEdge_envAct z ω x
  simp only [firstTightDisplacement, firstTightCode, h, hw,
    show ∀ i : Fin 4, x + Planar.unitVec i + z = (x + z) + Planar.unitVec i by intro i; abel]

theorem firstTightGraph_geodesic {ω : Config} {b : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hcoc : IsCocycle b) (hdom : IsDominated ω b) (hrec : IsRecovering ω b) (x : ℤ × ℤ) :
    arrowPath (firstTightDisplacement ω b) x ∈ rays ω x ∧
      ∀ i j, i ≤ j → b (arrowPath (firstTightDisplacement ω b) x i)
        (arrowPath (firstTightDisplacement ω b) x j) =
          (passageTime ω (arrowPath (firstTightDisplacement ω b) x i)
            (arrowPath (firstTightDisplacement ω b) x j) : ℝ) := by
  have hstep (k : ℕ) : IsTightSuccessor ω b
      (arrowPath (firstTightDisplacement ω b) x k)
      (arrowPath (firstTightDisplacement ω b) x (k + 1)) := by
    rw [arrowPath_succ]
    exact firstTightDisplacement_tight hrec _
  simpa only [arrowPath_zero] using mem_rays_of_isTightSuccessor hcoc hdom hstep

end AhlbergHoffman.A2.PartA
