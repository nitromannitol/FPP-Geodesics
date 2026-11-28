/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour.Basic

/-!
# Crossing states and the successor map

The profile `x ↦ Profile B ω t x` is interpolated affinely on the triangulation of every lattice
square along its diagonal from the lower-left to the upper-right corner.  A level `s` is regular
when it is not a vertex value.  A crossing state is a directed occurrence of a regular level on a
primal edge, leaving the dual cell (the lattice square) with lower-left index `q`, with the higher
phase on its right.  The successor follows the strand paired by the triangle segments through
the adjacent square; the predecessor is its inverse.  Both keep `ω, t, s`; the translation of the
new cell back to the reference cell is the covariance statement.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour

/-- A regular level is not a vertex value. -/
def RegularLevel (B : Config → ℝ → Cocycle) (ω : Config) (t s : ℝ) : Prop :=
  s ∉ range (Profile B ω t)

/-- A directed crossing state: a regular level `s` at the time `t ∈ (0, L ω)` and a directed
occurrence on the edge `i` of the dual cell `q` leaving it, with the higher phase on the right. -/
structure CrossingState (L : Config → ℝ) (B : Config → ℝ → Cocycle) where
  ω : Config
  t : ℝ
  s : ℝ
  q : Vertex
  i : Fin 4
  time_window : 0 < t ∧ t < L ω
  regular : RegularLevel B ω t s
  outgoing : IsOutgoing (Profile B ω t) s q i

namespace CrossingState

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The coordinates of a crossing state. -/
def coord (ξ : CrossingState L B) : Config × ℝ × ℝ × Vertex × Fin 4 :=
  (ξ.ω, ξ.t, ξ.s, ξ.q, ξ.i)

instance : MeasurableSpace (CrossingState L B) :=
  MeasurableSpace.comap coord inferInstance

theorem coord_measurable : Measurable (coord : CrossingState L B → _) :=
  comap_measurable _

theorem ext {ξ ζ : CrossingState L B} (hω : ξ.ω = ζ.ω) (ht : ξ.t = ζ.t) (hs : ξ.s = ζ.s)
    (hq : ξ.q = ζ.q) (hi : ξ.i = ζ.i) : ξ = ζ := by
  cases ξ; cases ζ; simp_all

theorem hreg (ξ : CrossingState L B) : ∀ x, Profile B ξ.ω ξ.t x ≠ ξ.s :=
  fun x h => ξ.regular ⟨x, h⟩

end CrossingState

open CrossingState

/-- The environment coordinate of a crossing state. -/
def crossingEnvironment (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ξ : CrossingState L B) : Config := ξ.ω

/-- The successor: follow the strand through the adjacent square. -/
noncomputable def crossingSuccessor (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ξ : CrossingState L B) : CrossingState L B where
  ω := ξ.ω
  t := ξ.t
  s := ξ.s
  q := (succData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).1
  i := (succData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).2
  time_window := ξ.time_window
  regular := ξ.regular
  outgoing := isOutgoing_succData ξ.hreg ξ.outgoing

/-- The predecessor: follow the paired strand backwards into the previous square. -/
noncomputable def crossingPredecessor (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ξ : CrossingState L B) : CrossingState L B where
  ω := ξ.ω
  t := ξ.t
  s := ξ.s
  q := (predData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).1
  i := (predData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).2
  time_window := ξ.time_window
  regular := ξ.regular
  outgoing := isOutgoing_predData ξ.hreg ξ.outgoing

/-- The dual unit step of the successor, embedded in the plane. -/
noncomputable def crossingDisplacement (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ξ : CrossingState L B) : Plane :=
  toPlane (step ξ.i)

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem crossingPredecessor_crossingSuccessor (ξ : CrossingState L B) :
    crossingPredecessor L B (crossingSuccessor L B ξ) = ξ := by
  have h := predData_succData ξ.hreg ξ.outgoing
  exact ext rfl rfl rfl (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem crossingSuccessor_crossingPredecessor (ξ : CrossingState L B) :
    crossingSuccessor L B (crossingPredecessor L B ξ) = ξ := by
  have h := succData_predData ξ.hreg ξ.outgoing
  exact ext rfl rfl rfl (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The successor and the predecessor are mutually inverse. -/
theorem crossingSuccessor_leftInverse :
    Function.LeftInverse (crossingPredecessor L B) (crossingSuccessor L B) :=
  crossingPredecessor_crossingSuccessor

theorem crossingSuccessor_rightInverse :
    Function.RightInverse (crossingPredecessor L B) (crossingSuccessor L B) :=
  crossingSuccessor_crossingPredecessor

theorem crossingSuccessor_bijective : Function.Bijective (crossingSuccessor L B) :=
  ⟨crossingSuccessor_leftInverse.injective, crossingSuccessor_rightInverse.surjective⟩

/-- The displacement is one of the four dual unit steps. -/
theorem crossingDisplacement_mem (ξ : CrossingState L B) :
    crossingDisplacement L B ξ ∈
      ({toPlane (0, -1), toPlane (1, 0), toPlane (0, 1), toPlane (-1, 0)} : Set Plane) := by
  unfold crossingDisplacement
  generalize ξ.i = i
  fin_cases i <;> simp [step]

/-- The successor cell is the old cell moved by the displacement. -/
theorem toPlane_successor_q (ξ : CrossingState L B) :
    toPlane (crossingSuccessor L B ξ).q = toPlane ξ.q + crossingDisplacement L B ξ := by
  simp only [crossingSuccessor, crossingDisplacement, succData, toPlane]
  ext k
  fin_cases k <;> simp

/-- The predecessor cell is the successor cell of the predecessor moved back by its displacement. -/
theorem toPlane_predecessor_q (ξ : CrossingState L B) :
    toPlane ξ.q = toPlane (crossingPredecessor L B ξ).q +
      crossingDisplacement L B (crossingPredecessor L B ξ) := by
  have h := toPlane_successor_q (crossingPredecessor L B ξ)
  rwa [crossingSuccessor_crossingPredecessor] at h

/-! ### Translation covariance -/

/-- Covariance of the successor under a lattice translation `z` and an increasing change of
values `φ` (the marked shift changes the level affinely): if the profile and level of `ξ'`
are those of `ξ` seen from `z`, then the successor of `ξ'` is the successor of `ξ` moved back
by `z`. -/
theorem crossingSuccessor_cov {ξ ξ' : CrossingState L B} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (z : Vertex) (hf : ∀ x, Profile B ξ'.ω ξ'.t x = φ (Profile B ξ.ω ξ.t (x + z)))
    (hs : ξ'.s = φ ξ.s) (hq : ξ.q = ξ'.q + z) (hi : ξ.i = ξ'.i) :
    (crossingSuccessor L B ξ').q = (crossingSuccessor L B ξ).q - z ∧
      (crossingSuccessor L B ξ').i = (crossingSuccessor L B ξ).i := by
  have h := succData_cov hφ z hf hs ξ'.q ξ'.i
  rw [← hq] at h
  exact ⟨by simpa only [crossingSuccessor, hi] using congrArg Prod.fst h,
    by simpa only [crossingSuccessor, hi] using congrArg Prod.snd h⟩

theorem crossingPredecessor_cov {ξ ξ' : CrossingState L B} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (z : Vertex) (hf : ∀ x, Profile B ξ'.ω ξ'.t x = φ (Profile B ξ.ω ξ.t (x + z)))
    (hs : ξ'.s = φ ξ.s) (hq : ξ.q = ξ'.q + z) (hi : ξ.i = ξ'.i) :
    (crossingPredecessor L B ξ').q = (crossingPredecessor L B ξ).q - z ∧
      (crossingPredecessor L B ξ').i = (crossingPredecessor L B ξ).i := by
  have h := predData_cov hφ z hf hs ξ'.q ξ'.i
  rw [← hq] at h
  exact ⟨by simpa only [crossingPredecessor, hi] using congrArg Prod.fst h,
    by simpa only [crossingPredecessor, hi] using congrArg Prod.snd h⟩

theorem crossingDisplacement_cov {ξ ξ' : CrossingState L B} (hi : ξ.i = ξ'.i) :
    crossingDisplacement L B ξ = crossingDisplacement L B ξ' := by
  simp only [crossingDisplacement, hi]

/-! ### Measurability -/

section Measurability

variable (hB : ∀ x, Measurable (fun p : Config × ℝ => Profile B p.1 p.2 x))
include hB

theorem measurable_bits (q : Vertex) :
    Measurable (fun a : Config × ℝ × ℝ =>
      bits (Profile B a.1 a.2.1) a.2.2 q) := by
  rw [measurable_pi_iff]
  intro k
  unfold bits
  have h1 : Measurable fun a : Config × ℝ × ℝ => Profile B a.1 a.2.1 (corner q k) :=
    (hB _).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  apply measurable_to_bool
  have e : (fun a : Config × ℝ × ℝ => decide (a.2.2 < Profile B a.1 a.2.1 (corner q k))) ⁻¹'
      {true} = {a | a.2.2 < Profile B a.1 a.2.1 (corner q k)} := by
    ext a; simp
  rw [e]
  exact measurableSet_lt measurable_snd.snd h1

/-- The successor on coordinates is measurable. -/
theorem measurable_succTuple :
    Measurable (fun c : Config × ℝ × ℝ × Vertex × Fin 4 =>
      succData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2)) := by
  have hm : Measurable (fun c : Config × ℝ × ℝ × Vertex × Fin 4 =>
      ((c.1, c.2.1, c.2.2.1), (c.2.2.2.1, c.2.2.2.2))) := by fun_prop
  let G : (Config × ℝ × ℝ) × (Vertex × Fin 4) → Vertex × Fin 4 :=
    fun p => succData (Profile B p.1.1 p.1.2.1) p.1.2.2 p.2
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    rintro ⟨q, i⟩
    show Measurable fun a : Config × ℝ × ℝ => (q + step i, succEdge (Profile B a.1 a.2.1) a.2.2 q i)
    refine measurable_const.prodMk ?_
    exact (measurable_of_countable (fun h : Fin 4 → Bool => partner h (i + 2))).comp
      (measurable_bits hB (q + step i))
  exact hG.comp hm

theorem measurable_predTuple :
    Measurable (fun c : Config × ℝ × ℝ × Vertex × Fin 4 =>
      predData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2)) := by
  have hm : Measurable (fun c : Config × ℝ × ℝ × Vertex × Fin 4 =>
      ((c.1, c.2.1, c.2.2.1), (c.2.2.2.1, c.2.2.2.2))) := by fun_prop
  let G : (Config × ℝ × ℝ) × (Vertex × Fin 4) → Vertex × Fin 4 :=
    fun p => predData (Profile B p.1.1 p.1.2.1) p.1.2.2 p.2
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    rintro ⟨q, i⟩
    have h2 : Measurable fun a : Config × ℝ × ℝ =>
        partner (bits (Profile B a.1 a.2.1) a.2.2 q) i :=
      (measurable_of_countable (fun h : Fin 4 → Bool => partner h i)).comp
        (measurable_bits hB q)
    show Measurable fun a : Config × ℝ × ℝ => (q + step (predEdge (Profile B a.1 a.2.1) a.2.2 q i),
      predEdge (Profile B a.1 a.2.1) a.2.2 q i + 2)
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_of_countable (fun k : Fin 4 => q + step k)).comp h2
    · exact (measurable_of_countable (fun k : Fin 4 => k + 2)).comp h2
  exact hG.comp hm

theorem measurable_crossingSuccessor : Measurable (crossingSuccessor L B) := by
  apply measurable_comap_iff.2
  have hc := coord_measurable (L := L) (B := B)
  have h := (measurable_succTuple hB).comp hc
  exact (hc.fst).prodMk ((hc.snd.fst).prodMk ((hc.snd.snd.fst).prodMk h))

theorem measurable_crossingPredecessor : Measurable (crossingPredecessor L B) := by
  apply measurable_comap_iff.2
  have hc := coord_measurable (L := L) (B := B)
  have h := (measurable_predTuple hB).comp hc
  exact (hc.fst).prodMk ((hc.snd.fst).prodMk ((hc.snd.snd.fst).prodMk h))

omit hB in
theorem measurable_crossingDisplacement : Measurable (crossingDisplacement L B) := by
  have h : Measurable (fun i : Fin 4 => toPlane (step i)) := measurable_of_countable _
  exact h.comp (coord_measurable.snd.snd.snd.snd)

omit hB in
theorem measurable_crossingEnvironment : Measurable (crossingEnvironment L B) :=
  coord_measurable.fst

end Measurability

end AhlbergHoffman.A2.PartB.CornerFlux
