/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Bigeo.Part1.OppFuncAux

/-!
# Pathwise part of the branching bound

The boundary of a box, the retained endpoints of a boundary site, and the deterministic facts used to bound the
branching count: the boundary has `16 n` sites, at most `(2 R + 1)²` of them lie within distance `R` of a given site,
and a retained endpoint produces a far start with zero excess through the site.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.BranchingProbabilityBoundAux

/-- The boundary sites of the box of sup-norm radius `2 n`. -/
def boundary (n : ℕ) : Finset (ℤ × ℤ) :=
  (Shape.box (2 * n)).filter (fun a => Shape.supNorm a = 2 * n)

/-- The endpoints on the boundary of the box of radius `2 n` retained for `a`: some injective bigeodesic passes
through `a` and then through `b`. -/
def retSet (ω : Config) (n : ℕ) (a : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {b : ℤ × ℤ | Shape.supNorm b = 2 * n ∧ ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧
    ∃ i j : ℤ, i < j ∧ g i = a ∧ g j = b}

/-- Some start `b'` at distance at least `R` from `a` has `a` on a geodesic from `b'` to `b`. -/
def farEvent (R : ℕ) (a b : ℤ × ℤ) : Set Config :=
  {ω : Config | ∃ b' : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane (b' - a)‖ ∧ passExcess ω a b' b ≤ 0}

/-- The event of the statement: some start `b` at distance at least `R` from `0` has zero excess through `0` towards
`z`. -/
def excessEvent (R : ℕ) (z : ℤ × ℤ) : Set Config :=
  {ω : Config | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0}

/-- The event bounding the retention of `b` for `a`: everything when `b` is within distance `R` of `a`, and the far
event otherwise. -/
noncomputable def weightEvent (R : ℕ) (a b : ℤ × ℤ) : Set Config :=
  if ‖toPlane (b - a)‖ < (R : ℝ) then Set.univ else farEvent R a b

theorem supNorm_le_iff_mem_box {x : ℤ × ℤ} {N : ℕ} : Shape.supNorm x ≤ N ↔ x ∈ Shape.box N := by
  refine ⟨Shape.mem_box, fun h => ?_⟩
  simp only [Shape.box, Finset.mem_product, Finset.mem_Icc] at h
  simp only [Shape.supNorm, max_le_iff]
  omega

/-- The boundary of the box of radius `2 n` has `16 n` sites. -/
theorem card_boundary {n : ℕ} (hn : 1 ≤ n) : (boundary n).card = 16 * n := by
  have h : boundary n = Shape.box (2 * n) \ Shape.box (2 * n - 1) := by
    ext x
    simp only [boundary, Finset.mem_filter, Finset.mem_sdiff, ← supNorm_le_iff_mem_box]
    have := (supNorm_le_iff_mem_box (x := x) (N := 2 * n)).symm
    omega
  have hsub : Shape.box (2 * n - 1) ⊆ Shape.box (2 * n) := by
    intro x hx
    rw [← supNorm_le_iff_mem_box] at hx ⊢
    omega
  rw [h, Finset.card_sdiff_of_subset hsub, Shape.card_box, Shape.card_box]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e]
  have e2 : (2 * (2 * (k + 1)) + 1) ^ 2 = (2 * (2 * k + 1) + 1) ^ 2 + 16 * (k + 1) := by ring
  rw [e2, Nat.add_sub_cancel_left]

/-- At most `(2 R + 1)²` boundary sites lie within distance `R` of `a`. -/
theorem card_filter_lt_le (n R : ℕ) (a : ℤ × ℤ) :
    ((boundary n).filter (fun b => ‖toPlane (b - a)‖ < (R : ℝ))).card ≤ (2 * R + 1) ^ 2 := by
  classical
  have hsub : (boundary n).filter (fun b => ‖toPlane (b - a)‖ < (R : ℝ)) ⊆
      (Shape.box R).image (fun y => y + a) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_image]
    refine ⟨b - a, ?_, sub_add_cancel b a⟩
    refine Shape.mem_box ?_
    have h1 := Shape.supNorm_le_norm_toPlane (b - a)
    have h2 : (Shape.supNorm (b - a) : ℝ) < R := lt_of_le_of_lt h1 hb.2
    exact_mod_cast h2.le
  calc _ ≤ ((Shape.box R).image (fun y => y + a)).card := Finset.card_le_card hsub
    _ ≤ (Shape.box R).card := Finset.card_image_le
    _ = (2 * R + 1) ^ 2 := Shape.card_box R

open Classical in
/-- The number of retained endpoints of `a` is the sum over the boundary of the indicators. -/
theorem ncard_retSet (ω : Config) (n : ℕ) (a : ℤ × ℤ) :
    (retSet ω n a).ncard = ∑ b ∈ boundary n, if b ∈ retSet ω n a then 1 else 0 := by
  have h : retSet ω n a = ↑((boundary n).filter (fun b => b ∈ retSet ω n a)) := by
    ext b
    simp only [boundary, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq]
    refine ⟨fun hb => ⟨⟨Shape.mem_box hb.1.le, hb.1⟩, hb⟩, fun hb => hb.2⟩
  have h2 : (retSet ω n a).ncard = ((boundary n).filter (fun b => b ∈ retSet ω n a)).card := by
    conv_lhs => rw [h]
    exact Set.ncard_coe_finset _
  rw [h2, Finset.card_filter]

/-- An index shift of a bigeodesic is a bigeodesic. -/
theorem isBigeodesic_shift {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (c : ℤ) :
    IsBigeodesic ω (fun k => g (c + k)) := by
  intro i
  have := hg (c + i)
  simpa [add_assoc] using this

/-- **A retained endpoint gives a far start with zero excess.** If an injective bigeodesic passes through `a` and
then through `b`, then for every `R` some start `b'` at distance at least `R` from `a` satisfies
`T(b', a) + T(a, b) = T(b', b)`. -/
theorem mem_farEvent_of_mem_retSet {ω : Config} {n : ℕ} {a b : ℤ × ℤ} (R : ℕ) (h : b ∈ retSet ω n a) :
    ω ∈ farEvent R a b := by
  classical
  obtain ⟨-, g, hginj, hgbi, i, j, hij, hgi, hgj⟩ := h
  have hg' := isBigeodesic_shift hgbi i
  -- the points `g (i - m)`, `m : ℕ`, are pairwise distinct, hence not all in a finite box around `a`
  have hinf : (Set.range fun m : ℕ => g (i + -(m : ℤ))).Infinite := by
    refine Set.infinite_range_of_injective fun m m' hmm => ?_
    have := hginj hmm
    omega
  obtain ⟨y, ⟨m, rfl⟩, hy⟩ := hinf.exists_notMem_finset ((Shape.box R).image (fun y => y + a))
  have hfar : (R : ℝ) ≤ ‖toPlane (g (i + -(m : ℤ)) - a)‖ := by
    have hlt : R < Shape.supNorm (g (i + -(m : ℤ)) - a) := by
      by_contra hle
      rw [not_lt] at hle
      exact hy (Finset.mem_image.2 ⟨_, Shape.mem_box hle, sub_add_cancel _ a⟩)
    have h1 := Shape.supNorm_le_norm_toPlane (g (i + -(m : ℤ)) - a)
    have h2 : (R : ℝ) < Shape.supNorm (g (i + -(m : ℤ)) - a) := by exact_mod_cast hlt
    linarith
  refine ⟨g (i + -(m : ℤ)), hfar, ?_⟩
  have hadd := Bigeo.Part1.passageTime_bigeodesic_add hg' (j - i).toNat m
  have e1 : (fun k => g (i + k)) 0 = a := by simpa using hgi
  have e2 : (fun k : ℤ => g (i + k)) (((j - i).toNat : ℕ) : ℤ) = b := by
    simp only
    rw [← hgj]
    congr 1
    omega
  simp only [e1, e2] at hadd
  unfold passExcess
  linarith

end AhlbergHoffman.Ordinary.BranchingProbabilityBoundAux
