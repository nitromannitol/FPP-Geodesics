/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.R418.Basic.Family
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Bigeodesics, arms, directions from the root, path segments

Paths are maps `ℕ → ℤ²` (rays) or `ℤ → ℤ²` (bi-infinite paths). The predicates `IsRay`, `IsBigeodesic`,
`IsBusemann`, `BusemannLinearTo` for A1 and `Coalesce` of `R418` are reused.

* `bigeodesicEvent`: the configurations having a (self-avoiding) bigeodesic; this is the event of the
  theorem `AhlbergHoffman.Bigeo.no_bigeodesic`.
* `upperArm g`, `lowerArm g`: for an oriented bigeodesic `p` through `z = p₀`, the
  forward ray `p⁺ = (p_n)_{n ≥ 0}` and the backward ray `p⁻ = (p_{-n})_{n ≥ 0}`, both starting at `z`.
* `dirFrom g`: `Dir(g)`, the accumulation points of `(g_n - g_0)/|g_n - g_0|` (measured from the
  root `g_0`; the A1 `dir` is measured from the origin).
* `DisjointTails g h`: two paths have vertex-disjoint tails.
* `segEdges π i`: the edges of the initial segment `π[0, i]` of a path; used to sum weight increases
  ("gains") along initial segments.
* `IsFirstArrival`: the first visit of a path to a set of vertices (used for horizontal rows).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo

/-- The event that **a bigeodesic exists anywhere in `ℤ²`**: some doubly infinite
self-avoiding nearest-neighbour path all of whose finite segments are geodesics. This is
the event of the theorem `AhlbergHoffman.Bigeo.no_bigeodesic`. -/
def bigeodesicEvent : Set Config :=
  {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}

/-- The **forward ray** `p⁺ = (p_n)_{n ≥ 0}` of an oriented bi-infinite path `p` (line 1132). -/
def upperArm (g : ℤ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun n => g n

/-- The **backward ray** `p⁻ = (p_{-n})_{n ≥ 0}` of an oriented bi-infinite path `p` (line 1132). -/
def lowerArm (g : ℤ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun n => g (-(n : ℤ))

/-- `Dir(g)` (line 133): the accumulation points on `S¹` of `(g_n - g_0)/|g_n - g_0|` as `n → ∞`. -/
def dirFrom (g : ℕ → ℤ × ℤ) : Set Plane :=
  dir (fun n => g n - g 0)

/-- Two paths have **vertex-disjoint tails** (lines 1175–1181): after deleting finite prefixes they share no
vertex. -/
def DisjointTails (g h : ℕ → ℤ × ℤ) : Prop :=
  ∃ a b : ℕ, ∀ i j : ℕ, g (a + i) ≠ h (b + j)

/-- The edges of the **initial segment** `π[0, i]` of a path `π : ℕ → ℤ²`: the lattice edges
`{π_n, π_{n+1}}`, `n < i` (lines 1379–1381). -/
def segEdges (π : ℕ → ℤ × ℤ) (i : ℕ) : Set Edge :=
  {e | ∃ n < i, (e : Sym2 (ℤ × ℤ)) = s(π n, π (n + 1))}

/-- `n` is the **first arrival** of the path `π` in the vertex set `S`: `π_n ∈ S` and no earlier vertex of
`π` lies in `S` (line 1178: first arrivals on horizontal rows). -/
def IsFirstArrival (π : ℕ → ℤ × ℤ) (S : Set (ℤ × ℤ)) (n : ℕ) : Prop :=
  π n ∈ S ∧ ∀ m < n, π m ∉ S

theorem mem_bigeodesicEvent {ω : Config} :
    ω ∈ bigeodesicEvent ↔ ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g :=
  Iff.rfl

@[simp] theorem upperArm_apply (g : ℤ → ℤ × ℤ) (n : ℕ) : upperArm g n = g n := rfl

@[simp] theorem lowerArm_apply (g : ℤ → ℤ × ℤ) (n : ℕ) : lowerArm g n = g (-(n : ℤ)) := rfl

@[simp] theorem upperArm_zero (g : ℤ → ℤ × ℤ) : upperArm g 0 = g 0 := rfl

@[simp] theorem lowerArm_zero (g : ℤ → ℤ × ℤ) : lowerArm g 0 = g 0 := by simp [lowerArm]

/-- The forward ray of a bigeodesic is a geodesic ray. -/
theorem isRay_upperArm {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) :
    IsRay ω (upperArm g) := by
  have h := hg 0
  simp only [zero_add] at h
  exact h

/-- The backward ray of a bigeodesic is a geodesic ray (the reversal of a bigeodesic is one). -/
theorem isRay_lowerArm {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) :
    IsRay ω (lowerArm g) := by
  have h := R418.Sector.isBigeodesic_neg hg 0
  simp only [zero_add] at h
  exact h

/-- The forward arm of a self-avoiding bi-infinite path is self-avoiding. -/
theorem injective_upperArm {g : ℤ → ℤ × ℤ} (hg : Function.Injective g) :
    Function.Injective (upperArm g) := fun _ _ h => Nat.cast_injective (hg h)

/-- The backward arm of a self-avoiding bi-infinite path is self-avoiding. -/
theorem injective_lowerArm {g : ℤ → ℤ × ℤ} (hg : Function.Injective g) :
    Function.Injective (lowerArm g) := fun _ _ h => Nat.cast_injective (neg_injective (hg h))

/-- Both arms of a bigeodesic through `z` are rays from `z`. -/
theorem upperArm_mem_rays {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) :
    upperArm g ∈ rays ω (g 0) :=
  ⟨rfl, isRay_upperArm hg⟩

theorem lowerArm_mem_rays {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) :
    lowerArm g ∈ rays ω (g 0) :=
  ⟨lowerArm_zero g, isRay_lowerArm hg⟩

/-- The initial segment of length `i` has at most `i` edges. -/
theorem segEdges_finite (π : ℕ → ℤ × ℤ) (i : ℕ) : (segEdges π i).Finite := by
  have h : ∀ n, ({e : Edge | (e : Sym2 (ℤ × ℤ)) = s(π n, π (n + 1))}).Subsingleton :=
    fun n e he e' he' => Subtype.ext (he.trans he'.symm)
  refine ((Finset.range i).finite_toSet.biUnion fun n _ => (h n).finite).subset ?_
  rintro e ⟨n, hn, he⟩
  exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hn)) he

theorem segEdges_mono (π : ℕ → ℤ × ℤ) {i j : ℕ} (hij : i ≤ j) : segEdges π i ⊆ segEdges π j := by
  rintro e ⟨n, hn, he⟩
  exact ⟨n, lt_of_lt_of_le hn hij, he⟩

end AhlbergHoffman.Bigeo
