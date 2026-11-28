/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.Rays

/-!
# Prefix cylinders, the cut order of global ends, all-root families, trees

* `cyl ω v P` — the prefix cylinder `Cyl_v(P)` of the rays from `v` that start with the finite path `P`.
  A finite path `P = (v = v₀, v₁, …, v_k)` from `v` is written as the list
  `[v₁, …, v_k]` of its vertices after the root, so `|P| = P.length`; `pathPrefix g k` is `g[0, k]`.
* `EndsLE E g h` — `end(g) ⪯ end(h)` in the linear order of global ends cut immediately clockwise of
  `end(E)` (the end of `E` is the minimum; distinct ends different from `end(E)` are
  compared by the counterclockwise exit order `(E, g, h)`); `EndsLT` is the strict order `≺`.
* `DirEdge` — the directed nearest-neighbour edges `E⃗`; `raysThrough ω v e` — the rays
  `ℛ_v(ω; e⃗)` from `v` traversing `e⃗`.
* `IsAllRootFamily ω H` — an end with coalescing geodesic representatives `H(x) ∈ ℛ_x(ω)` from every
  vertex.
* `connectorRay x π h q` — the path that follows the finite path `π` from `x` and then the suffix
  `h[q, ∞)` of `h` (the connector conditions of the fusion proposition).
* `IsAdmissibleTree ω T` — an admissible binary tree of finite paths from `0`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartD

/-- The *prefix cylinder* `Cyl_v(P)`: the rays from `v` whose
vertices `1, …, |P|` are those of the finite path `P = (v, v₁, …, v_k)`, given as the list `[v₁, …, v_k]`
of its vertices after the root. `Cyl_v(P) ≠ ∅` means that `P` is ray-extendible. -/
def cyl (ω : Config) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) : Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω v ∧ ∀ i (hi : i < P.length), g (i + 1) = P[i]}

/-- The `k`-step prefix `g[0, k]` of a path `g`, as the list `[g 1, …, g k]` of its vertices after the
root. -/
def pathPrefix (g : ℕ → ℤ × ℤ) (k : ℕ) : List (ℤ × ℤ) :=
  (List.range k).map fun i => g (i + 1)

/-- `end(g) ⪯ end(h)` in the linear order `⪯` of global ends cut immediately clockwise of `end(E)`:
the ends are equal, or `end(g) = end(E)` (the minimum), or the ends of
`E, g, h` are in strict counterclockwise order. -/
def EndsLE (E g h : ℕ → ℤ × ℤ) : Prop :=
  Coalesce g h ∨ Coalesce g E ∨ EndsCCW E g h

/-- The strict order `end(g) ≺ end(h)` of the cut order: `end(g) = end(E)` and
`end(h) ≠ end(E)`, or the ends of `E, g, h` are in strict counterclockwise order. -/
def EndsLT (E g h : ℕ → ℤ × ℤ) : Prop :=
  (Coalesce g E ∧ ¬ Coalesce h E) ∨ EndsCCW E g h

/-- The directed nearest-neighbour edges `E⃗ = {(x, y) : ‖y - x‖₁ = 1}` of `ℤ²`. -/
abbrev DirEdge : Type := {p : (ℤ × ℤ) × (ℤ × ℤ) // grid.Adj p.1 p.2}

/-- The translate `e⃗ + z` of a directed edge. -/
def DirEdge.shift (z : ℤ × ℤ) (e : DirEdge) : DirEdge :=
  ⟨(e.1.1 + z, e.1.2 + z), (gridTranslate z).map_adj_iff.2 e.2⟩

/-- The rays `ℛ_v(ω; e⃗)` from `v` traversing the directed edge `e⃗ = (x, y)`. -/
def raysThrough (ω : Config) (v : ℤ × ℤ) (e : DirEdge) : Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω v ∧ ∃ n : ℕ, g n = e.1.1 ∧ g (n + 1) = e.1.2}

/-- `H` is an *all-root coalescent family* at `ω`: a geodesic ray `H x` from
every vertex `x`, all of them coalescing (one end with representatives from every vertex). -/
def IsAllRootFamily (ω : Config) (H : ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  (∀ x : ℤ × ℤ, H x ∈ rays ω x) ∧ ∀ x y : ℤ × ℤ, Coalesce (H x) (H y)

/-- The *connector path* of the fusion proposition: from `x` along the finite path
`π = (x, π₁, …, π_ℓ)` (given as `[π₁, …, π_ℓ]`), then along the suffix `h[q + 1, ∞)` of `h`; the connector
condition for a source `x` is that `π_ℓ = h q` and this path is a geodesic ray. -/
def connectorRay (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (h : ℕ → ℤ × ℤ) (q : ℕ) : ℕ → ℤ × ℤ :=
  fun k => if h0 : k = 0 then x else if hk : k ≤ π.length then π[k - 1]'(by omega) else h (q + (k - π.length))

/-- `T` is an *admissible binary tree* of finite paths from `0` at `ω`: for every
binary word `σ`, the paths `T (σ ++ [false])` and `T (σ ++ [true])` properly extend `T σ`, neither is a
prefix of the other, and `Cyl_0(T σ) ≠ ∅`. -/
def IsAdmissibleTree (ω : Config) (T : List Bool → List (ℤ × ℤ)) : Prop :=
  ∀ σ : List Bool,
    (∀ b : Bool, T σ <+: T (σ ++ [b]) ∧ T σ ≠ T (σ ++ [b])) ∧
      ¬ T (σ ++ [false]) <+: T (σ ++ [true]) ∧ ¬ T (σ ++ [true]) <+: T (σ ++ [false]) ∧
      (cyl ω 0 (T σ)).Nonempty

/-! ### Basic API -/

theorem mem_cyl {ω : Config} {v : ℤ × ℤ} {P : List (ℤ × ℤ)} {g : ℕ → ℤ × ℤ} :
    g ∈ cyl ω v P ↔ g ∈ rays ω v ∧ ∀ i (hi : i < P.length), g (i + 1) = P[i] :=
  Iff.rfl

theorem cyl_subset_rays (ω : Config) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) : cyl ω v P ⊆ rays ω v :=
  fun _ hg => hg.1

@[simp] theorem cyl_nil (ω : Config) (v : ℤ × ℤ) : cyl ω v [] = rays ω v := by
  ext g
  simp [cyl]

theorem cyl_append_subset (ω : Config) (v : ℤ × ℤ) (P Q : List (ℤ × ℤ)) :
    cyl ω v (P ++ Q) ⊆ cyl ω v P := by
  intro g ⟨hg, hP⟩
  refine ⟨hg, fun i hi => ?_⟩
  have hi' : i < (P ++ Q).length := by simp; omega
  rw [hP i hi', List.getElem_append_left hi]

@[simp] theorem length_pathPrefix (g : ℕ → ℤ × ℤ) (k : ℕ) : (pathPrefix g k).length = k := by
  simp [pathPrefix]

theorem getElem_pathPrefix (g : ℕ → ℤ × ℤ) (k i : ℕ) (hi : i < (pathPrefix g k).length) :
    (pathPrefix g k)[i] = g (i + 1) := by
  simp [pathPrefix]

theorem mem_cyl_pathPrefix {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v) (k : ℕ) :
    g ∈ cyl ω v (pathPrefix g k) :=
  ⟨hg, fun i hi => (getElem_pathPrefix g k i hi).symm⟩

theorem EndsLT.endsLE {E g h : ℕ → ℤ × ℤ} (hlt : EndsLT E g h) : EndsLE E g h := by
  rcases hlt with ⟨hg, -⟩ | hc
  · exact Or.inr (Or.inl hg)
  · exact Or.inr (Or.inr hc)

theorem endsLE_of_coalesce {E g h : ℕ → ℤ × ℤ} (h' : Coalesce g h) : EndsLE E g h :=
  Or.inl h'

theorem connectorRay_zero (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (h : ℕ → ℤ × ℤ) (q : ℕ) :
    connectorRay x π h q 0 = x := by
  simp [connectorRay]

theorem connectorRay_of_lt {x : ℤ × ℤ} {π : List (ℤ × ℤ)} {h : ℕ → ℤ × ℤ} {q k : ℕ}
    (hk : π.length < k) : connectorRay x π h q k = h (q + (k - π.length)) := by
  have h0 : k ≠ 0 := by omega
  have h1 : ¬ k ≤ π.length := by omega
  simp [connectorRay, h0, h1]

theorem IsAllRootFamily.mem_rays {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsAllRootFamily ω H)
    (x : ℤ × ℤ) : H x ∈ rays ω x :=
  hH.1 x

theorem DirEdge.shift_fst (z : ℤ × ℤ) (e : DirEdge) : (e.shift z).1.1 = e.1.1 + z := rfl

theorem DirEdge.shift_snd (z : ℤ × ℤ) (e : DirEdge) : (e.shift z).1.2 = e.1.2 + z := rfl

end AhlbergHoffman.A2.PartD
