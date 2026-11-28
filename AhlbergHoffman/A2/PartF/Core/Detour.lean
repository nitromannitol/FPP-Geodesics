/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core.Qbi

/-!
# Path-detour costs `Δ_{m,k₀}`, `Δ_∞^{+,k₀}` and `D_max^{+,k₀}`

Definitions for the detour costs. Finite paths, their edge sets, simplicity and passage times are the existing notions:
a finite path `π` from `u` to `v` is a walk `π : grid.Walk u v`, simple means `π.IsPath`, its edge set is
`π.edges`, and its passage time is `T_ω(π) = walkCost ω π` (`Statements/WalkCost.lean`, the sum of the weights
along `π`). The passage time of the segment `q[-r, s]` of a bigeodesic is the sum `segmentTime` of the weights of
its edges `{q_j, q_{j+1}}`, `-r ≤ j < s` (`T_ω(π) = Σ ω_{v_{i-1} v_i}`).

* `segEdges g a b` — the edge set `E(g[a, b])` of the segment of a path;
* `segmentTime ω q hq r s` — `T_ω(q[-r, s])` of the segment of the bigeodesic `q` (domain: `IsBigeodesic ω q`, which
  makes `q` a nearest-neighbour path);
* `detourCost ω q hq k₀ m hm` — `Δ_{m,k₀}(q; ω)`, in `[-∞, ∞]`, the infimum over `r ≥ 0`, `s ≥ m` and
  finite simple paths `π : q_{-r} → q_s` with `E(π) ∩ E(q⁺[k₀, m]) = ∅`; the domain `m > k₀` is a proof argument;
* `detourInfty ω q hq k₀` — `Δ_∞^{+,k₀}(q; ω) = sup_{m > k₀} Δ_{m,k₀}(q; ω)`;
* `detourMax ω x I₀ P` — `D_max^{+,k₀}(x; I₀, P_*; ω)`, `k₀ = P.length`, with `sup ∅ = -∞`.

That `Δ_{m,k₀} ≥ 0`, that it is nondecreasing in `m`, the limit formula and the Borel measurability of `Δ_∞` are
proved separately and are not part of the definitions.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- The edge set `E(g[a, b])` of the segment `g[a, b] = (g_a, …, g_b)` of a path `g`:
the edges `{g_i, g_{i+1}}` with `a ≤ i < b`. -/
def segEdges (g : ℕ → Vertex) (a b : ℕ) : Set (Sym2 Vertex) :=
  {e | ∃ i : ℕ, a ≤ i ∧ i < b ∧ e = s(g i, g (i + 1))}

/-- The passage time `T_ω(q[-r, s]) = Σ_{j=-r}^{s-1} ω_{\{q_j, q_{j+1}\}}` of the segment `q[-r, s]` of a bigeodesic
`q`: the sum of the weights of the edges `{q_j, q_{j+1}}`, `-r ≤ j < s`, which are edges
of `ℤ²` because `q` is a nearest-neighbour path (`adj_of_isBigeodesic`). -/
noncomputable def segmentTime (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (r s : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (-(r : ℤ)) (s : ℤ), (ω ⟨s(q i, q (i + 1)), adj_of_isBigeodesic hq i⟩ : ℝ)

/-- **`Δ_{m,k₀}(q; ω)`**, for a bigeodesic `q` (`IsBigeodesic ω q`; one usually takes `q ∈ 𝒫_x`
with distinct vertices, but the formula needs only the nearest-neighbour property), `k₀ ≥ 0` and `m > k₀`:
`inf { T_ω(π) - T_ω(q[-r, s]) : r ≥ 0, s ≥ m, π a finite simple path q_{-r} → q_s, E(π) ∩ E(q⁺[k₀, m]) = ∅ }`
in `[-∞, ∞]`, with `T_ω(π) = walkCost ω π` and `inf ∅ = +∞`. The domain `m > k₀` is the proof argument. -/
noncomputable def detourCost (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (k₀ m : ℕ) (_ : k₀ < m) :
    EReal :=
  ⨅ (r : ℕ) (s : ℕ) (_ : m ≤ s) (π : grid.Walk (q (-(r : ℤ))) (q (s : ℤ))) (_ : π.IsPath)
    (_ : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) k₀ m)),
    (((walkCost ω π : ℝ) - segmentTime ω q hq r s : ℝ) : EReal)

/-- **`Δ_∞^{+,k₀}(q; ω)`**: `sup_{m > k₀} Δ_{m,k₀}(q; ω)`, in `[-∞, ∞]` (its range `[0, ∞]` is a property). -/
noncomputable def detourInfty (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (k₀ : ℕ) : EReal :=
  ⨆ (m : ℕ) (hm : k₀ < m), detourCost ω q hq k₀ m hm

/-- **`D_max^{+,k₀}(x; I₀, P_*; ω)`**: `sup { Δ_∞^{+,k₀}(q; ω) : q ∈ Qbi_{x,I₀,P_*}(ω),
Δ_∞^{+,k₀}(q; ω) < ∞ }` with `k₀ = |P_*|` (`P = [P₁, …, P_{k₀}]` the vertices of `P_*` after the root), in
`[-∞, ∞]`, with `sup ∅ := -∞` (`sSup ∅ = ⊥`). -/
noncomputable def detourMax (ω : Config) (x : Vertex) (I₀ : Set Slope) (P : List Vertex) : EReal :=
  sSup {d : EReal | ∃ (q : ℤ → Vertex) (hq : q ∈ Qbi ω x I₀ P),
    d = detourInfty ω q (Qbi.isBigeodesic hq) P.length ∧ d < ⊤}

/-! ### Basic API -/

section API

variable {ω : Config} {q : ℤ → Vertex} {hq : IsBigeodesic ω q} {k₀ m : ℕ}

theorem detourCost_le_detourInfty (hm : k₀ < m) : detourCost ω q hq k₀ m hm ≤ detourInfty ω q hq k₀ :=
  le_iSup₂ (f := fun (m : ℕ) (hm : k₀ < m) => detourCost ω q hq k₀ m hm) m hm

theorem segEdges_mono {g : ℕ → Vertex} {a b b' : ℕ} (h : b ≤ b') : segEdges g a b ⊆ segEdges g a b' :=
  fun _ ⟨i, h1, h2, h3⟩ => ⟨i, h1, h2.trans_le h, h3⟩

end API

end AhlbergHoffman.A2.PartF
