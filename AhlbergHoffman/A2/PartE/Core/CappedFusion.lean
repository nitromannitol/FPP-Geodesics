/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Excess
public import AhlbergHoffman.A2.PartD.Core.Fusion

/-!
# The capped fusion classes `S_{y,P,c,𝒞}`

Definitions for the fusion proposition, used with caps.

The constrained class for a root `y`, a prefix path `P`, a finite set `c` of rational upper bounds
on `q_g^y(x) := B_g(y, x) = sup_m (T(y, g_m) - T(x, g_m))` and a finite list `𝒞` of connector conditions is the set
of rays `g ∈ Cyl_y(P)` with `q_g^y(x) ≤ c_x` and all connector conditions. The part of it without caps is
the closed A2 class `PartD.fusionClass` (prefix cylinder and connectors); the caps are added here.

* `CapOK ω v h caps` — `q_h^v(x) ≤ c_x` for every cap `(x, c_x) ∈ caps`, with `q_h^v(x) = rayBusemann ω h v x`;
* `cappedClass ω v Q caps C` — the class `S_{v,Q,caps,C}(ω)`: `fusionClass ω v Q C` with the caps;
* `CappedFailure ω v Q caps C x` — the failure event `A` of the proof for the capped class: the class is
  nonempty but no member has a coalescing geodesic ray from the new source `x`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartD

/-- The caps of the class: `q_h^v(x) ≤ c_x` for every cap `(x, c_x)` of the finite list `caps`
(rational upper bounds), where `q_h^v(x) = B_h(v, x) = sup_m (T(v, h_m) - T(x, h_m))` is `rayBusemann ω h v x`
(defined for `h ∈ rays ω v`). -/
def CapOK (ω : Config) (v : Vertex) (h : Ray) (caps : List (Vertex × ℚ)) : Prop :=
  ∀ hh : h ∈ rays ω v, ∀ p ∈ caps, rayBusemann ω h v p.1 hh ≤ (p.2 : ℝ)

/-- The constrained class `S_{v,Q,caps,C}(ω)` of the fusion proposition for the root `v`, the prefix
path `Q = [v₁, …, v_k]` after `v`, the finite list `caps` of rational upper bounds on `q_g^v` and the finite list `C`
of connector conditions: the rays `g ∈ Cyl_v(Q; ω)` (satisfying every connector condition of `C`) with
`q_g^v(x) ≤ c_x` for all `(x, c_x) ∈ caps`. With `caps = []` this is `PartD.fusionClass ω v Q C`. -/
def cappedClass (ω : Config) (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) :
    Set Ray :=
  {h | h ∈ fusionClass ω v Q C ∧ CapOK ω v h caps}

/-- The failure event `A` of the proof of the fusion proposition for the capped class `S_{v,Q,caps,C}`
and the new source `x`: the class is nonempty but no member has a coalescing geodesic ray from `x`. -/
def CappedFailure (ω : Config) (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector)
    (x : Vertex) : Prop :=
  (cappedClass ω v Q caps C).Nonempty ∧ ∀ g ∈ cappedClass ω v Q caps C, ∀ ρ ∈ rays ω x, ¬ Coalesce ρ g

end AhlbergHoffman.A2.PartE
